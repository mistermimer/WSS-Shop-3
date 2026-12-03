"""Product Sales 1.4.1 for FunPay Cardinal 0.1.17.15+ / Python 3.11+.

Install this file into plugins/ and restart Cardinal. Telegram command: /sales.
Reads existing FunPay sales history on demand. No paid actions, auto-delivery
handlers, third-party endpoints or extra dependencies. Opt-in daily summaries.
Quantities and seller amounts come from full order details.
Only PAID and CLOSED orders enter sales totals; refunds are separate.
Dates returned by FunPayAPI are Moscow time; reports use Moscow time (UTC+3).
Reports live in memory. CSV is sent directly to the requesting administrator.
"""
from __future__ import annotations

import csv
import datetime as dt
import html
import io
import json
import logging
import math
import os
import re
import secrets
import threading
import time
from copy import copy
from dataclasses import dataclass, field, replace
from decimal import Decimal, InvalidOperation
from functools import partial
from typing import Any, Callable

NAME = "Product Sales — продажи по товарам"
VERSION = "1.4.1"
DESCRIPTION = "История продаж по товарам: заказы, количество, суммы, возвраты и CSV. Команда /sales."
CREDITS = "Custom plugin for your Cardinal installation"
UUID = "8275f8cb-4850-48ec-b563-9c0cf56d2d0e"
SETTINGS_PAGE = False
BIND_TO_DELETE = None

REPORT_TZ = dt.timezone(dt.timedelta(hours=3), "MSK")
FUNPAY_TZ = dt.timezone(dt.timedelta(hours=3), "MSK")
PAGE_SIZE = 5
MAX_PAGES = 2000
MAX_SECONDS = 900
REQUEST_DELAY = 0.8
PREFIX = "psales1:"
logger = logging.getLogger("FPC.ProductSales")
_scan_lock = threading.Lock()
_state_lock = threading.RLock()
_cancel = threading.Event()
_owner: tuple[int, int] | None = None
_snapshots: dict[str, tuple[float, int, int, Any]] = {}
_selections: dict[str, set[int]] = {}
SELECT_PAGE_SIZE = 10
DAILY_FILE = "storage/plugins/product_sales_daily.json"
GROUPS_UUID = "36abadad-de40-46e9-a00a-99011916d88d"
_daily_workers: set[tuple[int, int]] = set()
_daily_attempts: dict[int, float] = {}


@dataclass
class Period:
    label: str
    start: dt.datetime | None
    end: dt.datetime | None


def parse_period(argument: str, now: dt.datetime | None = None) -> Period:
    now = now or dt.datetime.now(REPORT_TZ)
    if now.tzinfo is None:
        now = now.replace(tzinfo=REPORT_TZ)
    today = now.astimezone(REPORT_TZ).date()
    text = argument.strip().lower()
    if text in ("all", "все", "всё"):
        return Period("Вся доступная история", None, None)
    end = today
    if text in ("today", "сегодня"):
        start = today
    elif text in ("yesterday", "вчера"):
        start = end = today - dt.timedelta(days=1)
    elif text in ("month", "месяц"):
        start = today.replace(day=1)
    elif re.fullmatch(r"\d{1,4}", text):
        days = int(text)
        if not 1 <= days <= 3660:
            raise ValueError("Укажи число дней от 1 до 3660.")
        start = today - dt.timedelta(days=days - 1)
    else:
        parts = text.split()
        try:
            if len(parts) != 2:
                raise ValueError
            start, end = (dt.date.fromisoformat(part) for part in parts)
        except (ValueError, TypeError):
            raise ValueError("Пример: /sales 30 или /sales 2026-11-01 2026-11-10") from None
        if start > end or end.year == 9999:
            raise ValueError("Проверь даты: начало должно быть не позже конца.")
    return Period(
        f"{start:%d.%m.%Y} — {end:%d.%m.%Y}",
        dt.datetime.combine(start, dt.time.min, REPORT_TZ),
        dt.datetime.combine(end + dt.timedelta(days=1), dt.time.min, REPORT_TZ),
    )


def order_datetime(value: Any) -> dt.datetime | None:
    if not isinstance(value, dt.datetime):
        return None
    if value.tzinfo is None:
        value = value.replace(tzinfo=FUNPAY_TZ)
    return value.astimezone(REPORT_TZ)


def number(value: Any, positive: bool = False) -> Decimal | None:
    if value is None or isinstance(value, bool):
        return None
    try:
        result = Decimal(str(value))
        if not result.is_finite() or result < 0 or (positive and result == 0):
            return None
        return result
    except (InvalidOperation, ValueError, TypeError):
        return None


def fmt(value: Decimal) -> str:
    text = format(value, "f")
    return text.rstrip("0").rstrip(".") if "." in text else text


def clean(value: Any) -> str:
    return " ".join(str(value or "").split())


def currency_code(value: Any) -> str:
    return clean(getattr(value, "code", None) or getattr(value, "name", None) or value or "?").upper()


def status_name(value: Any) -> str:
    return str(getattr(value, "name", value) or "UNKNOWN").upper()


@dataclass
class Product:
    category: str
    title: str
    variant: str
    currency: str
    orders: int = 0
    units: Decimal = Decimal(0)
    unknown_units: int = 0
    paid: int = 0
    closed: int = 0
    refunded: int = 0
    partial: int = 0
    unverified: int = 0
    revenue: Decimal = Decimal(0)
    unknown_revenue: int = 0
    group_id: str | None = None
    games: set[int] = field(default_factory=set)
    currency_totals: dict[str, Decimal] | None = None

    @property
    def identity(self) -> tuple[str, ...]:
        if self.group_id is not None:
            return (self.group_id,)
        return (self.category, self.title, self.variant, self.currency)

    def amounts(self) -> dict[str, Decimal]:
        return {self.currency: self.revenue} if self.currency_totals is None else self.currency_totals


def merge_currencies(rows: list[Product]) -> Product:
    if len(rows) == 1:
        return rows[0]
    totals = {row.currency: row.revenue for row in rows if row.orders}
    currencies = sorted(totals or {row.currency for row in rows})
    return replace(rows[0], currency=" + ".join(currencies), revenue=Decimal(0), currency_totals=totals,
                   orders=sum(row.orders for row in rows), units=sum((row.units for row in rows), Decimal(0)),
                   paid=sum(row.paid for row in rows), closed=sum(row.closed for row in rows),
                   unknown_units=sum(row.unknown_units for row in rows), refunded=sum(row.refunded for row in rows),
                   partial=sum(row.partial for row in rows), unverified=sum(row.unverified for row in rows),
                   unknown_revenue=sum(row.unknown_revenue for row in rows),
                   games=set().union(*(row.games for row in rows)))


@dataclass
class Report:
    period: Period
    products: dict[tuple[str, ...], Product] = field(default_factory=dict)
    scanned: int = 0
    selected: int = 0
    pages: int = 0
    complete: bool = True
    missing_dates: int = 0
    missing_details: int = 0
    notes: list[str] = field(default_factory=list)
    generated: dt.datetime = field(default_factory=lambda: dt.datetime.now(REPORT_TZ))
    scope: str = ""

    def rows(self, *, separate_currencies: bool = False) -> list[Product]:
        rows = self.products.values()
        if not separate_currencies:
            grouped = {}
            for row in rows:
                grouped.setdefault(row.identity, []).append(row)
            rows = [merge_currencies(bucket) for bucket in grouped.values()]
        return sorted(rows, key=lambda row: (-row.orders, row.category, row.title, row.variant, row.currency))


def add_order(report: Report, shortcut: Any, detail: Any | None, matcher=None) -> None:
    """Count the status from the sales list if the detailed card is unavailable."""
    status = status_name(getattr(detail if detail is not None else shortcut, "status", None))
    if status == "UNPAID":
        return
    category = clean(getattr(shortcut, "subcategory_name", None)) or "Без категории"
    section = getattr(detail, "subcategory", None) or getattr(shortcut, "subcategory", None)
    section_type = status_name(getattr(section, "type", None))
    title = clean(getattr(detail, "short_description", None)) if detail is not None else ""
    if not title and detail is not None and section_type == "CURRENCY":
        title = "Игровая валюта"
    if not title:
        title = clean(getattr(shortcut, "description", None)) or "Без названия"
        suffix = re.search(r",\s*([\d\s]+)\s*(?:шт|pcs)\.\s*$", title, re.IGNORECASE)
        if suffix and number(suffix.group(1).replace(" ", "")) == number(getattr(detail, "amount", None), True):
            title = title[:suffix.start()].strip() or title
    server, side = (clean(getattr(getattr(detail, attr, None), "name", None)) for attr in ("server", "side"))
    variant = " / ".join(dict.fromkeys(value for value in (server, side) if value))
    cur = currency_code(getattr(detail, "currency", None) or getattr(shortcut, "currency", None))
    key = (category, title, variant, cur)
    group_id = None
    game_id = None
    if matcher is not None and section_type == "COMMON":
        lot_id = (getattr(detail, "lot_id", None) or getattr(detail, "offer_id", None)
                  or getattr(shortcut, "lot_id", None) or getattr(shortcut, "offer_id", None))
        match = matcher.match(lot_id=lot_id, section_id=getattr(section, "id", None),
                              title=title, server=server, side=side)
        if match is not None:
            group, lot = match
            group_id = group.id
            game_id = getattr(getattr(section, "category", None), "id", None) or lot.game_id or lot.section_id
            category, title, variant = "Группа товаров", group.name, ""
            key = (group_id, cur)
    row = report.products.setdefault(key, Product(category, title, variant, cur, group_id=group_id))
    if status in ("PAID", "CLOSED"):
        row.orders += 1
        if game_id is not None:
            row.games.add(game_id)
        if status == "PAID":
            row.paid += 1
        else:
            row.closed += 1
        quantity = number(getattr(detail, "amount", None), positive=True)
        if quantity is None:
            row.unknown_units += 1
            report.complete = False
        else:
            row.units += quantity
        price = number(getattr(detail, "sum", None))
        if price is None:
            row.unknown_revenue += 1
            report.complete = False
        else:
            row.revenue += price
    elif status == "REFUNDED":
        row.refunded += 1
    elif status == "PARTIALLY_REFUNDED":
        row.partial += 1
    else:
        row.unverified += 1
        report.complete = False


class Cancelled(Exception):
    pass


class ScanProblem(Exception):
    pass


class ReadProblem(ScanProblem):
    def __init__(self, message, retry_single=False):
        super().__init__(message)
        self.retry_single = retry_single


class SalesPageAccount:
    """Delegate to Cardinal's account with a repaired sales filter for this read only."""

    def __init__(self, account):
        object.__setattr__(self, "_account", account)

    def __getattr__(self, name):
        return getattr(self._account, name)

    def __setattr__(self, name, value):
        setattr(self._account, name, value)

    def method(self, request_method, api_method, *args, **kwargs):
        response = self._account.method(request_method, api_method, *args, **kwargs)
        from bs4 import BeautifulSoup

        page = BeautifulSoup(response.content.decode("utf-8"), "lxml")
        options = [option for option in page.select('select[name="game"] option[value]')
                   if option["value"] and not (option.get("data-data") or "").strip()]
        if not options:
            return response
        for option in options:
            # Cardinal 0.1.17 calls json.loads on each nonempty game's data-data.
            option["data-data"] = "[]"
        repaired = copy(response)
        repaired._content = page.encode("utf-8")
        return repaired


class Scanner:
    def __init__(self, account: Any, progress: Callable[[int, int], None] | None = None,
                 cancelled: Callable[[], bool] | None = None, delay: float = REQUEST_DELAY,
                 pause: Callable[[float], None] = time.sleep, max_pages: int = MAX_PAGES,
                 max_seconds: float = MAX_SECONDS, grouping=None):
        self.account = account
        self.progress = progress or (lambda *_: None)
        self.cancelled = cancelled or (lambda: False)
        self.delay = delay
        self.pause = pause
        self.max_pages = max_pages
        self.max_seconds = max_seconds
        self.started = time.monotonic()
        self.calls = 0
        self.grouping = grouping

    def checkpoint(self) -> None:
        if self.cancelled():
            raise Cancelled
        if time.monotonic() - self.started >= self.max_seconds:
            raise ScanProblem("Достигнут лимит 15 минут. Выбери более короткий период и повтори сбор.")

    def wait(self, seconds: float) -> None:
        while seconds > 0:
            self.checkpoint()
            step = min(0.2, seconds)
            self.pause(step)
            seconds -= step
        self.checkpoint()

    def call(self, method: Callable, *, stage: str, **kwargs) -> Any:
        for attempt in range(3):
            self.checkpoint()
            if self.calls:
                self.wait(self.delay)
            self.calls += 1
            try:
                return method(**kwargs)
            except (Cancelled, ScanProblem):
                raise
            except Exception as exc:
                response = getattr(exc, "response", None)
                code = getattr(response, "status_code", None)
                error = type(exc).__name__
                logger.warning("Product Sales: read request failed (%s; %s, HTTP %s).", stage, error, code)
                if code in (401, 403) or error == "UnauthorizedError":
                    raise ReadProblem(f"{stage}: FunPay отклонил доступ. Проверь подключение аккаунта в Cardinal.") from None
                if code in (200, 400, 404, 422) or isinstance(exc, (AttributeError, IndexError, KeyError, TypeError, ValueError)):
                    problem = f"HTTP {code}" if code is not None else error
                    raise ReadProblem(f"{stage}: не удалось разобрать ответ ({problem}).", retry_single=True) from None
                if attempt == 2:
                    problem = f"HTTP {code}" if code is not None else error
                    raise ReadProblem(f"{stage}: запрос завершился ошибкой после трёх попыток ({problem}).") from None
                retry_after = getattr(response, "headers", {}).get("Retry-After", "") if response is not None else ""
                try:
                    seconds = min(30.0, max(1.0, float(retry_after)))
                    if not math.isfinite(seconds):
                        seconds = 2 ** (attempt + 1)
                except (ValueError, TypeError):
                    seconds = 2 ** (attempt + 1)
                self.wait(seconds)

    def group_matcher(self, report):
        grouping = self.grouping
        if grouping is None:
            return None
        try:
            groups = grouping.store_for(self.account.id).load()
        except grouping.GroupError:
            report.notes.append("Настройки групп не прочитаны. Сводка показывает исходные товарные позиции.")
            return None
        if not groups:
            return None
        sections = {lot.section_id for group in groups for lot in (*group.lots, *group.previous_titles)}
        catalog = {}
        for section_id in sorted(sections):
            try:
                offers = self.call(self.account.get_my_subcategory_lots, stage="Лоты раздела",
                                   subcategory_id=section_id, locale="ru")
            except ScanProblem:
                continue
            catalog[section_id] = grouping.lot_references(offers).values()
        missing = len(sections) - len(catalog)
        if missing:
            report.notes.append(f"Не получены лоты из {missing} разделов. Для них группировка работает только по ID лота.")
        return grouping.OrderMatcher(groups, catalog)

    def sales_page(self, **kwargs):
        get_sales = self.account.get_sales
        if not kwargs["start_from"] and getattr(get_sales, "__module__", None) == "FunPayAPI.account":
            return get_sales.__func__(SalesPageAccount(self.account), **kwargs)
        return get_sales(**kwargs)

    def detail_cards(self, order_ids):
        options = dict(include_details=True, include_users=True, include_review=False, locale="ru")
        batch = getattr(self.account, "get_orders_by_ids", None)
        single = getattr(self.account, "get_order", None)
        details = {}
        if batch is not None:
            try:
                response = self.call(partial(batch, *order_ids), stage="Карточки заказов", **options)
            except ReadProblem as exc:
                if not exc.retry_single:
                    return details
            else:
                if isinstance(response, dict):
                    details.update(response)
                else:
                    logger.warning("Product Sales: read request failed (Карточки заказов, неверный формат).")
        if single is not None:
            for order_id in order_ids:
                if details.get(order_id) is None:
                    try:
                        details[order_id] = self.call(partial(single, order_id), stage="Карточка заказа", **options)
                    except ReadProblem as exc:
                        if not exc.retry_single:
                            break
        return details

    def run(self, period: Period) -> Report:
        result = Report(period)
        seen: set[str] = set()
        cursors: set[str] = set()
        cursor = None
        locale = "ru"
        subcategories = None
        try:
            matcher = self.group_matcher(result)
            for page in range(1, self.max_pages + 1):
                self.checkpoint()
                response = self.call(
                    self.sales_page, stage="Список продаж", start_from=cursor, include_paid=True,
                    include_closed=True, include_refunded=True, locale=locale,
                    subcategories=subcategories,
                )
                if not isinstance(response, (tuple, list)) or len(response) != 4:
                    raise ScanProblem("Формат FunPayAPI отличается от Cardinal 0.1.17.15.")
                next_cursor, batch, locale, subcategories = response
                result.pages = page
                selected = []
                for shortcut in batch:
                    order_id = str(getattr(shortcut, "id", "")).lstrip("#")
                    if not order_id or order_id == "ADTEST" or order_id in seen:
                        continue
                    seen.add(order_id)
                    result.scanned += 1
                    date = order_datetime(getattr(shortcut, "date", None))
                    if period.start is not None:
                        if date is None:
                            result.missing_dates += 1
                            result.complete = False
                            continue
                        if not period.start <= date < period.end:
                            continue
                    selected.append(shortcut)
                    result.selected += 1
                for offset in range(0, len(selected), 10):
                    group = selected[offset:offset + 10]
                    ids = [str(order.id).lstrip("#") for order in group]
                    details = self.detail_cards(ids)
                    for shortcut, order_id in zip(group, ids):
                        detail = details.get(order_id)
                        seller_id = getattr(detail, "seller_id", None)
                        account_id = getattr(self.account, "id", None)
                        if detail is not None and seller_id is not None and account_id is not None and seller_id != account_id:
                            detail = None
                        if detail is None:
                            result.missing_details += 1
                            result.complete = False
                        add_order(result, shortcut, detail, matcher)
                    self.progress(result.scanned, result.selected)
                self.progress(result.scanned, result.selected)
                if not next_cursor:
                    break
                next_cursor = str(next_cursor)
                if next_cursor in cursors or next_cursor == cursor or not batch:
                    raise ScanProblem("FunPay повторил страницу истории. Повтори сбор позже.")
                cursors.add(next_cursor)
                cursor = next_cursor
            else:
                raise ScanProblem("Достигнут лимит 2000 страниц; история загружена частично.")
        except ScanProblem as exc:
            result.complete = False
            result.notes.append(str(exc))
        result.generated = dt.datetime.now(REPORT_TZ)
        return result


def short(value: str, limit: int) -> str:
    return html.escape(value[:limit] + ("…" if len(value) > limit else ""))


def currency_amounts(totals, symbols=None):
    symbols = symbols or {}
    return " + ".join(f"{fmt(value)} {html.escape(symbols.get(currency, currency))}"
                      for currency, value in sorted(totals.items())) or "0"


def render_report(report: Report, page: int = 0) -> tuple[str, int, int]:
    rows = report.rows()
    pages = max(1, math.ceil(len(rows) / PAGE_SIZE))
    page = min(max(0, page), pages - 1)
    lines = ["📊 <b>Продажи по товарам</b>", html.escape(report.period.label) + " · UTC+3"]
    if report.scope:
        lines.append(html.escape(report.scope))
    if not report.complete:
        lines += ["⚠️ <b>ОТЧЁТ НЕПОЛНЫЙ</b> — смотри пояснения ниже."]
    total = sum(row.orders for row in rows)
    if total or report.complete:
        lines += [f"Оплаченных заказов: <b>{total}</b> · строк товаров: {len(rows)}",
                  "В итог входят оплаченные и подтверждённые заказы.",
                  "Полные и частичные возвраты показаны отдельно."]
    else:
        lines.append("Количество оплаченных заказов за этот период неизвестно.")
    for index, row in enumerate(rows[page * PAGE_SIZE:(page + 1) * PAGE_SIZE], page * PAGE_SIZE + 1):
        title = short(row.title, 90)
        if row.variant:
            title += " · " + short(row.variant, 40)
        units = fmt(row.units) + " ед."
        if row.unknown_units:
            units = (f"{units} + ? в {row.unknown_units} заказах"
                     if row.unknown_units < row.orders else "не уточнено")
        if row.unknown_revenue and row.unknown_revenue == row.orders:
            amount = "не уточнена"
        else:
            amount = currency_amounts(row.amounts())
            if row.unknown_revenue:
                amount += f" + ? в {row.unknown_revenue} заказах"
        category = f"Разделов FunPay: {len(row.games)}" if row.group_id is not None else short(row.category, 45)
        lines += ["", f"<b>{index}. {title}</b>", category,
                  f"Заказов: {row.orders} · количество: <b>{units}</b>",
                  f"Подтверждено: {row.closed} · ожидают подтверждения: {row.paid}",
                  f"Сумма: {amount}"]
        if row.refunded or row.partial or row.unverified:
            lines += [f"Возвратов: {row.refunded} · частичных: {row.partial} · не уточнено: {row.unverified}"]
    if not rows and report.complete:
        lines += ["", "В полученных данных нет продаж за выбранный период."]
    if report.missing_dates:
        lines += [f"⚠️ Без даты: {report.missing_dates} заказов; в период не включены."]
    if report.missing_details:
        lines += [f"⚠️ Карточки не получены: {report.missing_details}. Для этих заказов сумма и количество неизвестны."]
    lines += ["⚠️ " + html.escape(note) for note in report.notes]
    lines += ["", f"Страница {page + 1}/{pages} · обновлено {report.generated:%d.%m %H:%M} UTC+3",
              "Количество — единицы лота FunPay. В CSV суммы разбиты по валютам."]
    return "\n".join(lines), page, pages


def csv_safe(value: Any) -> str:
    text = str(value)
    if text.lstrip().startswith(("=", "+", "-", "@")) or text.startswith(("\t", "\r", "\n")):
        text = "'" + text
    return text


def render_brief(report: Report) -> list[str]:
    rows = report.rows()
    totals: dict[str, Decimal] = {}
    for row in rows:
        if row.unknown_revenue and row.unknown_revenue == row.orders:
            continue
        for currency, revenue in row.amounts().items():
            totals[currency] = totals.get(currency, Decimal(0)) + revenue
    symbols = {"RUB": "₽", "USD": "$", "EUR": "€"}
    lines = ["📊 <b>Краткая сводка продаж</b>", html.escape(report.period.label) + " · МСК, UTC+3", ""]
    if report.scope:
        lines += [html.escape(report.scope)]
    if not report.complete:
        lines += ["⚠️ <b>ОТЧЁТ НЕПОЛНЫЙ</b>"]
    orders = sum(row.orders for row in rows)
    unknown_revenue = sum(row.unknown_revenue for row in rows)
    if orders or report.complete:
        lines.append(f"✅ Покупок: <b>{orders}</b>")
        if unknown_revenue and unknown_revenue == orders:
            lines.append("💰 Сумма заказов пока неизвестна.")
        else:
            label = "Известная сумма продаж" if unknown_revenue else "Сумма продаж"
            lines.append(f"💰 {label}: <b>{currency_amounts(totals, symbols)}</b>")
    else:
        lines.append("Количество оплаченных заказов за этот период неизвестно.")
    if orders:
        lines += ["", "<b>Проданные товары:</b>"]
    for row in rows:
        if not row.orders:
            continue
        title = short(row.title, 72)
        if row.variant:
            title += " · " + short(row.variant, 24)
        quantity = f" / {fmt(row.units)} ед." if row.units != row.orders and row.unknown_units < row.orders else ""
        if row.unknown_units:
            quantity += f" / кол-во не уточнено в {row.unknown_units} зак."
        sections = f" · разделов: {len(row.games)}" if row.group_id is not None else ""
        if row.unknown_revenue == row.orders:
            amount = ", сумма неизвестна"
        else:
            amount = f", на <b>{currency_amounts(row.amounts(), symbols)}</b>"
            if row.unknown_revenue:
                amount += " + неуточнённая сумма"
        lines.append(f"• {title} — <b>{row.orders}</b> покупок{quantity}{amount}{sections}")
    if not orders and report.complete:
        lines += ["В полученных данных продаж за период нет."]
    refunds, partial = sum(r.refunded for r in rows), sum(r.partial for r in rows)
    if refunds or partial:
        lines += ["", f"↩️ Возвраты отдельно: {refunds} полных, {partial} частичных."]
    if report.missing_dates or report.missing_details:
        lines += [f"⚠️ Не уточнено: без даты {report.missing_dates}, без карточки {report.missing_details}."]
    lines += ["⚠️ " + html.escape(note) for note in report.notes]
    chunks, chunk = [], ""
    for line in lines:
        if len(chunk) + len(line) + 1 > 3300:
            chunks.append(chunk)
            chunk = "📊 <b>Сводка — продолжение</b>\n"
        chunk += line + "\n"
    if chunk:
        chunks.append(chunk.rstrip())
    return chunks


def selected_report(report: Report, indices: set[int]) -> Report:
    rows = report.rows()
    if not indices:
        raise ValueError("Сначала отметь хотя бы один товар.")
    if any(not isinstance(i, int) or isinstance(i, bool) or i < 0 or i >= len(rows) for i in indices):
        raise ValueError("Некорректный выбор товаров. Открой список заново.")
    identities = {rows[i].identity for i in indices}
    products = {key: row for key, row in report.products.items() if row.identity in identities}
    return replace(report, products=products, notes=list(report.notes),
                   scope=f"Выбрано товарных позиций: {len(identities)} из {len(rows)}")


def load_daily() -> dict:
    with _state_lock:
        if not os.path.exists(DAILY_FILE):
            return {"version": 1, "subscribers": {}}
        with open(DAILY_FILE, encoding="utf-8") as stream:
            config = json.load(stream)
        if not isinstance(config, dict) or not isinstance(config.get("subscribers"), dict):
            raise ValueError("Некорректные настройки ежедневной сводки")
        if config.get("report_timezone") != "MSK":
            now = dt.datetime.now(REPORT_TZ)
            for entry in config["subscribers"].values():
                if not isinstance(entry, dict) or not entry.get("enabled"):
                    continue
                clock = entry.get("time", "00:05")
                if not re.fullmatch(r"(?:[01]\d|2[0-3]):[0-5]\d", str(clock)):
                    clock = "00:05"
                    entry["time"] = clock
                first = now.date() + dt.timedelta(days=int(now.strftime("%H:%M") >= clock))
                entry["not_before"] = first.isoformat()
                entry["last_sent"] = None
            config["report_timezone"] = "MSK"
            save_daily(config)
        return config


def save_daily(config: dict) -> None:
    with _state_lock:
        config["report_timezone"] = "MSK"
        os.makedirs(os.path.dirname(DAILY_FILE), exist_ok=True)
        temporary = DAILY_FILE + ".tmp"
        with open(temporary, "w", encoding="utf-8") as stream:
            json.dump(config, stream, ensure_ascii=False)
        os.chmod(temporary, 0o600)
        os.replace(temporary, DAILY_FILE)


def configure_daily(user_id: int, chat_id: int, argument: str, now: dt.datetime | None = None) -> str:
    now = (now or dt.datetime.now(REPORT_TZ)).astimezone(REPORT_TZ)
    argument = argument.strip().lower()
    with _state_lock:
        config = load_daily()
        subscribers = config["subscribers"]
        previous = subscribers.get(str(user_id), {})
        if not argument:
            return (f"Ежедневная сводка: в {previous['time']} UTC+3 за предыдущий день."
                    if previous.get("enabled") else "Ежедневная сводка выключена. Включить: /sales_daily on")
        if argument in ("off", "выкл"):
            previous["enabled"] = False
            subscribers[str(user_id)] = previous
            save_daily(config)
            return "Ежедневная сводка выключена."
        clock = "00:05" if argument in ("on", "вкл") else argument
        if not re.fullmatch(r"(?:[01]\d|2[0-3]):[0-5]\d", clock):
            return "Пример: /sales_daily on, /sales_daily 09:00 или /sales_daily off"
        due_date = now.date()
        if now.strftime("%H:%M") >= clock:
            due_date += dt.timedelta(days=1)
        subscribers[str(user_id)] = {"chat_id": chat_id, "enabled": True, "time": clock,
                                      "not_before": due_date.isoformat(), "last_sent": None}
        save_daily(config)
        return f"Включено: сводка за предыдущий день в {clock} по Москве. Первая: {due_date:%d.%m.%Y}."


def daily_due(entry: dict, now: dt.datetime) -> bool:
    today = now.astimezone(REPORT_TZ).date().isoformat()
    return bool(entry.get("enabled") and entry.get("not_before", today) <= today
                and entry.get("last_sent") != today and now.astimezone(REPORT_TZ).strftime("%H:%M") >= entry.get("time", "99:99"))


def send_brief(bot, chat_id: int, report: Report) -> None:
    for text in render_brief(report):
        bot.send_message(chat_id, text, parse_mode="HTML")


def enabled_grouping(cardinal):
    installed = cardinal.plugins.get(GROUPS_UUID)
    if installed and installed.enabled:
        from plugins import rxp_product_groups

        return rxp_product_groups
    return None


def daily_tick(c, now: dt.datetime | None = None, run_id: int | None = None) -> None:
    global _owner
    now = now or dt.datetime.now(REPORT_TZ)
    run_id = c.run_id if run_id is None else run_id
    plugin = c.plugins.get(UUID)
    if not plugin or not plugin.enabled or not c.telegram or not getattr(c.account, "is_initiated", False):
        return
    entries = load_daily()["subscribers"]
    for uid, entry in entries.items():
        user_id = int(uid)
        if user_id not in c.telegram.authorized_users or not daily_due(entry, now):
            continue
        chat_id = int(entry["chat_id"])
        if chat_id != user_id or time.monotonic() - _daily_attempts.get(user_id, -1e9) < 600:
            continue
        if not _scan_lock.acquire(blocking=False):
            return
        _daily_attempts[user_id] = time.monotonic()
        try:
            _cancel.clear()
            with _state_lock:
                _owner = (chat_id, user_id)
            def stopped():
                current = c.plugins.get(UUID)
                return (_cancel.is_set() or c.run_id != run_id or not current or not current.enabled
                        or user_id not in c.telegram.authorized_users)
            report = Scanner(c.account, cancelled=stopped, grouping=enabled_grouping(c)).run(parse_period("yesterday", now))
            current = load_daily()["subscribers"].get(uid, {})
            if stopped() or not daily_due(current, now):
                continue
            send_brief(c.telegram.bot, chat_id, report)
            with _state_lock:
                config = load_daily()
                if uid in config["subscribers"]:
                    config["subscribers"][uid]["last_sent"] = now.astimezone(REPORT_TZ).date().isoformat()
                    save_daily(config)
        except Cancelled:
            pass
        finally:
            with _state_lock:
                _owner = None
            _scan_lock.release()


def start_daily(c, *args) -> None:
    key = (id(c), c.run_id)
    with _state_lock:
        if key in _daily_workers or c.telegram is None:
            return
        _daily_workers.add(key)
    def loop():
        try:
            while c.run_id == key[1]:
                try:
                    daily_tick(c, run_id=key[1])
                except Exception as exc:
                    logger.error("Product Sales daily: %s", type(exc).__name__)
                for _ in range(30):
                    if c.run_id != key[1]:
                        return
                    time.sleep(1)
        finally:
            with _state_lock:
                _daily_workers.discard(key)
    threading.Thread(target=loop, name="ProductSalesDaily", daemon=True).start()


def csv_bytes(report: Report) -> bytes:
    if not report.products and not report.complete:
        raise ValueError("Нет полученных данных для CSV. Повтори сбор отчёта.")
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, delimiter=";")
    writer.writerow(["Категория", "Товар", "Вариант", "Валюта", "Оплаченных заказов",
                     "Количество единиц (если полностью известно)", "Известная часть количества",
                     "Заказов с неизвестным количеством", "Подтверждено заказов",
                     "Ожидают подтверждения", "Полных возвратов", "Частичных возвратов",
                     "Неуточненных заказов", "Сумма оплаченных заказов (известная часть)",
                     "Заказов с неизвестной суммой", "Полнота отчета", "Период", "Обновлено UTC+3", "Выбор товаров"])
    for row in report.rows(separate_currencies=True):
        writer.writerow([
            *(csv_safe(text) for text in (row.category, row.title, row.variant, row.currency)),
            row.orders, fmt(row.units).replace(".", ",") if not row.unknown_units else "",
            fmt(row.units).replace(".", ","), row.unknown_units, row.closed, row.paid,
            row.refunded, row.partial, row.unverified, fmt(row.revenue).replace(".", ","),
            row.unknown_revenue, "полный" if report.complete else "НЕПОЛНЫЙ",
            csv_safe(report.period.label), report.generated.isoformat(timespec="seconds"), csv_safe(report.scope),
        ])
    return stream.getvalue().encode("utf-8-sig")


def init_plugin(c, *args) -> None:
    if c.telegram is None:
        return
    from telebot.types import InlineKeyboardButton as Button, InlineKeyboardMarkup as Keyboard
    tg, bot = c.telegram, c.telegram.bot

    def allowed(obj) -> bool:
        chat = getattr(obj, "chat", None) or getattr(getattr(obj, "message", None), "chat", None)
        user = getattr(obj, "from_user", None)
        plugin = c.plugins.get(UUID)
        return bool(plugin and plugin.enabled and user and user.id in tg.authorized_users
                    and chat and chat.type == "private")

    def menu_keyboard(select=False):
        keyboard = Keyboard(row_width=2)
        for label, period in (("Сегодня", "today"), ("Вчера", "yesterday"), ("7 дней", "7"),
                              ("30 дней", "30"), ("Этот месяц", "month"), ("Всё время", "all")):
            keyboard.add(Button(label, callback_data=PREFIX + ("pickrun:" if select else "run:") + period))
        return keyboard

    def report_keyboard(token, page, pages):
        keyboard = Keyboard(row_width=2)
        buttons = []
        if page:
            buttons.append(Button("← Назад", callback_data=f"{PREFIX}page:{token}:{page - 1}"))
        if page + 1 < pages:
            buttons.append(Button("Далее →", callback_data=f"{PREFIX}page:{token}:{page + 1}"))
        if buttons:
            keyboard.add(*buttons)
        keyboard.add(Button("📄 Скачать CSV", callback_data=PREFIX + "csv:" + token))
        keyboard.add(Button("Краткая сводка", callback_data=PREFIX + "brief:" + token))
        keyboard.add(Button("☑ Выбрать товары", callback_data=PREFIX + "choose:" + token + ":0"))
        keyboard.add(Button("Выбрать период", callback_data=PREFIX + "menu"))
        return keyboard

    def send_menu(chat_id, select=False):
        bot.send_message(chat_id,
                         "📊 <b>Продажи по товарам</b>\nВыбери период или введи:\n"
                         "<code>/sales 30</code>\n<code>/sales all</code>\n"
                         "<code>/sales 2026-11-01 2026-11-10</code>\n\n"
                         "Отчёты используют московское время (UTC+3).\n"
                         "Для первого сбора большой истории может потребоваться несколько минут.\n"
                         "Выбрать несколько товаров: /sales_select\n"
                         "Остановить сбор: /sales_cancel", reply_markup=menu_keyboard(select), parse_mode="HTML")

    def remember(report, chat_id, user_id):
        token, now = secrets.token_hex(6), time.monotonic()
        with _state_lock:
            for key, value in list(_snapshots.items()):
                if now - value[0] > 3600:
                    del _snapshots[key]
                    _selections.pop(key, None)
            while len(_snapshots) >= 8:
                old = next(iter(_snapshots))
                del _snapshots[old]
                _selections.pop(old, None)
            _snapshots[token] = (now, chat_id, user_id, report)
            _selections[token] = set()
        return token

    def selection_view(token, report, page=0):
        rows = report.rows()
        pages = max(1, math.ceil(len(rows) / SELECT_PAGE_SIZE))
        page = min(max(0, page), pages - 1)
        with _state_lock:
            selected = set(_selections.get(token, set()))
        keyboard = Keyboard(row_width=1)
        titles = [r.title for r in rows]
        for index in range(page * SELECT_PAGE_SIZE, min(len(rows), (page + 1) * SELECT_PAGE_SIZE)):
            row = rows[index]
            title = row.title[:65] + ("…" if len(row.title) > 65 else "")
            if row.variant:
                title += " · " + row.variant[:20]
            if titles.count(row.title) > 1:
                title += " · " + row.category[:25]
            mark = "✅" if index in selected else "⬜"
            label = f"{mark} {index + 1}. {title} — {row.orders} покупок · {row.currency}"
            keyboard.add(Button(label, callback_data=f"{PREFIX}toggle:{token}:{index}:{page}"))
        nav = []
        if page:
            nav.append(Button("← Назад", callback_data=f"{PREFIX}choose:{token}:{page - 1}"))
        if page + 1 < pages:
            nav.append(Button("Далее →", callback_data=f"{PREFIX}choose:{token}:{page + 1}"))
        if nav:
            keyboard.row(*nav)
        keyboard.row(Button("Выбрать все", callback_data=f"{PREFIX}all:{token}:{page}"),
                     Button("Снять выбор", callback_data=f"{PREFIX}clear:{token}:{page}"))
        keyboard.add(Button(f"📊 Получить сводку ({len(selected)})", callback_data=f"{PREFIX}picked:{token}"))
        text = ("☑ <b>Выбери товары</b>\n" + html.escape(report.period.label) + " · МСК\n\n"
                "Нажимай на товары, чтобы поставить или убрать отметки.\n"
                f"Выбрано: <b>{len(selected)}</b> · страница {page + 1}/{pages}\n"
                "Цифры на кнопках — покупки за выбранный период, не остатки товара.")
        if not rows:
            text += "\nЗа этот период товарных позиций не найдено."
        if not report.complete:
            text += "\n⚠️ Исходный отчёт неполный; это будет отмечено и в сводке."
        return text, keyboard

    def worker(chat_id, user_id, period, message_id, brief=False):
        global _owner
        run_id = c.run_id
        last_progress = 0.0

        def stopped():
            plugin = c.plugins.get(UUID)
            return (_cancel.is_set() or c.run_id != run_id or not plugin or not plugin.enabled
                    or user_id not in tg.authorized_users)

        def progress(scanned, selected):
            nonlocal last_progress
            if time.monotonic() - last_progress < 8:
                return
            last_progress = time.monotonic()
            try:
                bot.edit_message_text(
                    f"⏳ Читаю историю FunPay…\nПросмотрено: {scanned}\nЗа выбранный период: {selected}\n"
                    "Остановить: /sales_cancel", chat_id, message_id, parse_mode="HTML")
            except Exception:
                pass

        try:
            report = Scanner(c.account, progress, stopped, grouping=enabled_grouping(c)).run(period)
            if stopped():
                raise Cancelled
            token = remember(report, chat_id, user_id)
            if brief == "select":
                text, keyboard = selection_view(token, report)
                bot.edit_message_text(text, chat_id, message_id, parse_mode="HTML", reply_markup=keyboard)
                return
            if brief:
                send_brief(bot, chat_id, report)
                bot.edit_message_text("Краткая сводка готова. CSV и подробности — по кнопкам ниже.",
                                      chat_id, message_id, reply_markup=report_keyboard(token, 0, 1))
                return
            text, page, pages = render_report(report)
            bot.edit_message_text(text, chat_id, message_id, parse_mode="HTML",
                                  reply_markup=report_keyboard(token, page, pages))
        except Cancelled:
            if user_id in tg.authorized_users:
                bot.send_message(chat_id, "Сбор отчёта остановлен.")
        except Exception as exc:
            logger.error("Product Sales: report failed (%s).", type(exc).__name__)
            if user_id in tg.authorized_users:
                bot.send_message(chat_id, "Не удалось сформировать отчёт. Повтори /sales; подробности в логах Cardinal.")
        finally:
            with _state_lock:
                _owner = None
            _scan_lock.release()

    def start(chat_id, user_id, argument, brief=False):
        global _owner
        try:
            period = parse_period(argument)
        except ValueError as exc:
            bot.send_message(chat_id, html.escape(str(exc)), parse_mode="HTML")
            return
        if not getattr(c.account, "is_initiated", False):
            bot.send_message(chat_id, "Cardinal ещё подключается к FunPay. Повтори команду чуть позже.")
            return
        if not _scan_lock.acquire(blocking=False):
            bot.send_message(chat_id, "Сбор отчёта уже выполняется. Дождись окончания или используй /sales_cancel.")
            return
        try:
            _cancel.clear()
            with _state_lock:
                _owner = (chat_id, user_id)
            message = bot.send_message(chat_id, "⏳ Читаю историю FunPay… Остановить: /sales_cancel")
            threading.Thread(target=worker, args=(chat_id, user_id, period, message.message_id, brief),
                             name="ProductSalesRead", daemon=True).start()
        except Exception:
            with _state_lock:
                _owner = None
            _scan_lock.release()
            raise

    def command(message):
        if not allowed(message):
            return
        argument = (message.text or "").split(maxsplit=1)
        if len(argument) == 1:
            send_menu(message.chat.id)
        else:
            start(message.chat.id, message.from_user.id, argument[1])

    def cancel_command(message):
        if not allowed(message):
            return
        with _state_lock:
            owner = _owner
        if owner == (message.chat.id, message.from_user.id):
            _cancel.set()
            bot.send_message(message.chat.id, "Останавливаю сбор после текущего запроса FunPay…")
        else:
            bot.send_message(message.chat.id, "У тебя сейчас нет запущенного сбора отчёта.")

    def brief_command(message):
        if allowed(message):
            parts = (message.text or "").split(maxsplit=1)
            start(message.chat.id, message.from_user.id, parts[1] if len(parts) > 1 else "today", True)

    def daily_command(message):
        if allowed(message):
            parts = (message.text or "").split(maxsplit=1)
            text = configure_daily(message.from_user.id, message.chat.id, parts[1] if len(parts) > 1 else "")
            bot.send_message(message.chat.id, text)

    def select_command(message):
        if not allowed(message):
            return
        parts = (message.text or "").split(maxsplit=1)
        if len(parts) == 1:
            send_menu(message.chat.id, select=True)
        else:
            start(message.chat.id, message.from_user.id, parts[1], "select")

    def callback(call):
        if not allowed(call):
            bot.answer_callback_query(call.id, "Нет доступа к этому отчёту.", show_alert=True)
            return
        parts = call.data[len(PREFIX):].split(":")
        action = parts[0]
        bot.answer_callback_query(call.id)
        chat_id, user_id = call.message.chat.id, call.from_user.id
        if action == "menu":
            send_menu(chat_id)
            return
        if action == "run" and len(parts) == 2:
            start(chat_id, user_id, parts[1])
            return
        if action == "pickrun" and len(parts) == 2:
            start(chat_id, user_id, parts[1], "select")
            return
        if action not in ("page", "csv", "brief", "choose", "toggle", "all", "clear", "picked") or len(parts) < 2:
            return
        with _state_lock:
            snapshot = _snapshots.get(parts[1])
        if snapshot is None or snapshot[1:3] != (chat_id, user_id) or time.monotonic() - snapshot[0] > 3600:
            bot.send_message(chat_id, "Этот отчёт устарел или принадлежит другому пользователю. Открой /sales.")
            return
        report = snapshot[3]
        token = parts[1]
        if action == "picked":
            with _state_lock:
                selected = set(_selections.get(token, set()))
            try:
                filtered = selected_report(report, selected)
            except ValueError as exc:
                bot.send_message(chat_id, str(exc))
                return
            send_brief(bot, chat_id, filtered)
            frozen_token = remember(filtered, chat_id, user_id)
            bot.send_message(chat_id, "Сводка по выбранным товарам готова. CSV содержит только этот выбор.",
                             reply_markup=report_keyboard(frozen_token, 0, 1))
        elif action in ("choose", "toggle", "all", "clear"):
            page = 0
            if action == "toggle":
                if len(parts) != 4 or not parts[2].isdigit() or not parts[3].isdigit():
                    return
                index, page = int(parts[2]), int(parts[3])
                if index >= len(report.products):
                    return
                with _state_lock:
                    selected = _selections.setdefault(token, set())
                    if index in selected:
                        selected.remove(index)
                    else:
                        selected.add(index)
            else:
                if len(parts) != 3 or not parts[2].isdigit():
                    return
                page = int(parts[2])
                with _state_lock:
                    if action == "all":
                        _selections[token] = set(range(len(report.products)))
                    elif action == "clear":
                        _selections[token] = set()
            text, keyboard = selection_view(token, report, page)
            bot.edit_message_text(text, chat_id, call.message.message_id, parse_mode="HTML", reply_markup=keyboard)
        elif action == "brief":
            send_brief(bot, chat_id, report)
        elif action == "csv":
            if not report.products and not report.complete:
                bot.send_message(chat_id, "Историю получить не удалось. Повтори сбор через /sales; CSV пока пуст.")
                return
            document = io.BytesIO(csv_bytes(report))
            document.name = f"product_sales_{report.generated:%Y%m%d_%H%M%S}.csv"
            bot.send_document(chat_id, document, caption=("Продажи по товарам · " + report.period.label +
                                                        (" · ОТЧЁТ НЕПОЛНЫЙ" if not report.complete else "")))
        elif len(parts) == 3 and parts[2].isdigit():
            text, page, pages = render_report(report, int(parts[2]))
            bot.edit_message_text(text, chat_id, call.message.message_id, parse_mode="HTML",
                                  reply_markup=report_keyboard(parts[1], page, pages))

    tg.msg_handler(command, commands=["sales"])
    tg.msg_handler(cancel_command, commands=["sales_cancel"])
    tg.msg_handler(brief_command, commands=["sales_brief"])
    tg.msg_handler(daily_command, commands=["sales_daily"])
    tg.msg_handler(select_command, commands=["sales_select"])
    tg.cbq_handler(callback, func=lambda call: bool(call.data and call.data.startswith(PREFIX)))
    c.add_telegram_commands(UUID, [("sales", "Продажи по товарам и CSV", True),
                                   ("sales_cancel", "Остановить сбор отчёта", False),
                                   ("sales_brief", "Краткая сводка продаж", True),
                                   ("sales_select", "Выбрать несколько товаров для сводки", True),
                                   ("sales_daily", "Ежедневная сводка: on/off или ЧЧ:ММ", True)])
    logger.info("Product Sales: /sales registered; reports use UTC+3.")


BIND_TO_PRE_INIT = [init_plugin]
BIND_TO_POST_START = [start_daily]
