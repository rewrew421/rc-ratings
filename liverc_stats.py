#!/usr/bin/env python3
"""LiveRC driver stats and iRating-style ratings.

Needs only Python 3.9 or newer. Nothing else to install.

EASY WAY: double-click this file and answer the questions.

Or type commands:

  python liverc_stats.py demo                      try it with made-up drivers
  python liverc_stats.py tracks polk               find a track's LiveRC address
  python liverc_stats.py add polkcountyrcraceway   follow a track
  python liverc_stats.py sync                      pull new results, update ratings and report
  python liverc_stats.py top                       leaderboard in the terminal
  python liverc_stats.py driver "JANE DOE"         one driver's stats
  python liverc_stats.py merge "J DOE" "JANE DOE"  treat two names as one driver
  python liverc_stats.py serve --lan               open the report on your phone

Results live in liverc.db (SQLite). The report is written to report.html.
"""
import argparse
import csv
import datetime as dt
import html
import json
import math
import os
import random
import re
import socket
import sqlite3
import sys
import time
import traceback
import unicodedata
import urllib.error
import urllib.request
import webbrowser
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urljoin, urlparse

DEFAULTS = {
    "start_rating": "1350",  # rating given to a driver's first race
    "min_starters": "3",     # races with fewer starters are not rated
    "dns_penalty": "on",     # on = no-shows lose rating, as in iRacing; off = ignore them
    "rate_heats": "off",     # on = qualifying heats also change ratings
}
BRAND = "The Driver Index"    # the site name; ratings are called DIR, for Driver Index Rating
OVERALL = ""                 # the scope that every rated race counts toward
PROVISIONAL = 10             # fewer rated races than this is shown as provisional
SETTLE_DAYS = 7              # keep re-checking an event this long, for corrections
USER_AGENT = "liverc-stats/1.0 (personal driver statistics)"


# ---------------------------------------------------------------- rating math

SCALE = 1600 / math.log(2)
FLOOR = 100.0


def beat_chance(a, b):
    """Chance that a driver rated a finishes ahead of one rated b."""
    ea, eb = math.exp(-a / SCALE), math.exp(-b / SCALE)
    return (1 - ea) * eb / ((1 - eb) * ea + (1 - ea) * eb)


def strength_of_field(ratings):
    return SCALE * math.log(len(ratings) / sum(math.exp(-r / SCALE) for r in ratings))


def rating_changes(ratings, started):
    """Rating change for each driver, given in finishing order.

    This is the community-derived iRating formula. iRacing does not publish
    its own. No-shows go last with started=False.
    """
    n, starters = len(ratings), sum(started)
    no_shows = n - starters
    if starters < 2:
        return [0.0] * n
    expected = [sum(beat_chance(a, b) for b in ratings) - 0.5 for a in ratings]
    changes = [0.0] * n
    for i in range(n):
        if started[i]:
            pos = i + 1
            fudge = ((n - no_shows / 2) / 2 - pos) / 100
            changes[i] = (n - pos - expected[i] - fudge) * 200 / starters
    if no_shows:
        pool = sum(changes)
        expected_out = sum(e for e, s in zip(expected, started) if not s)
        for i in range(n):
            if not started[i]:
                changes[i] = -pool * expected[i] / expected_out
    return changes


# ------------------------------------------------------------- page parsing

class FormatError(Exception):
    """A LiveRC page did not look the way this program expects."""


class Page(HTMLParser):
    """Collects every table row and link. Tags count as spaces between words."""

    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.rows, self.links = [], []   # row = {"cells": [str], "links": [[href, text]]}
        self._stack, self._link, self._skip = [], None, 0
        self.feed(text)
        self.close()
        while self._stack:
            self._end_row()
            self._stack.pop()
        for row in self.rows:
            row["cells"] = [" ".join(c.split()) for c in row["cells"]]
        for link in self.links:
            link[1] = " ".join(link[1].split())

    def _end_row(self):
        top = self._stack[-1]
        if top["row"] and top["row"]["cells"]:
            self.rows.append(top["row"])
        top["row"], top["cell"] = None, False

    def _add(self, text):
        if self._stack and self._stack[-1]["cell"]:
            self._stack[-1]["row"]["cells"][-1] += text
        if self._link:
            self._link[1] += text

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style"):
            self._skip += 1
        elif tag == "table":
            self._stack.append({"row": None, "cell": False})
        elif tag == "tr" and self._stack:
            self._end_row()
            self._stack[-1]["row"] = {"cells": [], "links": []}
        elif tag in ("td", "th") and self._stack and self._stack[-1]["row"]:
            self._stack[-1]["row"]["cells"].append("")
            self._stack[-1]["cell"] = True
        else:
            self._add(" ")
        if tag == "a":
            self._link = [dict(attrs).get("href") or "", ""]
            self.links.append(self._link)
            if self._stack and self._stack[-1]["row"]:
                self._stack[-1]["row"]["links"].append(self._link)

    def handle_endtag(self, tag):
        if tag in ("script", "style"):
            self._skip = max(0, self._skip - 1)
        elif tag == "table" and self._stack:
            self._end_row()
            self._stack.pop()
        elif tag == "tr" and self._stack:
            self._end_row()
        elif tag in ("td", "th") and self._stack:
            self._stack[-1]["cell"] = False
        elif tag == "a":
            self._link = None
        else:
            self._add(" ")

    def handle_data(self, data):
        if not self._skip:
            self._add(data)


def link_id(links, view):
    for href, text in links:
        query = parse_qs(urlparse(href).query)
        if query.get("p") == [view] and query.get("id", [""])[0].isdigit():
            return int(query["id"][0]), text
    return None, ""


def parse_when(text):
    """'Dec 19, 2026 at 4:07pm' or '2026-12-19 ...' to an ISO string, or ''."""
    m = re.search(r"\b(\d{4}-\d\d-\d\d)(?:[ T](\d\d:\d\d))?", text)
    if m:
        return m[1] + (" " + m[2] if m[2] else "")
    m = re.search(r"([A-Z][a-z]{2})[a-z]*\.? (\d{1,2}), (\d{4})(?: at (\d{1,2}):(\d\d) ?([ap])m)?", text, re.I)
    if not m:
        return ""
    try:
        day = dt.datetime.strptime(f"{m[1]} {m[2]} {m[3]}", "%b %d %Y")
    except ValueError:
        return ""
    if not m[4]:
        return day.strftime("%Y-%m-%d")
    hour = int(m[4]) % 12 + (12 if m[6].lower() == "p" else 0)
    return day.strftime("%Y-%m-%d") + f" {hour:02d}:{m[5]}"


def parse_events(text):
    events = {}
    for row in Page(text).rows:
        event_id, name = link_id(row["links"], "view_event")
        when = next((w for w in map(parse_when, row["cells"][1:]) if w), "")
        if event_id and when:
            events[event_id] = {"id": event_id, "name": name, "date": when[:10]}
    return list(events.values())


MAIN_WORDS = re.compile(r"\b(?:[A-Z]\d*[- ]?Main|Main|Finals?)\b", re.I)


def parse_event(text):
    """Races listed on an event page, with the round each belongs to."""
    races, current_round = {}, ""
    for row in Page(text).rows:
        race_id, label = link_id(row["links"], "view_race_result")
        if race_id:
            label = re.sub(r"^Race \d+:\s*", "", label)
            when = next((w for w in map(parse_when, row["cells"]) if w), "")
            races[race_id] = {"id": race_id, "label": label, "round": current_round, "completed": when}
        elif len(row["cells"]) > 1 and row["cells"][1].lower() == "time completed":
            current_round = row["cells"][0]
    return list(races.values())


def is_main(round_name, label):
    if re.search(r"\b(practice|qualif|seed|heat)", f"{round_name} {label}", re.I):
        return bool(re.search(r"\b[A-Z]\d*-Main\b", label, re.I))
    return bool(re.search(r"\bmain", round_name, re.I) or MAIN_WORDS.search(label))


def split_label(label):
    """'Losi Late Model A2-Main' to ('Losi Late Model', 'A')."""
    letter = re.search(r"\b([A-Z])\d*[- ]Main\b", label, re.I)
    name = re.sub(r"\s*\(Heat[^)]*\)", "", label, flags=re.I)
    name = re.sub(r"\s+[A-Z]\d*[- ]Main\b.*$", "", name, flags=re.I)
    name = re.sub(r"\s+(?:\d+/\d+\s+)?(?:Main|Finals?)$", "", name, flags=re.I)
    return name.strip() or label, letter[1].upper() if letter else "A"


def number(text, kind=float):
    m = re.search(r"-?\d+(?:\.\d+)?", text or "")
    return kind(m[0]) if m else None


def lap_seconds(text):
    """'3.868 40' (lap time, lap number) or '1:02.345' to seconds."""
    m = re.match(r"(?:(\d+):)?(\d+\.\d{1,3})", text or "")
    return round(int(m[1] or 0) * 60 + float(m[2]), 3) if m else None


def parse_race(text):
    page = Page(text)
    header = next((i for i, r in enumerate(page.rows)
                   if "Pos" in r["cells"] and "Driver" in r["cells"]), None)
    if header is None:
        raise FormatError("no results table on the race page")
    columns = page.rows[header]["cells"]

    def column(name):
        return next((i for i, c in enumerate(columns) if c.startswith(name)), None)

    index = {k: column(v) for k, v in {
        "pos": "Pos", "driver": "Driver", "qual": "Qual", "result": "Laps/Time",
        "fast": "Fastest Lap", "avg": "Avg Lap", "cons": "Consistency"}.items()}
    if index["result"] is None:
        raise FormatError("no Laps/Time column on the race page")
    results = []
    for row in page.rows[header + 1:]:
        cells = row["cells"]
        if len(cells) != len(columns) or not re.fullmatch(r"\d+", cells[index["pos"]]):
            if results:
                break       # end of the results table
            continue

        def get(key):
            return cells[index[key]] if index[key] is not None else ""

        name = re.sub(r"\s*View Laps.*$", "", get("driver"), flags=re.I)
        name = re.sub(r"^\d+\s+(?=\S)", "", name).strip()     # car number
        if not name:
            continue
        results.append({
            "pos": int(get("pos")), "name": name, "qual": number(get("qual"), int),
            "result": get("result"), "laps": number(get("result").split("/")[0], int) or 0,
            "fast": lap_seconds(get("fast")), "avg": lap_seconds(get("avg")),
            "cons": number(get("cons"))})
    title = page.rows[0]["cells"][0] if header else ""
    m = re.match(r"(?:\d+\s+)?(.*?)\s*Round:\s*(.*?)\s*(?:Length:.*)?$", title)
    return {"label": m[1] if m else "", "round": m[2] if m else "", "results": results}


# ----------------------------------------------------------------- fetching

class Blocked(Exception):
    pass


class Fetcher:
    def __init__(self, delay):
        self.delay, self.last = delay, 0.0

    def __call__(self, url):
        for attempt in range(3):
            time.sleep(max(0.0, self.last + self.delay - time.monotonic()))
            try:
                request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
                with urllib.request.urlopen(request, timeout=30) as reply:
                    return reply.read().decode("utf-8", "replace")
            except urllib.error.HTTPError as err:
                if err.code in (401, 403, 429):
                    raise Blocked(f"LiveRC refused the request (HTTP {err.code}). Wait a while before trying again.")
                if err.code < 500 or attempt == 2:
                    raise
            except (urllib.error.URLError, TimeoutError, ConnectionError):
                if attempt == 2:
                    raise
            finally:
                self.last = time.monotonic()
            time.sleep(3 * (attempt + 1))


def track_host(text):
    """Accepts 'polkcountyrcraceway', a host name or any page address on it."""
    text = text.strip().lower()
    host = urlparse(text if "//" in text else "//" + text).hostname or ""
    slug = host[:-len(".liverc.com")] if host.endswith(".liverc.com") else host
    if not re.fullmatch(r"[a-z0-9-]+", slug) or slug in ("live", "www"):
        sys.exit(f"'{text}' is not a LiveRC track address. Try: tracks <part of the name>")
    return slug + ".liverc.com"


# ----------------------------------------------------------------- database

SCHEMA = """
CREATE TABLE IF NOT EXISTS tracks (host TEXT PRIMARY KEY, name TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS events (
  id INTEGER PRIMARY KEY, host TEXT NOT NULL REFERENCES tracks(host),
  name TEXT NOT NULL, date TEXT NOT NULL,
  done INTEGER NOT NULL DEFAULT 0);          -- 0 re-check, 1 mains saved, 2 heats too
CREATE TABLE IF NOT EXISTS races (
  id INTEGER PRIMARY KEY, event_id INTEGER NOT NULL REFERENCES events(id) ON DELETE CASCADE,
  label TEXT NOT NULL, class TEXT NOT NULL, class_key TEXT NOT NULL,
  round TEXT NOT NULL, main TEXT, completed TEXT NOT NULL); -- main: letter, NULL for heats
CREATE TABLE IF NOT EXISTS results (
  race_id INTEGER NOT NULL REFERENCES races(id) ON DELETE CASCADE, pos INTEGER NOT NULL,
  name TEXT NOT NULL, name_key TEXT NOT NULL, qual INTEGER, result TEXT NOT NULL,
  laps INTEGER NOT NULL, fast REAL, avg REAL, cons REAL, PRIMARY KEY (race_id, pos, name));
CREATE TABLE IF NOT EXISTS aliases (kind TEXT, key TEXT, target TEXT, PRIMARY KEY (kind, key));
CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS rating_history (
  scope TEXT NOT NULL, race_id INTEGER NOT NULL, driver TEXT NOT NULL,
  before REAL NOT NULL, after REAL NOT NULL, sof REAL NOT NULL,
  PRIMARY KEY (scope, race_id, driver));
CREATE TABLE IF NOT EXISTS ratings (
  scope TEXT NOT NULL, driver TEXT NOT NULL, rating REAL NOT NULL, peak REAL NOT NULL,
  races INTEGER NOT NULL, PRIMARY KEY (scope, driver));
"""


def open_db(path):
    db = sqlite3.connect(path)
    db.row_factory = sqlite3.Row
    db.execute("PRAGMA foreign_keys = ON")
    db.executescript(SCHEMA)
    return db


def make_key(name):
    """Same person, same key: ignores case, accents, punctuation and spacing."""
    plain = "".join(c for c in unicodedata.normalize("NFKD", name) if not unicodedata.combining(c))
    return " ".join(re.sub(r"[\W_]+", " ", plain).upper().split()) or name.upper()


def settings(db):
    return {**DEFAULTS, **{r["key"]: r["value"] for r in db.execute("SELECT * FROM settings")}}


def aliases(db, kind):
    table = {r["key"]: r["target"] for r in db.execute("SELECT * FROM aliases WHERE kind = ?", (kind,))}

    def resolve(key):
        seen = set()
        while key in table and key not in seen:
            seen.add(key)
            key = table[key]
        return key
    return resolve


def class_resolver(db):
    """(track host, class key) to the class it counts as. A rename can apply
    to one track ('host|KEY') or everywhere ('KEY')."""
    table = {x["key"]: x["target"] for x in db.execute("SELECT * FROM aliases WHERE kind = 'class'")}

    def resolve(host, key):
        seen = set()
        while key not in seen:
            seen.add(key)
            key = table.get(f"{host}|{key}") or table.get(key) or key
        return key
    return resolve


def load_names(db):
    """Read merges.txt (drivers) and classes.txt (classes at each track)."""
    rows = []
    for line in read_list("merges.txt"):
        old, equals, keep = line.partition("=")
        old, keep = make_key(old), make_key(keep)
        if equals and old and keep and old != keep:
            rows.append(("driver", old, keep))
    host = None
    for line in read_list("classes.txt"):
        section = re.fullmatch(r"\[(.+)\]", line)
        word, _, rest = line.partition(":")
        word, rest = word.strip().upper(), rest.strip()
        if section:
            host = track_host(section[1])
        elif word == "MINIMUM DAYS" and rest.isdigit():
            rows.append(("days", "minimum", rest))
        elif host and word in ("HIDE", "SHOW") and rest:
            rows.append(("display", f"{host}|{make_key(rest)}", word.lower()))
        elif host and word == "RENAME" and "=" in rest:
            old, new = (x.strip() for x in rest.split("=", 1))
            if old and new:
                rows.append(("name", make_key(new), new))
                if make_key(old) != make_key(new):
                    rows.append(("class", f"{host}|{make_key(old)}", make_key(new)))
        else:
            print(f"::warning::classes.txt has a line I could not read: {line}")
    with db:
        db.execute("DELETE FROM aliases")
        db.executemany("INSERT OR REPLACE INTO aliases VALUES (?,?,?)", rows)


def class_setup(db):
    """Classes run at each track, as LiveRC names them, with the current settings."""
    saved = {(x["kind"], x["key"]): x["target"] for x in db.execute("SELECT * FROM aliases")}
    tracks = {}
    for x in db.execute("""SELECT e.host, COALESCE(t.name, e.host) AS track, a.class_key, a.class, e.date,
                           COUNT(*) AS mains FROM races a JOIN events e ON e.id = a.event_id
                           LEFT JOIN tracks t ON t.host = e.host WHERE a.main IS NOT NULL
                           GROUP BY e.host, a.class_key, e.date ORDER BY e.host, e.date"""):
        track = tracks.setdefault(x["host"], {"host": x["host"], "name": x["track"], "classes": {}})
        c = track["classes"].setdefault(x["class_key"], {"key": x["class_key"], "mains": 0, "days": []})
        c["name"] = x["class"]
        c["mains"] += x["mains"]
        c["days"].append(x["date"])
        c["display"] = saved.get(("display", f"{x['host']}|{x['class_key']}"), "auto")
        c["into"] = saved.get(("class", f"{x['host']}|{x['class_key']}"), "")
    names = {k: v for (kind, k), v in saved.items() if kind == "name"}
    return {"minimum": int(saved.get(("days", "minimum"), 2)), "names": names,
            "tracks": [{**t, "classes": sorted(t["classes"].values(), key=lambda c: (-len(c["days"]), c["name"]))}
                       for t in tracks.values()]}


def shown_classes(db):
    """{host: [class keys to display]}, after renames. Hidden classes keep
    their races and still count toward overall ratings."""
    setup, class_of, shown = class_setup(db), class_resolver(db), {}
    for track in setup["tracks"]:
        days, choice = {}, {}
        for c in track["classes"]:
            key = class_of(track["host"], c["key"])
            days.setdefault(key, set()).update(c["days"])
        for x in db.execute("SELECT key, target FROM aliases WHERE kind = 'display'"):
            host, _, key = x["key"].partition("|")
            if host == track["host"]:
                choice[key] = x["target"]
        shown[track["host"]] = [k for k, d in days.items()
                                if choice.get(k, "show" if len(d) >= setup["minimum"] else "hide") == "show"]
    return shown


def save_race(db, event_id, race, page):
    label = page["label"] or race["label"]
    round_name = page["round"] or race["round"]
    class_name, letter = split_label(label)
    main = letter if is_main(round_name, label) else None
    db.execute("DELETE FROM races WHERE id = ?", (race["id"],))
    db.execute("INSERT INTO races VALUES (?,?,?,?,?,?,?,?)",
               (race["id"], event_id, label, class_name, make_key(class_name), round_name, main, race["completed"]))
    db.executemany("INSERT OR IGNORE INTO results VALUES (?,?,?,?,?,?,?,?,?,?)", [
        (race["id"], r["pos"], r["name"], make_key(r["name"]), r["qual"], r["result"],
         r["laps"], r["fast"], r["avg"], r["cons"]) for r in page["results"]])


def sync_track(db, fetch, host, since, heats, log=print):
    today = dt.date.today()
    base = f"https://{host}"
    events = parse_events(fetch(f"{base}/events/"))
    if not events:
        raise FormatError(f"no events found at {base}/events/")
    level = 2 if heats else 1
    done = {r["id"] for r in db.execute("SELECT id FROM events WHERE host = ? AND done >= ?", (host, level))}
    todo = sorted((e for e in events if since <= e["date"] <= today.isoformat() and e["id"] not in done),
                  key=lambda e: e["date"])
    log(f"{host}: {len(todo)} event(s) to check")
    for event in todo:
        races = parse_event(fetch(f"{base}/results/?p=view_event&id={event['id']}"))
        races = [r for r in races if heats or is_main(r["round"], r["label"])]
        pages, failed = [], 0
        for race in races:
            try:
                pages.append((race, parse_race(fetch(f"{base}/results/?p=view_race_result&id={race['id']}"))))
            except (FormatError, urllib.error.HTTPError) as err:
                failed += 1
                log(f"  could not read race {race['id']} ({race['label']}): {err}")
        settled = (today - dt.date.fromisoformat(event["date"])).days >= SETTLE_DAYS
        with db:        # one event is saved whole or not at all
            db.execute("INSERT INTO events VALUES (?,?,?,?,?) ON CONFLICT(id) DO UPDATE SET "
                       "name = excluded.name, date = excluded.date, done = excluded.done",
                       (event["id"], host, event["name"], event["date"], level if settled and not failed else 0))
            for race, page in pages:
                race["completed"] = race["completed"] or event["date"]
                save_race(db, event["id"], race, page)
            if not failed and races:    # drop races that LiveRC no longer lists
                keep = {r["id"] for r in races}
                for row in db.execute("SELECT id, main FROM races WHERE event_id = ?", (event["id"],)).fetchall():
                    if row["id"] not in keep and (heats or row["main"]):
                        db.execute("DELETE FROM races WHERE id = ?", (row["id"],))
        log(f"  {event['date']}  {event['name']}: {len(pages)} race(s)")


def rated_field(entries, conf):
    """Drivers who count in a race, {driver: started}, or None if it is not rated.
    entries is [(driver, started)] in finishing order with no-shows last."""
    field = {}
    for driver, started in entries:
        if started or conf["dns_penalty"] == "on":
            field.setdefault(driver, started)
    return field if sum(field.values()) >= max(2, int(conf["min_starters"])) else None


def rating_scopes(db):
    """Which ratings a race counts toward: overall and class, and with more
    than one track also overall and class at that track alone ('@host|class')."""
    several = db.execute("SELECT COUNT(DISTINCT host) FROM events").fetchone()[0] > 1

    def scopes(host, cls):
        return (OVERALL, cls) + ((f"@{host}|", f"@{host}|{cls}") if several else ())
    return scopes


def recalculate(db):
    """Rebuild every rating from the first race on, so late or corrected
    results always land in the right order."""
    conf = settings(db)
    start = float(conf["start_rating"])
    driver_of, class_of = aliases(db, "driver"), class_resolver(db)
    scopes = rating_scopes(db)
    current, peak, count, history = {}, {}, {}, []
    by_race = {}
    for r in db.execute("SELECT race_id, name_key, laps FROM results ORDER BY race_id, laps = 0, pos"):
        by_race.setdefault(r["race_id"], []).append((driver_of(r["name_key"]), r["laps"] > 0))
    for race in db.execute("SELECT a.*, e.host FROM races a JOIN events e ON e.id = a.event_id "
                           "ORDER BY a.completed, a.id").fetchall():
        if not race["main"] and conf["rate_heats"] != "on":
            continue
        field = rated_field(by_race.get(race["id"], []), conf)
        if not field:
            continue
        drivers, started = list(field), list(field.values())
        for scope in scopes(race["host"], class_of(race["host"], race["class_key"])):
            before = [current.get((scope, d), start) for d in drivers]
            sof = strength_of_field(before)
            for d, old, change in zip(drivers, before, rating_changes(before, started)):
                new = max(FLOOR, old + change)
                current[scope, d] = new
                peak[scope, d] = max(peak.get((scope, d), start), new)
                count[scope, d] = count.get((scope, d), 0) + 1
                history.append((scope, race["id"], d, old, new, sof))
    with db:
        db.execute("DELETE FROM rating_history")
        db.execute("DELETE FROM ratings")
        db.executemany("INSERT INTO rating_history VALUES (?,?,?,?,?,?)", history)
        db.executemany("INSERT INTO ratings VALUES (?,?,?,?,?)",
                       [(s, d, r, peak[s, d], count[s, d]) for (s, d), r in current.items()])


# -------------------------------------------------------------------- stats

def collect(db):
    """Everything the report, terminal and CSV output need."""
    driver_of, class_of = aliases(db, "driver"), class_resolver(db)
    ratings = {(r["scope"], r["driver"]): r for r in db.execute("SELECT * FROM ratings")}
    history = {(r["scope"], r["race_id"], r["driver"]): r for r in db.execute("SELECT * FROM rating_history")}
    names, class_names, races, lines, stats = {}, {}, {}, [], {}
    scopes, hosts = rating_scopes(db), {}
    for r in db.execute("""
            SELECT r.*, a.label, a.class, a.class_key, a.main, a.completed, e.name AS event, e.host,
                   COALESCE(t.name, e.host) AS track
            FROM results r JOIN races a ON a.id = r.race_id JOIN events e ON e.id = a.event_id
            LEFT JOIN tracks t ON t.host = e.host ORDER BY a.completed, a.id, r.pos"""):
        driver, cls = driver_of(r["name_key"]), class_of(r["host"], r["class_key"])
        if r["name_key"] == driver or driver not in names:
            names[driver] = r["name"]
        if r["class_key"] == cls or cls not in class_names:
            class_names[cls] = r["class"]
        race = races.setdefault(r["race_id"], {
            "id": r["race_id"], "date": r["completed"][:10], "track": r["track"], "host": r["host"], "event": r["event"],
            "label": r["label"], "cls": cls, "main": r["main"], "starters": 0})
        started = r["laps"] > 0
        race["starters"] += started
        line = {"race": r["race_id"], "driver": driver, "pos": r["pos"], "qual": r["qual"],
                "result": r["result"], "fast": r["fast"], "cons": r["cons"], "dns": not started}
        hosts[r["host"]] = r["track"]
        mine = scopes(r["host"], cls)
        for field, scope in zip(("all", "cls", "tall", "tcls"), mine):
            h = history.get((scope, r["race_id"], driver))
            line[field] = [round(h["before"]), round(h["after"]), round(h["sof"])] if h else None
        lines.append(line)
        for scope in mine:
            s = stats.setdefault((scope, driver), dict(
                mains=0, amains=0, wins=0, awins=0, podiums=0, tqs=0, dns=0, heats=0, laps=0,
                _pos=0, _gain=0, _gained=0, _cons=0.0, _consn=0, events=set(), last=""))
            if not started:
                s["dns"] += 1
                continue
            s["laps"] += r["laps"]
            s["events"].add((r["track"], r["event"], race["date"]))
            s["last"] = max(s["last"], race["date"])
            if r["cons"] is not None:
                s["_cons"] += r["cons"]
                s["_consn"] += 1
            if not r["main"]:
                s["heats"] += 1
                continue
            top = r["main"] == "A"
            s["mains"] += 1
            s["amains"] += top
            s["wins"] += r["pos"] == 1
            s["awins"] += top and r["pos"] == 1
            s["podiums"] += top and r["pos"] <= 3
            s["tqs"] += top and r["qual"] == 1
            s["_pos"] += r["pos"]
            if r["qual"]:
                s["_gain"] += r["qual"] - r["pos"]
                s["_gained"] += 1
    for x in db.execute("SELECT key, target FROM aliases WHERE kind = 'name'"):
        if x["key"] in class_names:
            class_names[x["key"]] = x["target"]
    table = []
    for (scope, driver), s in stats.items():
        rated = ratings.get((scope, driver))
        table.append({
            "scope": scope, "driver": driver, "name": names[driver],
            "rating": round(rated["rating"]) if rated else None,
            "peak": round(rated["peak"]) if rated else None,
            "rated": rated["races"] if rated else 0,
            **{k: v for k, v in s.items() if k[0] != "_" and k != "events"},
            "events": len(s["events"]),
            "avg_finish": round(s["_pos"] / s["mains"], 2) if s["mains"] else None,
            "avg_gain": round(s["_gain"] / s["_gained"], 2) if s["_gained"] else None,
            "consistency": round(s["_cons"] / s["_consn"], 1) if s["_consn"] else None})
    table.sort(key=lambda d: (-(d["rating"] or 0), d["name"]))
    return {"stats": table, "classes": class_names, "races": races, "lines": lines, "tracks": hosts, "shown": shown_classes(db)}


def find_scope(data, text):
    if not text:
        return OVERALL
    key = make_key(text)
    hits = [k for k in data["classes"] if key == k] or [k for k in data["classes"] if key in k]
    if len(hits) != 1:
        options = ", ".join(sorted(data["classes"][k] for k in hits or data["classes"]))
        sys.exit(f"Which class? {options}")
    return hits[0]


# ------------------------------------------------------------------- report

def hide_drivers(db, data, names):
    """Take drivers out of the data completely. Returns how many were found."""
    driver_of = aliases(db, "driver")
    hidden = {driver_of(make_key(n)) for n in names if n.strip()}
    found = {s["driver"] for s in data["stats"]} & hidden
    for line in data["lines"]:
        if line["driver"] in hidden:
            race = data["races"][line["race"]]
            race["hidden"] = race.get("hidden", 0) + 1
    for part in ("stats", "lines"):
        data[part] = [x for x in data[part] if x["driver"] not in hidden]
    return len(found)


def write_report(db, path, note="", title="RC driver ratings", hidden=(), public=False):
    data = collect(db)
    if hidden:
        print(f"Hidden drivers: {hide_drivers(db, data, hidden)} found of {len(hidden)} listed")
    payload = json.dumps({**data, "note": note, "brand": BRAND, "title": title, "live": public, "provisional": PROVISIONAL,
                          "start": float(settings(db)["start_rating"]),
                          "made": dt.datetime.now().strftime("%b %d, %Y at %H:%M")},
                         separators=(",", ":")).replace("<", "\\u003c")
    page = TEMPLATE.replace("<title>Driver ratings", "<title>" + html.escape(f"{BRAND}: {title}"))
    if public:      # keep racers' names out of search engines
        page = page.replace("<title>", '<meta name="robots" content="noindex">\n<title>', 1)
    Path(path).write_text(page.replace("/*DATA*/null", payload), encoding="utf-8")


def read_list(path):
    """Lines of a text file, without blanks and # comments."""
    if not Path(path).exists():
        return []
    lines = (x.strip() for x in Path(path).read_text(encoding="utf-8-sig").splitlines())
    return [x for x in lines if x and not x.startswith("#")]


def hidden_names():
    return [x for x in os.environ.get("HIDDEN_DRIVERS", "").splitlines() if x.strip()]


def published_live():
    """The live.json now on the website, or {} if there is none."""
    owner, _, repo = os.environ.get("GITHUB_REPOSITORY", "").partition("/")
    if not repo:
        return {}
    try:
        data = json.loads(Fetcher(0)(f"https://{owner}.github.io/{repo}/live.json?t={int(time.time())}"))
        return data if isinstance(data, dict) else {}
    except (Blocked, OSError, ValueError):
        return {}


def track_names(db, hosts):
    known = {x["host"]: x["name"] for x in db.execute("SELECT * FROM tracks")}
    return [{"host": h, "name": known.get(h, h.split(".")[0])} for h in hosts]


def write_site(db, hosts, live):
    Path("site").mkdir(exist_ok=True)
    write_report(db, "site/index.html", hidden=hidden_names(), public=True)
    style = TEMPLATE[TEMPLATE.index("<style>"):TEMPLATE.index("</style>")]
    page = LIVE_TEMPLATE.replace("/*STYLE*/", style.replace("<style>", "")).replace("BRAND", html.escape(BRAND))
    Path("site/live.html").write_text(page, encoding="utf-8")
    setup = json.dumps({**class_setup(db), "repo": os.environ.get("GITHUB_REPOSITORY", "")},
                       separators=(",", ":")).replace("<", "\\u003c")
    page = CLASS_TEMPLATE.replace("/*STYLE*/", style.replace("<style>", "")).replace("BRAND", html.escape(BRAND))
    Path("site/classes.html").write_text(page.replace("/*DATA*/null", setup), encoding="utf-8")
    Path("site/live.json").write_text(json.dumps(live, separators=(",", ":")), encoding="utf-8")


# ------------------------------------------------- live strength of field

def parse_lineup(text):
    """Races on a LiveRC lineup page, in running order."""
    races = []
    for row in Page(text).rows:
        cells = row["cells"]
        m = re.match(r"(\d+)\s+(.*?)\s*Length:.*Status:\s*(.*)", cells[0])
        if m:
            races.append({"n": int(m[1]), "label": m[2], "done": m[3].lower().startswith("complete"),
                          "id": link_id(row["links"], "view_race_result")[0], "names": []})
        elif races and len(cells) > 1 and re.fullmatch(r"\d+", cells[0]):
            name = re.sub(r"^\d+\s+(?=\S)", "", cells[1]).strip()
            if name:
                races[-1]["names"].append(name)
    return races


def event_dates(text):
    """First and last day of the event shown on a results page."""
    heading = " ".join(re.findall(r"<h5\b.*?</h5>", text, re.S | re.I)) or text
    heading = " ".join(re.sub(r"<[^>]+>", " ", heading).split())
    days = [parse_when(d) for d in re.findall(r"[A-Z][a-z]{2,8}\.? \d{1,2}, \d{4}", heading)]
    days = [d for d in days if d]
    return (min(days), max(days)) if days else ("", "")


def read_live(fetch, host, saved_sheets, saved_results):
    """Today's event at a track, or None. Finished pages are not fetched twice."""
    text = fetch(f"https://{host}/results/")
    first, last = event_dates(text)
    now = dt.datetime.now()
    day = (now - dt.timedelta(hours=4)).date().isoformat()      # racing can run past midnight
    if not first or not first <= day <= last:
        return None
    sheets = {}
    for link in Page(text).links:
        sheet_id, name = link_id([link], "view_heat_sheet")
        if sheet_id:
            sheets[sheet_id] = name
    races = []
    for sheet_id in sorted(sheets):
        lineup = saved_sheets.get(sheet_id)
        if not lineup:
            lineup = parse_lineup(fetch(f"https://{host}/results/?p=view_heat_sheet&id={sheet_id}"))
            if lineup and all(x["done"] for x in lineup):
                saved_sheets[sheet_id] = lineup
        races += [{**x, "round": sheets[sheet_id]} for x in lineup]
    completed = {x["id"]: x["completed"] for x in parse_event(text)}
    finished = [i for i, x in enumerate(races) if x["done"]]
    for i, x in enumerate(races):       # results of mains, this round, and the last race run
        x["completed"], x["result"] = completed.get(x["id"], ""), None
        if not x["done"] or not x["id"]:
            continue
        if is_main(x["round"], x["label"]) or x["round"] == races[-1]["round"] or i == finished[-1]:
            if x["id"] not in saved_results:
                try:
                    page = parse_race(fetch(f"https://{host}/results/?p=view_race_result&id={x['id']}"))
                except (FormatError, urllib.error.HTTPError) as err:
                    print(f"Result {x['id']} is not ready: {err}")
                    continue
                if not page["results"]:
                    continue
                saved_results[x["id"]] = page["results"]
            x["result"] = saved_results[x["id"]]
    title = html.unescape((re.search(r"<title[^>]*>(.*?)</title>", text, re.S | re.I) or ["", ""])[1]).split("::")
    return {"host": host, "day": day, "track": title[0].strip(), "event": title[1].strip() if len(title) > 2 else "", "races": races}


def rate_lineups(db, events):
    """Strength of field for the round being run at each track, plus results
    and rating changes for finished races. Uses the same steps as recalculate()."""
    every = [x for event in events for x in event["races"]]
    conf = settings(db)
    start = float(conf["start_rating"])
    driver_of, class_of = aliases(db, "driver"), class_resolver(db)
    ratings = {(x["scope"], x["driver"]): x["rating"] for x in db.execute("SELECT * FROM ratings")}
    hidden = {driver_of(make_key(n)) for n in hidden_names()}
    scopes = rating_scopes(db)
    for event in events:
        for x in event["races"]:
            x["scopes"] = scopes(event["host"], class_of(event["host"], make_key(split_label(x["label"])[0])))
            x["overall"], x["class"] = x["scopes"][-2:]     # this track's own ratings if there are several
    for x in every:
        x["moves"] = {}         # {(scope, driver): (before, after)}
    for x in sorted((x for x in every if x["result"]), key=lambda x: (x["completed"] or "9", x["id"])):
        if not is_main(x["round"], x["label"]) and conf["rate_heats"] != "on":
            continue
        order = sorted(x["result"], key=lambda y: (y["laps"] == 0, y["pos"]))
        field = rated_field([(driver_of(make_key(y["name"])), y["laps"] > 0) for y in order], conf)
        if not field:
            continue
        saved = db.execute("SELECT * FROM rating_history WHERE race_id = ?", (x["id"],)).fetchall()
        if saved:               # the ratings already include this race
            x["moves"] = {(h["scope"], h["driver"]): (h["before"], h["after"]) for h in saved}
            continue
        for scope in x["scopes"]:
            before = [ratings.get((scope, d), start) for d in field]
            for d, old, change in zip(field, before, rating_changes(before, list(field.values()))):
                ratings[scope, d] = max(FLOOR, old + change)
                x["moves"][scope, d] = (old, ratings[scope, d])

    def describe(x, state):
        rows = [(driver_of(make_key(y["name"])), y["name"], y) for y in x["result"]] if x["result"] else \
               [(driver_of(make_key(n)), n, None) for n in x["names"]]
        drivers = []
        for k, name, y in rows:
            d = {"name": "Hidden driver", "rating": None} if k in hidden else {"name": name}
            if y:
                d.update(pos=y["pos"] if y["laps"] else None, result=y["result"] if y["laps"] else "Did not start")
            if k not in hidden:
                for scope, value, change in ((x["class"], "rating", "change"), (x["overall"], "overall", "overall_change")):
                    move = x["moves"].get((scope, k))
                    d[value] = round(move[1] if move else ratings.get((scope, k), start))
                    if move:
                        d[change] = round(move[1]) - round(move[0])
                d["new"] = not y and (x["class"], k) not in ratings
            drivers.append(d)
        if not x["result"]:
            drivers.sort(key=lambda d: -(d["rating"] or 0))
        def sof(scope):
            values = [b for (s, _), (b, _) in x["moves"].items() if s == scope]
            return round(strength_of_field(values or [ratings.get((scope, k), start) for k, _, _ in rows]))
        return {"n": x["n"], "label": x["label"], "round": x["round"], "drivers": drivers,
                "state": state, "results": bool(x["result"]), "rated": bool(x["moves"]),
                "sof": sof(x["class"]), "all_sof": sof(x["overall"])}

    out = []
    for event in events:
        races = event["races"]
        finished = [i for i, x in enumerate(races) if x["done"]]
        now = finished[-1] + 1 if finished else 0       # the race after the last finished one
        current_round = races[min(now, len(races) - 1)]["round"]
        cards = [(x["round"], describe(x, "now" if i == now else "done" if i < now else "next"))
                 for i, x in enumerate(races) if x["names"] or x["result"]]
        done = [card for _, card in cards if card["state"] == "done"]
        out.append({**{k: v for k, v in event.items() if k != "races"},
                    "round": current_round, "waiting": now >= len(races), "last": done[-1] if done else None,
                    "races": [card for name, card in cards if name == current_round]})
    return out


def run_live(db_path, fetch, minutes):
    """Used by the website on race days. Watches until something changes,
    then writes the site and tells GitHub to publish it."""
    def tell(**values):
        print(values)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as f:
                f.writelines(f"{k}={str(v).lower()}\n" for k, v in values.items())

    if not Path(db_path).exists():
        print("No saved results yet. Run 'Update ratings' first.")
        return tell(changed=False, again=False)
    db = open_db(db_path)
    hosts = [track_host(t) for t in read_list("tracks.txt")]
    old = {x["host"]: x for x in published_live().get("tracks", [])}
    idle = time.time() - max([x["changed"] for x in old.values()], default=0)
    stop, saved = time.monotonic() + minutes * 60, {h: ({}, {}) for h in hosts}
    names = track_names(db, hosts)
    load_names(db)
    recalculate(db)
    while True:
        events, failed = [], []
        for host in hosts:
            try:
                event = read_live(fetch, host, *saved[host])
                if event and event["races"]:
                    events.append(event)
            except (OSError, FormatError) as err:       # one bad page load should not end the day
                print(f"Could not read {host} this time: {err}")
                failed.append(host)
        if not events and not failed:
            print("No race lineups for today.")
            return tell(changed=False, again=False)
        tracks, changed = {}, False
        for x in rate_lineups(db, events):
            before = old.get(x["host"], {})
            same = {k: v for k, v in before.items() if k != "changed"} == x
            tracks[x["host"]] = before if same else {**x, "changed": int(time.time())}
            changed = changed or not same
        if changed:
            tracks.update({h: old[h] for h in failed if h in old})
            write_site(db, hosts, {"menu": names, "tracks": [tracks[h] for h in hosts if h in tracks]})
            return tell(changed=True, again=True)
        if idle > 90 * 60:
            return tell(changed=False, again=False)     # racing looks over; the timer checks again later
        if time.monotonic() > stop:
            return tell(changed=False, again=True)
        time.sleep(25)


def build_site(db_path, fetch):
    """Used by the website: tracks.txt and merges.txt in, site/index.html out."""
    hosts = [track_host(t) for t in read_list("tracks.txt")]
    if not hosts:
        sys.exit("tracks.txt has no tracks in it.")
    db = open_db(db_path)
    marks = ",".join("?" * len(hosts))
    with db:        # a track taken out of tracks.txt leaves the site
        db.execute(f"DELETE FROM events WHERE host NOT IN ({marks})", hosts)
        db.execute(f"DELETE FROM tracks WHERE host NOT IN ({marks})", hosts)
    failed = 0
    for host in hosts:
        try:
            name = track_name(fetch(f"https://{host}/events/"), host)
            with db:
                db.execute("INSERT INTO tracks VALUES (?,?) ON CONFLICT(host) DO UPDATE SET name = excluded.name",
                           (host, name))
            sync_track(db, fetch, host, os.environ.get("RESULTS_SINCE") or "2025-12-26", False)
        except (OSError, FormatError) as err:       # one track's trouble should not stop the others
            failed += 1
            print(f"::warning::{host} was not updated: {err}")
    if failed == len(hosts):
        sys.exit("No track could be updated, so the page was not changed.")
    load_names(db)
    if not db.execute("SELECT 1 FROM results").fetchone():
        sys.exit("No results were found, so the page was not changed.")
    recalculate(db)
    live = published_live()
    live = {"menu": track_names(db, hosts), "tracks": [x for x in live.get("tracks", []) if x["host"] in hosts]}
    write_site(db, hosts, live)
    db.close()
    print("Page built.")


TEMPLATE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Driver ratings</title>
<style>
:root{--bg:#f4f5f3;--card:#fff;--ink:#191c1a;--soft:#5b635e;--line:#dde1dd;--accent:#c8301c;--up:#1b7a43;--down:#b3261e;--track:#e9ece8}
@media (prefers-color-scheme:dark){:root{--bg:#131614;--card:#1c201d;--ink:#eef1ee;--soft:#a0aaa3;--line:#303632;--accent:#ff6a52;--up:#5ccb8a;--down:#ff8a80;--track:#272c29}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.45 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-variant-numeric:tabular-nums}
main{max-width:920px;margin:0 auto;padding:20px 16px 56px}
h1{font-size:1.75rem;line-height:1.15;margin:0 0 4px;letter-spacing:-.02em;text-wrap:balance}
h2{font-size:1.05rem;margin:28px 0 10px}
.soft{color:var(--soft)}.small{font-size:.86rem}
.note{border:1px solid var(--accent);border-radius:8px;padding:8px 12px;margin:12px 0}
.bar{display:flex;gap:10px;flex-wrap:wrap;margin:18px 0 12px}
.bar>*{flex:1 1 180px;min-width:0;font:inherit;color:inherit;background:var(--card);border:1px solid var(--line);border-radius:8px;padding:10px 12px}
button{font:inherit;color:inherit;cursor:pointer}
:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.board{list-style:none;margin:0;padding:0;background:var(--card);border:1px solid var(--line);border-radius:10px;overflow:hidden}
.board li+li{border-top:1px solid var(--line)}
.board button{display:grid;grid-template-columns:2.4em minmax(0,1fr) auto;gap:10px;align-items:center;width:100%;text-align:left;background:none;border:0;padding:10px 14px}
.board button:hover{background:var(--track)}
.rank{font-weight:700;color:var(--soft);text-align:right}
.name{font-weight:600;overflow-wrap:anywhere}
.rating{font-size:1.25rem;font-weight:700;text-align:right}
.rating .small{display:block;font-weight:500}
.unit{font:600 .72rem system-ui,sans-serif;letter-spacing:.03em;color:var(--soft);margin-left:4px}
.up{color:var(--up)}.down{color:var(--down)}
.back{background:none;border:0;padding:6px 0;margin:0 0 10px;color:var(--accent);font-weight:600}
.head{display:flex;justify-content:space-between;gap:16px;align-items:flex-end;flex-wrap:wrap}
.big{font-size:2.6rem;font-weight:750;line-height:1;letter-spacing:-.03em}
.tiles{display:grid;grid-template-columns:repeat(3,1fr);gap:1px;background:var(--line);border:1px solid var(--line);border-radius:10px;overflow:hidden;margin-top:16px}
.tiles div{background:var(--card);padding:10px 12px}
.tiles b{display:block;font-size:1.2rem}
.chart{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px}
.chart svg{display:block;width:100%;height:auto;touch-action:pan-y}
.chart text{fill:var(--soft);font-size:12px}
.wrap{overflow-x:auto;background:var(--card);border:1px solid var(--line);border-radius:10px}
table{border-collapse:collapse;width:100%;font-size:.92rem}
th,td{padding:8px 12px;text-align:right;white-space:nowrap}
th{color:var(--soft);font-weight:600}
th:first-child,td:first-child{text-align:left;white-space:normal;min-width:190px}
.fit th:first-child,.fit td:first-child{min-width:0}
tbody tr{border-top:1px solid var(--line)}
.link{background:none;border:0;padding:0;text-align:left;color:var(--accent);font-weight:600;overflow-wrap:anywhere}
.pick{cursor:pointer}.pick:hover,.me{background:var(--track)}
.tiles.two{grid-template-columns:1fr 1fr}
.res td{vertical-align:top}.wrap .res th:first-child,.wrap .res td:first-child{min-width:170px}
.fin{display:flex;gap:10px}.pos{min-width:1.3em;text-align:right;font-weight:700}
.chg{display:block;font-weight:700;font-size:.92rem}
.more{display:block;width:100%;margin-top:10px;padding:10px;border:1px solid var(--line);border-radius:8px;background:var(--card)}
@media(min-width:640px){.tiles{grid-template-columns:repeat(6,1fr)}}
</style></head><body><main id="app"></main>
<script>
const D=/*DATA*/null;
const app=document.getElementById('app');
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const val=(v,s='')=>v===null||v===undefined?'–':v+s;
const statOf=new Map(D.stats.map(s=>[s.scope+'\n'+s.driver,s]));
const keyFor=cls=>state.track?`@${state.track}|${cls}`:cls;
const overallOf={get:d=>(statOf.get(keyFor('')+'\n'+d)||{}).rating};
const signed=n=>n>0?'+'+n:n<0?'−'+-n:'0';
const tone=n=>n>0?'up':n<0?'down':'soft';
const byDriver=new Map();
for(const l of D.lines){if(!byDriver.has(l.driver))byDriver.set(l.driver,[]);byDriver.get(l.driver).push(l)}
const classes=Object.entries(D.classes).sort((a,b)=>a[1].localeCompare(b[1]));
const state={track:'',scope:'',query:'',driver:null,race:null,limit:100,races:25};
const byRace=new Map();
for(const l of D.lines){if(!byRace.has(l.race))byRace.set(l.race,[]);byRace.get(l.race).push(l)}
const nameOf=new Map(D.stats.map(s=>[s.driver,s.name]));
const moved=q=>q?`<b>${q[1]}</b><span class="chg ${tone(q[1]-q[0])}">${signed(q[1]-q[0])}</span>`:'–';
const linesFor=d=>byDriver.get(d).filter(l=>(!state.scope||D.races[l.race].cls===state.scope)&&(!state.track||D.races[l.race].host===state.track));
const ratingOf=l=>state.track?(state.scope?l.tcls:l.tall):(state.scope?l.cls:l.all);
const tracks=Object.entries(D.tracks).sort((a,b)=>a[1].localeCompare(b[1]));
const classesAt={};for(const r of Object.values(D.races))classesAt[r.host]??=new Set(D.shown[r.host]||[]);
const visible=k=>state.track?classesAt[state.track].has(k):Object.values(classesAt).some(s=>s.has(k));
const only=()=>state.track?`Ratings count only races at ${esc(D.tracks[state.track])}.`:'Ratings count every track.';
function lastChange(d){const l=linesFor(d).filter(ratingOf).at(-1);return l?ratingOf(l)[1]-ratingOf(l)[0]:0}
function picker(){return (tracks.length>1?`<select id="attrack" aria-label="Track"><option value="">All tracks</option>${tracks.map(([h,n])=>`<option value="${esc(h)}"${h===state.track?' selected':''}>${esc(n)}</option>`).join('')}</select>`:'')+`<select id="scope" aria-label="Class"><option value="">All classes</option>${classes.filter(([k])=>visible(k)).map(([k,n])=>`<option value="${esc(k)}"${k===state.scope?' selected':''}>${esc(n)}</option>`).join('')}</select>`}
function board(){
  const all=D.stats.filter(s=>s.scope===keyFor(state.scope)&&s.rating!==null);
  const rows=all.map((s,i)=>({...s,rank:i+1})).filter(s=>s.name.toLowerCase().includes(state.query.toLowerCase()));
  document.getElementById('list').innerHTML=rows.length?`<ol class="board">${rows.slice(0,state.limit).map(s=>{const c=lastChange(s.driver);return `<li><button data-driver="${esc(s.driver)}"><span class="rank">${s.rank}</span><span><span class="name">${esc(s.name)}</span><br><span class="soft small">${s.mains} mains, ${s.wins} wins${s.rated<D.provisional?', provisional':''}${state.scope?`<br>Overall DIR ${val(overallOf.get(s.driver))}`:''}</span></span><span class="rating">${s.rating}<i class="unit">DIR</i><span class="small ${tone(c)}">${signed(c)}</span></span></button></li>`}).join('')}</ol>${rows.length>state.limit?'<button class="more" id="more">Show more drivers</button>':''}`:'<p>No rated drivers match. Try a shorter name or another class.</p>';
}
function home(){
  app.innerHTML=`<h1>${esc(D.brand)}</h1><div>${esc(D.title)}</div><div class="soft small">${Object.keys(D.races).length} races, updated ${esc(D.made)}</div>${D.live?'<p><a href="live.html" style="color:var(--accent);font-weight:600">Live race strength of field</a></p>':''}${D.note?`<div class="note small">${esc(D.note)}</div>`:''}<div class="bar"><input id="q" type="search" placeholder="Find a driver" aria-label="Find a driver" value="${esc(state.query)}">${picker()}</div><div id="list"></div><p class="soft small">DIR is the Driver Index Rating. Every driver starts at ${D.start} and moves up or down after each main. The small number is the change from each driver’s last rated race. Provisional means fewer than ${D.provisional} rated races.${tracks.length>1?' '+only():''}</p>`;
  board();
}
function chart(points){
  if(points.length<2)return '<p class="soft">The rating chart appears after two rated races.</p>';
  const W=Math.max(300,Math.min(860,app.clientWidth-58)),H=230,L=46,R=12,T=14,B=26,v=points.map(p=>p.y);
  let lo=Math.min(...v),hi=Math.max(...v);const step=[25,50,100,200,250,500,1000].find(s=>(hi-lo)/s<=4)||2000;
  lo=Math.floor(lo/step)*step;hi=Math.ceil(hi/step)*step;if(lo===hi)hi+=step;
  const x=i=>L+(W-L-R)*i/(points.length-1),y=r=>T+(H-T-B)*(hi-r)/(hi-lo);let grid='';
  for(let r=lo;r<=hi;r+=step)grid+=`<line x1="${L}" x2="${W-R}" y1="${y(r)}" y2="${y(r)}" stroke="var(--line)"/><text x="${L-8}" y="${y(r)+4}" text-anchor="end">${r}</text>`;
  return `<div class="chart"><svg id="plot" viewBox="0 0 ${W} ${H}" role="img" aria-label="Rating after each rated race">${grid}<text x="${L}" y="${H-6}">${esc(points[0].d)}</text><text x="${W-R}" y="${H-6}" text-anchor="end">${esc(points.at(-1).d)}</text><polyline fill="none" stroke="var(--accent)" stroke-width="2.5" stroke-linejoin="round" points="${points.map((p,i)=>x(i).toFixed(1)+','+y(p.y).toFixed(1)).join(' ')}"/><circle id="dot" r="5" fill="var(--accent)" stroke="var(--card)" stroke-width="2" cx="${x(points.length-1)}" cy="${y(v.at(-1))}"/></svg><div id="read" class="small soft">${esc(points.at(-1).t)}</div></div>`;
}
function profile(){
  const find=()=>statOf.get(keyFor(state.scope)+'\n'+state.driver);
  if(!find())state.scope='';
  if(!find())state.track='';
  const s=find();
  const lines=linesFor(state.driver),rated=lines.filter(ratingOf);
  const points=rated.map(l=>{const r=D.races[l.race],q=ratingOf(l);return{y:q[1],d:r.date,t:`${r.date}: ${q[1]} (${signed(q[1]-q[0])}), ${r.label}`}});
  const tiles=[['Mains',s.mains],['Main wins',s.wins],['A-main wins',s.awins],['A-main podiums',s.podiums],['A-main TQs',s.tqs],['Avg finish',val(s.avg_finish)],['Avg places gained',val(s.avg_gain)],['Consistency',val(s.consistency,'%')],['Peak DIR',val(s.peak)],['Laps',s.laps.toLocaleString()],['Events',s.events],['No-shows',s.dns]];
  const lead=state.track?`@${state.track}|`:'';
  const mine=D.stats.filter(x=>x.driver===state.driver&&x.rating!==null&&(lead?x.scope.startsWith(lead):x.scope[0]!=='@')).map(x=>({...x,scope:x.scope.slice(lead.length)})).filter(x=>!x.scope||visible(x.scope)).sort((a,b)=>(a.scope!=='')-(b.scope!=='')||b.rated-a.rated);
  const byClass=mine.length?`<h2>Overall and class DIR</h2><div class="wrap"><table class="fit"><thead><tr><th>Class</th><th>DIR</th><th>Peak</th><th>Rated races</th></tr></thead><tbody>${mine.map(x=>`<tr><td>${x.scope?esc(D.classes[x.scope]):'<b>Overall</b>'}${x.rated<D.provisional?' <span class="soft small">provisional</span>':''}</td><td><b>${x.rating}</b></td><td>${x.peak}</td><td>${x.rated}</td></tr>`).join('')}</tbody></table></div>`:'';
  app.innerHTML=`<button class="back" id="back">← All drivers</button><div class="head"><div><h1>${esc(s.name)}</h1><div class="soft small">${s.last?'Last raced '+esc(s.last):'No starts yet'}${s.rated<D.provisional?', provisional DIR':''}</div></div><div class="big">${val(s.rating)}<i class="unit">DIR</i><div class="soft small" style="font-weight:500;letter-spacing:0;margin-top:6px;text-align:right">${state.scope?`${esc(D.classes[state.scope])}<br>Overall ${val(overallOf.get(s.driver))}`:'Overall'}</div></div></div><div class="bar">${picker()}</div>${tracks.length>1?`<p class="soft small">${only()}</p>`:''}${chart(points)}<div class="tiles">${tiles.map(([k,v])=>`<div><span class="soft small">${k}</span><b>${v}</b></div>`).join('')}</div>${byClass}<h2>Races</h2><p class="soft small">Tap a race to see its full results.</p><div class="wrap"><table><thead><tr><th>Race</th><th>Finish</th><th>Qual</th><th>Laps/Time</th><th>Fast lap</th><th>Field</th><th>Rating</th></tr></thead><tbody>${lines.slice().reverse().slice(0,state.races).map(l=>{const r=D.races[l.race],q=ratingOf(l),c=q?q[1]-q[0]:0;return `<tr class="pick" data-race="${l.race}"><td><button class="link" data-race="${l.race}">${esc(r.label)}</button><br><span class="soft small">${esc(r.date)}, ${esc(r.track)}</span></td><td>${l.dns?'DNS':l.pos+' of '+r.starters}</td><td>${val(l.qual)}</td><td>${esc(l.result)}</td><td>${l.fast===null?'–':l.fast.toFixed(3)}</td><td>${q?q[2]:'–'}</td><td>${q?`${q[1]} <span class="${tone(c)}">${signed(c)}</span>`:'–'}</td></tr>`}).join('')}</tbody></table></div>${lines.length>state.races?'<button class="more" id="moreraces">Show more races</button>':''}<p class="soft small">Field is the strength of the field: the average rating of everyone entered, weighted the way iRacing does it.</p>`;
  const svg=document.getElementById('plot');
  if(svg){const pts=svg.querySelector('polyline').getAttribute('points').split(' ').map(p=>p.split(','));
    svg.onpointermove=svg.onpointerdown=e=>{const b=svg.getBoundingClientRect(),px=(e.clientX-b.left)/b.width*svg.viewBox.baseVal.width;let k=0;pts.forEach((p,i)=>{if(Math.abs(p[0]-px)<Math.abs(pts[k][0]-px))k=i});const dot=document.getElementById('dot');dot.setAttribute('cx',pts[k][0]);dot.setAttribute('cy',pts[k][1]);document.getElementById('read').textContent=points[k].t}}
}
function race(){
  const r=D.races[state.race],lines=byRace.get(state.race).slice().sort((a,b)=>a.dns-b.dns||a.pos-b.pos),K=state.track&&lines[0]&&lines[0].tall!==undefined?'tcls':'cls',A=K==='tcls'?'tall':'all',q=lines.find(l=>l[K]),extra=r.hidden||0;
  const back=state.driver===null?'All drivers':nameOf.get(state.driver);
  app.innerHTML=`<button class="back" id="back">← ${esc(back)}</button><h1>${esc(r.label)}</h1><div class="soft small">${esc([r.date,r.event,r.track].filter(Boolean).join(', '))}</div>${q?`<div class="tiles two"><div><span class="soft small">Field, class DIR</span><b>${q[K][2]}</b></div><div><span class="soft small">Field, overall DIR</span><b>${q[A][2]}</b></div></div>`:'<p class="soft">This race did not change ratings.</p>'}<h2>Results</h2><div class="wrap"><table class="res"><thead><tr><th>Finish</th><th>Class DIR</th><th>Overall DIR</th><th>Fast lap</th><th>Qual</th><th>Consistency</th></tr></thead><tbody>${lines.map(l=>`<tr class="${l.driver===state.driver?'me':''}"><td><span class="fin"><span class="pos">${l.dns?'–':l.pos}</span><span><button class="link" data-driver="${esc(l.driver)}">${esc(nameOf.get(l.driver))}</button><br><span class="soft small">${l.dns?'Did not start':esc(l.result)}</span></span></span></td><td>${moved(l[K])}</td><td>${moved(l[A])}</td><td>${l.fast===null?'–':l.fast.toFixed(3)}</td><td>${val(l.qual)}</td><td>${val(l.cons,'%')}</td></tr>`).join('')}</tbody></table></div><p class="soft small">${q?'Ratings are what each driver had right after this race, with the gain or loss below. '+(tracks.length>1?only()+' ':''):''}${extra?`${extra} hidden ${extra===1?'driver is':'drivers are'} not shown. `:''}Tap a driver to see their page.</p>`;
}
const draw=()=>state.race!==null?race():state.driver===null?home():profile();
const keep=()=>({track:state.track,scope:state.scope,query:state.query,driver:state.driver,race:state.race,limit:state.limit,races:state.races});
function go(change){history.replaceState({...keep(),y:scrollY},'');Object.assign(state,change);history.pushState(keep(),'');draw();scrollTo(0,0)}
addEventListener('popstate',e=>{if(!e.state)return;const {y,...rest}=e.state;Object.assign(state,rest);draw();scrollTo(0,y||0)});
history.scrollRestoration='manual';history.replaceState(keep(),'');
app.addEventListener('input',e=>{if(e.target.id==='q'){state.query=e.target.value;state.limit=100;board()}});
app.addEventListener('change',e=>{if(e.target.id==='attrack'){state.track=e.target.value;state.limit=100;if(state.track&&state.scope&&!classesAt[state.track].has(state.scope))state.scope='';draw()}
  if(e.target.id==='scope'){state.scope=e.target.value;state.limit=100;draw()}});
app.addEventListener('click',e=>{const b=e.target.closest('button')||e.target.closest('tr.pick');if(!b)return;
  if(b.dataset.race!==undefined)go({race:+b.dataset.race});
  else if(b.dataset.driver!==undefined)go({driver:b.dataset.driver,race:null,races:25});
  else if(b.id==='back')history.back();
  else if(b.id==='more'){state.limit+=200;board()}
  else if(b.id==='moreraces'){state.races+=100;draw()}});
draw();
</script></body></html>
"""


LIVE_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="robots" content="noindex">
<title>BRAND: live strength of field</title>
<style>/*STYLE*/
a{color:var(--accent);font-weight:600}
.brand{margin:0 0 6px}
.now{background:var(--card);border:1px solid var(--line);border-top:4px solid var(--accent);border-radius:10px;padding:16px;margin-top:16px}
.now h2{margin:2px 0 14px;font-size:1.35rem;line-height:1.2;text-wrap:balance}
.tag{color:var(--accent);font-weight:700}
.sof{font-size:4rem;font-weight:750;line-height:1;letter-spacing:-.04em}
.now table{margin-top:14px;font-size:1rem}
.now td:first-child{min-width:0;font-weight:600;overflow-wrap:anywhere}
.now td,.now th{padding:8px 0 8px 14px}.now td:first-child,.now th:first-child{padding-left:0;min-width:0}.now td:nth-child(2){font-weight:700}
details summary{display:grid;grid-template-columns:minmax(0,1fr) auto;gap:12px;align-items:center;padding:12px 14px;cursor:pointer;list-style:none}
details summary::-webkit-details-marker{display:none}
details table{margin:0 0 8px}details td,details th{padding:5px 14px}details td:first-child,details th:first-child{min-width:0;overflow-wrap:anywhere}
.board summary b{font-size:1.2rem}
.last{background:var(--card);border:1px solid var(--line);border-radius:10px;overflow:hidden}
.lasthead{display:flex;justify-content:space-between;gap:12px;align-items:center;padding:12px 14px}.lasthead b{font-size:1.2rem;color:var(--ink);margin-left:4px}
.res td,.res th{padding:7px 14px 7px 0;vertical-align:top}.res th:first-child{padding-left:14px;min-width:0}
.res td:first-child{display:flex;gap:10px;min-width:0;font-weight:600;overflow-wrap:anywhere;padding-left:14px}.res td:first-child .small{font-weight:400}
.pos{min-width:1.3em;text-align:right;font-weight:700}
.chg{display:block;font-weight:700;font-size:.92rem}
.why{padding:0 14px;margin:4px 0 12px}
.over .name,.over summary b{color:var(--soft)}
</style></head><body><main>
<p class="brand"><a href="./">BRAND</a></p>
<h1>Live strength of field</h1>
<div class="bar" id="menu" hidden><select id="track" aria-label="Track"></select></div>
<div class="soft small" id="sub"></div>
<div id="app"><p>Loading…</p></div>
<p class="soft small">DIR is the Driver Index Rating. Ratings on this page count only races at this track. Class is the rating in that race’s car class. Overall covers every class the driver races here. The big strength of field numbers use class ratings. Strength of field is the average rating of the drivers in a race, weighted the way iRacing does it. Drivers new to a class count as 1350. A race moves to finished when LiveRC posts its result, so this page can run a few minutes behind the track. The + or − is what a driver gained or lost in that race. Only mains change ratings. Ratings here move after each main. The driver ratings page catches up the next morning, and can also show every track combined.</p>
<p><a href="./">All driver ratings</a></p>
</main>
<script>
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const app=document.getElementById('app');let round='',J=null,D=null,failed=false,drawn='';const open=new Set();
let pick='';try{pick=localStorage.getItem('live-track')||''}catch{}
const menu=document.getElementById('menu'),trackBox=document.getElementById('track');
const live=t=>t&&t.changed&&Date.now()/1000-t.changed<4*3600&&t.races&&t.races.length;
function choose(){
  const all=J.menu||[],by=new Map((J.tracks||[]).map(t=>[t.host,t]));
  let host=all.some(t=>t.host===pick)?pick:'';
  if(!host)host=(all.find(t=>live(by.get(t.host))&&!by.get(t.host).waiting)||all.find(t=>live(by.get(t.host)))||all[0]||{}).host||'';
  menu.hidden=all.length<2;
  const html=all.map(t=>{const x=by.get(t.host);return `<option value="${esc(t.host)}">${esc(t.name)}${live(x)?(x.waiting?' (round finished)':' (racing)'):''}</option>`}).join('');
  if(html!==drawn){drawn=html;trackBox.innerHTML=html}
  trackBox.value=host;
  const x=by.get(host)||{track:(all.find(t=>t.host===host)||{}).name};
  const key=host+'|'+(x.round||'');if(key!==round){round=key;open.clear()}
  D=x;
}
trackBox.addEventListener('change',()=>{pick=trackBox.value;try{localStorage.setItem('live-track',pick)}catch{}choose();draw()});
const people=r=>`<table><thead><tr><th>Driver</th><th>Class DIR</th><th>Overall DIR</th></tr></thead><tbody>${r.drivers.map(d=>`<tr><td>${esc(d.name)}${d.new?' <span class="soft small">new to class</span>':''}</td><td>${d.rating??'–'}</td><td class="soft">${d.overall??'–'}</td></tr>`).join('')}</tbody></table>`;
const move=c=>c===undefined||c===null?'':` <span class="chg ${c>0?'up':c<0?'down':'soft'}">${c>0?'+'+c:c<0?'−'+-c:'0'}</span>`;
const results=r=>`<table class="res"><thead><tr><th>Finish</th><th>Class DIR</th><th>Overall DIR</th></tr></thead><tbody>${r.drivers.map(d=>`<tr><td><span class="pos">${d.pos??'–'}</span><span>${esc(d.name)}<br><span class="soft small">${esc(d.result)}</span></span></td><td><b>${d.rating??'–'}</b>${move(d.change)}</td><td>${d.overall??'–'}${move(d.overall_change)}</td></tr>`).join('')}</tbody></table>${r.rated?'':`<p class="soft small why">${/main/i.test(r.round+r.label)?'Not enough starters to change ratings.':'This was not a main, so ratings did not change.'}</p>`}`;
const body=r=>r.results?results(r):people(r);
function ago(t){const m=Math.max(0,Math.round((Date.now()/1000-t)/60));return m<1?'just now':m===1?'1 minute ago':m<60?m+' minutes ago':m<120?'over an hour ago':Math.floor(m/60)+' hours ago'}
function draw(){
  if(!D){app.innerHTML=failed?'<p>Could not load the race. Check your signal. This page keeps trying.</p>':'<p>Loading…</p>';return}
  document.getElementById('sub').textContent=D.track||'';
  if(!live(D)){const others=(J.tracks||[]).filter(t=>live(t)&&t!==D);app.innerHTML='<div class="now"><h2>No racing right now</h2><p class="soft">On race days, the current race shows up here by itself once lineups are posted on LiveRC.</p></div>'+(others.length?`<p>Racing today at ${others.map(t=>esc(t.track)).join(' and ')}. Pick it from the menu.</p>`:'');return}
  document.getElementById('sub').textContent=[D.track,D.event,D.round].filter(Boolean).join(', ');
  const now=D.races.find(r=>r.state==='now');
  const row=r=>`<li class="${r.state==='done'?'over':''}"><details data-n="${r.n}"${open.has(String(r.n))?' open':''}><summary><span><span class="name">${r.n}. ${esc(r.label)}</span><br><span class="soft small">${r.drivers.length} drivers</span></span><b>${r.sof}</b></summary>${body(r)}</details></li>`;
  const L=D.last,isLast=r=>L&&r.n===L.n&&r.round===L.round;
  const lastCard=L?`<h2>Latest result</h2><div class="last"><div class="lasthead"><span><span class="name">${L.n}. ${esc(L.label)}</span><br><span class="soft small">${esc(L.round)}</span></span><span class="soft small">Field <b>${L.sof}</b></span></div>${body(L)}</div>`:'';
  const list=(t,s)=>{const x=D.races.filter(r=>r.state===s&&!isLast(r));return x.length?`<h2>${t}</h2><ol class="board">${x.map(row).join('')}</ol>`:''};
  const quiet=Date.now()/1000-D.changed>40*60;
  app.innerHTML=(now?`<div class="now"><div class="tag">Race ${now.n}, on track or up next</div><h2>${esc(now.label)}</h2><div class="sof">${now.sof}</div><div class="soft small">Strength of field, ${now.drivers.length} drivers. Using overall DIR: ${now.all_sof??'–'}</div>${people(now)}</div>`:`<div class="now"><h2>${esc(D.round)} finished</h2><p class="soft">If there is another round, it shows up here when the lineups are posted.</p></div>`)+`<p class="soft small">Last change ${ago(D.changed)}.${quiet&&now?' Racing may be on a break, or this page may be behind.':''}</p>`+lastCard+list('Coming up','next')+list('Earlier this round','done');
}
app.addEventListener('toggle',e=>{const n=e.target.dataset.n;if(n)e.target.open?open.add(n):open.delete(n)},true);
async function load(){try{const r=await fetch('live.json?t='+Date.now(),{cache:'no-store'});if(!r.ok)throw 0;J=await r.json();failed=false;choose()}catch{failed=true}draw()}
load();setInterval(()=>{if(!document.hidden)load()},30000);
document.addEventListener('visibilitychange',()=>{if(!document.hidden)load()});
</script></body></html>
"""


CLASS_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="robots" content="noindex">
<title>BRAND: class setup</title>
<style>/*STYLE*/
a{color:var(--accent);font-weight:600}
main{padding-bottom:120px}
select,input{font:inherit;color:inherit;background:var(--bg);border:1px solid var(--line);border-radius:8px;padding:8px 10px;max-width:100%}
.row{display:grid;gap:8px;padding:12px 14px}
@media(min-width:640px){.row{grid-template-columns:minmax(0,1fr) 300px;align-items:center}}
.row select,.row input{width:100%}.row input{margin-top:6px}
.off .name{color:var(--soft)}
.hint{color:inherit;background:none;border:1px solid var(--accent);border-radius:8px;padding:3px 9px;margin-top:6px;font-size:.86rem}
.save{position:fixed;left:0;right:0;bottom:0;background:var(--card);border-top:1px solid var(--line);padding:12px 16px}
.save div{max-width:888px;margin:0 auto;display:flex;gap:12px;align-items:center;flex-wrap:wrap}
.go{background:var(--accent);color:var(--bg);border:0;border-radius:8px;padding:10px 16px;font-weight:700}
.plain{background:none;border:1px solid var(--line);border-radius:8px;padding:9px 14px}
ol.steps li{margin:4px 0}
</style></head><body><main>
<p class="brand"><a href="./">BRAND</a></p>
<h1>Class setup</h1>
<p>Choose which classes show up at each track, and combine ones that were typed in differently. Hidden classes leave the menus and class lists. Their races stay on the site and still count toward overall DIR.</p>
<p><label>Hide a class by itself until it has been raced on <input id="min" type="number" min="1" max="99" style="width:5em"> days</label></p>
<div id="lists"></div>
<h2>Put your changes on the site</h2>
<ol class="steps"><li>Press <b>Save classes.txt</b> below.</li><li>Drag that file onto your <a id="up" href="https://github.com">GitHub upload page</a> and press <b>Commit changes</b>. The name has to be exactly classes.txt.</li><li>On GitHub, go to Actions, Update ratings, Run workflow.</li></ol>
<p class="soft small">Nothing on the site changes until you do these steps. Only the site’s owner can do them.</p>
</main><div class="save"><div><button class="go" id="save">Save classes.txt</button><button class="plain" id="copy">Copy the text</button><span id="msg" class="small" role="status"></span></div></div>
<script>
const D=/*DATA*/null;
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const keyOf=s=>s.normalize('NFKD').replace(/\p{M}/gu,'').replace(/[^\p{L}\p{N}]+/gu,' ').trim().toUpperCase().split(/\s+/).join(' ');
const $=id=>document.getElementById(id);
const rawName={};for(const t of D.tracks)for(const c of t.classes)rawName[c.key]??=c.name;
const nameOf=k=>D.names[k]||rawName[k]||k;
let min=D.minimum,changed=false;
// each class: choice is auto, show, hide, into or name
for(const t of D.tracks)for(const c of t.classes){
  const own=D.names[c.key];
  c.choice=c.into?(rawName[c.into]?'into':'name'):own&&own!==c.name?'name':c.display;
  c.text=c.choice==='name'?nameOf(c.into||c.key):'';}
const target=(t,k)=>{const seen=new Set();for(;;){if(seen.has(k))return k;seen.add(k);const c=t.classes.find(c=>c.key===k);if(!c)return k;
  if(c.choice==='into')k=c.into;else if(c.choice==='name'&&keyOf(c.text))k=keyOf(c.text);else return k}};
function days(t,k){const s=new Set();for(const c of t.classes)if(target(t,c.key)===k)c.days.forEach(d=>s.add(d));return s.size}
const digits=s=>(s.match(/\d+/g)||[]).join(' ');
function near(a,b){ // how alike two names are, 0 to 1
  const m=[...Array(b.length+1).keys()];for(let i=1;i<=a.length;i++){let p=m[0];m[0]=i;for(let j=1;j<=b.length;j++){const q=m[j];m[j]=Math.min(m[j]+1,m[j-1]+1,p+(a[i-1]!==b[j-1]));p=q}}
  return 1-m[b.length]/Math.max(a.length,b.length)}
function guess(t,c){let best=null;for(const o of t.classes)if(o!==c&&o.days.length>c.days.length&&digits(o.key)===digits(c.key)){const n=near(c.key,o.key);if(n>=.8&&(!best||n>best.n))best={n,o}}return best&&best.o}
function status(t,c){
  if(c.choice==='into')return ['Counts as '+nameOf(c.into),0];
  if(c.choice==='hide')return ['Hidden',0];
  if(c.choice==='show')return ['Shown',1];
  const k=target(t,c.key),n=days(t,k),on=n>=min;
  return [(c.choice==='name'&&c.text?'Renamed to '+c.text+'. ':'')+(on?'Shown':'Hidden for now, raced on '+n+(n===1?' day':' days')),on]}
function draw(){
  $('lists').innerHTML=D.tracks.map((t,ti)=>{
    const here=t.classes.map(c=>c.key),else_=[...new Set(D.tracks.filter(o=>o!==t).flatMap(o=>o.classes.map(c=>c.key)))].filter(k=>!here.includes(k));
    return `<h2>${esc(t.name)}</h2><ol class="board">${t.classes.map((c,ci)=>{
      const [say,on]=status(t,c),g=['auto','show'].includes(c.choice)?guess(t,c):null,opt=(v,l)=>`<option value="${esc(v)}"${v===(c.choice==='into'?'into:'+c.into:c.choice)?' selected':''}>${esc(l)}</option>`;
      const group=(l,ks)=>ks.length?`<optgroup label="${l}">${ks.slice().sort((a,b)=>nameOf(a).localeCompare(nameOf(b))).map(k=>opt('into:'+k,nameOf(k))).join('')}</optgroup>`:'';
      return `<li class="row ${on?'':'off'}"><div><span class="name">${esc(c.name)}</span><br><span class="soft small">${c.days.length} race ${c.days.length===1?'day':'days'}, ${c.mains} ${c.mains===1?'main':'mains'}, last ${esc(c.days.at(-1))}</span><br><span class="small">${esc(say)}</span>${g?`<br><button class="hint" data-at="${ti},${ci}" data-into="${esc(g.key)}">Same as ${esc(nameOf(g.key))}? Combine</button>`:''}</div><div><select data-at="${ti},${ci}" aria-label="${esc(c.name)}">${opt('auto','Automatic')}${opt('show','Always show')}${opt('hide','Hide')}${opt('name','Rename')}${group('Combine into',here.filter(k=>k!==c.key))}${group('Combine into a class from another track',else_)}</select>${c.choice==='name'?`<input data-at="${ti},${ci}" value="${esc(c.text)}" placeholder="New name" aria-label="New name for ${esc(c.name)}">`:''}</div></li>`}).join('')}</ol>`}).join('');
}
const at=e=>{const [t,c]=e.dataset.at.split(',').map(Number);return D.tracks[t].classes[c]};
function touch(){changed=true;$('msg').textContent='You have changes that are not saved yet.'}
$('lists').addEventListener('change',e=>{const c=at(e.target),v=e.target.value;
  if(e.target.tagName==='INPUT')c.text=v.replace(/[=\n]/g,' ').trim();
  else if(v.startsWith('into:')){c.choice='into';c.into=v.slice(5)}else{c.choice=v;if(v==='name')c.text=c.text||c.name}
  touch();draw()});
$('lists').addEventListener('click',e=>{const b=e.target.closest('.hint');if(!b)return;const c=at(b);c.choice='into';c.into=b.dataset.into;touch();draw()});
$('min').value=min;$('min').addEventListener('change',e=>{min=Math.max(1,Math.round(+e.target.value)||1);e.target.value=min;touch();draw()});
function text(){
  const out=['# Class setup for BRAND. Made on the Class setup page.','MINIMUM DAYS: '+min];
  for(const t of D.tracks){out.push('','['+t.host.split('.')[0]+']');
    for(const c of t.classes){
      if(c.choice==='hide')out.push('HIDE: '+c.name);
      if(c.choice==='show')out.push('SHOW: '+c.name);
      if(c.choice==='into')out.push('RENAME: '+c.name.replace(/=/g,' ')+' = '+nameOf(c.into).replace(/=/g,' '));
      if(c.choice==='name'&&keyOf(c.text))out.push('RENAME: '+c.name.replace(/=/g,' ')+' = '+c.text)}}
  return out.join('\n')+'\n'}
const done=m=>{changed=false;$('msg').textContent=m};
$('save').addEventListener('click',()=>{const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([text()],{type:'text/plain'}));a.download='classes.txt';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),5000);done('Saved to your downloads. Now drag it onto the upload page.')});
$('copy').addEventListener('click',async()=>{try{await navigator.clipboard.writeText(text());done('Copied.')}catch{$('msg').textContent='Could not copy. Use Save classes.txt instead.'}});
addEventListener('beforeunload',e=>{if(changed)e.preventDefault()});
if(D.repo)$('up').href='https://github.com/'+D.repo+'/upload/main';
draw();
</script></body></html>
"""


# --------------------------------------------------------------------- demo

def fill_demo(db):
    """A made-up season. Every driver and track here is invented."""
    rng = random.Random(7)
    names = ("AXLE BRANNIGAN,TESS CORDELL,MILO VANTREE,RUBY OKONSKI,DEX HALLORAN,JUNE PARDEE,OTIS KEMPLIN,"
             "WREN SALTER,GUS MARCHETTO,IVY TREMBLOR,HANK DOVETAIL,NELL QUARRY,BO STANNICK,FERN ADELROY,"
             "CY LUNDEGAARD,POLLY REXFORD,ROSCO TIDEWELL,EDIE CROSSLAND").split(",")
    skill = {n: rng.gauss(0, 1) for n in names}
    db.execute("INSERT INTO tracks VALUES ('demo.liverc.com', 'Demo Speedway')")
    first, race_id = dt.date.today() - dt.timedelta(weeks=26), 0
    for week in range(26):
        date = (first + dt.timedelta(weeks=week)).isoformat()
        db.execute("INSERT INTO events VALUES (?,?,?,?,1)", (week + 1, "demo.liverc.com", f"Club Race {week + 1}", date))
        for c, (cls, laps, pace) in enumerate((("17.5 Buggy", 20, 15.2), ("Late Model", 50, 4.1))):
            pool = rng.sample(names[c * 4:c * 4 + 14], rng.randint(9, 14))
            pool.sort(key=lambda n: -skill[n] + rng.gauss(0, .6))
            mains = [("B", pool[7:]), ("A", pool[:7])] if len(pool) > 9 else [("A", pool)]
            for letter, field in mains:
                race_id += 1
                order = sorted(field, key=lambda n: -skill[n] + rng.gauss(0, .8))
                results, seconds = [], laps * pace
                for i, n in enumerate(order):
                    seconds += rng.uniform(.4, 4)
                    dns = i == len(order) - 1 and rng.random() < .15
                    done = 0 if dns else laps - i // 3
                    fast = round(pace * (1 - .06 * rng.random()) - skill[n] * pace * .01, 3)
                    results.append({"pos": i + 1, "name": n, "qual": field.index(n) + 1, "laps": done,
                                    "result": f"{done}/{int(seconds // 60)}:{seconds % 60:06.3f}" if done else "0",
                                    "fast": None if dns else fast, "avg": None if dns else round(pace * 1.05, 3),
                                    "cons": None if dns else round(min(98, 88 + 3 * skill[n] + rng.gauss(0, 2)), 2)})
                save_race(db, week + 1, {"id": race_id, "label": "", "round": "",
                                         "completed": f"{date} {18 + c}:{race_id % 60:02d}"},
                          {"label": f"{cls} {letter}-Main", "round": "Main Events", "results": results})
    db.commit()


# ------------------------------------------------------- double-click version

def find_tracks(search):
    """(name, host) for every LiveRC track whose name contains the search text."""
    found = {}
    for href, name in Page(Fetcher(0)("https://live.liverc.com/")).links:
        host = urlparse(urljoin("https://live.liverc.com/", href)).hostname or ""
        if host.endswith(".liverc.com") and host not in ("live.liverc.com", "www.liverc.com") and name:
            found[host] = name
    return sorted((n, h) for h, n in found.items() if search.lower() in (n + h).lower())


def track_name(page, host):
    title = re.search(r"<title[^>]*>(.*?)</title>", page, re.S | re.I)
    return html.unescape(title[1]).split("::")[0].strip() if title else host


def guided_add(run):
    while True:
        search = input("\nType part of your track's name, then press Enter: ").strip()
        if not search:
            return
        hits = find_tracks(search)[:20]
        if not hits:
            print("No track matches that. Try just one word of the name.")
            continue
        for i, (name, _) in enumerate(hits, 1):
            print(f"  {i}. {name}")
        pick = input("Type the number of your track (or press Enter to search again): ").strip()
        if pick.isdigit() and 1 <= int(pick) <= len(hits):
            run(["add", hits[int(pick) - 1][1]])
            return


def guided():
    """Runs when the file is double-clicked."""
    os.chdir(Path(__file__).resolve().parent)

    def run(args):
        try:
            main(args)
        except SystemExit as stop:
            if isinstance(stop.code, str):
                print(stop.code)

    def update():
        print("\nGetting results from LiveRC. The first time can take 15 minutes or more.")
        print("Leave this window open.\n")
        run(["sync"])
        show()

    def show():
        if Path("report.html").exists():
            webbrowser.open(Path("report.html").resolve().as_uri())
            print("\nThe report should now be open in your web browser.")
        else:
            print("\nNo report yet. Choose 1 first.")

    print(BRAND + ": RC driver ratings")
    while True:
        try:
            db = open_db("liverc.db")
            tracks = [r["name"] for r in db.execute("SELECT name FROM tracks ORDER BY name")]
            db.close()
            if not tracks:
                guided_add(run)
                db = open_db("liverc.db")
                added = db.execute("SELECT 1 FROM tracks").fetchone()
                db.close()
                if not added:
                    return
                update()
                continue
            print("\nYour tracks: " + ", ".join(tracks))
            print("  1. Get new results\n  2. Open the report\n  3. Add another track\n  4. Quit")
            choice = input("Type a number, then press Enter: ").strip()
            if choice == "1":
                update()
            elif choice == "2":
                show()
            elif choice == "3":
                guided_add(run)
                print("Choose 1 to get its results.")
            elif choice == "4":
                return
        except (KeyboardInterrupt, EOFError):
            return
        except Exception as err:
            if isinstance(err, (Blocked, FormatError, OSError)):
                print(f"\nProblem: {err}")
            else:
                traceback.print_exc()
            print("\nSend a picture of this window to Claude to get it fixed.")
            input("Press Enter to close.")
            return


# ------------------------------------------------------------- command line

def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--db", default="liverc.db", help="database file (default: liverc.db)")
    p.add_argument("--report", default="report.html", help="report file (default: report.html)")
    sub = p.add_subparsers(dest="cmd", required=True, metavar="command")
    sub.add_parser("demo", help="build demo-report.html from invented drivers")
    c = sub.add_parser("tracks", help="search LiveRC's track list")
    c.add_argument("search", nargs="?", default="")
    c = sub.add_parser("add", help="follow a track")
    c.add_argument("track")
    c = sub.add_parser("sync", help="download new results")
    c.add_argument("--since", help="earliest event date, YYYY-MM-DD (default: one year back)")
    c.add_argument("--heats", action="store_true", help="also download qualifying heats (about 3 times slower)")
    c.add_argument("--delay", type=float, default=1.5, help="seconds between pages (default 1.5)")
    c = sub.add_parser("top", help="show the leaderboard")
    c.add_argument("--class", dest="cls", default="")
    c.add_argument("-n", type=int, default=20)
    c = sub.add_parser("driver", help="show one driver")
    c.add_argument("name")
    for name, what in (("merge", "drivers"), ("merge-class", "classes")):
        c = sub.add_parser(name, help=f"count two names as one of the {what}")
        c.add_argument("old")
        c.add_argument("keep")
    c = sub.add_parser("unmerge", help="undo merge or merge-class for a name")
    c.add_argument("old")
    c = sub.add_parser("set", help="show or change settings, e.g. set dns_penalty off")
    c.add_argument("key", nargs="?", choices=DEFAULTS)
    c.add_argument("value", nargs="?")
    sub.add_parser("report", help="recalculate and rewrite the report")
    sub.add_parser("site", help="build site/index.html (used by the website)")
    c = sub.add_parser("live", help="watch today's lineups (used by the website)")
    c.add_argument("--minutes", type=float, default=15)
    sub.add_parser("export", help="write drivers.csv and results.csv")
    c = sub.add_parser("serve", help="show the report in a browser")
    c.add_argument("--lan", action="store_true", help="let other devices on your network open it")
    c.add_argument("--port", type=int, default=8000)
    a = p.parse_args(argv)

    if a.cmd == "demo":
        db = open_db(":memory:")
        fill_demo(db)
        recalculate(db)
        write_report(db, "demo-report.html", "Demo data. Every driver and result here is invented.")
        return print("Wrote demo-report.html. Open it in a browser.")
    if a.cmd == "tracks":
        hits = find_tracks(a.search)
        for name, host in hits:
            print(f"{host.split('.')[0]:32} {name}")
        return None if hits else print("No track matches that.")

    if a.cmd == "site":
        return build_site(a.db, Fetcher(1.5))
    if a.cmd == "live":
        return run_live(a.db, Fetcher(1.5), a.minutes)

    db = open_db(a.db)

    def refresh():
        recalculate(db)
        write_report(db, a.report)
        print(f"Ratings updated. Report: {a.report}")

    if a.cmd == "add":
        host = track_host(a.track)
        page = Fetcher(0)(f"https://{host}/events/")
        if not parse_events(page):
            sys.exit(f"Found no events at https://{host}/events/")
        name = track_name(page, host)
        with db:
            db.execute("INSERT INTO tracks VALUES (?,?) ON CONFLICT(host) DO UPDATE SET name = excluded.name", (host, name))
        print(f"Following {name}. Now run: sync")
    elif a.cmd == "sync":
        hosts = [r["host"] for r in db.execute("SELECT host FROM tracks ORDER BY host")]
        if not hosts:
            sys.exit("No tracks yet. Use: add <track>")
        since = a.since or (dt.date.today() - dt.timedelta(days=365)).isoformat()
        try:
            dt.date.fromisoformat(since)
        except ValueError:
            sys.exit("--since needs a date like 2026-01-31")
        fetch, problems = Fetcher(max(0.5, a.delay)), 0
        try:
            for host in hosts:
                try:
                    sync_track(db, fetch, host, since, a.heats)
                except (FormatError, OSError) as err:
                    problems += 1
                    print(f"{host}: stopped early: {err}", file=sys.stderr)
        except Blocked as err:
            problems += 1
            print(err, file=sys.stderr)
        except KeyboardInterrupt:
            print("\nStopped. Finished events are saved; run sync again to carry on.")
        refresh()
        sys.exit(1 if problems else 0)
    elif a.cmd in ("top", "driver"):
        data = collect(db)
        if a.cmd == "top":
            scope = find_scope(data, a.cls)
            rows = [s for s in data["stats"] if s["scope"] == scope and s["rating"] is not None][:a.n]
            print(f"{'':>4} {'Driver':28}{'Rating':>7}{'Rated':>7}{'Mains':>7}{'Wins':>6}{'Avg fin':>9}")
            for i, s in enumerate(rows, 1):
                print(f"{i:>4} {s['name'][:27]:28}{s['rating']:>7}{s['rated']:>7}{s['mains']:>7}{s['wins']:>6}{s['avg_finish'] or '-':>9}")
        else:
            key = make_key(a.name)
            keys = {s["driver"]: s["name"] for s in data["stats"] if key in s["driver"]}
            if key in keys:
                keys = {key: keys[key]}
            if len(keys) != 1:
                sys.exit("Which driver? " + ", ".join(sorted(keys.values())[:20]) if keys else "No driver matches that.")
            driver = next(iter(keys))
            for s in data["stats"]:
                if s["driver"] == driver and s["scope"][:1] != "@":
                    print("\n" + (data["classes"][s["scope"]] if s["scope"] else f"{s['name']}, all classes"))
                    print("  " + ", ".join(f"{k.replace('_', ' ')} {v}" for k, v in s.items()
                                            if k not in ("scope", "driver", "name") and v is not None))
    elif a.cmd in ("merge", "merge-class"):
        kind = "driver" if a.cmd == "merge" else "class"
        table, column = ("results", "name_key") if kind == "driver" else ("races", "class_key")
        old, keep = make_key(a.old), aliases(db, kind)(make_key(a.keep))
        for key, text in ((old, a.old), (keep, a.keep)):
            if not db.execute(f"SELECT 1 FROM {table} WHERE {column} = ?", (key,)).fetchone():
                sys.exit(f"No {kind} called '{text}' in the database.")
        if old == keep:
            sys.exit("Those are already the same.")
        with db:
            db.execute("INSERT OR REPLACE INTO aliases VALUES (?,?,?)", (kind, old, keep))
        refresh()
    elif a.cmd == "unmerge":
        with db:
            gone = db.execute("DELETE FROM aliases WHERE key = ?", (make_key(a.old),)).rowcount
        if not gone:
            sys.exit("That name was not merged.")
        refresh()
    elif a.cmd == "set":
        if a.key and a.value is not None:
            if not re.fullmatch(r"on|off" if DEFAULTS[a.key] in ("on", "off") else r"[1-9]\d*", a.value):
                sys.exit(f"{a.key} needs " + ("on or off" if DEFAULTS[a.key] in ("on", "off") else "a whole number"))
            with db:
                db.execute("INSERT OR REPLACE INTO settings VALUES (?,?)", (a.key, a.value))
            refresh()
        for key, value in settings(db).items():
            print(f"{key} = {value}")
    elif a.cmd == "report":
        refresh()
    elif a.cmd == "export":
        data = collect(db)
        with open("drivers.csv", "w", newline="", encoding="utf-8-sig") as f:
            rows = [{**s, "class": data["classes"].get(s["scope"], "ALL")} for s in data["stats"]
                    if s["scope"][:1] != "@"]
            w = csv.DictWriter(f, ["class", "name", "rating", "peak", "rated", "events", "mains", "amains", "wins", "awins",
                                   "podiums", "tqs", "avg_finish", "avg_gain", "consistency", "laps", "heats", "dns", "last"],
                               extrasaction="ignore")
            w.writeheader()
            w.writerows(rows)
        with open("results.csv", "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f)
            w.writerow(["date", "track", "event", "race", "driver", "finish", "qual", "laps_time", "fast_lap", "consistency",
                        "rating_before", "rating_after"])
            names = {s["driver"]: s["name"] for s in data["stats"]}
            for x in data["lines"]:
                r = data["races"][x["race"]]
                w.writerow([r["date"], r["track"], r["event"], r["label"], names[x["driver"]], "DNS" if x["dns"] else x["pos"],
                            x["qual"], x["result"], x["fast"], x["cons"], *(x["all"][:2] if x["all"] else ("", ""))])
        print("Wrote drivers.csv and results.csv")
    elif a.cmd == "serve":
        if not Path(a.report).exists():
            refresh()

        class Handler(BaseHTTPRequestHandler):
            def do_GET(self):
                if self.path != "/":
                    return self.send_error(404)
                body = Path(a.report).read_bytes()
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *args):
                pass

        address = "127.0.0.1"
        if a.lan:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                try:
                    s.connect(("192.0.2.1", 9))     # sends nothing; finds this computer's address
                    address = s.getsockname()[0]
                except OSError:
                    pass
        print(f"Open http://{address}:{a.port}  (Ctrl+C to stop)")
        try:
            ThreadingHTTPServer(("0.0.0.0" if a.lan else "127.0.0.1", a.port), Handler).serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    if len(sys.argv) == 1:
        guided()
        sys.exit()
    try:
        main()
    except (Blocked, FormatError, OSError) as err:
        sys.exit(f"Problem: {err}")
