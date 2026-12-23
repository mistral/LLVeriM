#!/usr/bin/env python3
"""Generate the landing page of the repository's documentation site from its packages' metadata.

Usage:
    python3 -I .github/scripts/site.py --site DIR [--repo-url URL] [--root DIR]
    python3 -I .github/scripts/site.py --self-test

Why: the site publishes each package's documentation in a folder of its own, and a new package must
appear on its landing page without an edit to the page. Each package that publishes documentation
describes itself in its `docs/site.toml`; this script reads those files, the packages' tags and
their Lake manifests, and writes the page.

Inputs, under `--root`, the top of the repository (by default the one that holds this script):
  - `<folder>/docs/site.toml`, for each folder at the top or under `applications/` that has one
    (fvm/CONTRIBUTING.md, "Language packages"), with the fields
        name = "FVM"          # the display name
        description = "…"     # one line
        kind = "framework"    # "framework" for fvm, "application" under applications/, else "language"
        manual = "/fvm/"      # optional: the manual's folder in the site, by default /<package>/
  - the package's tags `<package>-v<MAJOR>.<MINOR>.<PATCH>`, read with git: the highest version is
    its latest (the checkout needs the tags; in CI, `fetch-depth: 0`). Other tags are ignored;
  - for a language, the `fvm` entry of its `lake-manifest.json`, in the working tree (`main`, in
    CI) and at its latest tag: the FVM release it requires, from `inputRev` when that is a tag
    `fvm-v<version>`, otherwise the commit that the entry records;
  - the template `.github/pages/template.html` of this script's repository, whose placeholders
    `${stylesheet}`, `${languages}`, `${cards}`, `${compatibility}`, `${repo}` and `${repo_name}`
    the script fills.

Output: `DIR/index.html`, where `--site DIR` is the assembled site, each package's documentation in
its folder. The page has a card per package, the framework first: its name, kind and description,
its latest version and up to five earlier ones, each linked to its tag's page, for a language the
FVM release that its `main` requires, and links to its manual and to its folder on GitHub. With at
least one language or application, a compatibility table follows: the FVM release that each
package requires at
its latest version and on `main`. A card links to its manual only when the site holds it, and the
page takes the manual's fonts from `verso-vars.css` in the framework's manual, when the site has it.

Warnings, printed without failing (annotations in GitHub Actions): a folder of the site that no card
links to, a manual that the site lacks, a language's manifest without FVM, a shallow clone. Exits 1
on an error (a malformed `site.toml` or manifest, git failing, a relative link of the page to a
file that the site lacks), 0 otherwise.

`--self-test` builds pages from fixtures in a temporary directory, FVM alone and FVM with two
languages that have tags and manifests, and checks their cards, table, warnings and links, that a
missing manual is reported, and that malformed metadata is refused. Python 3.11 standard library
and git only; safe under `python3 -I` (no import from the script's directory). An older Python,
which a change of the runner's image could bring, stops the script with that reason.
"""

import sys

if sys.version_info < (3, 11):
    sys.exit(f"site: needs Python 3.11 or later (tomllib), not {sys.version.split()[0]}")

import argparse  # noqa: E402
import html  # noqa: E402
import json  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import tomllib  # noqa: E402
from dataclasses import dataclass  # noqa: E402
from html.parser import HTMLParser  # noqa: E402
from pathlib import Path  # noqa: E402
from string import Template  # noqa: E402
from urllib.parse import unquote, urlsplit

TOP = Path(__file__).resolve().parents[2]
TEMPLATE = TOP / ".github" / "pages" / "template.html"
REPO_URL = "https://github.com/mistral/LLVeriM"
FRAMEWORK = "fvm"
APPLICATIONS = "applications"
KIND_ORDER = {"framework": 0, "language": 1, "application": 2}
FIELDS = ("name", "description", "kind", "manual")
EARLIER = 5
FVM_TAG = re.compile(re.escape(FRAMEWORK) + r"-v(\d+\.\d+\.\d+)")
COMMIT = re.compile(r"[0-9a-f]{7,64}")
SEGMENT = re.compile(r"[A-Za-z0-9_][A-Za-z0-9._-]*")

Env = dict[str, str] | None
Version = tuple[tuple[int, int, int], str]


class SiteError(Exception):
    """A problem that stops the page from being generated."""


@dataclass
class Package:
    """A package's card: its metadata, its versions (newest first) and, for a language or
    application, the FVM that its `main` and its latest tag require, as HTML (None when not
    found)."""

    folder: str
    package: str
    name: str
    description: str
    kind: str
    manual: str
    versions: list[Version]
    pin: str | None = None
    pin_latest: str | None = None


def esc(text: str) -> str:
    return html.escape(text, quote=True)


def git(top: Path, args: list[str], env: Env, need: bool = False) -> str | None:
    """The output of `git -C top ARGS`; if git fails, None, or an error when `need`."""
    try:
        return subprocess.run(
            ["git", "-C", str(top), *args], capture_output=True, text=True, check=True, env=env
        ).stdout
    except (OSError, subprocess.CalledProcessError) as e:
        if need:
            why = e.stderr.strip() if isinstance(e, subprocess.CalledProcessError) else str(e)
            raise SiteError(f"git {' '.join(args)} failed in {top}: {why}") from e
        return None


def load(top: Path, folder: str) -> dict[str, str]:
    """The fields of `<folder>/docs/site.toml`, checked, with `manual` as a folder of the site,
    relative, ending in `/`."""
    rel = f"{folder}/docs/site.toml"
    pkg_name = Path(folder).name
    try:
        meta = tomllib.loads((top / rel).read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        raise SiteError(f"{rel}: {e}") from e
    unknown = sorted(set(meta) - set(FIELDS))
    if unknown:
        raise SiteError(f"{rel}: unknown field {', '.join(unknown)} (fields: {', '.join(FIELDS)})")
    for key in FIELDS[:3]:
        v = meta.get(key)
        if not isinstance(v, str) or not v.strip() or "\n" in v:
            raise SiteError(f"{rel}: {key} must be a non-empty string on one line")
    if folder == FRAMEWORK:
        want = "framework"
    elif folder.startswith(f"{APPLICATIONS}/"):
        want = "application"
    else:
        want = "language"
    if meta["kind"] != want:
        raise SiteError(
            f'{rel}: kind is "{meta["kind"]}", expected "{want}"'
            f' ("framework" for {FRAMEWORK}, "application" under {APPLICATIONS}/, "language"'
            " for any other package)"
        )
    manual = meta.get("manual", f"/{pkg_name}/")
    parts = manual.split("/") if isinstance(manual, str) else []
    if len(parts) < 3 or parts[0] or parts[-1] or not all(map(SEGMENT.fullmatch, parts[1:-1])):
        raise SiteError(f"{rel}: manual must be a folder of the site, such as /{pkg_name}/")
    return {k: meta[k].strip() for k in FIELDS[:3]} | {"manual": manual[1:]}


def versions(top: Path, pkg_name: str, env: Env) -> list[Version]:
    """The package's version tags, newest first."""
    out = git(top, ["tag", "--list", f"{pkg_name}-v*"], env, need=True) or ""
    pattern = re.compile(re.escape(pkg_name) + r"-v(\d+)\.(\d+)\.(\d+)")
    found = []
    for tag in out.split():
        m = pattern.fullmatch(tag)
        if m:
            found.append(((int(m[1]), int(m[2]), int(m[3])), tag))
    return sorted(found, reverse=True)


def pin(text: str, where: str, repo: str) -> str | None:
    """The FVM that a Lake manifest's `fvm` entry records, as HTML; None if it has none."""
    try:
        data = json.loads(text)
    except json.JSONDecodeError as e:
        raise SiteError(f"{where}: {e}") from e
    entries = data.get("packages") if isinstance(data, dict) else None
    if not isinstance(entries, list):
        raise SiteError(f"{where}: no list of packages")
    for p in entries:
        if not isinstance(p, dict) or p.get("name") != FRAMEWORK:
            continue
        if p.get("type") == "path":
            return f"the folder <code>{esc(str(p.get('dir')))}</code>"
        m = FVM_TAG.fullmatch(str(p.get("inputRev") or ""))
        if m:
            return f'<a href="{esc(repo)}/releases/tag/{m[0]}">{m[1]}</a>'
        rev = str(p.get("rev") or "")
        if COMMIT.fullmatch(rev):
            url = f"{esc(repo)}/tree/{rev}/{FRAMEWORK}"
            return f'commit <a href="{url}"><code>{rev[:8]}</code></a>'
        return f"<code>{esc(rev)}</code>"
    return None


def packages(top: Path, repo: str, env: Env, warnings: list[str]) -> list[Package]:
    """The packages with a `docs/site.toml`, the framework first, then languages, then
    applications, each group by display name."""
    meta_files = sorted(
        p for p in top.glob("*/docs/site.toml") if p.parent.parent.name != APPLICATIONS
    ) + sorted(top.glob(f"{APPLICATIONS}/*/docs/site.toml"))
    found = []
    for meta_file in meta_files:
        folder = meta_file.parent.parent.relative_to(top).as_posix()
        pkg_name = meta_file.parent.parent.name
        p = Package(
            folder=folder,
            package=pkg_name,
            versions=versions(top, pkg_name, env),
            **load(top, folder),
        )
        if p.kind in ("language", "application"):
            rel = f"{folder}/lake-manifest.json"
            if (top / rel).is_file():
                p.pin = pin((top / rel).read_text(encoding="utf-8"), rel, repo)
                if p.pin is None:
                    warnings.append(f"{rel} has no {FRAMEWORK} entry")
            else:
                warnings.append(f"{rel} is missing")
            if p.versions:
                tag = p.versions[0][1]
                text = git(top, ["show", f"{tag}:{rel}"], env)
                p.pin_latest = pin(text, f"{tag}:{rel}", repo) if text else None
        found.append(p)
    return sorted(found, key=lambda p: (KIND_ORDER[p.kind], p.name.lower(), p.folder))


def version_link(repo: str, version: Version) -> str:
    """A version, linked to its tag's page, which shows the tag's message."""
    numbers, tag = version
    return f'<a href="{esc(repo)}/releases/tag/{esc(tag)}">{".".join(map(str, numbers))}</a>'


def card(p: Package, site: Path, repo: str, warnings: list[str]) -> str:
    """A package's card."""
    rows = [("Lake package", f"<code>{esc(p.package)}</code>")]
    if p.versions:
        rows.append(("Latest version", version_link(repo, p.versions[0])))
        earlier = [version_link(repo, v) for v in p.versions[1:]]
        if earlier:
            text = ", ".join(earlier[:EARLIER])
            if len(earlier) > EARLIER:
                text += f', and <a href="{esc(repo)}/tags">{len(earlier) - EARLIER} more</a>'
            rows.append(("Earlier versions", text))
    else:
        rows.append(("Latest version", "no release yet"))
    if p.kind in ("language", "application"):
        rows.append(("Requires FVM", f"{p.pin or 'not found'} on <code>main</code>"))
    if (site / p.manual / "index.html").is_file():
        manual = f'<a href="{esc(p.manual)}">Manual</a>'
    else:
        warnings.append(f"{p.folder}: the site has no manual at /{p.manual}; its card links none")
        manual = "Manual not published"
    source = f'<a href="{esc(repo)}/tree/main/{esc(p.folder)}">Source on GitHub</a>'
    dl = "\n".join(f"    <dt>{k}</dt><dd>{v}</dd>" for k, v in rows)
    ident = f"pkg-{esc(p.package)}"
    return (
        f'<article class="card" aria-labelledby="{ident}">\n'
        f'  <h3><span id="{ident}">{esc(p.name)}</span> <span class="kind">{p.kind}</span></h3>\n'
        f"  <p>{esc(p.description)}</p>\n"
        f"  <dl>\n{dl}\n  </dl>\n"
        f'  <ul class="links">\n    <li>{manual}</li>\n    <li>{source}</li>\n  </ul>\n'
        f"</article>"
    )


def compatibility(langs: list[Package], repo: str) -> str:
    """The table of the FVM release that each language requires at its latest version and on
    `main`, a row group per language."""
    groups = []
    for p in langs:
        rows = []
        if p.versions:
            rows.append((version_link(repo, p.versions[0]), p.pin_latest or "not found"))
        rows.append(("<code>main</code>", p.pin or "not found"))
        span = f' rowspan="{len(rows)}"' if len(rows) > 1 else ""
        cells = [f"<td>{version}</td><td>{fvm}</td>" for version, fvm in rows]
        cells[0] = f'<th scope="rowgroup"{span}>{esc(p.name)}</th>' + cells[0]
        groups.append("<tbody>\n" + "\n".join(f"<tr>{c}</tr>" for c in cells) + "\n</tbody>")
    return (
        '<h2 id="compatibility">Compatibility</h2>\n'
        "<p>The FVM release that each language or application requires, at its latest version and on"
        " <code>main</code>. Packages used together require the same FVM release.</p>\n"
        "<table>\n"
        '<thead><tr><th scope="col">Package</th><th scope="col">Version</th>'
        '<th scope="col">Requires FVM</th></tr></thead>\n' + "\n".join(groups) + "\n</table>"
    )


def named(names: list[str]) -> str:
    """`A`, `A and B`, `A, B and C`."""
    return names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]


def build(
    top: Path, site: Path, repo: str, template: str, env: Env = None
) -> tuple[str, list[str]]:
    """The page and the warnings."""
    warnings: list[str] = []
    if git(top, ["rev-parse", "--is-shallow-repository"], env) == "true\n":
        warnings.append(f"{top} is a shallow clone: versions may be missing (fetch the tags)")
    pkgs = packages(top, repo, env, warnings)
    cards = [card(p, site, repo, warnings) for p in pkgs] or [
        "<p>No package publishes its documentation here yet.</p>"
    ]
    langs = [p for p in pkgs if p.kind == "language"]
    compat = [p for p in pkgs if p.kind in ("language", "application")]
    listed = {p.manual.split("/")[0] for p in pkgs}
    for d in sorted(x.name for x in site.iterdir() if x.is_dir()):
        if d not in listed:
            warnings.append(
                f"the site publishes {d}/, but no card links to it: add {d}/docs/site.toml"
            )
    css = [f"{p.manual}verso-vars.css" for p in pkgs if p.kind == "framework"]
    css = [c for c in css if (site / c).is_file()]
    page = Template(template).substitute(
        stylesheet="".join(f'<link rel="stylesheet" href="{esc(c)}">' for c in css),
        languages=f" ({esc(named([p.name for p in langs]))})" if langs else "",
        cards='<div class="cards">\n' + "\n".join(cards) + "\n</div>",
        compatibility=compatibility(compat, repo) if compat else "",
        repo=esc(repo),
        repo_name=esc(urlsplit(repo).path.strip("/") or repo),
    )
    return page, warnings


class Links(HTMLParser):
    """The `href` and `src` attributes of a page."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.links: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.links += [v for k, v in attrs if k in ("href", "src") and v is not None]


def check_links(page: str, site: Path) -> list[str]:
    """The page's relative links that reach neither a file of the site nor a folder of it with an
    `index.html`, and its root-relative links, which break when the site is served under a path."""
    parser = Links()
    parser.feed(page)
    problems = []
    for url in parser.links:
        parts = urlsplit(url)
        if parts.scheme or parts.netloc or url.startswith("#"):
            continue
        path = unquote(parts.path)
        target = site / path
        found = (target / "index.html").is_file() if path.endswith("/") else target.is_file()
        if path.startswith("/"):
            problems.append(f"{url}: a root-relative link")
        elif ".." in path.split("/") or not found:
            problems.append(f"{url}: not in the site")
    return problems


def report(kind: str, msg: str) -> None:
    if os.environ.get("GITHUB_ACTIONS") == "true":
        print(f"::{kind}::{msg}")
    else:
        print(f"site: {kind}: {msg}", file=sys.stderr)


def run(top: Path, site: Path, repo: str) -> int:
    try:
        if not site.is_dir():
            raise SiteError(f"{site} is not a folder")
        page, warnings = build(top, site, repo, TEMPLATE.read_text(encoding="utf-8"))
        broken = check_links(page, site)
        if broken:
            raise SiteError("the page links outside the site: " + "; ".join(broken))
        (site / "index.html").write_text(page, encoding="utf-8")
    except (SiteError, OSError, KeyError, ValueError) as e:
        report("error", f"{type(e).__name__}: {e}" if not isinstance(e, SiteError) else str(e))
        print("site: FAILED")
        return 1
    for w in warnings:
        report("warning", w)
    print(f"site: ok ({site / 'index.html'}; {len(warnings)} warnings)")
    return 0


# --- self-test -------------------------------------------------------------------------------


def fixture_env() -> dict[str, str]:
    """An environment in which git ignores the user's and the system's configuration, and any
    repository that a caller, such as a git hook, points it to."""
    who = {"NAME": "site self-test", "EMAIL": "self-test@example.invalid"}
    outer = ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY")
    return (
        {k: v for k, v in os.environ.items() if k not in outer}
        | {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        | {f"GIT_{role}_{k}": v for role in ("AUTHOR", "COMMITTER") for k, v in who.items()}
    )


def commit(root: Path, files: dict[str, str], tag: str | None = None) -> str:
    """Write `files` in the git repository at `root`, commit them and tag the commit; its hash."""

    def run_git(*args: str) -> str:
        return subprocess.run(
            ["git", "-C", str(root), *args],
            check=True,
            capture_output=True,
            text=True,
            env=fixture_env(),
        ).stdout

    root.mkdir(parents=True, exist_ok=True)
    if not (root / ".git").exists():
        run_git("init", "-q")
    for rel, text in files.items():
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text, encoding="utf-8")
    run_git("add", "-A")
    run_git("commit", "-q", "-m", "fixture")
    if tag:
        run_git("tag", "-a", tag, "-m", tag)
    return run_git("rev-parse", "HEAD").strip()


def meta(name: str, description: str, kind: str, extra: str = "") -> str:
    return f'name = "{name}"\ndescription = "{description}"\nkind = "{kind}"\n{extra}'


def manifest(name: str, fvm: dict[str, str] | None) -> str:
    """A Lake manifest whose only package is `fvm`'s entry, if given."""
    entry = {"type": "git", "name": FRAMEWORK, "subDir": FRAMEWORK, "url": REPO_URL} | (fvm or {})
    return json.dumps({"version": "1.3.0", "packages": [entry] if fvm else [], "name": name})


def at_tag(v: str) -> dict[str, str]:
    """The `fvm` entry of a manifest that requires FVM at the tag of its version `v`."""
    return {"inputRev": f"fvm-v{v}", "rev": "0" * 40}


def make_site(root: Path, folders: list[str]) -> Path:
    """A site with an `index.html` in each folder, and the `verso-vars.css` of FVM's manual."""
    for f in folders:
        (root / f).mkdir(parents=True, exist_ok=True)
        (root / f / "index.html").write_text("<!DOCTYPE html>\n", encoding="utf-8")
    if "fvm" in folders:
        (root / "fvm" / "verso-vars.css").write_text(":root {}\n", encoding="utf-8")
    return root


VOID = {"meta", "link", "br", "img", "hr", "input"}


class Page(HTMLParser):
    """What the self-test reads off a page, as text: the goal line, each card (its name, kind,
    description, `dt` to `dd`, and links as (text, href)), the table's rows and the stylesheets."""

    def __init__(self, page: str) -> None:
        super().__init__(convert_charrefs=True)
        self.cards: list[dict] = []
        self.rows: list[list[str]] = []
        self.styles: list[str] = []
        self.goal = ""
        self.open: list[list[str]] = []
        self.href: str | None = None
        self.dt = ""
        self.feed(page)

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        a = dict(attrs)
        if tag == "article" and a.get("class") == "card":
            self.cards.append({"name": "", "kind": "", "p": "", "dl": {}, "links": []})
        elif tag == "link" and a.get("rel") == "stylesheet":
            self.styles.append(a.get("href") or "")
        elif tag == "tr":
            self.rows.append([])
        elif tag in ("a", "li"):
            self.href = a.get("href")
        if tag not in VOID:
            self.open.append([tag, a.get("class") or "", ""])

    def handle_data(self, data: str) -> None:
        for e in self.open:
            e[2] += data

    def handle_endtag(self, tag: str) -> None:
        if not self.open or self.open[-1][0] != tag:
            return
        _, cls, raw = self.open.pop()
        text = " ".join(raw.split())
        c = self.cards[-1] if any(e[1] == "card" for e in self.open) else None
        if cls == "goal":
            self.goal = text
        elif tag in ("th", "td") and self.rows:
            self.rows[-1].append(text)
        elif c is None:
            return
        elif cls == "kind":
            c["kind"] = text
        elif tag == "span":
            c["name"] = text
        elif tag == "p":
            c["p"] = text
        elif tag == "dt":
            self.dt = text
        elif tag == "dd":
            c["dl"][self.dt] = text
        elif tag == "li":
            c["links"].append((text, self.href))


GOAL = (
    "A formal virtual machine in Lean 4, and the languages built on it{}, for functional"
    " verification and safety."
)


def self_test() -> int:
    errors: list[str] = []
    checks = 0
    template = TEMPLATE.read_text(encoding="utf-8")
    env = fixture_env()
    repo = REPO_URL
    tag = f"{repo}/releases/tag/"

    def expect(name: str, got: object, want: object) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            errors.append(f"{name}: got {got!r}, expected {want!r}")

    def refused(name: str, check, fragment: str) -> None:
        nonlocal checks
        checks += 1
        try:
            check()
            errors.append(f"{name}: accepted")
        except SiteError as e:
            if fragment not in str(e):
                errors.append(f"{name}: {str(e)!r} does not say {fragment!r}")

    with tempfile.TemporaryDirectory() as tmp:
        fvm_meta = meta("FVM", "The formal virtual machine.", "framework")

        # FVM alone, never released: one card, no table, no language named.
        alone = Path(tmp) / "alone"
        commit(alone, {"fvm/docs/site.toml": fvm_meta, "fvm/lake-manifest.json": "{}"})
        site = make_site(Path(tmp) / "alone-site", ["fvm"])
        page, warnings = build(alone, site, repo, template, env)
        got = Page(page)
        expect("alone: warnings", warnings, [])
        expect("alone: links", check_links(page, site), [])
        expect("alone: title", "<title>LLVeriM</title>" in page, True)
        expect("alone: goal", got.goal, GOAL.format(""))
        expect("alone: stylesheets", got.styles, ["fvm/verso-vars.css"])
        expect(
            "alone: cards",
            got.cards,
            [
                {
                    "name": "FVM",
                    "kind": "framework",
                    "p": "The formal virtual machine.",
                    "dl": {"Lake package": "fvm", "Latest version": "no release yet"},
                    "links": [("Manual", "fvm/"), ("Source on GitHub", f"{repo}/tree/main/fvm")],
                }
            ],
        )
        expect("alone: no table", ("<table" in page, got.rows), (False, []))

        # FVM and two languages: Lang, released twice, each release on the FVM of its day, and
        # Lang2, never released, on a commit of FVM, with its manual in a subfolder. Tags
        # that are not versions are ignored, and 0.10.0 is newer than 0.2.0.
        two = Path(tmp) / "two"
        lang_desc = "Semantics of Lang <programs> & their threads."
        lang_meta = meta("Lang", lang_desc, "language")
        commit(two, {"fvm/docs/site.toml": fvm_meta, "fvm/v": "1"}, "fvm-v0.1.0")
        lang_files = {"lang/docs/site.toml": lang_meta}
        lang_files["lang/lake-manifest.json"] = manifest("lang", at_tag("0.1.0"))
        commit(two, lang_files, "lang-v0.1.0")
        commit(two, {"fvm/v": "2"}, "fvm-v0.2.0")
        commit(two, {"lang/lake-manifest.json": manifest("lang", at_tag("0.2.0"))}, "lang-v0.2.0")
        commit(two, {"lang/rc": "1"}, "lang-v0.3.0-rc1")
        head = commit(two, {"fvm/v": "10"}, "fvm-v0.10.0")
        commit(two, {"fvm/w": "1"}, "fvm-vnext")
        lang2_meta = meta("Lang2", "Lang2.", "language", 'manual = "/lang2/manual/"\n')
        main = {
            "lang/lake-manifest.json": manifest("lang", at_tag("0.10.0")),
            "lang2/docs/site.toml": lang2_meta,
            "lang2/lake-manifest.json": manifest("lang2", {"inputRev": head, "rev": head}),
        }
        commit(two, main)
        site = make_site(Path(tmp) / "two-site", ["fvm", "lang", "lang2/manual", "stray"])
        page, warnings = build(two, site, repo, template, env)
        got = Page(page)
        stray = "the site publishes stray/, but no card links to it: add stray/docs/site.toml"
        expect("two: warnings", warnings, [stray])
        expect("two: links", check_links(page, site), [])
        expect("two: goal", got.goal, GOAL.format(" (Lang and Lang2)"))
        expect(
            "two: cards",
            [(c["name"], c["kind"]) for c in got.cards],
            [("FVM", "framework"), ("Lang", "language"), ("Lang2", "language")],
        )
        fvm_card, lang_card, lang2_card = (got.cards + [{}] * 3)[:3]
        expect(
            "two: FVM's card",
            fvm_card.get("dl"),
            {"Lake package": "fvm", "Latest version": "0.10.0", "Earlier versions": "0.2.0, 0.1.0"},
        )
        expect(
            "two: Lang's card",
            (lang_card.get("p"), lang_card.get("dl")),
            (
                lang_desc,
                {
                    "Lake package": "lang",
                    "Latest version": "0.2.0",
                    "Earlier versions": "0.1.0",
                    "Requires FVM": "0.10.0 on main",
                },
            ),
        )
        expect("two: Lang's description, escaped", html.escape(lang_desc) in page, True)
        expect(
            "two: Lang2's card",
            (lang2_card.get("dl"), lang2_card.get("links")),
            (
                {
                    "Lake package": "lang2",
                    "Latest version": "no release yet",
                    "Requires FVM": f"commit {head[:8]} on main",
                },
                [("Manual", "lang2/manual/"), ("Source on GitHub", f"{repo}/tree/main/lang2")],
            ),
        )
        expect(
            "two: table",
            got.rows,
            [
                ["Package", "Version", "Requires FVM"],
                ["Lang", "0.2.0", "0.2.0"],
                ["main", "0.10.0"],
                ["Lang2", "main", f"commit {head[:8]}"],
            ],
        )
        for want in (
            f'<a href="{tag}lang-v0.2.0">0.2.0</a>',
            f'<a href="{tag}fvm-v0.2.0">0.2.0</a>',
            f'<a href="{tag}fvm-v0.10.0">0.10.0</a>',
            f'<a href="{repo}/tree/{head}/fvm">',
            '<th scope="rowgroup" rowspan="2">Lang</th>',
        ):
            expect(f"two: {want}", want in page, True)

        # The same, with Lang2's manual missing from the site: no link to it, a warning.
        site = make_site(Path(tmp) / "partial-site", ["fvm", "lang"])
        page, warnings = build(two, site, repo, template, env)
        no_manual = "lang2: the site has no manual at /lang2/manual/; its card links none"
        expect("partial: warnings", warnings, [no_manual])
        expect("partial: links", check_links(page, site), [])
        links = (Page(page).cards + [{"links": []}])[2]["links"]
        expect("partial: Lang2's links", links[:1], [("Manual not published", None)])

        # More than five earlier versions: the five newest, then a link to every tag.
        many = Path(tmp) / "many"
        commit(many, {"fvm/docs/site.toml": fvm_meta}, "fvm-v0.1.0")
        for minor in range(2, 9):
            commit(many, {"fvm/v": str(minor)}, f"fvm-v0.{minor}.0")
        page, _ = build(many, make_site(Path(tmp) / "many-site", ["fvm"]), repo, template, env)
        expect(
            "many: earlier versions",
            Page(page).cards[0]["dl"].get("Earlier versions"),
            "0.7.0, 0.6.0, 0.5.0, 0.4.0, 0.3.0, and 2 more",
        )

        # The link check itself.
        expect(
            "links: broken",
            check_links(
                '<a href="x/">x</a><link href="fvm/none.css"><a href="/fvm/">a</a>'
                '<a href="fvm/../fvm/">b</a><a href="#top">t</a><a href="https://e.org/">e</a>',
                site,
            ),
            [
                "x/: not in the site",
                "fvm/none.css: not in the site",
                "/fvm/: a root-relative link",
                "fvm/../fvm/: not in the site",
            ],
        )

        # An application under applications/ gets its own card and compatibility row, with
        # Lake package name, tags and default manual from its leaf folder and source link to
        # applications/<name>.
        apps = Path(tmp) / "apps"
        app_meta = meta("Checker", "An application.", "application")
        commit(apps, {"fvm/docs/site.toml": fvm_meta}, "fvm-v0.1.0")
        commit(
            apps,
            {
                "applications/checker/docs/site.toml": app_meta,
                "applications/checker/lake-manifest.json": manifest("checker", at_tag("0.1.0")),
            },
            "checker-v0.1.0",
        )
        apps_site = make_site(Path(tmp) / "apps-site", ["fvm", "checker"])
        page, warnings = build(apps, apps_site, repo, template, env)
        got = Page(page)
        expect("apps: warnings", warnings, [])
        expect("apps: links", check_links(page, apps_site), [])
        expect(
            "apps: cards",
            [(c["name"], c["kind"]) for c in got.cards],
            [("FVM", "framework"), ("Checker", "application")],
        )
        app_card = (got.cards + [{}] * 2)[1]
        expect(
            "apps: card",
            (app_card.get("dl"), app_card.get("links")),
            (
                {
                    "Lake package": "checker",
                    "Latest version": "0.1.0",
                    "Requires FVM": "0.1.0 on main",
                },
                [
                    ("Manual", "checker/"),
                    ("Source on GitHub", f"{repo}/tree/main/applications/checker"),
                ],
            ),
        )

        # Malformed metadata and manifests are refused, with the reason.
        bad = Path(tmp) / "bad"
        for name, folder, text, fragment in (
            ("framework as language", "fvm", meta("FVM", "d", "language"), 'expected "framework"'),
            ("language as framework", "lang", meta("P", "d", "framework"), 'expected "language"'),
            (
                "application as language",
                "applications/app",
                meta("A", "d", "language"),
                'expected "application"',
            ),
            ("unknown field", "fvm", fvm_meta + 'descripton = "x"\n', "unknown field descripton"),
            ("no description", "fvm", 'name = "FVM"\nkind = "framework"\n', "description must"),
            ("two lines", "fvm", meta("FVM", "a\\nb", "framework"), "description must"),
            ("manual outside", "fvm", fvm_meta + 'manual = "/../x/"\n', "manual must"),
            ("manual not a folder", "fvm", fvm_meta + 'manual = "fvm"\n', "manual must"),
            ("not TOML", "fvm", "name = \n", "fvm/docs/site.toml: "),
        ):
            (bad / folder / "docs").mkdir(parents=True, exist_ok=True)
            (bad / folder / "docs" / "site.toml").write_text(text, encoding="utf-8")
            refused(name, lambda: load(bad, folder), fragment)
        refused("manifest not JSON", lambda: pin("{", "m.json", repo), "m.json: ")
        refused("manifest without packages", lambda: pin("{}", "m.json", repo), "no list")
        expect("manifest without fvm", pin(manifest("x", None), "m.json", repo), None)
        path = manifest("x", {"type": "path", "dir": "../fvm"})
        expect("manifest with a path", pin(path, "m.json", repo), "the folder <code>../fvm</code>")

        # Outside a git repository, the versions cannot be read: an error, with git's reason.
        nogit = Path(tmp) / "nogit"
        (nogit / "fvm" / "docs").mkdir(parents=True)
        (nogit / "fvm" / "docs" / "site.toml").write_text(fvm_meta, encoding="utf-8")
        ceiling = env | {"GIT_CEILING_DIRECTORIES": tmp}

        def build_nogit() -> object:
            return build(nogit, site, repo, template, ceiling)

        refused("not a git repository", build_nogit, "git tag --list fvm-v* failed in")

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"site self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--site", type=Path, help="the assembled site; the page is SITE/index.html")
    mode.add_argument("--self-test", action="store_true")
    ap.add_argument("--root", type=Path, default=TOP, help="the repository (default: %(default)s)")
    ap.add_argument("--repo-url", default=REPO_URL, help="its GitHub URL (default: %(default)s)")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    return run(opts.root, opts.site, opts.repo_url.rstrip("/"))


if __name__ == "__main__":
    sys.exit(main())
