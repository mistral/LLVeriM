#!/usr/bin/env python3
"""List the repository's language packages and how CI checks each, as a JSON matrix.

Usage:
    python3 -I .github/scripts/packages.py [--root DIR] [--changed-since REV]
                                           [--docs | --gates | --texts]
    python3 -I .github/scripts/packages.py --self-test

Why: the workflows `languages.yml` and `package.yml` build each language package, and a language
such as LLVM needs a larger runner and a longer time than the default. Each package says so in its
own `ci.toml`; this script reads those files and gives the workflows their matrix, so that a new
package needs no edit to a workflow.

Inputs, under `--root`, the top of the repository (by default the one that holds this script):
  - the packages: each folder at the top, other than `fvm/`, `applications/` and the hidden
    folders, that holds a `lakefile.toml` or a `lakefile.lean`, and each folder under
    `applications/` that holds one (fvm/CONTRIBUTING.md, "Language packages");
  - each package's optional `<folder>/ci.toml`, with the fields, each optional:
        runner = "2x4gi-x86"           # the label of the runner of the package's check
        early_warning_runner = "…"     # that of the early-warning job, by default `runner`
        timeout = 120                  # minutes, at most 360, for the build and its tests
        targets = []                   # what the early-warning job builds; [] is `lake build`
        test = true                    # whether the package's check runs `lake test`
        early_warning_test = true      # whether the early-warning job runs `lake test`
        [gate]                         # the package's own gate, in parts that run side by side,
        axioms = ["sh", "scripts/check.sh", "--build", "--only", "build"]
                                       # each an argv list run from its folder; `gate = {}`, none
        gate_targets = []              # what the check job of a gated package builds beyond its
                                       # default targets, for the gate jobs, such as executables
        build_check = ["python3", "-I", "scripts/build-times.py", "--log"]
                                       # a check of the check job's build, run from its folder
                                       # with the build's log appended as its last word, whenever
                                       # the build ran (a failed build's log too); [] is none
        texts = ["sh", "scripts/check.sh", "--only", "public"]
                                       # the parts of the package's own checks that read its
                                       # prose files (below), run from its folder by package.yml's
                                       # job texts; [] is none; unset, a gated package's change
                                       # to its prose files alone gets its whole check
  - the rule for a package that has `scripts/check.sh`: its `ci.toml` sets `gate` explicitly, the
    parts that CI runs of it, or `gate = {}` with a comment saying which other workflow runs its
    check, so that a package's own checks cannot be left out of CI by omission. A part's name is
    lower case, letters, digits and `-`; `tests` is the workflow's own part (below);
  - with `--changed-since REV`, the files that differ between HEAD and its merge base with REV
    (`git diff --name-only REV...HEAD`): only the packages that hold one are listed, or every
    package when one of them is a file of the package check's own machinery (`MACHINERY`:
    `package.yml`, this script, `lakefile.py` and `fvm-gates.sh`), since such a change alters how
    every package is checked and no package would check it otherwise;
  - with `--docs`, only the packages with documentation, a Lake package in their `docs/` folder,
    for the documentation's job of `lean_action_ci.yml`;
  - the prose files, `PROSE` at a package's top (AGENTS.md, CONTRIBUTING.md and README.md), which no
    build, test or manual of a package reads: with `--changed-since`, a package whose changed files
    are all among its own is left out of the list, and of `--docs`'s, and `--texts` lists it
    instead, for package.yml's job texts, which runs, without a build, the checks that read them:
    FVM's citation gate and the package's `texts`. A gated package whose ci.toml leaves `texts`
    unset stays in the list, since nothing says which parts of its gate read them. Without
    `--changed-since`, `--texts` lists none.

Output: on stdout, one line, a JSON list with an object per package, sorted by folder, whose keys
are `package`, the folder, `name`, the Lake package's name (the folder's leaf), the fields of
`ci.toml`, defaults filled in (`texts` is null when unset), and four more for the jobs.
`gated` says whether the package has a gate: then package.yml's check job only builds it, and its
gate jobs, which start from that build, run its tests and FVM's gates (the part `tests`) and each
part of its gate, side by side. `--gates` lists those jobs instead, one object per part, the part
`tests` first and the others in the order of their names, with the keys `package`, `name`,
`part`, `command` (the part's argv, `[]` for `tests`), `runner`, `cpus`, `timeout`, `job_timeout`,
`test` and `gate_targets`. `--texts` lists, one object per package, `package`, `name` and `texts`
(`[]` when unset).
`cpus` and `early_warning_cpus` are the CPUs of each runner, from its label (at least 1), for the
jobs' `LEAN_NUM_THREADS`: Lean runs a thread, and Lake a `lean` process, per CPU that the host
reports, which on a runner that is a container on a large host is far more than the runner's own.
`job_timeout` is the jobs' own time limit, in minutes: twice the build's `timeout`, since the
package's check runs FVM's gates after its build, each within `timeout`, and the early warning
builds a language a second time against FVM's base when the first build fails (a gate job runs
`lake test` and FVM's gates, or one part, within the same limit); plus `JOB_MARGIN` for the steps
around them (checkout, toolchain, cache). `[]` when there is no package. Exits
1 on an error (a malformed `ci.toml`: not TOML, an unknown field or a value of the wrong type; a
`ci.toml` in a folder without a Lake package; a package with `scripts/check.sh` whose `ci.toml`
omits `gate`; a gate part named `tests`; git failing), with the reason on stderr, as an error
annotation in GitHub Actions, and 0 otherwise.

`--self-test` writes fixtures to a temporary directory, no package, a package without `ci.toml`, one
that sets every field, malformed files, a git history for `--changed-since`, packages with and
without documentation for `--docs`, and changes to prose files alone, beside code or elsewhere for
`--texts`, and checks the matrix or the error of each, and the CPUs read
off a few labels. Python 3.11 standard library and
git only; safe under `python3 -I` (no import from the script's directory). An older Python, which
a change of the runner's image could bring, stops the script with that reason.
"""

import sys

if sys.version_info < (3, 11):
    sys.exit(f"packages: needs Python 3.11 or later (tomllib), not {sys.version.split()[0]}")

import argparse  # noqa: E402
import json  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
import tomllib  # noqa: E402
from pathlib import Path  # noqa: E402

TOP = Path(__file__).resolve().parents[2]
FRAMEWORK = "fvm"
APPLICATIONS = "applications"
LAKEFILES = ("lakefile.toml", "lakefile.lean")
# The fields of ci.toml and their defaults; early_warning_runner's is the package's runner.
DEFAULTS = {
    "runner": "2x4gi-x86",
    "early_warning_runner": None,
    "timeout": 120,
    "targets": [],
    "test": True,
    "early_warning_test": True,
    "gate": {},
    "gate_targets": [],
    "build_check": [],
    "texts": None,
}
RUNNERS = ("runner", "early_warning_runner")
MAX_TIMEOUT = 360
# Minutes that a job gets beyond its long steps, for checkout, the toolchain and the cache.
JOB_MARGIN = 20
# The package check's own machinery: a change to one of these files changes how every package is
# checked, so `--changed-since` lists every package when one of them changed.
MACHINERY = (
    ".github/workflows/package.yml",
    ".github/scripts/packages.py",
    ".github/scripts/lakefile.py",
    ".github/scripts/fvm-gates.sh",
)
# A runner label: CPUs, memory and architecture, such as 2x4gi-x86 or 0.5x512mi-x86.
RUNNER = re.compile(r"(\d+(?:\.\d+)?)x\d+[gm]i-[a-z0-9_]+")
# A Lake target: a library, an executable, a package (`@pkg`) or a module (`+Mod`), with an
# optional facet; no whitespace, quote or glob, since the workflow passes the list to a shell.
TARGET = re.compile(r"[@+]?[A-Za-z_][A-Za-z0-9_.'/-]*(:[A-Za-z0-9_.-]+)?")
# A word of the package's gate: no whitespace, quote, glob or shell operator, since the workflow
# joins the words with spaces and lets the shell split them.
GATE_WORD = re.compile(r"[A-Za-z0-9_./=,:+@-]+")
# The name of a part of the gate, which names its job.
PART = re.compile(r"[a-z][a-z0-9-]*")
# The workflow's own part of a gated package: its `lake test` and FVM's gates.
TESTS_PART = "tests"
# The package's own check, which its ci.toml must account for in `gate`.
CHECK_SCRIPT = "scripts/check.sh"
# The prose files at a package's top: text for the people and agents who change it, which no build,
# test or manual reads, so a change to these alone runs only the checks that read them (the job
# texts). A Markdown file elsewhere, such as one in docs/ or beside a script, may be the input of a
# check, and selects the whole check.
PROSE = ("AGENTS.md", "CONTRIBUTING.md", "README.md")

Env = dict[str, str] | None


class ConfigError(Exception):
    """A problem that stops the matrix from being made."""


def git(top: Path, args: list[str], env: Env) -> str:
    """The output of `git -C top ARGS`, or an error with git's reason."""
    try:
        return subprocess.run(
            ["git", "-C", str(top), *args], capture_output=True, text=True, check=True, env=env
        ).stdout
    except (OSError, subprocess.CalledProcessError) as e:
        why = e.stderr.strip() if isinstance(e, subprocess.CalledProcessError) else str(e)
        raise ConfigError(f"git {' '.join(args)} failed in {top}: {why}") from e


def is_package(top: Path, folder: str) -> bool:
    return any((top / folder / f).is_file() for f in LAKEFILES)


def folders(top: Path) -> list[str]:
    """The language and application packages, sorted; an error for a `ci.toml` outside a Lake
    package, a package directly in `applications/`, or duplicate package names."""
    found = []
    for d in sorted(top.iterdir()):
        if not d.is_dir() or d.name.startswith(".") or d.name == FRAMEWORK:
            continue
        if d.name == APPLICATIONS:
            if is_package(top, d.name):
                raise ConfigError(
                    f"{APPLICATIONS}/ holds application packages in subfolders, not a Lake "
                    "package of its own"
                )
            if (d / "ci.toml").is_file():
                raise ConfigError(
                    f"{APPLICATIONS}/ci.toml: {APPLICATIONS}/ holds no Lake package "
                    f"({' or '.join(LAKEFILES)})"
                )
            for sub in sorted(d.iterdir()):
                if not sub.is_dir() or sub.name.startswith("."):
                    continue
                rel = f"{APPLICATIONS}/{sub.name}"
                if is_package(top, rel):
                    found.append(rel)
                elif (sub / "ci.toml").is_file():
                    raise ConfigError(
                        f"{rel}/ci.toml: {rel}/ holds no Lake package ({' or '.join(LAKEFILES)})"
                    )
        elif is_package(top, d.name):
            found.append(d.name)
        elif (d / "ci.toml").is_file():
            raise ConfigError(
                f"{d.name}/ci.toml: {d.name}/ holds no Lake package ({' or '.join(LAKEFILES)})"
            )
    seen: dict[str, str] = {}
    for folder in found:
        name = Path(folder).name
        if name in seen:
            raise ConfigError(f"{folder}/ and {seen[name]}/ share the package name {name!r}")
        seen[name] = folder
    return sorted(found)


def cpus(label: str) -> int:
    """The CPUs of a runner, from its label's first part, rounded down, at least 1."""
    m = RUNNER.fullmatch(label)
    if not m:
        raise ConfigError(f"{label!r} is not a runner label, such as {DEFAULTS['runner']}")
    return max(1, int(float(m[1])))


def load(top: Path, folder: str) -> dict:
    """The package's row of the matrix: its folder and the fields of its `ci.toml`, checked, with
    the defaults for those it omits or when it has none, then the CPUs of its two runners."""
    rel = f"{folder}/ci.toml"
    path = top / rel
    conf = {}
    if path.is_file():
        try:
            conf = tomllib.loads(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
            raise ConfigError(f"{rel}: {e}") from e
    unknown = sorted(set(conf) - set(DEFAULTS))
    if unknown:
        raise ConfigError(
            f"{rel}: unknown field {', '.join(unknown)} (fields: {', '.join(DEFAULTS)})"
        )
    row = {"package": folder, "name": Path(folder).name} | DEFAULTS | conf
    if "early_warning_runner" not in conf:
        row["early_warning_runner"] = row["runner"]
    for key in RUNNERS:
        if not isinstance(row[key], str) or not RUNNER.fullmatch(row[key]):
            raise ConfigError(
                f"{rel}: {key} must be a runner label, such as {DEFAULTS['runner']}"
            )
    t = row["timeout"]
    if not isinstance(t, int) or isinstance(t, bool) or not 1 <= t <= MAX_TIMEOUT:
        raise ConfigError(f"{rel}: timeout must be a whole number of minutes, 1 to {MAX_TIMEOUT}")
    for key in ("targets", "gate_targets"):
        targets = row[key]
        if not isinstance(targets, list) or not all(
            isinstance(x, str) and TARGET.fullmatch(x) for x in targets
        ):
            raise ConfigError(f'{rel}: {key} must be a list of Lake targets, such as ["Lang"]')
    for key in ("test", "early_warning_test"):
        if not isinstance(row[key], bool):
            raise ConfigError(f"{rel}: {key} must be true or false")
    gate = row["gate"]
    if not isinstance(gate, dict) or not all(
        isinstance(k, str) and PART.fullmatch(k) and isinstance(v, list) and v
        and all(isinstance(x, str) and GATE_WORD.fullmatch(x) for x in v)
        for k, v in gate.items()
    ):
        raise ConfigError(
            f"{rel}: gate must be a table of parts, each a list of words, such as "
            '[gate] axioms = ["sh", "scripts/check.sh", "--only", "axioms"]'
        )
    check = row["build_check"]
    if not isinstance(check, list) or not all(
        isinstance(x, str) and GATE_WORD.fullmatch(x) for x in check
    ):
        raise ConfigError(
            f"{rel}: build_check must be a list of words, to which the workflow appends the "
            'build log\'s path, such as ["python3", "-I", "scripts/build-times.py", "--log"]'
        )
    texts = row["texts"]
    if texts is not None and (
        not isinstance(texts, list)
        or not all(isinstance(x, str) and GATE_WORD.fullmatch(x) for x in texts)
    ):
        raise ConfigError(
            f"{rel}: texts must be a list of words, such as "
            '["sh", "scripts/check.sh", "--only", "public"]'
        )
    if TESTS_PART in gate:
        raise ConfigError(f"{rel}: gate.{TESTS_PART} is the workflow's own part: rename it")
    if "gate" not in conf and (top / folder / CHECK_SCRIPT).is_file():
        raise ConfigError(
            f"{rel}: the package has {CHECK_SCRIPT}: set gate, the parts CI runs of it "
            "(or gate = {} if another workflow runs it)"
        )
    return row | {
        "cpus": cpus(row["runner"]),
        "early_warning_cpus": cpus(row["early_warning_runner"]),
        "job_timeout": 2 * t + JOB_MARGIN,
        "gated": bool(gate),
    }


def gate_jobs(rows: list[dict]) -> list[dict]:
    """A gated package's gate jobs: the part `tests`, then its gate's parts by name."""
    keep = ("package", "name", "runner", "cpus", "timeout", "job_timeout", "test", "gate_targets")
    return [
        {k: r[k] for k in keep} | {"part": part, "command": command}
        for r in rows
        if r["gated"]
        for part, command in [(TESTS_PART, [])] + sorted(r["gate"].items())
    ]


def has_docs(top: Path, folder: str) -> bool:
    return any((top / folder / "docs" / f).is_file() for f in LAKEFILES)


def changed(top: Path, rev: str, env: Env) -> list[str]:
    """The files changed between HEAD and its merge base with `rev`, on either side of a rename."""
    out = git(top, ["diff", "--name-only", "--no-renames", f"{rev}...HEAD", "--"], env)
    return out.splitlines()


def prose_only(folder: str, files: list[str]) -> bool:
    """Whether the package's files among `files` are all prose files at its top (PROSE)."""
    mine = [f.removeprefix(f"{folder}/") for f in files if f.startswith(f"{folder}/")]
    return bool(mine) and all(f in PROSE for f in mine)


def matrix(
    top: Path, since: str | None = None, env: Env = None, docs: bool = False, texts: bool = False
) -> list[dict]:
    """The matrix: a row per package, or per one changed since `since` beyond its prose files
    (every package when the package check's machinery changed), or per one with documentation; with
    `texts`, a row per package changed in its prose files only."""
    pkgs = folders(top)
    prose: list[str] = []
    if since is not None:
        files = changed(top, since, env)
        if not set(files) & set(MACHINERY):
            pkgs = [p for p in pkgs if any(f.startswith(f"{p}/") for f in files)]
            prose = [p for p in pkgs if prose_only(p, files)]
    if docs:
        pkgs = [p for p in pkgs if has_docs(top, p)]
    rows = [load(top, p) for p in pkgs]
    # A gated package that does not say, by `texts`, which parts of its gate read its prose files
    # gets its whole check.
    prose = [
        r["package"]
        for r in rows
        if r["package"] in prose and (r["texts"] is not None or not r["gated"])
    ]
    if texts:
        return [
            {"package": r["package"], "name": r["name"], "texts": r["texts"] or []}
            for r in rows
            if r["package"] in prose
        ]
    return [r for r in rows if r["package"] not in prose]


def report(msg: str) -> None:
    """An error, on stderr: stdout holds the matrix only."""
    if os.environ.get("GITHUB_ACTIONS") == "true":
        print(f"::error::{msg}", file=sys.stderr)
    else:
        print(f"packages: error: {msg}", file=sys.stderr)


def run(
    top: Path, since: str | None, docs: bool, gates: bool = False, texts: bool = False
) -> int:
    try:
        rows = matrix(top, since, docs=docs, texts=texts)
        if gates:
            rows = gate_jobs(rows)
    except (ConfigError, OSError) as e:
        report(str(e) if isinstance(e, ConfigError) else f"{type(e).__name__}: {e}")
        return 1
    print(json.dumps(rows))
    return 0


# --- self-test -------------------------------------------------------------------------------


def fixture_env() -> dict[str, str]:
    """An environment in which git ignores the user's and the system's configuration, and any
    repository that a caller, such as a git hook, points it to."""
    who = {"NAME": "packages self-test", "EMAIL": "self-test@example.invalid"}
    outer = ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY")
    return (
        {k: v for k, v in os.environ.items() if k not in outer}
        | {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        | {f"GIT_{role}_{k}": v for role in ("AUTHOR", "COMMITTER") for k, v in who.items()}
    )


def write(root: Path, files: dict[str, str | None]) -> None:
    """Write `files` under `root`; None deletes the file."""
    for rel, text in files.items():
        if text is None:
            (root / rel).unlink()
            continue
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text, encoding="utf-8")


def commit(root: Path, files: dict[str, str | None]) -> str:
    """Write `files` in the git repository at `root` and commit them; the commit's hash."""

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
    write(root, files)
    run_git("add", "-A")
    run_git("commit", "-q", "-m", "fixture")
    return run_git("rev-parse", "HEAD").strip()


LAKEFILE = 'name = "pkg"\n'


def self_test() -> int:
    errors: list[str] = []
    checks = 0
    env = fixture_env()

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
        except ConfigError as e:
            if fragment not in str(e):
                errors.append(f"{name}: {str(e)!r} does not say {fragment!r}")

    def defaults(folder: str) -> dict:
        return {
            "package": folder,
            "name": Path(folder).name,
            "runner": "2x4gi-x86",
            "early_warning_runner": "2x4gi-x86",
            "timeout": 120,
            "targets": [],
            "test": True,
            "early_warning_test": True,
            "gate": {},
            "gate_targets": [],
            "build_check": [],
            "texts": None,
            "cpus": 2,
            "early_warning_cpus": 2,
            "job_timeout": 260,
            "gated": False,
        }

    with tempfile.TemporaryDirectory() as tmp:
        # No language package: FVM, the repository's own files and a folder without a Lake
        # package. FVM is no language package, even with a ci.toml.
        none = Path(tmp) / "none"
        write(
            none,
            {
                "fvm/lakefile.toml": LAKEFILE,
                "fvm/ci.toml": "unknown = 1\n",
                ".github/lakefile.toml": LAKEFILE,
                "notes/README.md": "notes\n",
                "README.md": "top\n",
            },
        )
        expect("none: matrix", matrix(none), [])

        # A package without ci.toml, by lakefile.toml, one by lakefile.lean, and an application
        # package under applications/: the defaults.
        plain = Path(tmp) / "plain"
        write(
            plain,
            {
                "fvm/lakefile.toml": LAKEFILE,
                "lang2/lakefile.toml": LAKEFILE,
                "lang/lakefile.lean": "import Lake\n",
                "applications/app/lakefile.toml": LAKEFILE,
                "applications/README.md": "notes\n",
            },
        )
        expect(
            "plain: matrix",
            matrix(plain),
            [defaults("applications/app"), defaults("lang"), defaults("lang2")],
        )

        # A package that sets every field; one that sets its runner, which the early-warning job
        # then takes too; one that sets the early-warning job's runner alone.
        full = Path(tmp) / "full"
        write(
            full,
            {
                "llvm/lakefile.toml": LAKEFILE,
                "llvm/ci.toml": (
                    '# The whole build needs 15 GB.\nrunner = "8x32gi-x86"\n'
                    'early_warning_runner = "4x16gi-x86"\ntimeout = 180\n'
                    'targets = ["LLVM", "LLVM.Tests"]\ntest = true\nearly_warning_test = false\n'
                    'gate_targets = ["llvm-run"]\n'
                    'build_check = ["python3", "-I", "scripts/build-times.py", "--log"]\n'
                    'texts = ["sh", "scripts/check.sh", "--only", "public"]\n'
                    '[gate]\nfaults = ["sh", "scripts/check.sh", "--only", "faults"]\n'
                    'axioms = ["sh", "scripts/check.sh", "--build", "--only", "build"]\n'
                ),
                "lang/lakefile.toml": LAKEFILE,
                "lang/ci.toml": 'runner = "4x16gi-x86"\n',
                "lang2/lakefile.toml": LAKEFILE,
                "lang2/ci.toml": 'test = false\nearly_warning_runner = "1x1gi-x86"\n',
            },
        )
        big = {"runner": "4x16gi-x86", "early_warning_runner": "4x16gi-x86"}
        expect(
            "full: matrix",
            matrix(full),
            [
                defaults("lang") | big | {"cpus": 4, "early_warning_cpus": 4},
                defaults("lang2")
                | {"test": False, "early_warning_runner": "1x1gi-x86", "early_warning_cpus": 1},
                {
                    "package": "llvm",
                    "name": "llvm",
                    "runner": "8x32gi-x86",
                    "early_warning_runner": "4x16gi-x86",
                    "timeout": 180,
                    "targets": ["LLVM", "LLVM.Tests"],
                    "test": True,
                    "early_warning_test": False,
                    "gate": {
                        "faults": ["sh", "scripts/check.sh", "--only", "faults"],
                        "axioms": ["sh", "scripts/check.sh", "--build", "--only", "build"],
                    },
                    "gate_targets": ["llvm-run"],
                    "build_check": ["python3", "-I", "scripts/build-times.py", "--log"],
                    "texts": ["sh", "scripts/check.sh", "--only", "public"],
                    "cpus": 8,
                    "early_warning_cpus": 4,
                    "job_timeout": 380,
                    "gated": True,
                },
            ],
        )
        expect(
            "full: JSON",
            json.loads(json.dumps(matrix(full)))[1],
            {
                "package": "lang2",
                "name": "lang2",
                "runner": "2x4gi-x86",
                "early_warning_runner": "1x1gi-x86",
                "timeout": 120,
                "targets": [],
                "test": False,
                "early_warning_test": True,
                "gate": {},
                "gate_targets": [],
                "build_check": [],
                "texts": None,
                "cpus": 2,
                "early_warning_cpus": 1,
                "job_timeout": 260,
                "gated": False,
            },
        )
        # The gate jobs: the gated package's `tests`, then its parts by name; no other package.
        job = {
            "package": "llvm",
            "name": "llvm",
            "runner": "8x32gi-x86",
            "cpus": 8,
            "timeout": 180,
            "job_timeout": 380,
            "test": True,
            "gate_targets": ["llvm-run"],
        }
        expect(
            "full: gate jobs",
            json.loads(json.dumps(gate_jobs(matrix(full)))),
            [
                job | {"part": "tests", "command": []},
                job
                | {
                    "part": "axioms",
                    "command": ["sh", "scripts/check.sh", "--build", "--only", "build"],
                },
                job | {"part": "faults", "command": ["sh", "scripts/check.sh", "--only", "faults"]},
            ],
        )
        # --docs: the packages with a Lake package in docs/, by lakefile.toml or lakefile.lean.
        write(
            full,
            {
                "applications/app/lakefile.toml": LAKEFILE,
                "applications/app/docs/lakefile.toml": LAKEFILE,
                "llvm/docs/lakefile.toml": LAKEFILE,
                "lang2/docs/lakefile.lean": "import Lake\n",
                "lang/docs/README.md": "no package\n",
            },
        )
        expect(
            "docs",
            [(r["package"], r["name"]) for r in matrix(full, docs=True)],
            [("applications/app", "app"), ("lang2", "lang2"), ("llvm", "llvm")],
        )
        expect("docs: none", matrix(plain, docs=True), [])

        # The CPUs of a runner, from its label: whole, at least 1.
        for label, n in (
            ("2x4gi-x86", 2),
            ("4x16gi-x86", 4),
            ("8x32gi-x86", 8),
            ("16x64gi-x86", 16),
            ("0.5x512mi-x86", 1),
            ("2.5x8gi-arm64", 2),
        ):
            expect(f"cpus of {label}", cpus(label), n)
        refused("cpus of a bad label", lambda: cpus("large"), "not a runner label")
        write(full, {"llvm/ci.toml": 'targets = ["@llvm", "+LLVM.Basic", "LLVM:olean"]\n'})
        expect("targets: specs", matrix(full)[3]["targets"], ["@llvm", "+LLVM.Basic", "LLVM:olean"])

        # A package's own check: a package with scripts/check.sh sets gate, explicitly empty when
        # another workflow runs the check; a gate's jobs have the check's time limit.
        write(full, {"llvm/scripts/check.sh": "true\n", "llvm/ci.toml": "gate = {}\n"})
        expect("check.sh: gate = {}", matrix(full)[3], defaults("llvm"))
        expect("check.sh: no gate jobs", gate_jobs(matrix(full)), [])
        write(full, {"llvm/ci.toml": 'gate = { all = ["sh", "scripts/check.sh"] }\ntimeout = 30\n'})
        expect(
            "check.sh: a gate",
            matrix(full)[3],
            defaults("llvm")
            | {
                "gate": {"all": ["sh", "scripts/check.sh"]},
                "timeout": 30,
                "job_timeout": 80,
                "gated": True,
            },
        )

        # Malformed ci.toml files are refused, with the reason.
        bad = Path(tmp) / "bad"
        write(bad, {"lang/lakefile.toml": LAKEFILE})
        for name, text, fragment in (
            ("unknown field", "runner = '4x16gi-x86'\ntimout = 60\n", "unknown field timout"),
            ("not TOML", "runner = \n", "lang/ci.toml: "),
            ("runner not a string", "runner = 4\n", "runner must"),
            ("runner not a label", 'runner = "4x16gi"\n', "runner must"),
            ("runner with a space", 'runner = "runner 4x16gi-x86"\n', "runner must"),
            ("early runner not a label", 'early_warning_runner = "big"\n', "early_warning_runner"),
            ("early runner empty", 'early_warning_runner = ""\n', "early_warning_runner must"),
            ("timeout as a string", 'timeout = "120"\n', "timeout must"),
            ("timeout as a boolean", "timeout = true\n", "timeout must"),
            ("timeout as a float", "timeout = 90.5\n", "timeout must"),
            ("timeout zero", "timeout = 0\n", "timeout must"),
            ("timeout too long", "timeout = 361\n", "timeout must"),
            ("targets as a string", 'targets = "Lang"\n', "targets must"),
            ("target not a string", "targets = [1]\n", "targets must"),
            ("target with a space", 'targets = ["Lang Tests"]\n', "targets must"),
            ("target as a glob", 'targets = ["Lang*"]\n', "targets must"),
            ("gate target with a space", 'gate_targets = ["a b"]\n', "gate_targets must"),
            ("test as a string", 'test = "true"\n', "test must"),
            ("early_warning_test as 0", "early_warning_test = 0\n", "early_warning_test must"),
            ("a table", "[ci]\nrunner = '2x4gi-x86'\n", "unknown field ci"),
            ("gate as a string", 'gate = "sh scripts/check.sh"\n', "gate must"),
            ("gate as a list", 'gate = ["sh", "scripts/check.sh"]\n', "gate must"),
            ("gate part as a string", 'gate = { a = "sh scripts/check.sh" }\n', "gate must"),
            ("gate part empty", "gate = { a = [] }\n", "gate must"),
            ("gate part named in capitals", 'gate = { All = ["sh"] }\n', "gate must"),
            ("gate part named with a space", 'gate = { "a b" = ["sh"] }\n', "gate must"),
            ("gate part named tests", 'gate = { tests = ["sh"] }\n', "gate.tests is"),
            ("gate word not a string", "gate = { a = [1] }\n", "gate must"),
            ("gate word empty", 'gate = { a = ["sh", ""] }\n', "gate must"),
            ("gate word with a space", 'gate = { a = ["sh scripts/check.sh"] }\n', "gate must"),
            ("gate word with ;", 'gate = { a = ["sh", "a;rm"] }\n', "gate must"),
            ("gate word with a glob", 'gate = { a = ["ls", "*"] }\n', "gate must"),
            ("build_check as a string", 'build_check = "sh check.sh"\n', "build_check must"),
            ("build_check word not a string", "build_check = [1]\n", "build_check must"),
            ("build_check word empty", 'build_check = ["sh", ""]\n', "build_check must"),
            ("build_check word with a space", 'build_check = ["sh x.sh"]\n', "build_check must"),
            ("build_check word with ;", 'build_check = ["sh", "a;rm"]\n', "build_check must"),
            ("texts as a string", 'texts = "sh scripts/check.sh"\n', "texts must"),
            ("texts word not a string", "texts = [1]\n", "texts must"),
            ("texts word with a space", 'texts = ["sh x.sh"]\n', "texts must"),
        ):
            write(bad, {"lang/ci.toml": text})
            refused(name, lambda: matrix(bad), fragment)
        write(bad, {"lang/scripts/check.sh": "true\n", "lang/ci.toml": "timeout = 60\n"})
        refused(
            "check.sh without a gate",
            lambda: matrix(bad),
            "lang/ci.toml: the package has scripts/check.sh: set gate",
        )
        write(bad, {"lang/ci.toml": None})
        refused("check.sh without a ci.toml", lambda: matrix(bad), "set gate")
        write(bad, {"lang/scripts/check.sh": None, "other/ci.toml": ""})
        refused("ci.toml without a package", lambda: matrix(bad), "other/ holds no Lake package")
        write(bad, {"other/ci.toml": None, "applications/ci.toml": ""})
        refused(
            "applications/ci.toml without a package",
            lambda: matrix(bad),
            "applications/ holds no Lake package",
        )
        write(bad, {"applications/ci.toml": None, "applications/lakefile.toml": LAKEFILE})
        refused(
            "applications/ as a package",
            lambda: matrix(bad),
            "applications/ holds application packages in subfolders",
        )
        write(bad, {"applications/lakefile.toml": None, "applications/empty/ci.toml": ""})
        refused(
            "applications/empty/ci.toml without a package",
            lambda: matrix(bad),
            "applications/empty/ holds no Lake package",
        )
        write(
            bad,
            {"applications/empty/ci.toml": None, "applications/lang/lakefile.toml": LAKEFILE},
        )
        refused(
            "duplicate package name",
            lambda: matrix(bad),
            "share the package name 'lang'",
        )

        # A change to a package's prose files alone: the job texts, with the package's `texts`,
        # and neither its check nor its documentation's; but for a gated package without `texts`,
        # and for a Markdown file elsewhere in the package, or prose beside code or ci.toml.
        prose = Path(tmp) / "prose"
        gate = '[gate]\nall = ["sh", "scripts/check.sh"]\n'
        public = ["sh", "scripts/check.sh", "--only", "public"]
        start = commit(
            prose,
            {
                "fvm/lakefile.toml": LAKEFILE,
                "lang/lakefile.toml": LAKEFILE,
                "lang/Lang.lean": "-- 1\n",
                "lang/docs/lakefile.toml": LAKEFILE,
                "llvm/lakefile.toml": LAKEFILE,
                "llvm/scripts/check.sh": "true\n",
                "llvm/ci.toml": f"texts = {json.dumps(public)}\n{gate}",
                "lang2/lakefile.toml": LAKEFILE,
                "lang2/scripts/check.sh": "true\n",
                "lang2/ci.toml": gate,
                "applications/app/lakefile.toml": LAKEFILE,
            },
        )
        last = commit(
            prose,
            {
                "lang/AGENTS.md": "agents\n",
                "lang/CONTRIBUTING.md": "rules\n",
                "lang/README.md": "readme\n",
                "llvm/README.md": "readme\n",
                "lang2/README.md": "readme\n",
                "applications/app/AGENTS.md": "agents\n",
                "README.md": "top\n",
            },
        )
        expect("prose: the checks", [r["package"] for r in matrix(prose, start, env)], ["lang2"])
        expect(
            "prose: the gate jobs",
            [(r["package"], r["part"]) for r in gate_jobs(matrix(prose, start, env))],
            [("lang2", "tests"), ("lang2", "all")],
        )
        expect("prose: no documentation", matrix(prose, start, env, docs=True), [])
        expect(
            "prose: the job texts",
            matrix(prose, start, env, texts=True),
            [
                {"package": "applications/app", "name": "app", "texts": []},
                {"package": "lang", "name": "lang", "texts": []},
                {"package": "llvm", "name": "llvm", "texts": public},
            ],
        )
        expect("prose: no texts without --changed-since", matrix(prose, texts=True), [])
        for name, files in (
            ("a README in docs/", {"lang/docs/README.md": "manual\n"}),
            ("another Markdown file at the top", {"lang/THIRD-PARTY.md": "licences\n"}),
            ("a prose file's name in a subfolder", {"lang/Lang/README.md": "readme\n"}),
            ("prose and code", {"lang/README.md": "readme 2\n", "lang/Lang.lean": "-- 2\n"}),
            ("prose and ci.toml", {"lang/AGENTS.md": "agents 2\n", "lang/ci.toml": "timeout = 60\n"}),
            ("prose moved to docs/", {"lang/CONTRIBUTING.md": None, "lang/docs/rules.md": "rules\n"}),
        ):
            head = commit(prose, files)
            expect(f"{name}: the check", [r["package"] for r in matrix(prose, last, env)], ["lang"])
            expect(f"{name}: no texts", matrix(prose, last, env, texts=True), [])
            last = head
        commit(prose, {"lang/README.md": None})
        expect("a prose file deleted: no check", matrix(prose, last, env), [])
        expect(
            "a prose file deleted: the job texts",
            [r["package"] for r in matrix(prose, last, env, texts=True)],
            ["lang"],
        )

        # --changed-since: the packages with a file changed since the merge base, ci.toml
        # included, on either side of a rename; FVM's changes and a removed package list none.
        repo = Path(tmp) / "repo"
        base = commit(
            repo,
            {
                "fvm/lakefile.toml": LAKEFILE,
                "fvm/FVM.lean": "-- 1\n",
                "lang/lakefile.toml": LAKEFILE,
                "lang/Lang.lean": "-- 1\n",
                "lang2/lakefile.toml": LAKEFILE,
                "lang2/Lang2.lean": "-- 1\n",
                "applications/app/lakefile.toml": LAKEFILE,
                "applications/app/App.lean": "-- 1\n",
                "applications/other/lakefile.toml": LAKEFILE,
                "applications/other/Other.lean": "-- 1\n",
                "old/lakefile.toml": LAKEFILE,
            },
        )
        expect("since HEAD: nothing", matrix(repo, "HEAD", env), [])
        fvm_only = commit(
            repo,
            {"fvm/FVM.lean": "-- 2\n", "README.md": "top\n", "applications/README.md": "apps\n"},
        )
        expect("FVM's change: nothing", matrix(repo, base, env), [])
        app_change = commit(repo, {"applications/app/App.lean": "-- 2\n"})
        expect(
            "application's change",
            matrix(repo, fvm_only, env),
            [defaults("applications/app")],
        )
        commit(repo, {"lang/Lang.lean": "-- 2\n"})
        expect("Lang's change", matrix(repo, app_change, env), [defaults("lang")])
        expect(
            "since the base",
            matrix(repo, base, env),
            [defaults("applications/app"), defaults("lang")],
        )
        conf = commit(repo, {"lang2/ci.toml": "early_warning_test = false\n"})
        expect(
            "ci.toml's change",
            matrix(repo, base, env),
            [
                defaults("applications/app"),
                defaults("lang"),
                defaults("lang2") | {"early_warning_test": False},
            ],
        )
        commit(repo, {"old/lakefile.toml": None})
        expect("a removed package", matrix(repo, conf, env), [])
        commit(repo, {"lang/Lang.lean": None, "lang2/Lang.lean": "-- 2\n"})
        expect(
            "a file moved between packages",
            [r["package"] for r in matrix(repo, conf, env)],
            ["lang", "lang2"],
        )
        with_docs = commit(
            repo,
            {
                "lang/docs/lakefile.toml": LAKEFILE,
                "lang2/docs/lakefile.toml": LAKEFILE,
            },
        )
        commit(repo, {"lang2/Lang2.lean": "-- 2\n"})
        expect(
            "changed since with docs",
            [r["package"] for r in matrix(repo, with_docs, env, docs=True)],
            ["lang2"],
        )
        # A change to the package check's own machinery alone lists every package.
        every = [
            defaults("applications/app"),
            defaults("applications/other"),
            defaults("lang"),
            defaults("lang2") | {"early_warning_test": False},
        ]
        start = last = commit(repo, {"notes.md": "-- 1\n"})
        for f in MACHINERY:
            head = commit(repo, {f: f"# {f}\n"})
            expect(f"machinery {f}", matrix(repo, last, env), every)
            last = head
        commit(repo, {".github/workflows/other.yml": "# other\n"})
        expect("another workflow: nothing", matrix(repo, last, env), [])
        expect("machinery among other changes", matrix(repo, start, env), every)
        refused("an unknown revision", lambda: matrix(repo, "no-such-rev", env), "git diff")

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"packages self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--root", type=Path, default=TOP, help="the repository (default: %(default)s)")
    ap.add_argument(
        "--changed-since",
        metavar="REV",
        help="list only the packages changed since the merge base of REV and HEAD",
    )
    which = ap.add_mutually_exclusive_group()
    which.add_argument(
        "--docs", action="store_true", help="list only the packages with a Lake package in docs/"
    )
    which.add_argument(
        "--gates", action="store_true", help="list the gated packages' gate jobs, one per part"
    )
    which.add_argument(
        "--texts",
        action="store_true",
        help="list the packages changed in their prose files only, for package.yml's job texts",
    )
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    return run(opts.root, opts.changed_since, opts.docs, opts.gates, opts.texts)


if __name__ == "__main__":
    sys.exit(main())
