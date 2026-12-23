# Working in LLVeriM

This file is for the people who change the repository and for their coding agents: where each
package lives and which documents hold its rules, the rules that every change follows, how to check
a change, and how releases and pull requests go; `DESIGN.md` holds the design that every package
follows. It points
to the documents that hold the rules rather than restating them, and holds those that no other
document holds; review enforces each rule of these documents that names no stage of a gate.

The maintainers work in the team's own repository, from which this one is copied at each release:
the pull requests, CI, branches and repository rules that this file describes are that repository's.
This repository takes issues, not pull requests (`README.md`, "Contributions and maintenance").

## The packages

The repository holds independent Lake packages, one per folder, each with its own versions, tags,
checks and documentation; `README.md` ("Packages") lists them. Of the packages, the top level holds
FVM and the language LLVM2Lean; the applications svcomp and vellvm-equiv go under `applications/`.

| path | what it holds | its rules |
|---|---|---|
| `fvm/` | FVM, the package `fvm`: the core's layers, the libraries beside them, their tests and validation, and FVM's manual in `fvm/docs/` | `fvm/CONTRIBUTING.md`; for the manual, `WRITING.md` and `fvm/docs/WRITING.md` |
| `<package>/`, beside `fvm/` | a language built on FVM, in a folder named after its package: its code in `<Lang>/`, its tests in `<Lang>/Tests/`, its validations in `<Lang>/Validations/`, its manual in `docs/` | its own `AGENTS.md` and `CONTRIBUTING.md`; `fvm/CONTRIBUTING.md`, "Language packages", and FVM's manual, "Building a language on FVM" (`fvm/docs/FVMManual/BuildingALanguage.lean`); for its manual, `WRITING.md` |
| `applications/<package>/` | a package built on FVM and one or more languages that is not itself a language, called an application, such as a checker, a proof about one program or library, or an equivalence with another project's semantics (`DESIGN.md`, "Where code goes"), in a folder named after its package under `applications/`: its code in `<App>/`, its tests in `<App>/Tests/`, and optionally its validations and manual in `docs/` | its own `AGENTS.md` and `CONTRIBUTING.md`, FVM's three gates (`layers.py`, `axioms.sh`, `citations.py`), and the rules below; its tags follow "Releases", and local overrides in `.lake/package-overrides.json` point to `../../fvm` and `../../<lang>` |
| `README.md`, `SECURITY.md`, `WRITING.md`, `AGENTS.md`, `DESIGN.md` | the repository's front page, how to report a vulnerability, the writing guide of every package's manual, this file, and the design every package follows | the rules below |
| `.github/` | the scripts of the team's CI, the documentation site's landing page, a notice for pull requests, `CODEOWNERS` | the rules below, and the comment at the top of each script |

A package's own `AGENTS.md` adds to this file, holds at least what `fvm/CONTRIBUTING.md`,
"Language packages", lists for it, and wins inside the package's folder where the two differ. A
package's maintainers are the code owners of its folder in `.github/CODEOWNERS`; they decide what
`DESIGN.md`, "A design change", puts to them (step 7) and tag the package's releases.
vellvm-equiv has no `AGENTS.md` or `CONTRIBUTING.md` of its own: its README ("Building and
checking") gives its checks, and `CLAIMS.md` and `DIFFERENCES.md` its claims and their limits.

## The rules every change follows

A change to `fvm/` follows every rule of `fvm/CONTRIBUTING.md`. A change to a language or
application follows its own `AGENTS.md` and `CONTRIBUTING.md`, and the rules of
`fvm/CONTRIBUTING.md` ("Language packages"), which an application follows too, but for its layout
and its overrides' paths (its row above) and its documentation's card, whose `kind` in
`docs/site.toml` is `"application"`. Every change also follows these, and the design (`DESIGN.md`):

- **One package per pull request:** a pull request changes one package's folder, and the
  repository's own files, at its top and under `.github/`, only where the change needs them; each
  package has its own pull requests (`fvm/CONTRIBUTING.md`, "Language packages").
- **A language's or application's pull request never edits its dependencies:** a language's pull
  request never edits `fvm/`, and an application's pull request never edits `fvm/` or the
  languages it builds on. What a package needs in FVM is FVM's own pull request, which a branch
  of the requirer builds on and uses before FVM merges it, and which links that branch
  (`fvm/CONTRIBUTING.md`, "A change for a language", "One FVM branch per language"), and
  what an application needs in a language is likewise the language's own pull request. On `main`, a
  package requires those it builds on at tags, and by a commit's hash only on a development branch.
- **A package declares nothing in the namespaces of the packages it requires:** a language
  declares nothing in FVM's namespaces, and an application nothing in FVM's or its languages'
  (`FVM`, `LLVM2Lean`). Its declarations live under roots of its own, such as `SvComp`
  for `applications/svcomp/`, and so do its facts about another package's types, which it names
  in full rather than through dot notation (why: `DESIGN.md`, "Names stay apart by namespace, not
  by module").
- **One idea per commit**, and each commit passes its package's checks alone.
- **No `sorry` and no new axiom:** FVM's axiom gate admits only `propext`, `Classical.choice` and
  `Quot.sound` (`fvm/CONTRIBUTING.md`, "Rules for every change"). A language or application runs
  the same gate on its own row, `axioms.sh --language .`, which also admits, in the libraries of
  user proofs that its row allows `bv_decide`, the certificates of its reviewed list once it has
  checked each again (`fvm/CONTRIBUTING.md`, "Language packages").
- **A raised limit or a disabled linter has its scope and its reason:** a `set_option` that raises a
  limit (`maxHeartbeats`, `maxRecDepth`, `synthInstance.maxSize`) or turns a linter off applies to
  one declaration (`set_option … in`), never to a file, with the value measured for it and a comment
  saying why; a proof that needs more than the default is split first.
- **FVM's code and text name no language:** what goes into FVM can be said without the language's
  name, and FVM's manual speaks of "a language" (`fvm/CONTRIBUTING.md`, "A change for a language";
  `fvm/docs/WRITING.md`). They may name the platform, standard or hardware whose behaviour a piece
  models, when no language of the repository is named after it, such as Linux, POSIX, IEEE 754 or
  x86-TSO, and the sources that a credit names.
- **A change that breaks requirers lists, in its pull request, what they must change**, and a
  renamed declaration keeps its old name until the next minor release, as a deprecated alias, but
  for a provisional piece, which may change without one (`fvm/CONTRIBUTING.md`, "Versions and
  tags", "Stability tiers"; "Keeping languages in step").
- **Documentation follows `WRITING.md`**, and FVM's manual also `fvm/docs/WRITING.md`.
- **No secrets and no personal data** in a commit, its files or its message: no key, token or
  password, no e-mail address, not even in a trailer such as `Co-Authored-By`, which the squash
  message keeps from each commit and whoever merges deletes, and no path of a home folder.
- **No internal material:** no source, compiled code, names, data or results of a program that is
  not public, and no name of internal infrastructure (a cluster, a machine, an account, an internal
  path), in a commit, its files or its message.
- **Third-party code and text** that a package holds are listed in its `THIRD-PARTY.md`, or the file
  it names, each with its source, version, licence (or that none is given) and the changes made.

## The design every package follows

`DESIGN.md` holds it; read it before a design change, before placing a new piece or a package, and
before reviewing either.

## Checking a change

- **FVM**, from `fvm/`: `sh scripts/check.sh`, then `lake test`; then the manual's build, from
  `fvm/docs/`, `lake build` and `lake exe fvm-manual`, with no warning line, since the manual
  elaborates its examples against FVM's code (`fvm/CONTRIBUTING.md`, "Building and checking";
  `fvm/docs/README.md`, "Build").
- **A language or application**, from its folder: the checks that its `AGENTS.md` gives, and
  FVM's three gates, from the FVM it requires: the layer gate,
  `python3 -I .lake/packages/fvm/fvm/scripts/layers.py --language <file>`, where `<file>` is the
  package's row, such as `layers.toml`; the axiom gate on that row,
  `sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .`; and the citation gate,
  `python3 -I .lake/packages/fvm/fvm/scripts/citations.py --root .` (`fvm/CONTRIBUTING.md`,
  "Language packages", "A change for a language"; FVM's manual, "Checking what a language
  imports").
- **Threads and memory.** `lake build` runs up to one `lean` process per CPU, and Lake and Lean
  count the CPUs that the host reports, even in a container limited to fewer: set
  `LEAN_NUM_THREADS` to the CPUs you have. Each `lean` process takes at least 0.5 GB, and some
  packages need far more (their `AGENTS.md` says how much), so run one build at a time on a shared
  machine.
- **A check runs in CI:** a check that a rule requires or a text cites runs in CI on the head of
  every pull request into `main` that changes its package, since a check run only when remembered
  decays (into another branch: "The full check of a branch", below); one that needs an outside
  tool, hardware or a quiet machine is an experiment or a check by hand, whose text says who runs
  it and when. The exceptions are known limits, which llvm2lean and svcomp list in their
  `AGENTS.md`, vellvm-equiv, which has no `AGENTS.md`, in `CLAIMS.md` and `DIFFERENCES.md`, and FVM,
  which has neither, among LLVM2Lean's for now (`README.md`, "Contributions and maintenance").
- **CI** runs in the team's own repository, from which the public one is copied at each release; the
  public repository holds no workflow. A package's own check is the one `main` requires once the
  repository's rules say so ("Pull requests"): FVM's is `lean_action_ci.yml`, its checks and its
  manual's build; a language's or application's is `package.yml`, whose job `All changed packages`
  passes when every changed package passes. The early warning, `languages.yml`, is never required
  (`fvm/CONTRIBUTING.md`, "Language packages", "Keeping languages in step"). Likewise
  `applications.yml` builds each application against its languages' `main`, nightly and on pushes to
  `main`; it is never required either. Each workflow's header says what else it runs.
- **The full check of a branch.** In the team's repository, a pull request into a branch other than
  `main`, such as a release branch, and a push to it run only the fast jobs: the long ones (FVM's
  build, its API comparison and the manuals; each package's build, tests and gates; the early
  warning; vellvm-equiv's comparator) are skipped. Before such a branch merges into `main` or is
  released, dispatch the three workflows on its head and wait until all three pass:

  ```
  gh workflow run lean_action_ci.yml --ref <branch>
  gh workflow run package.yml --ref <branch>
  gh workflow run vellvm-equiv-comparator.yml --ref <branch>
  ```

  On `workflow_dispatch` the long jobs run too, and `package.yml` checks every package. Merge or
  release only a commit on which all three passed.
- **A removed check is named, with what rested on it:** a change that removes, disables or moves a
  check out of the gate says so ("Checks" in the template) and removes or weakens the claims and
  texts that rested on it; cost alone removes no check, and a check added is wired into CI at once.
- **A check is shown to fail:** a new gate stage, failure test or `#guard_msgs` test of a refusal
  comes with a planted violation that it rejects and a control that it accepts, as
  `axioms.sh --self-test` does, since a check that cannot fail guards nothing.

## Releases

By `fvm/CONTRIBUTING.md`, "Versions and tags", which a language or application follows with its
own name (the folder's last part) in place of `fvm` ("Language packages"), and "A change for a
language", "Used before it is merged, or provisional". **Only a maintainer tags**, the commit of a
merged release on `main`: never create or push a tag otherwise. A ruleset of the team's repository
keeps a tag from moving or being deleted.

## Pull requests

Pull requests go to the team's own repository; this one takes none. There, open a pull request with
the template, `.github/pull_request_template.md`, and delete the sections that do not apply. A pull
request is merged once its checks pass, never before they finish: FVM's `build`
(`lean_action_ci.yml`) and `All changed packages` (`package.yml`) ("Checking a change"); one that
changes a semantics or a claim, also once its review is recorded (`DESIGN.md`, "A design change",
step 6). It lands on `main` as one squashed commit, the repository's only merge method. Its checks
are its CI checks and those of its package that CI does not run yet, listed in its `AGENTS.md`
(FVM's `CONTRIBUTING.md`), which its author runs on its head and whose run its body reports
("Checks" in the template).
Which checks `main` requires is set in the repository's rules, not here. The maintainers are asked
to review each pull request through `.github/CODEOWNERS`. A pull request by a non-maintainer needs a
maintainer's approving review; a maintainer who is a repository admin may merge their own without
one, once its checks pass. A pull request past about 5,000 changed lines, recorded data and
generated files aside, says in its body why it is not split.
