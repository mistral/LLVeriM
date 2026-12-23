# decls: statement diff and dead-code closure

Two tools over the built environment of the package. Each loads every module of its libraries (the
statement diff: by default every module under `LLVM2Lean`, the kits, tests, validations, bench
proofs and case studies included; the closure: `LLVM2Lean` and the libraries its roots file names,
`LLVM2Lean` without the libraries in its folder): every file `Lib.lean` and `Lib/**/*.lean`
(`LLVM2Lean/Kit/**` for `LLVM2Lean.Kit`), whether or not the library's root imports it, as
`scripts/axioms.sh` does. The
package's modules share one environment, as in the axiom gate: two modules may not define one name
(except an equation lemma realized again), and the programs' `main`s other than `Interp`'s are in
root modules outside the libraries (`MainRoundTrip.lean`, `MainElabRun.lean`), which the tools do
not load. Modules that cannot share one environment would be loaded in separate import groups, two
modules clashing when they define one name with constants that an import does not merge; the
package's form one group. So every module must be built first, including those the roots do not
import (`lake build +<Module>`; `sh scripts/axioms.sh` builds them all): a module with no `.olean`,
or one an import does not load, stops the tool with an error. Each takes up to 6 GB of memory and
one to two minutes.

`sh scripts/decls/selftest.sh` checks, with no build, that the code the two Lean scripts share is
the same in both and that `diff.sh` reports each kind of change.

## Statement diff

```sh
lake env lean --run scripts/decls/Dump.lean -- before.tsv --pp      # on the old tree
lake env lean --run scripts/decls/Dump.lean -- after.tsv --pp       # on the new tree
sh scripts/decls/diff.sh before.tsv after.tsv > changes.tsv
```

`Dump.lean -- <out.tsv> [--pp] [--all] [library…]` writes one line per declaration of the
libraries' modules (default `LLVM2Lean`, every module under `LLVM2Lean/`; the core and the side
libraries are FVM's), sorted by module and name:

| column | content |
|---|---|
| name | the name as written (a private name without its module mangling) |
| module | the module that declares it |
| kind | `theorem`, `def`, `abbrev`, `opaque`, `axiom`, `instance`, `class`, `structure`, `inductive`, `ctor`, `projection` (`aux` with `--all`) |
| visibility | `public`, `private`, `protected` |
| type_hash | structural hash of the type and universe parameters: binder names and kinds count, metadata does not, private names are read without their module |
| value_hash | the same for the body of a definition or instance, `-` otherwise |

Declarations Lean generates for a parent follow it and are left out; `--all` lists them as
`aux`. A declaration counts as generated when Lean marks it so (auxiliary recursors such as
`casesOn` and `below`, `noConfusion`, recursors, matchers, reserved names such as equation
lemmas, `injEq` and `congr_simp`, names with macro scopes), or when it has no source range and
its name has a generated shape (`_proof_n`, `match_n.splitter`, `instBEqFoo.beq_1`, …). A
hand-written declaration always has a range, so it is listed whatever its name (`Root.below`);
the dump prints how many such names it kept. `--pp` also writes `<out.tsv>.pp`, the
pretty-printed type of each declaration. Two runs on the same tree give the same file, byte for
byte.

`diff.sh [--no-body] <before.tsv> <after.tsv>` prints one tab-separated line per difference
(category, old name, new name, old module, new module, detail) and a count per category on
stderr:

| category | meaning |
|---|---|
| `changed` | the same declaration with another type, kind or visibility (the detail says which, and adds `body` when the body changed too); with the `.pp` files, the old and new types follow |
| `body` | the same declaration and type, another body (definitions and instances); left out with `--no-body` |
| `renamed` | same module, kind, visibility, type hash and value hash, other name, when the pair is the only one with that signature |
| `moved` | same name, other module |
| `renamed-moved` | same kind, visibility, type hash and value hash, other name and module, again only for a unique pair |
| `removed`, `added` | the rest |

The same declaration means the same name (and module, for a private one), or the same name and
module when only the visibility changed between private and public. A rename whose type, body or
visibility also changed shows as `removed` and `added`, never as `renamed`. A theorem's statement
can change through a definition it mentions, so a refactor lists its statement changes from the
`changed`, `body`, `renamed`, `renamed-moved` and `removed` lines.

## Dead-code closure

```sh
lake env lean --run scripts/decls/Closure.lean -- scripts/decls/roots.default closure.tsv
lake env lean --run scripts/decls/Closure.lean -- scripts/decls/roots.default closure.tsv --no-cites
```

It follows every constant a declaration's type and value use, the names a definition builds as
`Name` literals (how `macro_rules` and elaborators name lemmas: an identifier in a syntax
quotation keeps its resolved name), the constructors, recursors and projections of an inductive
type, the other members of a mutual block, the implementation of a `partial` or
`implemented_by` definition (and back), and every constant a declaration's source names, read
from the `.ilean` files: a lemma `simp only` uses by `rfl`, or a definition `unfold` or `decide`
goes through, leaves no constant in the proof term (`--no-refs` drops these edges). Then it
classifies each declaration of `LLVM2Lean`:

- `dead`: no root reaches it;
- `tests-only`: only the `tests` roots reach it;
- `live`: another root reaches it; the `via` column lists every root directive whose own closure
  reaches it, so `live` with `via` = `attrs` alone means only an attribute keeps it.

A constant name that several import groups define (each program's `main`) is one node.

`closure.tsv` has one line per declaration (name, module, area, kind, status, via);
`closure.tsv.md` holds the table of dead / tests-only / live counts per area and kind, also
printed.

**Roots file** (`roots.default`), one directive per line:

| directive | roots |
|---|---|
| `tests <prefix>` | the declarations of every module under the prefix (the library's files, imported by its root or not), and every constant their `.ilean` files reference, so `example`, `#eval` and `#guard` count |
| `module <prefix>` | the same, for a real consumer (`BenchProofs`, `Interp`) |
| `instances` | every instance of the library |
| `attrs [except a b …]` | every declaration carrying an attribute: `@[…]` in its header, `attribute […] x` commands, and the simp sets, `spec` sets and label attributes of the environment (a command that generates lemmas can attach `@[spec]` out of the header's sight). Attributes that only change unfolding or compilation (`reducible`, `inline`, `inherit_doc`, …) do not count |
| `meta` | every macro, elaborator, parser, unexpander and simproc of the library |
| `family <glob>` | declarations whose last name component matches (one `*`): families a tactic looks up by a computed name (`*_appends`, `*_tickRead`) |
| `cites <path> [max <n>]` | declarations the manual cites, in the file or in every `.lean` file under the directory (`docs/LLVM2LeanManual`, relative to the package root): the names in its code spans (backquotes, fenced blocks included) and the full name of each `{name X}` role; a cited `A.b` matches every declaration ending in `A.b`; one-character names are skipped, and so is a bare name (no dot) matching more than `n` declarations (default 5: `step`, `run`, `mk` are ambiguous) |
| `name <Full.Name>`, `name <Prefix>.*` | one declaration, or a namespace |

`--no-<kind>` switches off every directive of a kind (`--no-tests`, `--no-attrs`, `--no-cites`,
…). `--scope <prefix>` classifies another library. `--cites <path>` reads another file or
directory than the one the `cites` directives name: one chapter, or another copy of the manual.

The lemmas of `fixes_*`, `nodiv_*`, `noSO_*`, `keeps_*` and the other `macro_rules` leaf
families need no `family` line: the `meta` roots reach the macros, and the macros name them.
Globbing them would hide a lemma no macro names.

Limits: a tactic that builds a name from a string is invisible unless a `family` line covers it;
a `@[simp]` lemma that plain `simp` applies by `rfl` leaves no constant in the proof and no name
in the source, hence the `attrs` roots. A name written in a proof counts even when the tactic did
not use it (`simp [foo]` with `foo` unused), so the source edges can only make less dead.

## Running them

Both tools load the whole package, so run them in a bounded job where it is built (4 CPUs, 16 GB
and 30 minutes are enough), as `lake env lean --run scripts/decls/Dump.lean -- decls.tsv`. On
a copy of the package that lacks `docs/`, give the closure `--cites <copy of the manual>` or
`--no-cites`.
