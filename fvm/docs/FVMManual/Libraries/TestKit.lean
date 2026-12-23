import VersoManual
import FVM.Libraries.TestKit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The test kit" =>
%%%
tag := "test-kit"
%%%

A test that runs a machine for a million steps is slow in the build, because the build runs a
`#guard` or an `#eval` in Lean's interpreter, and fast in compiled code. This library lets a
package move such a check out of the build into a _runner_, an executable that runs the heavy checks
compiled, with a time for each, and it keeps the move to one word in the source. It also gives the
lint that guards the price of a compiled runner, a heavy computation at every start. Any language
that has a check of this kind can use it; FVM's gate runs its runner, `fvm-cases`. The library
builds on none of the layers of {ref "core"}[the core] and on no other library, and the core does
not import it. It is _provisional_: it may change in any release of FVM, without a deprecated
alias.

:::table +header
*
  * part
  * what it gives a package
*
  * {ref "test-kit-why-a-compiled-runner"}[Why a compiled runner]
  * what a runner is for, what it costs, and what it leaves as it was
*
  * {ref "test-kit-cases-and-the-driver"}[Cases and the driver]
  * a check as a value with a place, and the `main` of a runner that runs, selects and times them
*
  * {ref "test-kit-guards-as-cases"}[Guards as cases]
  * `#guard_case`, which turns a `#guard` into a case in place
*
  * {ref "test-kit-what-a-runner-imports"}[What a runner imports]
  * the shape of a runner's root module, and the lint that its imports compute nothing heavy at
    start-up
:::

The next sections say how a language uses the kit: what it supplies, what the kit offers, FVM's
own runner as the example, what the kit guarantees and its limits. How it works then shows each
part.

# What a language supplies
%%%
tag := "test-kit-what-a-language-supplies"
%%%

A language that moves its heavy checks to a runner supplies four things.

- *A runner*: a `[[lean_exe]]` in its `lakefile.toml`, whose root module imports the modules that
  hold its cases and defines `main` by a call of the kit's driver
  ({ref "test-kit-fvms-runner"}[FVM's runner] shows one). The language may make it the package's
  `testDriver`, so that `lake test` runs it; the name of a `testDriver` must be an identifier, so
  without a hyphen.
- *Its cases*: each heavy check written `#guard_case` in place of `#guard`, in a module that the
  runner imports and whose definitions without arguments are light.
- *The prefixes of the lint*: the prefixes of the names of the modules that hold its cases and the
  definitions they run, which the runner's root names to `#check_light_init`.
- *A gate that runs the runner*, since the build does not, with `LEAN_ABORT_ON_PANIC=1`, so that a
  case that panics fails.

# What it offers
%%%
tag := "test-kit-what-it-offers"
%%%

The {ref "test-kit-reference"}[Reference] gives the signatures, and
{ref "test-kit-how-it-works"}[How it works] the design of each part.

:::table +header
*
  * definition
  * takes
  * gives
*
  * {name}`FVM.TestKit.Case`
  * a source file, a line, and a check of type `Unit → Bool`
  * a case, whose place {name}`FVM.TestKit.Case.place` writes as `file:line`
*
  * {name}`FVM.TestKit.driver`
  * a list of cases and the runner's command-line arguments
  * runs the cases that the arguments select, prints a line for each, with its verdict and time,
    and returns the exit code: 0 when all hold, 1 when one fails, 2 when there is no case or an
    argument selects none
*
  * `#guard_case e`
  * a check `e`, a `Bool` or a decidable proposition
  * a case at the command's place, elaborated by the build and not run
*
  * `guard_cases%`
  * nothing
  * the list of the cases of the current module's imports, then of its own
*
  * `#check_light_init P₁ … Pₙ`
  * prefixes of module names
  * an error that names each definition without arguments, in the imported modules whose names
    start with a prefix, that is neither light nor marked `@[light_init]`
*
  * `@[light_init]` ({name}`FVM.TestKit.lightInitAttr`)
  * a definition without arguments that its author checked cheap
  * the lint's acceptance of it
:::

# FVM's runner
%%%
tag := "test-kit-fvms-runner"
%%%

FVM's runner is the `lean_exe` `fvm-cases`, whose root is `AllCases.lean`. A runner's root module
sits outside the libraries, like FVM's test driver `AllTests`, since it defines `main`. It has the
shape every runner has, three parts:

```
import FVM.Libraries.TestKit
import FVM.Tests.TestKit.GuardCase

#check_light_init FVM

def main (args : List String) : IO UInt32 := FVM.TestKit.driver guard_cases% args
```

The imports bring the kit and the module that holds the cases, here the kit's own test module,
whose three `#guard_case`s include a loop of 2,000,000 steps. `#check_light_init FVM` checks every
imported module whose name starts with `FVM`, and building the runner runs it. `main` passes the
imported cases, `guard_cases%`, to the driver with its arguments. The axiom gate checks an
executable's root on its own and keeps it to at most eight non-empty lines, imports and a `main`
that calls a library function.

The runner runs in FVM's gate, in the stage `cases` of `scripts/check.sh`, after the build, as
`LEAN_ABORT_ON_PANIC=1 lake exe fvm-cases`
({ref "maintaining-checking-a-contribution"}[Checking a contribution]). `lake exe fvm-cases --list`
prints the places of the cases, and `lake exe fvm-cases FVM/Tests/TestKit/GuardCase.lean:15` runs
the case at that place alone. FVM's `testDriver` stays the library `AllTests`, so in FVM `lake test`
does not run the cases.

# What it guarantees
%%%
tag := "test-kit-what-it-guarantees"
%%%

*Nothing is proved.* The kit gives no theorem. A case is the verdict of code run by Lean, as a
`#guard` is: neither goes through the kernel, and no theorem can depend on a case, which is a
definition that no proof uses. {ref "maintaining-what-the-tests-check"}[What the tests check] says
what a test, run in this way, can and cannot show. So moving a check to a runner changes where it
runs and what its failure stops, not what it is worth.

*Tested.* Each part has tests, which the {ref "test-kit-reference"}[Reference] lists with its
module:

- the driver's selection of cases, its report lines and its exit codes, in
  `FVM.Tests.TestKit.Case`;
- the cases that `#guard_case` declares and the order in which `guard_cases%` lists them, in
  `FVM.Tests.TestKit.GuardCase`, whose cases `fvm-cases` also runs in the gate;
- the lint's exact error on a fixture of heavy and light definitions, and that the kit's own modules
  hold no heavy definition, in `FVM.Tests.TestKit.LightInit`.

*Checked by the gate.* FVM's layer gate (`scripts/layers.py`) fails on a module that declares a
case and that no executable of its package's `lakefile.toml` imports, directly or not, in FVM's run
and in a language's (`--language`), so a case cannot be left where it runs nowhere.

# Limits
%%%
tag := "test-kit-limits"
%%%

- The kit is provisional: its names and its commands may change in any release, without a deprecated
  alias.
- The build does not run a case: a failing case is caught only by running the runner
  ({ref "test-kit-why-a-compiled-runner"}[Why a compiled runner]).
- A case that panics may pass, unless the gate sets `LEAN_ABORT_ON_PANIC=1`
  ({ref "test-kit-cases-and-the-driver"}[Cases and the driver]).
- The lint does not report a heavy definition in a module outside the prefixes it is given, which
  the executable computes all the same ({ref "test-kit-what-a-runner-imports"}[What a runner
  imports]).
- A primitive, a function marked `@[extern]`, counts as light, though its time depends on the values
  of its arguments (`Array.replicate n` on `n`), but for those that apply a closure, a thunk's force
  and a task's start, map and bind ({name}`FVM.TestKit.closureRunners`). It is the lint's first
  named deviation.
- The action of an `initialize` declaration runs when the executable starts, and the lint does not
  look at it: its second named deviation. FVM's core and the kit hold such declarations, for their
  tactics' tables and the kit's extension and attribute, all cheap.
- The lint decides lightness, not speed: the time of a light definition is bounded by the size of
  the code it reaches, which may still be large, and a definition that the lint calls not light may
  be cheap, which `@[light_init]` records.

# How it works
%%%
tag := "test-kit-how-it-works"
%%%

The sections below say why a runner is compiled, then give the kit's three parts: the value that
stands for a check with the driver that runs them, the command that moves a `#guard` to the runner,
and the lint of the runner's imports.

## Why a compiled runner
%%%
tag := "test-kit-why-a-compiled-runner"
%%%

`#guard` and `#eval` run in the build's interpreter. A heavy check, such as a long run of a machine,
costs minutes there and seconds in compiled code. An imported definition runs compiled inside the
interpreter only if its library is precompiled, and code defined in the test file itself is always
interpreted, so a check whose loop lives in a test file stays slow however the rest is built.

A _runner_ is an executable, a `lean_exe` of the package, whose `main` runs the checks. Its code is
all compiled, the test file's included, so the same check takes seconds. A runner starts in
milliseconds, and a case that the interpreter takes seconds over takes milliseconds.

*The price.* `lake build` no longer catches a failing case: the build type-checks a case and does
not run it, so only running the runner shows that one fails. The runner must therefore run in the
package's gate, as FVM's does ({ref "test-kit-fvms-runner"}[FVM's runner]); a language makes its
runner its `testDriver`, so that `lake test` runs it, or adds it to its gate.

## Cases and the driver
%%%
tag := "test-kit-cases-and-the-driver"
%%%

A _case_ is a check with a place. {name}`FVM.TestKit.Case` has three fields: `file`, the check's
source file relative to its package's folder, written from the module's name (`A.B.C` is
`A/B/C.lean`, which holds while the package's modules sit in its folder, Lake's default; a package
that sets `srcDir` gets places relative to that folder); `line`, its line in that file; and `check`,
of type `Unit → Bool`. The check is a function of `Unit` so that nothing is computed when the runner
builds its list of cases: a runner computes only the cases it runs, and times each.
{name}`FVM.TestKit.Case.place` writes the place as `file:line`.

The runner's `main` calls {name}`FVM.TestKit.driver` with its cases and its command-line arguments,
and returns its result. The driver reads the arguments this way:

- no argument runs every case;
- `--list` prints the place of each case and runs none;
- any other argument is a file or a place, `file:line`, and the driver runs the cases that the
  arguments select ({name}`FVM.TestKit.select`). The match is exact, so `X.lean:12` does not select
  the case at `X.lean:120`.

It prints one line per case it runs, `ok` or `FAILED`, the time in milliseconds and the place, then
a summary line. The exit code is 0 when every case holds and 1 when one fails. It is 2 when there is
no case at all or an argument selects none ({name}`FVM.TestKit.unmatched`): a runner whose imports
lost their cases, or a mistyped place, fails instead of passing on nothing.

A case that panics, such as an index out of bounds under `get!`, returns a default value and may
pass, as a `#guard` does in the interpreter. FVM's gate runs the runner with
`LEAN_ABORT_ON_PANIC=1`, so a panic stops it with a non-zero exit code; since the driver prints a
case's line after the case runs, the case that panicked is the one after the last line printed. A
language's gate needs the same setting.

## Guards as cases
%%%
tag := "test-kit-guards-as-cases"
%%%

A package could write each case as a {name}`FVM.TestKit.Case` by hand, with its file and line, and
keep the list in step with its test files. `#guard_case e` does it from a `#guard`: moving a heavy
check from the build to the runner is one word, `#guard` to `#guard_case`, in place. The check keeps
its module, its namespaces and its `open`s, and the build still elaborates it, so a check that no
longer type-checks fails the build. Two conditions come with the word. A runner must import the
module, or its cases run nowhere, which FVM's layer gate checks
({ref "test-kit-what-it-guarantees"}[What it guarantees]). And the module's definitions without
arguments must be light, since the runner's lint checks its imports
({ref "test-kit-what-a-runner-imports"}[What a runner imports]): a module of heavy checks often
binds a heavy run to a name, which must first become a function.

The command declares the private `guardCase_<line> : Unit → Bool := fun _ => e` in the current
namespace, with `<line>` the line of the command. It is private, so that two modules with one
namespace, or none, may each hold a case at the same line; two `#guard_case`s on one line, from one
macro, still clash. It records the declaration with its file and line in an
environment extension ({name}`FVM.TestKit.guardCaseExt`; the file comes from the module's name,
{name}`FVM.TestKit.moduleFile`). The build evaluates nothing.

`guard_cases%` is a term that stands for the list of the cases declared by the modules that the
current module imports, in the order of the imports and then of the lines, followed by the module's
own. A runner's `main` passes it to the driver.

*Why the declaration turns off `extract_closed`.* The declaration sits under the option
`compiler.extract_closed false`, so that the check's body is computed at each call and its value
not kept. Otherwise the compiler lifts the closed body out of `fun _ =>` into a closed term, a
constant that Lean v4.35.0 computes at its first read, once, and holds until the executable exits
(`Lean.Compiler.LCNF.EmitC` initialises no closed term at start-up and reads one through a
`lean_…_once` function, `lean_obj_once` for an object). A case would still run when called and be
timed, but its value would stay in memory to the end.

## What a runner imports
%%%
tag := "test-kit-what-a-runner-imports"
%%%

A runner's root module imports the kit and the modules that hold the cases, runs the lint on its
imports, and defines `main` ({ref "test-kit-fvms-runner"}[FVM's runner] shows the three parts). It
states which of its imports `#check_light_init` checks: in FVM's, every module whose name starts
with `FVM`; in a language's, the prefixes of the modules that hold its cases and the definitions
they run.

*The lint.* An executable computes, when it starts, every definition without arguments of every
module it imports, but an `IO` action, a function of the world, and a value that the compiler lays
out as static data, such as one built of constructors and literals. A closed term that the compiler
lifted out of a definition, `…._closed_<n>`, is computed at its first read instead, so it costs at
start-up only when such a definition reads it. A heavy definition, such as a long run bound to a
name, delays every start of the runner, whatever cases it is asked to run, while a case pays for
its own computation inside the case, timed. `#check_light_init P₁ … Pₙ` reports each such
definition among the modules whose names start with one of the prefixes. Run in the runner's own
module, it makes the build of the runner a check, in any language and with no gate stage of its
own. It is a Lean command rather than a script because it reads the compiled code, which is what
the executable runs when it starts.

*What it decides.* Whether a computation is heavy cannot be decided, so the lint decides whether it
is _light_: the compiled code applies no closure and calls no recursive function, directly or
through the functions it calls and the closed terms it reads, so a loop makes it not light and its
time is otherwise bounded by the code it reaches. It looks at the definitions that the executable
computes when it starts, not at the closed terms themselves, which it follows only from a read. A
call chain of more than 32 calls, or a function with no compiled code, counts as not light too. The
lint reports the source definition of a compiled declaration, with its module.

*The remedies.* Give the definition an argument: a function of its fuel, or of `Unit`, so that
nothing is computed at start-up. Or, after checking
that the computation is cheap, mark it `@[light_init]` ({name}`FVM.TestKit.lightInitAttr`).

*Which prefixes.* Name the prefixes of the modules that hold the cases and the definitions they
run. A heavy definition in a module that no prefix names is not reported, and the executable
computes it all the same.

*In FVM.* FVM's runner names `FVM` but imports only the kit and its test module, so FVM's runs of
the lint check neither its core nor its other libraries; a language whose runner imports them names
`FVM` among its prefixes to have them checked. A module of tests often binds a run to a name, which
an executable computes at every start, so FVM's runner imports only the modules that hold its
cases.

# Reference
%%%
tag := "test-kit-reference"
%%%

The root module `FVM.Libraries.TestKit` gathers the library's four modules.
`FVM.Libraries.TestKit.Case` and `FVM.Libraries.TestKit.Driver` import nothing beyond `Init`, which
every Lean file imports; `FVM.Libraries.TestKit.GuardCase` and `FVM.Libraries.TestKit.LightInit`
import `Lean`, and `FVM.Libraries.TestKit.LightInit` also `Std`'s hash maps. The tests are the
modules `FVM.Tests.TestKit.*`, in the namespaces `FVM.Tests.TestKit.*`: `#guard`s and `#guard_msgs`
checks, checked when the tests build, and `#guard_case`s, which the runner `fvm-cases` runs.

## `FVM.Libraries.TestKit.Case`
%%%
tag := "test-kit-fvmlibrariestestkitcase"
%%%

A case, and the selection of cases by a runner's arguments.

- {name}`FVM.TestKit.Case` is a case; {name}`FVM.TestKit.Case.place` is its `file:line`.
- {name}`FVM.TestKit.Case.selectedBy` tests whether an argument selects a case, and
  {name}`FVM.TestKit.select` and {name}`FVM.TestKit.unmatched` apply it to a list of cases and
  arguments.
- {name}`FVM.TestKit.Case.run` runs one case and returns its verdict and its time in nanoseconds.

Tests: `FVM.Tests.TestKit.Case` checks the places, the selection by no argument, by a file and by a
place, that a prefix of a place selects nothing, the arguments that select no case, and the format
of a report line.

{docstring FVM.TestKit.Case}

{docstring FVM.TestKit.Case.place}

{docstring FVM.TestKit.Case.selectedBy}

{docstring FVM.TestKit.select}

{docstring FVM.TestKit.unmatched}

{docstring FVM.TestKit.Case.run}

## `FVM.Libraries.TestKit.Driver`
%%%
tag := "test-kit-fvmlibrariestestkitdriver"
%%%

The driver that a runner's `main` calls. {name}`FVM.TestKit.driver` does the work, with
{name}`FVM.TestKit.formatMs` and {name}`FVM.TestKit.reportLine` for the report's lines.

Tests: `FVM.Tests.TestKit.Case` checks the formats of a time and of a report line, the driver's exit
codes (1 when a case fails, 0 when the selected ones hold, 2 for an argument that selects nothing or
no case at all) and what `--list` prints. The driver also runs in the gate, in `lake exe fvm-cases`.

{docstring FVM.TestKit.driver}

{docstring FVM.TestKit.formatMs}

{docstring FVM.TestKit.reportLine}

## `FVM.Libraries.TestKit.GuardCase`
%%%
tag := "test-kit-fvmlibrariestestkitguardcase"
%%%

`#guard_case` and `guard_cases%`; meta code.

- `#guard_case e` declares the private check `guardCase_<line>` and records it in
  {name}`FVM.TestKit.guardCaseExt` as a {name}`FVM.TestKit.GuardCase`.
- {name}`FVM.TestKit.moduleFile` gives the file of a module from its name.
- {name}`FVM.TestKit.importedGuardCases` collects the recorded cases of the imports and of the
  current module, which `guard_cases%` turns into a list of {name}`FVM.TestKit.Case`.

Tests: `FVM.Tests.TestKit.GuardCase` declares three cases, one of them a loop of 2,000,000 steps,
checks that each is a declaration `guardCase_<line>` that holds, that `guard_cases%` lists their
places in the order of their lines, and the file that a module name gives.

{docstring FVM.TestKit.GuardCase}

{docstring FVM.TestKit.moduleFile}

{docstring FVM.TestKit.importedGuardCases}

## `FVM.Libraries.TestKit.LightInit`
%%%
tag := "test-kit-fvmlibrariestestkitlightinit"
%%%

The lint `#check_light_init`; meta code.

- {name}`FVM.TestKit.lightInitAttr` is the attribute `@[light_init]`.
- {name}`FVM.TestKit.lightCall` decides whether a call of a compiled function is light, with
  {name}`FVM.TestKit.lightExpr` and {name}`FVM.TestKit.lightBody` for the expressions and the bodies
  it reads, and a cache of the verdicts, {name}`FVM.TestKit.LightCache`;
  {name}`FVM.TestKit.isClosedTerm` tells a lifted closed term by its name, and
  {name}`FVM.TestKit.closureRunners` lists the primitives that apply a closure.
- {name}`FVM.TestKit.ownerOf` gives the source definition of a compiled declaration, and
  {name}`FVM.TestKit.heavyInits` lists the definitions of one module that the lint reports.

Tests: `FVM.Tests.TestKit.LightInit` checks the exact error that the lint gives on the fixture
`FVM.Tests.TestKit.LightInit.Heavy`, a module of heavy and light definitions that no runner imports
(a run bound to a name, a read of a heavy closed term, a forced thunk; a lifted closed term that
nothing reads at start-up, literals, a marked call, a function of its fuel), and that the library's
own modules hold no heavy definition.

{docstring FVM.TestKit.closureRunners}

{docstring FVM.TestKit.isClosedTerm}

{docstring FVM.TestKit.lightCall}

{docstring FVM.TestKit.lightExpr}

{docstring FVM.TestKit.lightBody}

{docstring FVM.TestKit.ownerOf}

{docstring FVM.TestKit.heavyInits}
