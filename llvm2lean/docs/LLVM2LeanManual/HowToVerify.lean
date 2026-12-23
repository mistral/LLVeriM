import VersoManual
import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "How to verify a program with LLVM2Lean" =>
%%%
tag := "how-to-verify"
%%%

This page takes one compiled function to a theorem about every call of it. The function is three
lines of C, compiled by clang to LLVM IR, and the theorem says that whatever its two arguments, a
call returns the expected quotient, reaches no undefined behaviour, ends, and keeps its caller's
memory, memory frames and active functions. The proof runs on LLVM2Lean's semantics, which aims at
the meaning that LLVM's Language Reference gives a module, validated rather than proved, with the
exceptions that {ref "limits"}[Limits] lists, and uses the program logic of
{ref "fvm" (remote := "fvm")}[FVM], the formal virtual machine: a Lean library that gives programs
a meaning, with nondeterministic choices, errors and a memory, and proves rules for reasoning
about them once, for every language built on it.

After a setup step, the page follows a user's work, from the C source to what the theorem rests
on, and ends with what a loop, memory or calls change. The manual's build elaborates every Lean
block on this page, so a proof that stops working fails the build. Each step links to the chapter
that explains it, and to FVM's manual for FVM's notions. The Language Reference is cited by commit
and heading, as LangRef `c46feed`, "'udiv' Instruction"
({ref "semantics-citing-langref"}[Citing LangRef]).

# Setting up
%%%
tag := "how-to-verify-setting-up"
%%%

A project requires the package `llvm2lean` from Git in its `lakefile.toml`, at a release tag
`llvm2lean-v<version>` (the package's `README.md`, "Requiring it from another project"):

```
[[require]]
name = "llvm2lean"
git = "https://github.com/mistral/LLVeriM.git"
rev = "llvm2lean-v0.4.1"
subDir = "llvm2lean"
```

The URL uses HTTPS, so fetching it needs no SSH key. The project builds with the package's Lean
toolchain, the version its `lean-toolchain` file names, and a project that also requires FVM
requires the release the package does (the package's `lakefile.toml`).

Its Lean files import the libraries they use. Besides Verso, which builds the manual, this page
imports two modules:

```
import LLVM2Lean                  -- the semantics, the front end, the program logic
import LLVM2Lean.Kit.Eval.Tactic  -- the tactic `llvm_eval`
```

The second is a module of LLVMKit, the package's LLVM proof kit, a Lake library of its own under
`LLVM2Lean.Kit` that builds on the generic ProofKit ({ref "kits"}[The proof kits]);
`import LLVM2Lean.Kit` brings the whole kit. The first brings the front end's commands for a
module's text, `ll_def` and `ll_def_file`, which reads the text from a file
(`LLVM2Lean/Frontend/LLDef.lean`).

The blocks of this page run in a namespace of their own and open those of FVM, of the semantics
(`LLVM2Lean.IR`), of its memory (`LLVM2Lean.IR.MemInst`), of its program logic over owned memory
(`LLVM2Lean.IR.Own`) and of LLVMKit:

```lean
namespace SafeDiv

open Std.WP FVM FVM.Memory LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own LLVMKit.Eval

variable {w : Who}
```

{name LLVM2Lean.IR.Who}`Who` is the running thread, a type class: a step of the semantics may read
which thread runs it, and never changes it. The theorems of this page bind it as `{w : Who}`, so
they hold for any thread; a run fixes it to the main thread, `Who.main`.

The interpreter, `llvm2lean-run`, is an executable of the package. `lake build llvm2lean-run` puts
it in the package's `.lake/build/bin/`, since a plain `lake build` builds only the libraries, and
`lake exe llvm2lean-run` builds it on first use and runs it.

# The program and its property
%%%
tag := "how-to-verify-the-program-and-its-property"
%%%

The C source, `HowToVerify/safe_div.c` beside this page in the manual's sources:

```
/* n / d, or n when d is zero. */
__attribute__((noinline)) unsigned safe_div(unsigned n, unsigned d) {
  return n / (d == 0 ? 1 : d);
}

int main(void) { return safe_div(7, 2) + safe_div(7, 0); }
```

`safe_div` divides `n` by `d`, and by 1 when `d` is zero. Without the guard, a zero divisor would
cost more than a wrong result: an unsigned division `udiv` by zero is undefined behaviour in LLVM
IR (LangRef `c46feed`, "'udiv' Instruction"), so a run that reaches one has no defined behaviour
({ref "operations-division-and-remainder"}[Division and remainder]). `main` calls the function
once on each side of the guard, which gives a run something to test. The `noinline` attribute
keeps those calls: without it, clang at `-O1` inlines both and computes `main`'s result at compile
time (`ret i32 10`), so a run of `main` would execute no division; `safe_div`'s own definition
comes out the same.

The property, in words: for all 32-bit `n` and `d`, the call `safe_div(n, d)` returns `quot n d`,
reaches no undefined behaviour, ends, and keeps its caller's state. `quot` states what the function
computes, on Lean's bit vectors {name}`BitVec` `32`, which are how the semantics reads LLVM's `i32`
({ref "types-and-values-types"}[Types]). A computation shows both cases:

```lean
/-- What `safe_div` computes: `n / d`, or `n` when `d` is zero. -/
def quot (n d : BitVec 32) : BitVec 32 := if d = 0 then n else n / d

#guard quot 7 2 == 3 && quot 7 0 == 7
```

The theorem will be about the compiled code, not about the C source. The compiler's step from C
to IR is neither verified nor trusted: what is proved holds for the LLVM IR of the next section,
whatever the source meant.

# From C to the module's text
%%%
tag := "how-to-verify-from-c-to-the-modules-text"
%%%

The module was produced with clang 23.1.5, not the pinned release 23.1.6
({ref "fidelity-recorded-results"}[Recorded results]):

```
clang --target=x86_64-unknown-linux-gnu -std=c11 -S -emit-llvm \
  -fno-discard-value-names -O1 safe_div.c -o safe_div.O1.ll
```

Run in the source's folder, the command records the bare file name in `source_filename`, not a path
of the machine; the name stays in the verified text, the one a binary is built from, whose digest
this page pins ({ref "how-to-verify-what-the-theorem-says-and-rests-on"}[What the theorem says and
rests on]). `--target` asks for x86-64 Linux, the semantics' CPU target and the only one `ll_def`
accepts ({ref "modules-the-one-supported-target"}[The two targets]). `-fno-discard-value-names`
keeps the names `%n` and `%d`, which make the text readable.

The result, `HowToVerify/safe_div.O1.ll`, is committed beside the source: another clang may
produce other text, and this text is the program the page is about. Its definitions and
declaration:

```
define dso_local noundef i32 @safe_div(i32 noundef %n, i32 noundef %d) local_unnamed_addr #0 {
entry:
  %cond = tail call i32 @llvm.umax.i32(i32 %d, i32 1)
  %div = udiv i32 %n, %cond
  ret i32 %div
}

define dso_local noundef i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @safe_div(i32 noundef 7, i32 noundef 2)
  %call1 = tail call i32 @safe_div(i32 noundef 7, i32 noundef 0)
  %add = add i32 %call1, %call
  ret i32 %add
}

declare i32 @llvm.umax.i32(i32, i32) #2
```

The compiler has rewritten the guard. `d == 0 ? 1 : d` became a call of the intrinsic
`llvm.umax.i32(d, 1)`, the unsigned maximum of `d` and 1 (LangRef `c46feed`, "'`llvm.umax.*`'
Intrinsic"): 1 when `d` is 0, and `d` otherwise, the same divisor without a branch. An intrinsic is
a function whose meaning LangRef itself defines. The semantics gives the ones it supports, a closed
list, the meaning stated there, and the front end refuses the others
({ref "intrinsics-integer-intrinsics"}[Integer intrinsics]). The proof reasons about `umax`, which
the C source never mentions: the plainest sign that it is about the IR.

The compiler has also written down, as attributes, what it inferred about each function. `noundef`
on the result and the arguments says that the value is never undefined or _poison_, LLVM's value
for the result of an operation that went wrong without being undefined behaviour, such as an
`add nsw` that overflows ({ref "types-and-values-poison"}[Poison]). The attribute group `#0`, at
the end of the file, holds the rest:

```
attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
  uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" … }
```

`memory(none)` says that the function accesses no memory, `norecurse` that it never calls itself,
even through others, `willreturn` that every call returns, and `mustprogress` that it cannot loop
forever without an observable effect. These promises are part of the program's
meaning: breaking one of them is undefined behaviour, so a proof that no call reaches undefined
behaviour shows that `safe_div` keeps them, and `norecurse` reappears in the contract
({ref "attributes-where-attributes-are-checked"}[Where attributes are checked]).

The file also states its target triple and its data layout, the sizes and alignments of the types
({ref "modules-the-data-layout"}[The data layout]). It ends with metadata: module flags, the
compiler's name and version, and an alias-analysis type tag for `errno`, which clang writes even
though the program never uses `errno`.

# Reading the module into Lean
%%%
tag := "how-to-verify-reading-the-module-into-lean"
%%%

One command reads the committed file into Lean and pins the digest of its verified text
({ref "how-to-verify-what-the-theorem-says-and-rests-on"}[What the theorem says and rests on]):

```lean
ll_def_file safeDivMod "HowToVerify/safe_div.O1.ll"
  (digest := "ebfbe95bc31c7d8ae10de43a9c4415f446254cf7170153a4bce19eb5bf96c55e")
```

The package's commands for concrete modules are `ll_def name "…"` (for inline text) and
`ll_def_file name "path"` (reading a `.ll` file relative to the Lean file directly, without
embedding the `.ll` text as a Lean string literal), so that the committed file is the program's one
copy. When the Lean file is elaborated, `ll_def_file` parses the text, checks the optional
`(digest := "…")` against {name LLVM2Lean.Frontend.verifiedDigest}`verifiedDigest`, elaborates it
into the syntax the semantics runs, an {name LLVM2Lean.IR.Module}`IR.Module`, with a table of its
alias metadata beside it, checks both with {name LLVM2Lean.IR.Module.wf}`Module.wf` (every global,
declaration and function well formed, among other checks), and emits the terms directly as closed
kernel expressions via `Lean.ToExpr`.

The front end runs at elaboration time, outside the proof, and its output becomes a closed term:
`safeDivMod` is the module, and each defined function, in the order of the text, is a literal of its
own, `safeDivMod.f0` for `safe_div` and `safeDivMod.f1` for `main`. A proof then looks a function up
by evaluating a literal, which the kernel does quickly, rather than by running the parser inside the
kernel on two kilobytes of text. The term is the front end's whole output: `ll_def` builds every
field of the module, the side tables included, such as which functions and globals the environment
cannot name, and stops with an error if the structure gains a field it does not build
(`llDefFields`). It is the same module that the interpreter of the next section runs from the same
text, so a proof and a run speak of one program.

`ll_def` reads the text in the front end's mode for proofs, which requires the module to state its
target: a data layout and an x86-64 Linux GNU triple. Without them, LLVM's tools would read the
module with defaults of their own, and a theorem about the front end's defaults would say nothing
about what LLVM compiles ({ref "front-end-modules-in-proofs"}[Modules in proofs]).

The front end also refuses the constructs that the text alone shows the semantics cannot read
exactly, so a module that uses one fails at this line with the front end's message, `ll_def: …`,
rather than giving a theorem about some other program
({ref "front-end-what-the-front-end-refuses"}[What the front end refuses]). The others, such as a
call of a C library function that has no semantics, answer `unsupported` when a run reaches them,
and a contract's exception postcondition excludes that answer
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]). This module is accepted, its intrinsic,
attributes and metadata included.

# Running it
%%%
tag := "how-to-verify-running-it"
%%%

The interpreter runs the `main` of each file it is given and prints one JSON report per file.
Beside `safe_div.O1.ll`, the folder holds `unsafe_div.O1.ll`, compiled with the same command from
`unsafe_div.c`: the same program with the guard removed (`return n / d;`) and the function renamed
`unsafe_div`. In that folder, with the package's `.lake/build/bin/` on the `PATH`:

```
llvm2lean-run safe_div.O1.ll unsafe_div.O1.ll
```

The two reports, wrapped here at commas:

```
{"file": "safe_div.O1.ll", "mode": "det", "verdict": "ret", "value": 10, "stdout": "",
 "ub_message": null, "stderr": "", "outputs": {}, "inputs_used": {}, "signal": null,
 "detail": null, "stage": "run", "internal_choices": 0,
 "alloc_choices": 0, "layout_choices": 4, "alias": {"judged": 0, "verdict": "none",
 "first": null, "ub": null, "pending": [], "pending_count": 0, "violations": 0,
 "complete": true}}
{"file": "unsafe_div.O1.ll", "mode": "det", "verdict": "ub", "value": null, "stdout": "",
 "ub_message": "udiv: divisor may be zero", "stderr": "", "outputs": {}, "inputs_used": {},
 "signal": null, "detail": null, "stage": "run", "internal_choices": 0, "alloc_choices": 0,
 "layout_choices": 4, "alias": {"judged": 0, "verdict": "none", "first": null, "ub": null,
 "pending": [], "pending_count": 0, "violations": 0, "complete": true}}
```

The guarded program returns 10, which is `quot 7 2 + quot 7 0 = 3 + 7`. The unguarded one ends in
undefined behaviour at its second call, and `ub_message` names the rule it broke, `udiv`'s, in the
semantics' fixed words. `stage` says where the run stopped, `run` here, or the front end's stage
that refused the module, and `detail` says why; `alias` reports the judgement of alias metadata,
none here. A `verdict` of `ret` or `ub` is a claim about the program; the other verdicts, such as
`unsupported`, make none ({ref "fidelity-the-interpreter"}[The interpreter]).

The semantics leaves some choices open, and a run reads each answer from an _oracle_
({ref "semantics-oracles"}[Oracles]); the mode `det` answers zero. Where a block of memory is
placed is such a choice, and a function's code is a block, so `layout_choices`, the blocks placed,
is not zero for a program that allocates nothing. `alloc_choices` counts whether the C library's
allocations succeed, and `internal_choices` the semantics' other internal choices, such as a
`freeze`'s; the environment's answers are not counted.

A run answers for one input, with one answer to each choice, yet it is the first check worth
making: a refused construct, or undefined behaviour on a test input, shows in seconds. The
interpreter is also how the semantics is validated, by
comparing its reports with what LLVM's own tools do on a corpus of programs
({ref "fidelity-the-differential-test"}[The differential test]).

The same two claims are proved in Lean by the tactic `llvm_eval`, which runs the semantics in
Lean's kernel, so the manual's build checks them. It proves goals of a few fixed forms, listed in
its documentation, and a return and an undefined behaviour take different ones:

- the first: the semantics' machine at the default configuration, written `{}` and named
  {name LLVM2Lean.IR.SemCfg.exact}`SemCfg.exact` (`sem {} safeDivMod`), run by
  the main thread at the zero oracle, halts with the result 10 after some trace `t`, from the call
  of function 1, `main`, with no arguments, in the state that
  {name LLVMKit.Eval.initState}`initState` builds by initialising the module;
- the second: the whole program's run {name LLVM2Lean.IR.runAt}`runAt` of function 1, at the
  zero oracle from an empty memory, ends, after the events `l`, in `udiv`'s undefined behaviour.

```lean
ll_def_file unsafeDivMod "HowToVerify/unsafe_div.O1.ll"

theorem main_returns_10 :
    ∃ t s', (haveI : Who := Who.main; SemM.machineStep (sem {} safeDivMod) Orc.zero).Halts
      (.call ⟨.fn 1, [], [], {}⟩ [], initState safeDivMod) t
      (.ok (.ret (.int 32 (.val 10))), s') := by
  llvm_eval

theorem unsafe_main_ub :
    ∃ l s, runAt {} unsafeDivMod 1 [] =
      .ret l (.error (.ub "udiv: divisor may be zero"), s) := by
  llvm_eval
```

```lean -show
/--
info: 'SafeDiv.main_returns_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_returns_10

/--
info: 'SafeDiv.unsafe_main_ub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unsafe_main_ub
```

The interpreter is compiled code that runs the same machine through a driver with fuel; a run
that ends within its fuel is, by a theorem of the package (`Exec.runAt_of_done`), the machine's run
at the same oracle, an exception leaving `main` read as a trap
({ref "semantics-the-executable-run"}[The executable run]; FVM's
{ref "effects-layer-the-executable-run" (remote := "fvm")}[The executable run]). The interpreter
starts from a setup and a configuration of its own, and also judges the alias metadata.

# Stating the contract
%%%
tag := "how-to-verify-stating-the-contract"
%%%

A call of a function is a _big step_ of the semantics, FVM's meaning of a call: build the frame of
a new _activation_, one run of the function from call to return
({ref "glossary-a" (remote := "fvm")}[FVM's glossary]), then run it until it returns
({ref "machine-layer-the-big-step-and-the-machine" (remote := "fvm")}[FVM's manual, "The big step
and the machine"]). For LLVM2Lean it is {name LLVM2Lean.IR.Module.call}`Module.call` `cfg mdl c`:
the call `c` in the module `mdl` at the configuration `cfg`, here the default `{}`.

A call names the code it enters, here `.fn g`, the function at index `g`; its arguments; the
argument types the call site states, which only an external function's call reads; and the call
site's function attributes, here the empty set `{}`. For `safe_div`, two `i32` values that are not
poison:

```lean
/-- The arguments of a call of `safe_div`. -/
def args (n d : BitVec 32) : List Val := [.int 32 (.val n), .int 32 (.val d)]
```

The contract is a triple of FVM's program logic over that big step
({ref "background-triples-and-weakest-preconditions" (remote := "fvm")}[FVM's manual, "Triples and
weakest preconditions"]; {ref "program-logic-function-contracts"}[Function contracts]). It has a
precondition on the state before the call, a postcondition on the result and the state after it,
and an exception postcondition on the runs that end otherwise or never end
({ref "background-exception-postconditions" (remote := "fvm")}[FVM's manual, "Exception
postconditions"]). An assertion reads the _oracle_, the state and the history of events so far, in
that order (`fun o s h`), and a postcondition first takes the call's result. FVM's triples hold at
every oracle, so the contract holds whatever the open choices are.

A run that does not return ends in an _outcome_: undefined behaviour, `unsupported`, an ill-formed
state, exhaustion of memory or of the stack, `exit`, a trap, or a cut run, one that breaks the one
named assumption the semantics watches, that callbacks stay within the attributes. The interpreter's
`ub`, `unsupported` and `cut` verdicts are three of them. The exception postcondition
{name LLVM2Lean.IR.ET}`ET` allows no outcome, and no divergence either, so every call ends.

The postcondition says that the call returns `quot n d` and keeps the caller's state,
{name LLVM2Lean.IR.St.Kept}`St.Kept` `s₀ s`: the blocks of memory and their contents, the memory
frames, the active functions, the stack's usage and three more fields of the caller's bookkeeping,
the activations, the root flag and the running thread's `errno` object, are those of `s₀`. It says
nothing of the rest of the state, such as the stack's high-water mark or the number the next
activation takes.

```lean
/-- The result `quot n d`, the caller's state `s₀` kept. -/
abbrev Post (n d : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (quot n d))) ∧ St.Kept s₀ s

/-- `safe_div`'s contract, as the function `g` of a module `mdl`, called from `s₀`. -/
abbrev Contract [Who] (mdl : Module) (g : FnId) (n d : BitVec 32) (tys : List Ty) (s₀ : St) :
    Prop :=
  ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
    Module.call {} mdl ⟨.fn g, args n d, tys, {}⟩
  ⦃Post n d s₀; ET⦄
```

`Contract` takes the running thread as an instance, `[Who]`, which a theorem supplies from its
`{w : Who}`. The precondition has three parts, each for a reason:

- `s = s₀` names the caller's state, which the postcondition compares with the state after the
  call.
- `g ∉ s.active`: `safe_div` is not already running. Clang marked it `norecurse`, which LangRef
  defines as never occurring inside a cycle of the dynamic call graph (LangRef `c46feed`, "Function
  Attributes"), and the semantics makes a call that closes such a cycle undefined behaviour; a
  caller that is not inside `safe_div` closes none.
- `s.mem.Wf`: the memory satisfies the memory model's invariant, which every state that a run
  reaches satisfies.

The contract speaks of any module `mdl` whose function `g` is `safe_div`, the hypothesis
`mdl.funcs[g]? = some safeDivMod.f0` of the theorems that follow: this file's module, or any other
that contains the function. The argument types `tys` are left free, since a call of a defined
function does not read them.

# The proof
%%%
tag := "how-to-verify-the-proof"
%%%

The proof is a lemma on bit vectors and three theorems, from the inside out: the function's body,
the call, and the contract over the whole state. The body and the call are proved as _local
triples_, FVM's triples over the part of the memory that the code owns, which hold beside any other
owned part ({ref "memory-layer-the-local-triple" (remote := "fvm")}[FVM's manual, "The local
triple"]). The semantics' state holds its memory, an FVM memory model, and a local triple reaches
it through a lens, {name LLVM2Lean.IR.MemInst.stL}`stL`
({ref "memory-layer-a-lens-onto-the-memory" (remote := "fvm")}[FVM's manual, "A lens onto the
memory"]).

`safe_div` touches no memory, so it owns nothing: its assertions on the owned part are the empty
one, `MProp.emp r`, and its activation's memory frame holds no block. A local triple's assertions
take the owned part last (`fun v o s h r`, with `v` the result), and its assertion on outcomes and
its divergence postcondition are two separate arguments, which the whole-state triple pairs as
`ET`.

*The walk.* The body is proved in FVM's body view: the owned memory is one hypothesis that the
proof carries along, and each step is a rule applied backward, so the proof of a basic block is a
deterministic walk with no search
({ref "memory-layer-the-body-view" (remote := "fvm")}[FVM's manual, "The body view"]).
`llvm_bwalk` applies to each instruction its specification, from the package's tables or from
the list it is given, and leaves what no rule closes as a verification condition
({ref "ownership-the-body-walk"}[The body walk]). For `safe_div` it evaluates the `umax` and leaves
two goals, shown as Lean prints them, without the hypotheses the proof does not use:

```
case vc1
a✝ : ((if d.ule 1#32 = true then 1#32 else d) == 0#32) = true
⊢ MemModel.Wf (stL.get s✝) ∧ own (R.sep fun x => False) (stL.get s✝)

case vc2
a✝¹ : ¬((if d.ule 1#32 = true then 1#32 else d) == 0#32) = true
a✝ : Body stL R [] s₀.Kept s'✝
⊢ MemModel.Wf (stL.get s'✝) ∧
    own
      (R.sep fun r =>
        Post n d s₀
            (Ret.ret
              (Val.int 32 (IBinOp.udiv.eval { } (PVal.val n)
                (PVal.val (if d.ule 1#32 = true then 1#32 else d)))))
            o✝ s'✝ hi'✝ ∧
          MProp.emp r)
      (stL.get s'✝)
```

`vc1` is the case of a zero divisor: it assumes one and asks for the assertion on undefined
behaviour, `False`, so it is closed by refuting the assumption. `vc2` is the return: the state after
the memory frame's pop (`Body … s₀.Kept s'`) must give the postcondition, with the value of `udiv`
on `n` and the divisor `if d.ule 1#32 then 1#32 else d`.

*The divisor.* The lemma states that value: `udiv` by that divisor, with no flags, not even `exact`
(`({} : IFlags)`), never gives poison and gives `quot n d`. Its proof unfolds the semantics'
definition of `udiv`, `IBinOp.eval` and its parts, and splits on `d` being 0, 1 or larger.

```lean
/-- `udiv` by `umax(d, 1)` computes `quot n d`. -/
theorem udiv_umax (n d : BitVec 32) :
    IBinOp.udiv.eval {} (.val n) (.val (if d.ule 1#32 = true then 1#32 else d)) =
      .val (quot n d) := by
  by_cases h0 : d = 0#32
  · subst h0
    simp [quot, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, BitVec.ule]
  · by_cases h1 : d = 1#32
    · subst h1
      simp [quot, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits]
    · have hu : d.ule 1#32 = false := by
        simp only [BitVec.ule, decide_eq_false_iff_not]; bv_omega
      simp [quot, h0, hu, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits]
```

*The body.* The theorem `body` is the triple of the function's body, run as a control-flow graph
from its entry basic block, label `0`, with the arguments as the entry's values; `call`, how the
body runs its calls, stays free, since its only call, the intrinsic's, pushes no frame. Its
precondition `InK s₀` says that the state is inside a call from `s₀`: one memory frame and one
activation over the caller's, the caller's blocks and contents unchanged, the new memory frame
holding no block. The proof's lines:

- `LTriple.runBM_one_body (As := [])` reads the triple of a function of one basic block in the body
  view, for every assertion `R` on the rest of the memory, with no owned cell (`As := []`);
- `simp only [args]` writes the arguments out, so that the walk meets two values;
- `llvm_bwalk [ … ]` walks the block, given the specification of the memory frame's pop at the
  `ret`,
  {name LLVM2Lean.IR.Own.body_popFrame_keptU}`body_popFrame_keptU`, which turns the facts `InK s₀`
  into `St.Kept s₀`, placed in the body view by `LTriple.bodySpec0` beside `R` with no owned cell;
- the two `case`s close the goals: `vc1` by splitting the `if` of its assumption, `vc2` by the
  body's state (`hb.toPost`) and the lemma.

Everything but the two `case`s stays the same for any function of one basic block that touches no
memory, takes no pointer and calls only intrinsics. A goal left open fails the build with a
message naming its case.

```lean
/-- Inside the call from `s₀`, the innermost memory frame holding no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

theorem body (s₀ : St) (mdl : Module) (g : FnId) (n d : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g safeDivMod.f0) (0, (args n d).toArray))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r)
      (fun v o s h r => Post n d s₀ v o s h ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one_body (As := []) fun R => ?_
  simp only [args]
  llvm_bwalk [LTriple.bodySpec0
    (body_popFrame_keptU s₀ (InK s₀) (fun _ h => h) DivPost.total) R []]
  case vc1 => rename_i hz; exfalso; split at hz <;> simp_all [BitVec.ule]
  case vc2 => rename_i hb; exact hb.toPost (by rw [udiv_umax])
```

*The call.* Entering a defined function pushes the frame of a new activation and binds the
arguments. A pointer argument may then be given a _root_: a tag the pointer carries, naming the
parameter and its activation, by which attributes such as `noalias` tell which pointers are based
on the argument ({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based
on]). An
integer argument needs none, and for a function whose entry roots no argument,
{name LLVM2Lean.IR.Own.ltripleL_call_unrooted}`ltripleL_call_unrooted` gives the call's triple
from the body's ({ref "ownership-calls-in-a-body"}[Calls in a body]). Its arguments, in order:

- `hg`: the function at index `g` is `safe_div`;
- two `rfl`s: the entry's checks on the text (the number of arguments, no variadic function, no
  unchecked function attribute, no call-site `norecurse` on a function without it) and that no
  argument needs a root, both decided by evaluation;
- `A`, the caller's precondition, and the proof that it gives the caller's side of the entry: no
  `norecurse` cycle (`NorecOK.of_not_mem`, from `g ∉ s.active`), each argument's entry check
  (`Or.inl rfl`: the case of an integer, whose check evaluates to `true`), and room on the stack
  (`trivial`: without a stack budget, always);
- the body's triple, from inside the call.

```lean
theorem call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some safeDivMod.f0)
    (n d : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args n d, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v o s h r => Post n d s₀ v o s h ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2,
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact body _ mdl g n d _
```

*The contract.* `call` is `safe_div`'s _native contract_, a local triple; `llvm_from_native` lifts
it to the whole-state statement `Contract`: a state whose memory satisfies the invariant owns, in
particular, the empty part that the local triple asks for
({ref "ownership-from-whole-state-proofs"}[From whole-state proofs]). `unfold Contract` first shows
the tactic the triple behind the name.

```lean
/-- **`safe_div`'s contract, for every `n` and `d`.** -/
theorem safe_div_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some safeDivMod.f0)
    (n d : BitVec 32) (tys : List Ty) (s₀ : St) : Contract mdl g n d tys s₀ := by
  unfold Contract
  llvm_from_native (call mdl g hg n d tys s₀)
```

# What the theorem says and rests on
%%%
tag := "how-to-verify-what-the-theorem-says-and-rests-on"
%%%

The theorem says that every call of `safe_div` with two defined `i32` arguments and no call-site
function attributes, from any caller that is not already inside it, in any module that holds it, at
the default configuration and at every oracle, returns `quot n d`, reaches no undefined behaviour,
ends, and keeps the caller's state in the sense of `St.Kept`: its memory blocks and their contents,
its memory frames and its active functions. The two calls of `main` are two instances. Lean's kernel
has checked it from three axioms, Lean's standard ones, which a guard fixes: a proof that used
`sorry`, or `native_decide`'s trust in compiled code, would add one and fail the build.

```lean
/--
info: 'SafeDiv.safe_div_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms safe_div_spec
```

Five links that no proof covers stand between the theorem and the program a processor runs;
{ref "limits-the-trusted-base"}[The trusted base] gives their reasons:

- Lean's kernel, and Lean's compiler too when the axioms list a `bv_decide` certificate, which
  here they do not;
- the front end reads the text as LLVM's tools do;
- the semantics agrees with LLVM, both LangRef and LLVM's optimiser: validated, not proved
  ({ref "fidelity"}[Fidelity]), and the module meets none of its known gaps
  ({ref "limits-known-gaps-pinned-by-tests"}[Known gaps]) nor a known wrong answer of this release
  ({ref "limits-known-wrong-answers"}[Known wrong answers]);
- the build: the binary is built from the verified text, by `llc` or a `clang` whose second
  optimisation cannot contract, and LLVM's code generation is correct;
- the program's environment meets the semantics' _named assumptions_, the facts it fixes about the
  environment rather than derives from LangRef.

`llvm2lean-run --assumptions safe_div.O1.ll` lists what a proof about a file takes from outside
the module ({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment]).
For this file it reports, in `target`, the triple and data layout as stated, not defaulted, and
the bound that the process's addresses are assumed to stay under; `alias_metadata_dropped`, since
the file's alias metadata is not in the verified text (below); and, under `env_assumptions`, one
named assumption, which the report explains in full:

```
"env_assumptions": {"stack-size": "the stack never runs out: …"}
```

LangRef makes an `alloca` without enough stack space undefined behaviour (LangRef `c46feed`,
"'alloca' Instruction"). The semantics' default configuration, which the contract uses, sets no
stack budget, so the theorem holds of a machine whose stack never runs out.

The binary should be built from the verified text, not from the committed file. The command

```
llvm2lean-run --emit-verified safe_div.verified.ll safe_div.O1.ll
```

writes the _verified text_ of the module, `safe_div.verified.ll`: the module printed again without
its alias metadata, here the line `!llvm.errno.tbaa` that names `errno`'s type tag (the tag's nodes
stay, unreferenced). It reports the text's SHA-256 and two commands that build it, `llc`'s and a
`clang -O2` one; the second optimises the text again, which the build link above rules out for
floating-point code that may contract ({ref "front-end-the-verified-text"}[The verified text]).

The reason: alias metadata is a promise about which accesses do not alias, which only adds
undefined behaviour (or, for `!tbaa.struct`, nondeterminism). The meaning that `Module.call` gives
a module, the one the contract is about, is that of the module without it, so the proof does not
show the promise, on which LLVM's code generation still relies.

{name LLVM2Lean.Frontend.verifiedDigest}`verifiedDigest` computes the same digest in Lean, and the
`(digest := "…")` of `ll_def_file` pins it on this page
({ref "how-to-verify-reading-the-module-into-lean"}[Reading the module into Lean]): if the verified
text of the committed file changes, the page fails the next time it is elaborated. Lake does not
re-elaborate the page for a change to the `.ll` file alone. Comparing the digest with that of the
text a build compiled is the build's step; nothing checks it automatically.

# Proving another function
%%%
tag := "how-to-verify-proving-another-function"
%%%

`safe_div` has one basic block, no memory and no call but the intrinsic's, so its proof is a single
walk. Each of those adds one thing. A loop needs a cut map, which names the basic blocks where the
proof states an invariant, and a measure that decreases on each round, for termination
({ref "examples-a-loop"}[A loop]). Memory needs the cells the function reads or writes, owned in the
precondition with the right to read or write them
({ref "memory-layer-permissions-and-resources" (remote := "fvm")}[FVM's manual, "Permissions and
resources"]), and the entry rule for pointer arguments, which roots them
({ref "examples-an-array-in-memory"}[An array in memory]). A call inside a body uses the callee's
contract at its call site, as `main` would use `safe_div_spec` ({ref "examples-a-call"}[A call]).
Floating point needs specifications that say which results a NaN or a rounding allows
({ref "program-logic-floating-point-specifications"}[Floating-point specifications]).

```lean -show
end SafeDiv
```
