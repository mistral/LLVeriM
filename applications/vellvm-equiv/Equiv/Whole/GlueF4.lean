import Equiv.Whole.GlueF3
import Equiv.Whole.GlueF6ArgsW
import Equiv.Corr.FragmentF4
import Equiv.Sim.OutDiv
import Equiv.Sim.DivOut
import Equiv.Sim.VLibCall
import Equiv.Sim.LocalsLive4
import Equiv.Ops.MemInvInitF4Defs
import Equiv.Ops.MemInvInitF4Align
import Equiv.Ops.MemInvInitF4Pin
import Equiv.Ops.MemInvInitF4Mod
import Equiv.Ops.MemF3InitF4LiveLow
import Equiv.Ops.MemInvInitF4Quiet
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Ops.NoPadOfInF4
import Equiv.Ops.EntryFragHeapF4
import Equiv.Sim.BlockSane4

/-!
# Cross-side lockstep with globals, the heap and output

Definitions are complete except the
run-level placeholders (`opaque`, as F3's run hypotheses); the glue theorems are `sorry`. F4 is F3
with global variables, `malloc`/`free`, `llvm.memcpy`/`memmove`/`memset` and `puts`/`putchar`
(`Corr.FragmentF4`). F4's step `StepF4` is `GlueF3.StepF3`'s, over F4's run machine (`VStep4`:
F3's `VStep` or a step over a library call, `LibCallStep`; `Reach4` its positions of `p`'s run),
with these additions:

1. **Library calls with output** (alternative 6, `LibStep`). On Vellvm's side `puts`/`putchar` are
   *library functions* (`Libraries.puts_denotation`), bound in the global environment and called
   through `CallE` (`lookup_defn fv F = some puts_denotation`); the call's tree emits one
   `IO_stdout bs` and returns `i8`. On LLVM2Lean's side the call is to `Code.decl d` with
   `Decl.builtin? = some .puts/.putchar`, and the built-in emits `Event.out 1 bytes`. The step
   relates one call on each side with the **same bytes** (`Equiv.V.bytes bs`) and resumes related.
   The results are not related: `puts` returns `i8 0` in Vellvm and a non-negative `i32` in
   LLVM2Lean, so `InF4D` requires the results unused.
2. **The heap and the memory intrinsics are code steps**, not glue alternatives: Vellvm handles
   `malloc`/`free`/`llvm.mem*` as `IntrinsicE` inside `interp_intrinsics` (memory handler,
   `handle_malloc`), with no call event, so they are part of the in-block steps of `RelF4`
   under `MemInv`'s heap part (`Ops.MemInv.malloc`, `free`, `memcpy`, `memset`). On F4's run
   machine they are `LibCallStep.intr`, which logs a `malloc` block at Vellvm's alignment `8`
   (`Memory.lean:365`), so F3's run hypotheses read heap pointers. F3 itself never reaches a
   library call (no declarations, `InF3D`; calls of defined functions only, `callOkD3`) and has no
   globals. (The bridge `RunHypF4 → RunHypF3`, `runHypF4_runHypF3`, has premises
   `GenvKeep3`/`F3Pin` that are not satisfiable on every F3 program, and it has no consumer.)
3. **LLVM2Lean's library failures at the oracle's choice** (alternative 7, `ExcusedL4`). LLVM2Lean
   lets the environment decide failures that Vellvm does not have: `malloc` returns null when the
   internal choice `allocSucceeds` answers `1`; an output built-in may trap or hang (`Libc.outEnd?`,
   an environment answer) and may write a strict prefix (`Libc.writeOrFail`, an odd environment
   answer). Vellvm's `malloc` never fails and its output always succeeds. So **E1 (every oracle) is
   false for an F4 program that calls `malloc`, `puts` or `putchar`** (D-0047). `equiv_F4` is
   stated as `E1ok`: E1 at the oracles `LibOk` where these choices succeed, which include `Orc.zero`
   (`libOk_zero`), so `E1ok` implies E2 and E3 (`E1ok.E2`, `E1ok.E3`).
   `equiv_F4` concludes `E1ok`, and the excluded oracles are the both-allowed D-0047, with its
   witness at a non-`LibOk` oracle (`Equiv.Differences.D0047.not_E1_D0047`). `LibOk` is a condition
   on LLVM2Lean's oracle only (`Whole/Defs.lean`); it excludes these failures by itself
   (`libOk_not_excusedL4`, no run hypothesis: `ExcusedL4` is oracle-only); failures that no oracle
   answer decides are item 5's.
4. **Stores to constants (D-0008).** Vellvm has no read-only memory: a store to a `constant`
   global succeeds, LLVM2Lean's is UB. `RunHypF4` adds `NoConstWrite` (defined over `Reach4`,
   `BadConstWrite`), and the step excuses a Vellvm store to a constant global (alternative 5,
   `ExcusedV4`, which also holds F3's `Bad`, `BadBoundMalloc` and `BadPutsByte`: a `puts` reading a
   non-`i8` byte, a Vellvm failure that `PutsDefined` excludes; D-0049).

5. **Memory exhaustion (H2, D-0036).** Some of LLVM2Lean's allocation failures read no oracle
   answer, so `LibOk` cannot exclude them: `malloc` of `Mem.maxAlloc = 2^63` bytes or more returns
   null whatever `allocSucceeds` answers (`Mem.malloc`, IR/Memory/Mem.lean:1287-1290), an `alloca`
   that large is UB (`allocaStep`, `Mem.alloca` :1158, D-0036), and an allocation for which no
   admissible address is left below the layout top `2^47` (`Target.layout`, :302) is `.error .oom`
   (`Mem.alloc`, :558-566). Vellvm's memory is unbounded (`handle_malloc` checks no size): it does
   not fail for size. No decider clause can exclude this (a loop of `malloc`s, deep recursion with
   `alloca`s), so run hypotheses are on Vellvm's run for all of F3..F6 and fr. For `alloca`,
   `RunHypF3.MemBound` (each request `< 2^63`, and Vellvm's live bytes plus the request
   `≤ RunHypF3.BV = PlaceOk.B / 2`), which F4 inherits; for `malloc`, F4's `MallocBound`, the same
   clause with the same bounds at each `malloc`. `place_ok`/`alloc_ne_oom_of_V` show that under
   them LLVM2Lean's `place`/`Mem.malloc` never fails for size reasons. The step has **no exhaustion
   alternative**: a Vellvm allocation that breaks them is an excused Vellvm segment, `BadBound`
   (F3's `MemBound`) or `BadBoundMalloc` (`MallocBoundFails`), both in `ExcusedV4` and stated on
   Vellvm's state and the requested size; `runHypF4_not_excused` rules them out along the run.
   Instance and mutation: `Equiv.Whole.AllocF4Examples` (`mallocbig.ll`, `malloc(2^63)` and a store,
   is in F4 and F4fr and is UB in LLVM2Lean at `Orc.zero` and breaks `MallocBound`; `mallocsmall.ll`,
   `malloc(4)`, returns `7` on both sides and meets it).
6. **Accesses to globals (D-0009's global variant).** Vellvm allocates a global like any block and
   checks no alignment; LLVM2Lean's access is UB when the address is misaligned for the access,
   which for a global follows its declared alignment (`@g = global [4 x i8]`, alignment 1, read by
   `load i32, align 4`: `global_i8arr_i32.ll`, Vellvm returns a value, LLVM2Lean is UB). F3's `Bad`
   reads only the alloca/malloc log, where a global never is, so the F4 run hypotheses read it over
   `logG` (`withLogG`): the log overlaid with each global's
   `⟨addr, Store_size g_typ, declAlign g_typ []⟩`. `RunF3On4` and `Bad4`'s first disjunct use it;
   `bad_withLogG` lifts F3's `Bad` to it. `Equiv.Whole.BadLogGlobalsExamples`
   (`global_i8arr_i32.ll` is `Bad` over `logG` and not over the plain log; `global_rw.ll`, an
   aligned `i32` global, is not `Bad` over `logG`). `RelF4.HeapAid` requires its aid logged, so a
   heap pointer is always read through the log's own entry, never the overlay's.

**The entry.** F4 modules have globals and declarations, so the glue loses `GlueF3`'s
`q.m_globals = []`, `q.m_declarations = []` and `m.globals = #[]`. Vellvm's entry is
`interpreter_main_entry_F4`: the library functions bound in `F`, the intrinsics unbound, an empty
heap, and each global's bytes. The glue takes `InF4D q` to discharge its premises (globals with atom
initialisers, no alias, names distinct). The lock receives the invariant as F3's does
(`GlueF3.e1_main0_F3`): for `i32 main()` after Vellvm's push of `@main`'s frame and LLVM2Lean's
(`MemF3 μ0 σ2 s1.mem.pushFrame`, from `MemInvInitMain.memF3_init_main0_pushed`), for
`i32 main(i32, ptr)` at the pre-call pair (`MemF3 μ0 s0.1 s1.mem`, with `file = "todo"`, H13),
each with `NoStack` and `PadG`; and `GlobalsInv`: each global's Vellvm pointer, read from the global
environment, is related at `μ0.ι` to LLVM2Lean's `s1.addrs.globals[i]`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL FunTable entryMainV)
open Equiv.Whole.GlueF3 (RunHypF3 memAfter mainPos0 mainPosArgc ArgcFileOk StepF3G PadG)

namespace Equiv.Whole.GlueF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.RunHypF3 (FTab VInstrT VFrm VCaller LogE VPos VStep VSteps RunsTo EvalTo SegAt
  VMainEntry ptrOf)

/-! ## F4's run machine: F3's, stepping over library calls

`RunHypF3`'s run machine (`VStep`) steps over a `call` only when the callee is a *defined* function
(`VStep.call`: `lookup_defn fv F = some (denote_function dfg)`), and `VStep.instr` admits no
`call` (`isCall i = false`). That is all F3 needs: F3 has no declarations (`InF3D`:
`q.m_declarations.isEmpty` in `f3frD?`, `Corr/FragmentF3.lean:311`) and its calls name defined
functions only (`callOkD3`: `defs.contains f`, `FragmentF3.lean:119-121`), so an F3 run never
reaches a library call: `puts`/`putchar` would need a declaration, and `malloc`/`free`/`llvm.mem*`
are not definitions of the module. RunHypF3 has no gap for them. F4's calls of `malloc`, `free`,
`llvm.memcpy`/`memmove`/`memset`, `puts` and `putchar` have no `VStep`, so `RunHypF3.Reach` stops
at the first of them. `LibCallStep` adds them, following Vellvm's own semantics:

* **`malloc`, `free`, `llvm.mem*`** (`LibCallStep.intr`): `denote_instr`'s call case takes the
  `intrinsic_exp f = some s` branch (`Denotation.lean:635-637`) and raises an `IntrinsicE`, which
  `interp_intrinsics` passes to the memory handler `handle_intrinsicM` (`Memory.lean:354-367`);
  there is no call event, so the instruction runs like any other (`RunsTo`; `VRun_intr` is the
  runner law). `malloc` logs its block, of the size `handle_malloc` allocates
  (`Memory.lean:329-335`, the `unsigned` value of the argument) and alignment **`8`**, the constant
  `handle_intrinsicM` passes (`Memory.lean:365`, `handle_malloc args' 8`), so `RunHypF3.BadAlign`
  and `BadInbounds` read heap pointers (D-0009, D-0007).
* **`puts`, `putchar`** (`LibCallStep.io`): library functions, bound in `F`
  (`Libraries.puts_denotation`/`putchar_denotation`) and called through `CallE`
  (`Denotation.lean:1004-1008`); the call emits one `IO_stdout bs`, then the rest of the
  instruction runs.

`Reach4` is `RunHypF3.Reach` over `VStep4 = (VStep from a non-library head) ∨ LibCallStep`,
from the same entry, pinned by `EntryPinF4` (F3's `EntryPin` without globals, or F4's `EntryPin4`
with `VPre`: every F4 entry state, `entryPin4_F4`), and by `GenvPin`. -/

/-- The callee of a `call` instruction, if it is one of Vellvm's intrinsics (`intrinsic_exp`). -/
def libIntr? (i : VInstrT) : Option string :=
  match i.1.2 with
  | INSTR_Call (_, f) _ _ _ => Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f
  | _ => none

/-- `f` names Vellvm's `malloc` intrinsic (`lookup_intrinsic`, `IntrinsicsDefinitions.lean:368`). -/
def isMallocExp (f : exp dtyp) : Bool :=
  match Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f with
  | some n => string.eqb n (string.ofString "malloc")
  | none => false

/-- The alignment of Vellvm's `malloc` blocks: `handle_intrinsicM` calls `handle_malloc args' 8`
(`Vellvm/Semantics/Implementations/Memory.lean:365`). The log records heap blocks at this
alignment, so `RunF3On4`'s `BadAlign` counts an `align 16` access into a `malloc` block as bad,
although LLVM2Lean's `Mem.malloc` block is 16-aligned. That is conservative (it only excludes
programs). -/
def mallocAlign : N := 8

/-- The log after the library intrinsic call `i` ran from `s` to `s'`: a `malloc` with result `x`
records its block, of `handle_malloc`'s size (`Memory.lean:329-335`) and alignment `mallocAlign`;
`free` and `llvm.mem*` leave the log as it is (as F3's log keeps popped `alloca`s). -/
def logAfterLib (F : FTab) (i : VInstrT) (s s' : FusedS) (log log' : N → Option LogE) : Prop :=
  match i.1 with
  | (IId x, INSTR_Call (_, f) [((t, e), _)] _ _) =>
      if isMallocExp f then
        ∃ v vb w base aid, EvalTo F (some t) e s v ∧
          dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb ∧
          Maps.lookup x (locals s') = some w ∧ ptrOf w = some (base, aid) ∧
          log' = fun a => if a = aid then some ⟨base, Z.to_N (dvalue_base_int_unsigned vb), mallocAlign⟩
            else log a
      else log' = log
  | _ => log' = log

/-- **A step over a library call** (module section above). -/
inductive LibCallStep (F : FTab) : VPos → VPos → Prop where
  /-- `malloc`, `free`, `llvm.mem*`: Vellvm's intrinsic, run by its memory handler. -/
  | intr (fr : VFrm) (i : VInstrT) (c : code dtyp) (cs : List VCaller) (s s' : FusedS)
      (log log' : N → Option LogE) (n : string) :
      fr.code = i :: c → libIntr? i = some n → RunsTo F (denote_instr i fr.va) s () s' →
      logAfterLib F i s s' log log' →
      LibCallStep F ⟨fr, cs, s, log⟩ ⟨{ fr with code := c }, cs, s', log'⟩
  /-- `puts`, `putchar`: the library function bound at `fv` emits `IO_stdout bs`, then the rest of
  the `call` instruction runs to `s'`. -/
  | io (fr : VFrm) (i : VInstrT) (c : code dtyp) (cs : List VCaller) (s s1 s' : FusedS)
      (log : N → Option LogE) (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop Unit) (ld : function_denotation)
      (bs : List Vellvm.Semantics.VellvmIntegers.int8) :
      fr.code = i :: c →
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
        ∀ k : Unit → CFGtop T,
        TauTo (r.run (ITree.bind (denote_instr i fr.va) k) s)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1) ∧
        ∃ k' : Unit → MCFGbot O,
          TauTo (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)
            (Vis (.inl1 (IO_stdout bs)) k') ∧
          TauTo (k' ()) (r.run (k ()) s')) →
      libIntr? i = none →
      lookup_defn fv F = some ld →
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
        ld = Vellvm.Semantics.Libraries.putchar_denotation) →
      LibCallStep F ⟨fr, cs, s, log⟩ ⟨{ fr with code := c }, cs, s', log⟩

/-- No intrinsic call at the head of `x`'s code (`libIntr?`). -/
def NoIntrHead (x : VPos) : Prop := ∀ i c, x.top.code = i :: c → libIntr? i = none

/-- The instruction `i` is a direct call of `@puts` or `@putchar` **that the module `q` declares**:
the library output functions that Vellvm binds in `F` (`Libraries.puts_denotation`/
`putchar_denotation`) and LLVM2Lean runs as built-ins. Vellvm does not treat them as intrinsics
(`libIntr? i = none`), so `NoIntrHead` does not see them.

**Relative to the module**: Vellvm binds a library function only when its name is among
`q.m_declarations`' `dc_name`s (`Libraries.library_functions`, `Libraries.lean:152`, called by
`TopLevel.lean:316` on `m_declarations`). A module that *defines* its own `@puts` and declares none
(`puts_defined.ll`, `pd.ll`: both sides run the body) binds nothing at that name, and its call is an
ordinary `VStep.call` into the definition, so `libIO?` is `false` there (`PutsDefF4.reach4_pd`).
On F3 programs (no declarations, `InF3D`) `libIO?` is always `false` (`libIO?_nil`). -/
def libIO? (q : mcfg dtyp) (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Call (_, EXP_Ident (ID_Global (Name n))) _ _ _ =>
      (string.eqb n (string.ofString "puts") || string.eqb n (string.ofString "putchar")) &&
        q.m_declarations.any (fun d => decide (dc_name d = Name n))
  | _ => false

/-- A module without declarations (every F3 program) has no `libIO?` call. -/
theorem libIO?_nil {q : mcfg dtyp} (h : q.m_declarations = []) (i : VInstrT) : libIO? q i = false := by
  unfold libIO?; split <;> simp [h]

/-- **No library call at the head of `x`'s code**:
neither one of Vellvm's intrinsics (`malloc`, `free`, `llvm.mem*`; `libIntr?`) nor a call of a
`@puts`/`@putchar` that `q` declares (`libIO? q`). `VStep4`'s guard on its `VStep` alternative. -/
def NoLibHead (q : mcfg dtyp) (x : VPos) : Prop :=
  ∀ i c, x.top.code = i :: c → libIntr? i = none ∧ libIO? q i = false

/-- **A library step's head is a library call of `q`** (`ioHeadDecl_stmt`): a head not one of
Vellvm's intrinsics is a call of a `@puts`/`@putchar` that `q` declares (`libIO? q`). `VStep4`'s
guard on its `LibCallStep` alternative. `LibCallStep.io` does not look at the instruction's callee
(its `fv` is constrained only by a `TauTo` premise over every runner with `LibCallLaw`), so without
the guard it would admit a ghost output step at a call of a *defined* `@g` whose body emits exactly
one output, or at a non-call head. Vellvm binds a declared `@puts`/`@putchar` to the library
denotation, and those are the only heads where it takes that step, so no real step is dropped; the
guard only shrinks `Reach4` (and the meaning of `Kept`), in the faithful direction, as `NoLibHead`
did. `LibCallStep.intr` heads (`libIntr? i = some _`) satisfy it outright (`LibHeadOK.of_intr`). -/
def LibHeadOK (q : mcfg dtyp) (x : VPos) : Prop :=
  ∀ i c, x.top.code = i :: c → libIntr? i = none → libIO? q i = true

theorem LibHeadOK.of_intr {q : mcfg dtyp} {x : VPos} {i : VInstrT} {c : code dtyp} {n : string}
    (hc : x.top.code = i :: c) (hn : libIntr? i = some n) : LibHeadOK q x :=
  fun i' c' hc' hn' => by rw [hc] at hc'; cases hc'; rw [hn] at hn'; cases hn'

theorem LibHeadOK.of_io {q : mcfg dtyp} {x : VPos} {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) (hio : libIO? q i = true) : LibHeadOK q x :=
  fun i' c' hc' _ => by rw [hc] at hc'; cases hc'; exact hio

/-- A call of a `@putchar` that `q` declares is a `libIO?` head. -/
theorem libIO?_putchar {q : mcfg dtyp} {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q) :
    libIO? q ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md)
      = true := by
  obtain ⟨d, hd, hn⟩ := List.mem_map.1 hf
  simp only [libIO?, Equiv.FragX.nm, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  exact ⟨.inr (by decide +kernel), d, hd, hn⟩

/-- A call of a `@puts` that `q` declares is a `libIO?` head. -/
theorem libIO?_puts {q : mcfg dtyp} {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    (hf : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD q) :
    libIO? q ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md)
      = true := by
  obtain ⟨d, hd, hn⟩ := List.mem_map.1 hf
  simp only [libIO?, Equiv.FragX.nm, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  exact ⟨.inl (by decide +kernel), d, hd, hn⟩

/-- On a module without declarations, `NoLibHead` is `NoIntrHead`. -/
theorem NoLibHead.of_noIntr {q : mcfg dtyp} {x : VPos} (h : q.m_declarations = [])
    (hI : NoIntrHead x) : NoLibHead q x :=
  fun i c hc => ⟨hI i c hc, libIO?_nil h i⟩

theorem NoLibHead.noIntr {q : mcfg dtyp} {x : VPos} (h : NoLibHead q x) : NoIntrHead x :=
  fun i c hc => (h i c hc).1

/-- One step of F4's run machine: a `VStep` from a position whose head is not a library call
(`NoLibHead q`: no intrinsic, no call of a `puts`/`putchar` that `q` declares), or a `LibCallStep`.

**`puts`/`putchar` heads** (`hghost`): the same ghost `VStep.call` exists at a `puts`/`putchar`
head, into a defined function that
`F` binds at the library function's address, and `VStep.call`'s `TauTo` premise does not pin the
callee (the target is a `Tau` tree, so `TauTo_det` does not apply). A real `VStep.call` at a call of
`@f` needs `fv = lookup (dc_name dfg) genv` for a definition `dfg`; `libIO? q` fires only when
`f` is a declaration of `q`, and in an `InF4D` program declaration and definition names are distinct
(`ModF4.nodup`), so Vellvm binds `f` to the library denotation and no real step is dropped: such a
head steps by `LibCallStep.io`. A call of a `@puts` that `q` defines and does not declare is not a
`libIO?` head and keeps its `VStep.call` (`PutsDefF4.reach4_pd`). Cost:
`lib_head_def` (a library declaration whose name the program also defines), 0 over the corpus and
the generated F4–F6 programs.

The restriction (`GlueF4`):
`VStep.call` does not look at the callee's name, so at an `llvm.memset`/`malloc`/`free` head it
would admit a "ghost" call into any defined function `dfg` satisfying the lookup premises (e.g.
`@main` itself, from `memsetvar.ll`'s entry), constrained only by an unrefutable `TauTo` premise.
Vellvm never issues a `Call` event for an `intrinsic_exp` callee (`denote_instr`'s call case,
`Denotation.lean:635-637`, dispatches it to `Intrinsic`), so no real step is dropped; an intrinsic
call head steps only by `LibCallStep.intr`.

**The global environment is kept**: every
`VStep4` keeps `y.st.2.2 = x.st.2.2`, on both alternatives. `VStep.call` constrains the state `s1`
at the call event only through a `TauTo` premise over every runner, which a silently diverging
callee does not refute for `VRunner` (both sides are `spin`), so the next position's environment
would otherwise be unconstrained and a library-call head inside such a callee could take a ghost
`VStep.call` (the `hghost` premise). Soundness:
the conjunct only shrinks `Reach4`, so the run hypotheses `∀ x, Reach4 p F x → ¬ Bad …` get
weaker; Vellvm's instructions, terminators, `φ`s, calls (`callSt`) and returns (`retSt` takes the
callee's environment, itself kept) never write the global environment after
`build_global_environment` (it is read by `GlobalRead` only), so no real step is dropped.
`VSteps4.genv_eq`/`Reach4.genv_eq` give fact (iii).

**The library alternative is guarded by `LibHeadOK`**: a non-intrinsic library step happens only at
a call of a
declared `@puts`/`@putchar` (`libIO? q`). This only shrinks `Reach4` (and the meaning of `Kept`),
in the faithful direction, as `NoLibHead` did: it drops the ghost `LibCallStep.io` steps at other
heads, which Vellvm never takes (`VStep4.not_lib_of_noIO`); declared `puts`/`putchar` calls still
step (`RelF4.call_step4_putchar`/`_puts`, `CallStep4LibX`). -/
def VStep4 (q : mcfg dtyp) (F : FTab) (x y : VPos) : Prop :=
  ((VStep q F x y ∧ NoLibHead q x) ∨ (LibCallStep F x y ∧ LibHeadOK q x)) ∧ y.st.2.2 = x.st.2.2

/-- **The ghost call is excluded** (rule 6 for `VStep4`'s restriction): at an intrinsic call head,
the `VStep` alternative of `VStep4` is empty, whatever `VStep.call`'s premises admit. -/
theorem VStep4.not_vstep_intr {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : VInstrT}
    {c : code dtyp} {n : string} (hc : x.top.code = i :: c) (hn : libIntr? i = some n) :
    ¬ (VStep q F x y ∧ NoLibHead q x) :=
  fun ⟨_, hI⟩ => by rw [(hI i c hc).1] at hn; cases hn

/-- **The ghost call at a `puts`/`putchar` head is excluded** (rule 6, mutation side, for
`NoLibHead`; `hghost`): at a `libIO?` head, the `VStep` alternative of `VStep4`
is empty, whatever `VStep.call`'s premises admit (a call into a defined function bound at the
library function's address by a reached `F`). -/
theorem VStep4.not_vstep_io {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : VInstrT}
    {c : code dtyp} (hc : x.top.code = i :: c) (hn : libIO? q i = true) :
    ¬ (VStep q F x y ∧ NoLibHead q x) :=
  fun ⟨_, hI⟩ => by rw [(hI i c hc).2] at hn; cases hn

/-- At a `puts`/`putchar` head, a `VStep4` is a `LibCallStep`. -/
theorem VStep4.lib_of_io {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : VInstrT}
    {c : code dtyp} (hc : x.top.code = i :: c) (hn : libIO? q i = true)
    (h : VStep4 q F x y) : LibCallStep F x y :=
  h.1.elim (fun h' => absurd h' (VStep4.not_vstep_io hc hn)) And.left

/-- **A library step's head is a library call** (the inversion behind `ioHeadDecl_stmt`):
a `VStep4` by its `LibCallStep` alternative at a non-intrinsic head is at a call of a `@puts` or
`@putchar` that `q` declares. -/
theorem VStep4.libIO_of_lib {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4 q F x y)
    (hnv : ¬ (VStep q F x y ∧ NoLibHead q x)) (hI : NoIntrHead x) :
    ∃ i c, x.top.code = i :: c ∧ libIO? q i = true := by
  rcases h.1 with h' | ⟨hl, hok⟩
  · exact absurd h' hnv
  · cases hl with
    | intr fr i c cs s s' log log' n hc hi => exact absurd (hI i c hc) (by rw [hi]; nofun)
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hn => exact ⟨i, c, hc, hok i c hc hn⟩

/-- **The ghost output step is excluded** (rule 6, mutation side, for `LibHeadOK`): at a head that
is neither an intrinsic nor a `libIO?` call (e.g. a call of a *defined* `@g`, or a non-call
instruction), `VStep4` has no `LibCallStep` alternative, whatever `LibCallStep.io`'s premises
admit. -/
theorem VStep4.not_lib_of_noIO {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : VInstrT}
    {c : code dtyp} (hc : x.top.code = i :: c) (hn : libIntr? i = none) (hio : libIO? q i = false) :
    ¬ (LibCallStep F x y ∧ LibHeadOK q x) :=
  fun ⟨_, hok⟩ => by rw [hok i c hc hn] at hio; cases hio

/-- At an intrinsic call head, a `VStep4` is a `LibCallStep`. -/
theorem VStep4.lib_of_intr {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : VInstrT}
    {c : code dtyp} {n : string} (hc : x.top.code = i :: c) (hn : libIntr? i = some n)
    (h : VStep4 q F x y) : LibCallStep F x y :=
  h.1.elim (fun h' => absurd h' (VStep4.not_vstep_intr hc hn)) And.left

/-- A `VStep4` keeps the global environment. -/
theorem VStep4.genv_eq {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4 q F x y) :
    y.st.2.2 = x.st.2.2 := h.2

/-- **A step that changes the global environment is not a `VStep4`** (rule 6 for the
environment conjunct): whatever `VStep`'s or `LibCallStep`'s premises admit, in particular the
ghost `VStep.call` whose call-time state `s1` a diverging callee leaves unconstrained. -/
theorem VStep4.not_genv_change {q : mcfg dtyp} {F : FTab} {x y : VPos}
    (h : y.st.2.2 ≠ x.st.2.2) : ¬ VStep4 q F x y := fun h' => h h'.2

/-- The reflexive-transitive closure of `VStep4`. -/
inductive VSteps4 (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : VSteps4 q F x x
  | step {x y z : VPos} : VStep4 q F x y → VSteps4 q F y z → VSteps4 q F x z

/-- **`@main`'s entry state pinned, F4**:
`RunHypF3.EntryPin` with `VEntryF3` replaced by `MemInvInitF4.VEntryF4`, whose keys and live bytes
are bounded by the module-size bound `MemInvInitF4.lowBound q` (globals have sizes that the
provenance counter does not bound). Every F4 entry state satisfies it (`entryPin4_F4`). -/
def EntryPin4 (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  (∃ μ, Equiv.Ops.MemInvInitF4.VEntryF4 q μ s0.1) ∧
    s0.1.state_provenance.toNat ≤ 2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length

/-- **Every F4 entry state is pinned**: on an F4 module, the state after `build_main_args` and
`build_global_environment` (`MemInvInitF4.VPre`) satisfies `EntryPin4`. -/
theorem entryPin4_F4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0) :
    EntryPin4 q s0 :=
  Equiv.Ops.MemInvInitF4.entryF4_of_vpre hM hba hV

/-- **`EntryPin4`'s bounds**: every key is in
`(0, lowBound q)` and there are fewer than `lowBound q` live bytes. -/
theorem EntryPin4.bounds {q : mcfg dtyp} {s0 : FusedS} (h : EntryPin4 q s0) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s0.1) (Equiv.Ops.MemInvInitF4.lowBound q) ∧
      Equiv.Ops.LiveBound.VLive s0.1 < Equiv.Ops.MemInvInitF4.lowBound q :=
  let ⟨⟨_, hE⟩, _⟩ := h; ⟨hE.keys, hE.live⟩

/-- **The headroom corollary**: under the module-size premise `globalsSmall q` (`lowBound q < 2^62`;
`InF4D`'s `globalsSmallD`, which has `lowBound`'s body), keys and live bytes are below `2^62`
(`Reach4.entryBound`'s bound). -/
theorem EntryPin4.small {q : mcfg dtyp} {s0 : FusedS} (h : EntryPin4 q s0)
    (hs : Equiv.Ops.MemInvInitF4.globalsSmall q = true) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s0.1) (2 ^ 62) ∧
      Equiv.Ops.LiveBound.VLive s0.1 < 2 ^ 62 := by
  have hlt : Equiv.Ops.MemInvInitF4.lowBound q < 2 ^ 62 := of_decide_eq_true hs
  have e : (2 : Nat) ^ 62 = 4611686018427387904 := rfl
  rw [e] at hlt ⊢
  obtain ⟨hk, hl⟩ := h.bounds
  refine ⟨fun z b hz => ?_, by omega⟩
  have := hk z b hz
  omega

/-- **Mutation (far key)**: an entry state with a Vellvm byte at an address `z ≥ lowBound q`
(or `z ≤ 0`) is not pinned by `EntryPin4`. -/
theorem not_entryPin4_of_far_key {q : mcfg dtyp} {s0 : FusedS} (z : Z) {b}
    (hz : read_byte_raw_mem (Equiv.Ops.memV s0.1) z = some b)
    (hfar : (Equiv.Ops.MemInvInitF4.lowBound q : Int) ≤ z.toInt ∨ z.toInt ≤ 0) :
    ¬ EntryPin4 q s0 := fun h => by
  have := h.bounds.1 z b hz
  omega

/-- **F3's real entries are `EntryPin4` entries**:
on a module without globals (F3's), whose declaration and definition names are distinct, every
state after `build_main_args` and `build_global_environment` satisfies `EntryPin4`. So the F3
glue's entry positions are pinned by `EntryPin4` as well as by `EntryPin`; no implication between
the two pins themselves is claimed (`EntryPin`'s key bound `16·(2+|defs|)` is weaker than
`lowBound = 21 + 16·|defs|`). -/
theorem entryPin4_F3 {q : mcfg dtyp} (hg : q.m_globals = [])
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name).Nodup)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0) :
    EntryPin4 q s0 :=
  entryPin4_F4 (m := {})
    { globals := by rw [hg]; exact .nil
      ok := by intro g hgm; rw [hg] at hgm; cases hgm
      nodup := by rw [hg]; simpa using hnd
      noKernel := rfl } hba hV

/-- **`@main`'s global environment pinned, F4**: each global
of `q` is bound by the entry's environment (`Tab`'s binding) to a
pointer `vptr (a, some [aid])` with one provenance, placed at an address `a` with `0 < a` and
`a + store size ≤ lowBound q`, i.e. inside the region whose keys `EntryPin4` bounds. A separate
conjunct of `Reach4`, not part of `EntryPin4`: F3's `EntryPin` can also hold
on F4 modules with small globals (`memsetvar.ll`: `VLive` 25 ≤ 32), and says nothing about the
environment. Vacuous on F3 modules (`(lower p).m_globals = []`, `Equiv.Corr.Lower.lower_globals`);
every F4 entry meets it (`genvPin_F4`). -/
def GenvPin (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  ∀ g ∈ q.m_globals, ∃ (a : Z) (aid : N),
    Maps.lookup g.g_ident s0.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
    0 < a.toInt ∧ a.toInt + Equiv.Ops.MainEntryF4.SS g.g_typ ≤ Equiv.Ops.MemInvInitF4.lowBound q

/-- **Every F4 entry environment is pinned**: on an F4 module, the global environment after
`build_main_args` and `build_global_environment` (`MemInvInitF4.VPre`) satisfies `GenvPin`
(`globals_low`'s lookup bound, kept by the initialiser stores). -/
theorem genvPin_F4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0) :
    GenvPin q s0 :=
  Equiv.Ops.MemInvInitF4.genv_of_vpre hM hba hV

/-- `GenvPin` holds vacuously on a module without globals (F3's). -/
theorem genvPin_nil {q : mcfg dtyp} (h : q.m_globals = []) (s0 : FusedS) : GenvPin q s0 := by
  intro g hg; rw [h] at hg; cases hg

/-- **`Reach4`'s entry pin**: F3's `EntryPin` on a
module without globals (F3's positions), or F4's `EntryPin4` together with
`MemInvInitF4.VPre`, i.e. `s0` is a state that `build_main_args` and then
`build_global_environment` reach (every F4 entry: `interpreter_main_entry_F4`'s last conjunct).
`VPre` fixes the bytes of the globals' initialisers (`PutsF4Global.holds_of_vpre`), which
`EntryPin4`, a bound on keys, does not (`hpre`). `F3`'s alternative is restricted to
`m_globals = []`, where `build_global_environment` allocates nothing. Soundness: it only shrinks
`Reach4`. -/
def EntryPinF4 (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  (Equiv.Whole.RunHypF3.EntryPin q s0 ∧ q.m_globals = []) ∨
    (EntryPin4 q s0 ∧ Equiv.Ops.MemInvInitF4.VPre q s0)

/-- **`VPre` fixes the entry state**: `build_main_args` and `build_global_environment` are
deterministic (`MemInvInitF4.TopRet_det`), so a module has at most one `VPre` state. With
`EntryPinF4`, every `Reach4` position of a module with globals starts from the interpreter's own
entry state, not from any state with the same keys (`hpre`). -/
theorem vpre_det {q : mcfg dtyp} {s0 s0' : FusedS} (h : Equiv.Ops.MemInvInitF4.VPre q s0)
    (h' : Equiv.Ops.MemInvInitF4.VPre q s0') : s0 = s0' := by
  obtain ⟨s1, a, h1, h2⟩ := h
  obtain ⟨s1', a', h1', h2'⟩ := h'
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1 h1'
  exact (Equiv.Ops.MemInvInitF4.TopRet_det h2 h2').1

/-- `Reach4`'s pin gives `EntryPin ∨ EntryPin4`. -/
theorem EntryPinF4.pin {q : mcfg dtyp} {s0 : FusedS} (h : EntryPinF4 q s0) :
    Equiv.Whole.RunHypF3.EntryPin q s0 ∨ EntryPin4 q s0 :=
  h.elim (fun h => .inl h.1) (fun h => .inr h.1)

/-- On a module with a global, `Reach4`'s pin is `VPre`. -/
theorem EntryPinF4.vpre {q : mcfg dtyp} {s0 : FusedS} (h : EntryPinF4 q s0)
    (hg : q.m_globals ≠ []) : Equiv.Ops.MemInvInitF4.VPre q s0 :=
  h.elim (fun h => absurd h.2 hg) (fun h => h.2)

/-- **Rule 6, mutation side of the pin**: on a module with globals, a state other than a `VPre`
state is not a `Reach4` entry, whatever `EntryPin4`/`GenvPin` admit (`vpre_det`). -/
theorem not_entryPinF4_of_ne {q : mcfg dtyp} {s0 s0' : FusedS} (hg : q.m_globals ≠ [])
    (hV : Equiv.Ops.MemInvInitF4.VPre q s0) (hne : s0' ≠ s0) : ¬ EntryPinF4 q s0' :=
  fun h => hne (vpre_det (h.vpre hg) hV)

/-- **The library functions are bound** (`interpreter_main_entry_F4`'s conclusion): each of
`q`'s declarations that names a library function (`puts`, `putchar`) is bound in `genv` to an
address whose entry in `F` is its denotation. -/
def LibTable (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) : Prop :=
  ∀ e ∈ Vellvm.Semantics.Libraries.library_functions q.m_declarations,
    ∃ fv, RM.find e.1 genv = some fv ∧ lookup_defn fv F = some e.2

/-- **`Reach4`'s real entry pin**: the
entry state is the interpreter's (`VPre`), the table `F` has every definition and every library
function at its name's address in `s0`'s global environment (`FunTable`, `LibTable`), and
`@main`'s arguments are the interpreter's own (`mainArgs (8, some [1])`, the pointer `interpreter`
passes to every `@main`, with or without `argc`). `Reach4`'s `TauTo` is tree equality up to taus,
which fixes neither `F`'s entries nor `s0` on a module without globals nor `ArgsPin`'s pointer; the
prefix lock (`RelF4Lock.lock_main0_F4`/`lock_main_argc_F4`) needs all four. Soundness: it only
shrinks `Reach4`. The interpreter's own entry satisfies it (`EntryPinReal.realPin_entry`); rule 6:
`EntryPinReal.not_pinF4_*`. `F` is pinned on bound names only: a table that agrees with the
interpreter's on every name of `s0`'s global environment but has extra entries at unbound addresses
also satisfies `PinF4`. Those entries are unreachable in F4: every call is direct, `@f` with `f`
a definition or declaration of the module (`FragmentF4.callOkD4`), so `lookup_defn` is only
consulted at a bound name's value. -/
def PinF4 (q : mcfg dtyp) (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue)) : Prop :=
  Equiv.Ops.MemInvInitF4.VPre q s0 ∧ Equiv.Whole.GlueF1.FunTable q F s0.2.2 ∧ LibTable q F s0.2.2 ∧
    a = Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])

/-- A position of `p`'s run in F4's machine: `RunHypF3.Reach`'s entry, then `VSteps4`. The entry
state is pinned by `EntryPinF4`: F3's `EntryPin` on a module without globals (F3's positions),
or F4's `EntryPin4` with `VPre` (every F4 entry, `entryPin4_F4`), and its global
environment by `GenvPin` (`genvPin_F4`). -/
def Reach4 (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop :=
  ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
    VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧ VSteps4 (Equiv.Corr.lower p) F x0 x ∧
    EntryPinF4 (Equiv.Corr.lower p) s0 ∧
    GenvPin (Equiv.Corr.lower p) s0 ∧ Equiv.Whole.RunHypF3.ArgsPin a ∧ PinF4 (Equiv.Corr.lower p) F s0 a

/-- **`@main`'s F4 entry is a `Reach4` position** (for consumers stating rule-6 pairs on a real
program with globals and declarations): `interpreter_main_entry_F4`'s `TauTo` and `VPre` conclusions
(its last conjunct is `VPre (lower p) s0`, with `q := lower p`), `RunHypF3.VMainEntry` at that `s0`
and `ArgsPin a` give the entry position, pinned by `EntryPin4` and `GenvPin`. -/
theorem reach4_entry {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower p) m)
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = []) {F : FTab} {fv : dvalue}
    {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (ht : TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK))
    (he : VMainEntry (Equiv.Corr.lower p) F fv a s0 x0)
    (hV : Equiv.Ops.MemInvInitF4.VPre (Equiv.Corr.lower p) s0)
    (hF : Equiv.Whole.GlueF1.FunTable (Equiv.Corr.lower p) F s0.2.2)
    (hL : LibTable (Equiv.Corr.lower p) F s0.2.2)
    (ha : a = Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])) : Reach4 p F x0 :=
  ⟨fv, a, s0, x0, ht, he, .refl _, .inr ⟨entryPin4_F4 hM hba hV, hV⟩, genvPin_F4 hM hba hV, ⟨_, ha⟩,
    hV, hF, hL, ha⟩

theorem VSteps4.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VSteps4 q F x y)
    (h2 : VSteps4 q F y z) : VSteps4 q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

/-- One `VStep4` is a `VSteps4` run. With `VSteps4.trans` this gives `GlueF3.EndsF3.sem`'s
`h1`/`hT` for F4's machine (`Ss := VSteps4 q F`, `S1 := VStep4 q F`). -/
theorem VSteps4.single {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4 q F x y) :
    VSteps4 q F x y := .step h (.refl _)

/-- **The global environment is constant along F4's machine**. -/
theorem VSteps4.genv_eq {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps4 q F x y) :
    y.st.2.2 = x.st.2.2 := by
  induction h with
  | refl => rfl
  | step h _ ih => exact ih.trans h.2

/-- F3's machine is part of F4's, along a run with no intrinsic call head (`VStep4`'s
restriction) whose steps keep the global environment (`VStep4`'s environment conjunct). -/
theorem VSteps4.of_vsteps {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps q F x y)
    (hI : ∀ z, VSteps q F x z → NoLibHead q z)
    (hG : ∀ z w, VSteps q F x z → VStep q F z w → w.st.2.2 = z.st.2.2) : VSteps4 q F x y := by
  induction h with
  | refl => exact .refl _
  | step h hs ih =>
      exact .step ⟨.inl ⟨h, hI _ (.refl _)⟩, hG _ _ (.refl _) h⟩
        (ih (fun z hz => hI z (.step h hz)) fun z w hz hw => hG z w (.step h hz) hw)

/-- `VSteps4.of_vsteps` along F3's pinned machine (`RunHypF3.VStepsN`), whose prefixes are
`RunHypF3.Reach`'s: the pin is forgotten (`VStepsN.vsteps`) step by step. -/
theorem VSteps4.of_vstepsN {q : mcfg dtyp} {F : FTab} {x y : VPos}
    (h : Equiv.Whole.RunHypF3.VStepsN q F x y)
    (hI : ∀ z, Equiv.Whole.RunHypF3.VStepsN q F x z → NoLibHead q z)
    (hG : ∀ z w, Equiv.Whole.RunHypF3.VStepsN q F x z → VStep q F z w → w.st.2.2 = z.st.2.2) :
    VSteps4 q F x y := by
  induction h with
  | refl => exact .refl _
  | step h hs ih =>
      exact .step ⟨.inl ⟨h.1, hI _ (.refl _)⟩, hG _ _ (.refl _) h.1⟩
        (ih (fun z hz => hI z (.step h hz)) fun z w hz hw => hG z w (.step h hz) hw)

/-- No position of `p`'s F3 run (`RunHypF3.Reach`) has a library call at its head (`NoLibHead`,
relative to `lower p`). It holds for F3 programs (no declarations, `InF3D`; calls of defined
functions only, `callOkD3`), and is the premise under which F3's positions are F4's. On a module
without declarations it is the intrinsic part alone (`NoIntrReach.of_noIntr`): `libIO?` reads
`m_declarations`, so a call of a *defined* `@puts` is not excluded. -/
def NoIntrReach (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x, Equiv.Whole.RunHypF3.Reach p F x → NoLibHead (Equiv.Corr.lower p) x

/-- On a module without declarations (every F3 program), `NoIntrReach` needs only that no
reachable head is an intrinsic call: the `libIO?` half is `libIO?_nil`. The
discharge (`noIntrReach_of_inF3D`, `libIntr? = none`) carries over unchanged. -/
theorem NoIntrReach.of_noIntr {p : Equiv.Fragment.Prog} {F : FTab}
    (hd : (Equiv.Corr.lower p).m_declarations = [])
    (h : ∀ x, Equiv.Whole.RunHypF3.Reach p F x → NoIntrHead x) : NoIntrReach p F :=
  fun x hx => NoLibHead.of_noIntr hd (h x hx)

/-- Every step of `p`'s F3 run (`RunHypF3.Reach`) keeps the global environment. True of Vellvm's
real steps (`VStep4`'s docstring), but, like `VStep4`'s conjunct, not derivable from `VStep.call`'s
premise when the callee diverges silently; the premise under which F3's positions are F4's.
**Caveat for a future caller**: this is probably
false for any F3 program with a reachable call of a silently diverging callee (`call_spin.ll`'s
`@spin`), since F3's `VStep` has the same ghost `VStep.call` with an arbitrary `s1.2.2` there. So
it is not dischargeable as stated on such programs. A future
F3 → F4 bridge should map only the environment-keeping, pinned part of F3's `Reach`. -/
def GenvKeep3 (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x y, Equiv.Whole.RunHypF3.Reach p F x → VStep (Equiv.Corr.lower p) F x y → y.st.2.2 = x.st.2.2

/-- `p`'s positions are closed under F4's machine. -/
theorem Reach4.steps {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (h : Reach4 p F x)
    (hxy : VSteps4 (Equiv.Corr.lower p) F x y) : Reach4 p F y :=
  let ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha, hP⟩ := h; ⟨fv, a, s0, x0, ht, he, hs.trans hxy, hp, hg, ha, hP⟩

/-- **A library call keeps the position in `p`'s run** (condition (2)). -/
theorem Reach4.lib {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (h : Reach4 p F x)
    (hxy : LibCallStep F x y) (hok : LibHeadOK (Equiv.Corr.lower p) x) (hg : y.st.2.2 = x.st.2.2) :
    Reach4 p F y :=
  h.steps (.step ⟨.inr ⟨hxy, hok⟩, hg⟩ (.refl y))

/-- `@main`'s entry position starts with the entry state's global environment
(`VMainEntry`: `callStV` keeps `s0.2.2`). -/
theorem vMainEntry_genv_eq {q : mcfg dtyp} {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)}
    {s0 : FusedS} {x : VPos} (h : VMainEntry q F fv a s0 x) : x.st.2.2 = s0.2.2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- **Every position of `p`'s F4 run has its entry's global environment** (fact (iii), for
`hghost`): `Reach4`'s witness, with
`x.st.2.2 = s0.2.2`. -/
theorem Reach4.genv_eq {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
      VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧ VSteps4 (Equiv.Corr.lower p) F x0 x ∧
      EntryPinF4 (Equiv.Corr.lower p) s0 ∧
      GenvPin (Equiv.Corr.lower p) s0 ∧ Equiv.Whole.RunHypF3.ArgsPin a ∧ x.st.2.2 = s0.2.2 :=
  let ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha, _⟩ := h
  ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha, hs.genv_eq.trans (vMainEntry_genv_eq he)⟩

/-- **`Reach4`'s witness with its real entry pin**: the entry `(F, s0, a)`
of every position of `p`'s F4 run satisfies `PinF4`. -/
theorem Reach4.pin {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
      VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧ VSteps4 (Equiv.Corr.lower p) F x0 x ∧
      PinF4 (Equiv.Corr.lower p) F s0 a :=
  let ⟨fv, a, s0, x0, ht, he, hs, _, _, _, hP⟩ := h
  ⟨fv, a, s0, x0, ht, he, hs, hP⟩

/-! ## Run hypotheses -/

/-- The type, address type and address operand of a `store` at the head of `x`. -/
def headStore (x : VPos) : Option (dtyp × dtyp × exp dtyp) :=
  match x.top.code with
  | ((IVoid _, INSTR_Store (t, _) (du, e) _), _) :: _ => some (t, du, e)
  | _ => none

/-- **A store into a `constant` global** (D-0008) at the head of `x`: the address is a pointer of
the allocation of a global `g` of `q` with `g_constant = true` (the allocation of the pointer that
`g` is bound to in Vellvm's global environment). Vellvm has no read-only memory (`g_constant` is
read by no semantic file), so the store succeeds; LLVM2Lean's is UB ("store to read-only memory",
`BlockMeta.readOnly`, IR/Memory/Mem.lean:777/793). -/
def BadConstWrite (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  ∃ (t du : dtyp) (e : exp dtyp) (v gv : dvalue) (addr gaddr : Z) (aid : N) (g : global dtyp),
    headStore x = some (t, du, e) ∧ EvalTo F (some du) e x.st v ∧ ptrOf v = some (addr, aid) ∧
    g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident (globals x.st) = some gv ∧
    ptrOf gv = some (gaddr, aid)

/-- The type and operand of the size argument of a `malloc` call at the head of `x` (Vellvm calls
`malloc` as an intrinsic: `intrinsic_exp` of the callee is `"malloc"`, `Denotation.lean:637`). -/
def headMalloc (x : VPos) : Option (dtyp × exp dtyp) :=
  match x.top.code with
  | ((_, INSTR_Call (_, f) [((t, e), _)] _ _), _) :: _ =>
      if isMallocExp f then some (t, e) else none
  | _ => none

/-- **A `malloc` over the budget** at the head of `x` (`MallocBound`, H2): the size Vellvm's
`handle_malloc` would allocate is `≥ 2^63`, or Vellvm's live bytes plus it exceed `RunHypF3.BV`.
Stated on Vellvm's state and the requested size, read before Vellvm allocates, like
`RunHypF3.BadBound`, not on LLVM2Lean's outcome (null or `oom`). The block count of the
form (`max(size, 1)` rounded up to the alignment) needs no extra term: a zero-size `malloc` is not
in F4 (`libArgsOk`: a literal `> 0`), and the alignment `8` divides LLVM2Lean's `16`, which
`LiveBound`'s factor 2 covers. The predicate is `RunHypF3.BadBound`'s own `¬ RunHypF3.AllocOk`
(see there for its conjuncts), applied at `malloc`'s request, `mallocAlign` and Vellvm's
`nextAddr`; `mallocAlign = 8`, so the alignment conjunct always holds. This is MemBound's
form for `malloc`, not a separate `AllocInRange`. -/
def BadBoundMalloc (F : FTab) (x : VPos) : Prop :=
  ∃ (t : dtyp) (e : exp dtyp) (v : dvalue) (vb : dvalue_base),
    headMalloc x = some (t, e) ∧ EvalTo F (some t) e x.st v ∧
    dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb ∧
    let req := Z.to_N (dvalue_base_int_unsigned vb)
    ¬ Equiv.Whole.RunHypF3.AllocOk (Equiv.Whole.RunHypF3.vlive x.st.1) req.toNat mallocAlign.toNat
      (Equiv.Whole.RunHypF3.nextAddr x.st.1 mallocAlign.toNat)

/-- `f` names Vellvm's `free` intrinsic (`lookup_intrinsic`, as `isMallocExp`). -/
def isFreeExp (f : exp dtyp) : Bool :=
  match Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f with
  | some n => string.eqb n (string.ofString "free")
  | none => false

/-- The type and operand of the argument of a `free` call at the head of `x`. -/
def headFree (x : VPos) : Option (dtyp × exp dtyp) :=
  match x.top.code with
  | ((_, INSTR_Call (_, f) [((t, e), _)] _ _), _) :: _ =>
      if isFreeExp f then some (t, e) else none
  | _ => none

/-- **The start of a live heap block of allocation `aid`** in Vellvm's state `σ`: `addr` is a key
of Vellvm's heap (`Memory_stack_heap`, the map `Free` looks up, `Memory.lean:665-674`), and the
byte at `addr` belongs to allocation `aid`. F4's `malloc` sizes are literals `> 0` (`libArgsOk`),
so a live block's first byte is mapped. -/
def LiveHeapStart (σ : state) (addr : Z) (aid : N) : Prop :=
  (Vellvm.Utils.IntMaps.lookup addr (Memory_stack_heap (state_memory_stack σ))).isSome ∧
    ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) addr = some (mb, some aid)

/-- **A `free` that LLVM2Lean rejects and Vellvm runs** (D-0042's run-time forms)
at the head of `x`: the argument is a non-null pointer that is not the start of a live heap block
of its own allocation (`LiveHeapStart`). Vellvm's `free` uses only the address (`handle_free`,
`Free`, `Memory.lean:338-349, 657-666`): it frees whatever heap block starts there, or gives UB if
none does. LLVM2Lean's `Mem.free` checks the block of the pointer's provenance and gives UB
("double free", "not the start of its block"). So a stale pointer whose address a later `malloc`
reused (`dfree_direct.ll`: `malloc p`, `free p`, `malloc q`, `free p`) is `ret` in Vellvm and UB
in LLVM2Lean. FragX.freeOk excludes the syntactic forms (the argument is a `malloc` root local);
this clause excludes the run-time ones. Null (address 0) is a no-op on both sides; a poison
argument is UB on both, so neither is `BadFree`. -/
def BadFree (F : FTab) (x : VPos) : Prop :=
  ∃ (t : dtyp) (e : exp dtyp) (v : dvalue) (addr : Z),
    headFree x = some (t, e) ∧ EvalTo F (some t) e x.st v ∧
    (∃ a, v = DVALUE_Base (DVALUE_Pointer a) ∧ a.1 = addr) ∧ addr.toInt ≠ 0 ∧
    ¬ ∃ aid, ptrOf v = some (addr, aid) ∧ LiveHeapStart x.st.1 addr aid

/-- The load of byte `j` of the string at `sp`, as `Libraries.i8_str_index` does it
(`Libraries.lean:79-82`) before it checks the value. -/
def strByteLoad (sp : ptr) (j : Z) : CFGtop dvalue := do
  let iptr ← EOU_to_itree (Vellvm.Semantics.Interfaces.IPtr.from_Z j)
  let addr ← EOU_to_itree (Vellvm.Semantics.Implementations.Memory.ptr_byte_offset sp iptr)
  load (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer addr))

/-- `d` is an `i8` value, the only case `i8_str_index` accepts (`Libraries.lean:83-85`). -/
def isI8 : dvalue → Bool
  | DVALUE_Base (DVALUE_I (xO (xO (xO xH))) _) => true
  | _ => false

/-- **`puts` reads a byte that is not an `i8`** at the head of `x`: the head is a call of the
library function `puts` (bound at `fv` in `F`) on a pointer `sp`; the bytes `0 … k-1` of the string
load as non-zero `i8`s and byte `k` loads as a value that is not an `i8` (poison). Vellvm's
`i8_str_index` then `raise`s (`Libraries.lean:85`), a `FailureE`, which `ObsV` reads as
`noClaim .vFailure` (`Obs.lean:331`); LLVM2Lean's `readCStr` gives UB (Libc `CStr.lean:48-51`).
`Agree` relates no `noClaim`, so this is excused, not UB on both sides. Difference **D-0049** (class
scope, Vellvm failure): C17 makes reading an indeterminate byte UB, so
LLVM2Lean's UB is the right end. Tested with `puts_test1.ll`. -/
def BadPutsByte (F : FTab) (x : VPos) : Prop :=
  ∃ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
      (pa : List param_attr) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)) (c : code dtyp)
      (fv : dvalue) (sp : ptr) (k : Nat) (d : dvalue),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: c ∧
    EvalTo F none f x.st fv ∧ lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation ∧
    EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)) ∧
    (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo F (strByteLoad sp (Z.of_nat j)) x.st (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
    RunsTo F (strByteLoad sp (Z.of_nat k)) x.st d x.st ∧ isI8 d = false

/-- **`BadPutsByte` is Vellvm's own failure** (the → direction): at
the failing byte, `i8_str_index` raises, for every runner of `F`. -/
theorem badPutsByte_raise {F : FTab} {s : FusedS} {sp : ptr} {k : Nat} {d : dvalue}
    (hl : RunsTo F (strByteLoad sp (Z.of_nat k)) s d s) (hd : isI8 d = false) :
    ∃ msg : string, ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ K : Vellvm.Numeric.Integers.bit_int 8 → CFGtop T,
      TauTo (r.run (ITree.bind (Vellvm.Semantics.Libraries.i8_str_index sp (Z.of_nat k)) K) s)
        (r.run (ITree.bind (raise msg) K) s) := by
  refine ⟨string% "i8_str_index failed with non-DVALUE_I8 " ++ show_dvalue d, fun r hr K => ?_⟩
  have h := hl r hr (fun d => ITree.bind (match d with
    | DVALUE_Base (DVALUE_I (xO (xO (xO xH))) b) => pure b
    | bad => raise (string% "i8_str_index failed with non-DVALUE_I8 " ++ show_dvalue bad)) K)
  have e : (match d with
    | DVALUE_Base (DVALUE_I (xO (xO (xO xH))) b) => (pure b : CFGtop _)
    | bad => raise (string% "i8_str_index failed with non-DVALUE_I8 " ++ show_dvalue bad)) =
      raise (string% "i8_str_index failed with non-DVALUE_I8 " ++ show_dvalue d) := by
    split
    · simp [isI8] at hd
    · rfl
  rw [e] at h
  have eq : ITree.bind (Vellvm.Semantics.Libraries.i8_str_index sp (Z.of_nat k)) K =
      ITree.bind (strByteLoad sp (Z.of_nat k)) (fun d => ITree.bind (match d with
        | DVALUE_Base (DVALUE_I (xO (xO (xO xH))) b) => (pure b : CFGtop _)
        | bad => raise (string% "i8_str_index failed with non-DVALUE_I8 " ++ show_dvalue bad)) K) := by
    show ITree.bind (ITree.bind _ _) K = ITree.bind (ITree.bind _ _) _
    simp only [ITree.bind_bind]
    congr 1; funext x
    show ITree.bind (ITree.bind _ _) K = ITree.bind (ITree.bind _ _) _
    simp only [ITree.bind_bind]
    congr 1; funext y
    show ITree.bind (ITree.bind _ _) K = _
    simp only [ITree.bind_bind]
    congr 1; funext z; congr 1
    split <;> split <;> (try subst_vars) <;>
      first | rfl | (rename_i hh; cases hh; rfl) | (exfalso; rename_i hz; exact hz _ rfl)
  rw [eq]
  exact h

/-! ## Globals in the log

F3's log (`VPos.log`) records `alloca`s only, and F4's adds `malloc` blocks (`logAfterLib`). A
global's block is allocated before `@main` runs (Vellvm's `allocate_global`: an `alloca` of
`g_typ g`, one element, no `align`) and is never logged, so `RunHypF3.BadAlign`,
`BadAllocEnd` and `BadInboundsLog`, which read `x.log aid = some le`, say nothing about an access
to a global. A counterexample is `@g = global [4 x i8]` read by
`load i32, ptr @g, align 4`. Vellvm returns a value,
LLVM2Lean is UB (its global is aligned at `1`), and `RunHypF4` held. That is D-0009's global
variant, a disagreement, not a bug of either side.

`logG q x` is `x.log` overlaid with each global's entry `⟨addr, Store_size g_typ, declAlign g_typ []⟩`,
read from Vellvm's global environment: the address the global is bound to, the bytes
`allocate_global` allocates and the alignment of an `alloca` with no `align` (`declAlign`'s
default, the preferred alignment). `x.log` wins where both are defined (`Option.or`), so the
overlay only adds entries (`logExt_logG`) and `Bad` is monotone in it (`bad_mono_log`,
`bad_withLogG`). F3's run machine is unchanged: the overlay is read
only by F4's run hypotheses (`RunF3On4`, `Bad4`). -/

/-- The log entry of the global of `q` whose Vellvm pointer, in `x`'s global environment, has
allocation id `aid`: its address, `Store_size` of its type and `declAlign g_typ []`. The first such
global of `q.m_globals` (two globals never share a block). -/
def globalLogE (q : mcfg dtyp) (x : VPos) (aid : N) : Option LogE :=
  q.m_globals.findSome? fun g =>
    match Maps.lookup g.g_ident (globals x.st) with
    | some gv =>
        match ptrOf gv with
        | some (addr, aid') =>
            if aid' = aid then
              some ⟨addr, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ,
                Equiv.Whole.RunHypF3.declAlign g.g_typ []⟩
            else none
        | none => none
    | none => none

/-- **The log with the globals**: `x.log`, then `globalLogE` where `x.log` has no entry. -/
def logG (q : mcfg dtyp) (x : VPos) : N → Option LogE :=
  fun aid => (x.log aid).or (globalLogE q x aid)

/-- `x` read over `logG`. -/
def withLogG (q : mcfg dtyp) (x : VPos) : VPos := { x with log := logG q x }

/-- Allocation ids carried by a list of Vellvm memory bits (the pointer bits). -/
def mbitAids : List memory_bit → List N
  | [] => []
  | Bit_ptr p _ :: bs => (Equiv.Bridge.VPtr.aid? p).toList ++ mbitAids bs
  | _ :: bs => mbitAids bs

/-- Allocation ids carried by a Vellvm memory byte. -/
def mbAids : dvalue_bv 8 → List N
  | BYTE_Pointer p _ => (Equiv.Bridge.VPtr.aid? p).toList
  | BYTE_I _ => []
  | BYTE_Mixed bits => mbitAids bits

/-- **`Pointers stored in `logG` blocks stay in `logG`** (the memory
half of `LocalsInLogG`): every allocation id carried by a byte stored in a block whose id has a
`logG q x` entry has a `logG q x` entry itself. Without it `LocalsInLogG` is not inductive: a `load`
of a pointer from a logged block (or a global) would bring an unlogged aid into a local. It is
restricted to `logG` blocks because `argv`'s pointer array holds aids that are not in `logG` (they
are only reached through `argv`, `FragX.argvUnused`). It is kept by `store` (the stored value comes
from a local or a global, both in `logG`), `memcpy`/`memmove` (bytes copied between `logG` blocks)
and `alloca`/`malloc` (the fresh block holds no pointer); it holds at entry because a global's
initialiser can only point to globals (`globalLogE`). In F4 itself the `load ptr` case does not
arise: F4's memory types exclude `ptr` (`FragmentX.memTyOk`: `TYPE_Pointer` only from k = 6) and
Corr rejects a pointer in an integer initialiser (`PtrInitF4Examples.not_corrP_pun`), so `logG`
blocks hold no pointer bytes and the invariant holds trivially along F4 runs; the only
pointer-holding block is `argv`'s array, which is not in `logG`. -/
def MemInLogG (q : mcfg dtyp) (x : VPos) : Prop :=
  ∀ a mb aid0, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, some aid0) →
    (logG q x aid0).isSome = true → ∀ aid ∈ mbAids mb, (logG q x aid).isSome = true

/-- **`MemInLogG` at a return** (half of `StepF3G`'s `logK` at F4, `HeapRetLog4`):
whatever state `y`'s `ret` terminator ends in, `MemInLogG` holds there over `y`'s log and the
globals of that state.
Alternative 1 provides it at the callee's returning position, and alternative 4's resume reads it at
the state `st2` its `RunsTo` premise ends in: Vellvm's memory after the resume is `st2`'s with the
callee's frame freed (`retSt`), not `y.st`'s, so plain `MemInLogG q y` would not reach it. The
callee's own `MemInLogG` carries it. `RelF4.atTerm_ret4` discharges it from `AtTermF4`'s
`MemInLogG` in two steps:
* an F4 `ret` runs from `st` to `st`, so `atTerm_ret4` has one run ending at `y.st`. The lemma for
  `ret` of an atom is `Equiv.Sim.TermF4Edge.VRun_term_ret4`, through `TermF4Edge.term_sim_edge4`;
  for `ret void` it is `Equiv.Sim.VInstr.VRun_term_ret_void`. `ResumeMemLogExamples.runsTo_ret`
  packages the former as a `RunsTo`;
* `RunsTo` is deterministic (`RunHypF3Reach.RunsTo.det`), so every run of the terminator ends at
  that state.
At an F4 `ret` it is equivalent to `MemInLogG q y` (`ResumeMemLogExamples.retMemInLogG_iff`).
`RetMemInLogG` is vacuous where the terminator has no `.inr` run, so the rule-6 instance
(`ResumeMemLogReach.retMemInLogG_u`) also exhibits the run, at a reached `ret`. -/
def RetMemInLogG (q : mcfg dtyp) (F : FTab) (y : VPos) : Prop :=
  ∀ (v : dvalue) (st' : FusedS), RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
    MemInLogG q { y with st := st' }

/-- The overlay only adds entries. -/
theorem logExt_logG (q : mcfg dtyp) (x : VPos) :
    Equiv.Whole.RunHypF3.LogExt x.log (logG q x) := by
  intro aid le h
  simp only [logG, h, Option.some_or]

/-- **`Bad` is monotone in the log**: the log-reading clauses (`BadAlign`, `BadAllocEnd`,
`BadInboundsLog`) read an entry `x.log aid = some le`, which an extension keeps; the others
(`BadRange`, `BadInboundsNull`, `BadBound`) do not read the log. -/
theorem bad_mono_log {F : FTab} {x : VPos} {l : N → Option LogE}
    (hl : Equiv.Whole.RunHypF3.LogExt x.log l) (h : Equiv.Whole.RunHypF3.Bad F x) :
    Equiv.Whole.RunHypF3.Bad F { x with log := l } := by
  rcases h with (h | ⟨t, k, du, e, v, addr, aid, le, h1, h2, h3, h4, h5⟩) |
      (⟨id, fl, t, du, e, idxs, md, c, v, vs, a, aid, le, steps, h1, h2, h3, h4, h5, h6⟩ | h) |
      ⟨t, k, du, e, v, addr, aid, le, h1, h2, h3, h4, h5⟩ | h
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨t, k, du, e, v, addr, aid, le, h1, h2, h3, hl _ _ h4, h5⟩)
  · exact .inr (.inl (.inl ⟨id, fl, t, du, e, idxs, md, c, v, vs, a, aid, le, steps, h1, h2, h3,
      h4, hl _ _ h5, h6⟩))
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr (.inl ⟨t, k, du, e, v, addr, aid, le, h1, h2, h3, hl _ _ h4, h5⟩))
  · exact .inr (.inr (.inr h))

/-- `Bad` at `x` gives `Bad` over the global-overlaid log. -/
theorem bad_withLogG {q : mcfg dtyp} {F : FTab} {x : VPos} (h : Equiv.Whole.RunHypF3.Bad F x) :
    Equiv.Whole.RunHypF3.Bad F (withLogG q x) :=
  bad_mono_log (logExt_logG q x) h

/-- The memory intrinsic (`Corr.memIntr?`: `llvm.memcpy.*`, `llvm.memmove.*`, `llvm.memset.*`) called
at the head of `x`, with the call's typed operands. -/
def headMemIntr (x : VPos) : Option (LLVM2Lean.IR.Intrinsic × List (dtyp × exp dtyp)) :=
  match x.top.code with
  | ((_, INSTR_Call (_, EXP_Ident (ID_Global (Name s))) args _ _), _) :: _ =>
      (Equiv.Corr.memIntr? s).map fun i => (i, args.map Prod.fst)
  | _ => none

/-- The pointer operands a memory intrinsic accesses, each with `true` for a write: `memset`
writes its destination (operand 0), `memcpy`/`memmove` write operand 0 and read operand 1
(`handle_memset`/`handle_memtransfer`, `Implementations/Memory.lean:350`; LLVM2Lean's
`memsetExec`/`memcpyExec`). The length is operand 2 for all three. -/
def intrAccesses : LLVM2Lean.IR.Intrinsic → List (dtyp × exp dtyp) → List ((dtyp × exp dtyp) × Bool)
  | .memset, d :: _ => [(d, true)]
  | .memcpy, d :: s :: _ => [(d, true), (s, false)]
  | .memmove, d :: s :: _ => [(d, true), (s, false)]
  | _, _ => []

/-- **A bad memory-intrinsic access** at the head of `x` (memIntr_sim4):
the call accesses `n > 0` bytes (operand 2, its `unsigned` value, as
`handle_memset`/`handle_memtransfer` read it) through a pointer operand `a` into the allocation
`aid`, and
* the bytes leave `[0, 2^64)` (D-0045, `RunHypF3.BadRange`'s condition), or
* they leave Vellvm's logged allocation `le`, read over `logG` so that a global's allocation
  (`Store_size` of its type, `globalLogE`) counts as for `load`/`store` (D-0026,
  `RunHypF3.BadAllocEnd`'s condition), or
* `a` is written (`intrAccesses`' flag) and `aid` is a `constant` global's allocation (D-0008,
  `BadConstWrite`'s condition).
`RunHypF3.Bad` reads only `load`/`store` (`headAccess`), so these are F4's own. An access of `0`
bytes is not counted (both sides do nothing). -/
def BadIntrAccess (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  ∃ (i : LLVM2Lean.IR.Intrinsic) (args : List (dtyp × exp dtyp)) (a : dtyp × exp dtyp) (w : Bool)
      (tl : dtyp) (el : exp dtyp) (lv : dvalue) (lb : dvalue_base) (v : dvalue) (addr : Z) (aid : N),
    headMemIntr x = some (i, args) ∧ (a, w) ∈ intrAccesses i args ∧ args[2]? = some (tl, el) ∧
    EvalTo F (some tl) el x.st lv ∧
    dvalue_to_dvalue_base lv = Vellvm.Semantics.EOU.raise_ret lb ∧
    0 < (dvalue_base_int_unsigned lb).toInt ∧
    EvalTo F (some a.1) a.2 x.st v ∧ ptrOf v = some (addr, aid) ∧
    (¬ (0 ≤ addr.toInt ∧ addr.toInt + (dvalue_base_int_unsigned lb).toInt ≤ 2 ^ 64) ∨
     (∃ le, logG q x aid = some le ∧
       Equiv.Whole.RunHypF3.inAlloc (addr.toInt - le.base.toInt)
         (dvalue_base_int_unsigned lb).toInt.toNat le.size.toNat = false) ∨
     (w = true ∧ ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
       g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident (globals x.st) = some gv ∧
       ptrOf gv = some (gaddr, aid)))

/-- Any of F4's run-hypothesis violations at the head of `x`: F3's (`RunHypF3.Bad`, read on F4's
machine), a store into a constant (D-0008), a `malloc` over the budget (H2), a non-`i8` byte read
by `puts`, a bad memory-intrinsic access (`BadIntrAccess`), a `free` of a pointer that is not a
live heap block's start (`BadFree`, D-0042). -/
def Bad4 (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  Equiv.Whole.RunHypF3.Bad F (withLogG q x) ∨ BadConstWrite q F x ∨ BadBoundMalloc F x ∨
    BadPutsByte F x ∨ BadIntrAccess q F x ∨ BadFree F x

/-- **F3's run hypotheses along F4's machine**: D-0045, D-0007, D-0009 and `MemBound` (the
`alloca`s), now also after library calls, with `malloc` blocks in the log, and read over the
global-overlaid log `logG` (a misaligned or out-of-object access to a global is `Bad`, D-0009's
global variant). -/
def RunF3On4 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ Equiv.Whole.RunHypF3.Bad F (withLogG (Equiv.Corr.lower p) x)

/-- **NoConstWrite** (D-0008, `DIFFERENCES.md`): no store of Vellvm's run of `p` writes into
a `constant` global (`BadConstWrite`). Whether a store's address is in a constant global is not
decidable statically, so this is a run hypothesis, like F3's. It is measurable: a run at
`Orc.zero` that reaches LLVM2Lean's read-only UB is counted (`RunHypF4`: no in-F4
`corrP`-ok program of the corpus). Mutation: `differences/D-0008-align.ll`
(`align 4` store to a `constant` global; InF4, corrP ok, fails it); instance: the
non-`constant` variant. -/
def NoConstWrite (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ BadConstWrite (Equiv.Corr.lower p) F x

/-- **MallocBound** (H2): no reachable position of Vellvm's run of `p` is a `malloc` over the
budget. With `RunHypF3.MemBound` (the `alloca`s) it keeps Vellvm's live bytes within `BV`, so
LLVM2Lean's `Mem.malloc` is neither null for its size (`maxAlloc = 2^63`) nor `oom`, at every
oracle (`place_ok`; at the step, `LiveBound.malloc_ne_oom_of_V`). That lemma also
needs `SizeBound μ m` at the `malloc`: on a state that already
holds heap blocks, `SizeBound` comes from F4's preservation lemmas along the lock,
`LiveBound.SizeBound.malloc`/`SizeBound.free`, `NoCopy.malloc`/`NoCopy.free` and `MemInv.malloc_sb`
(proved), not from entry. -/
def MallocBound (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ BadBoundMalloc F x

/-- **PutsDefined**: no `puts` of Vellvm's run of `p` reads a byte that is not an `i8`
(`BadPutsByte`). It excludes the in-F4 programs of **D-0049**
(`puts` of a string with a poison byte: Vellvm fails, LLVM2Lean is UB). -/
def PutsDefined (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ BadPutsByte F x

/-- **IntrAccessOk** (D-0045, D-0026 and D-0008 for `llvm.memcpy`/`memmove`/`memset`;
memIntr_sim4): no reachable memory-intrinsic call of Vellvm's run of `p` accesses bytes
outside `[0, 2^64)`, past Vellvm's allocation, or writes a `constant` global (`BadIntrAccess`).
`AccessInRange`'s and `NoConstWrite`'s clause for the intrinsics, which `RunHypF3.headAccess` does
not read. Instance and mutation: `IntrF4Examples` (`memset.ll`; `memset` into a `constant`
global). -/
def IntrAccessOk (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ BadIntrAccess (Equiv.Corr.lower p) F x

/-- **FreeOk** (D-0042's run-time forms; see
`dfree_direct.ll`): no `free` of Vellvm's run of `p` is `BadFree`, i.e. every `free` is of null or
of the start of a live heap block of the pointer's own allocation. `FragX.freeOk` (syntactic: the
argument is a `malloc` root local) does not exclude a double free after an address is reused;
this run hypothesis does. Mutation: `dfree_direct.ll` (InF4,
corrP ok; Vellvm `ret 1`, LLVM2Lean UB "double free"); instance: `free_start.ll`. -/
def FreeOk (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ BadFree F x

/-- The run hypotheses of `equiv_F4`, all over F4's machine (`Reach4`): F3's (`RunF3On4`),
`NoConstWrite` (D-0008), `MallocBound` (H2), `PutsDefined`, `IntrAccessOk` and `FreeOk` (D-0042). -/
def RunHypF4 (p : Equiv.Fragment.Prog) : Prop :=
  RunF3On4 p ∧ NoConstWrite p ∧ MallocBound p ∧ PutsDefined p ∧ IntrAccessOk p ∧ FreeOk p

/-- **No position of `p`'s run is `Bad4` under `RunHypF4 p`.** -/
theorem runHypF4_not_bad {p : Equiv.Fragment.Prog} (h : RunHypF4 p) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) : ¬ Bad4 (Equiv.Corr.lower p) F x := by
  rintro (hb | hb | hb | hb | hb | hb)
  · exact h.1 F x hx hb
  · exact h.2.1 F x hx hb
  · exact h.2.2.1 F x hx hb
  · exact h.2.2.2.1 F x hx hb
  · exact h.2.2.2.2.1 F x hx hb
  · exact h.2.2.2.2.2 F x hx hb

/-! `LibOk`, `E1ok` and `E3` are defined in `Whole/Defs.lean`, next to E1 and E2. -/

/-! ## Excused segments -/

/-- **An excused Vellvm segment, F4** (`RunHypF3.ExcusedV` on F4's machine): from the position
`x` where the segment `cv` starts, Vellvm's run reaches a position inside `cv` whose next
instruction is `Bad4`: one of F3's, a store into a constant (D-0008), a `malloc` over the budget
(`MallocBoundFails`, H2), or a non-`i8` byte read by `puts` (`PutsPoisonV`, D-0049). -/
def ExcusedV4 (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VSteps4 q F x y ∧ SegAt F cv y ∧ Bad4 q F y

/-- **A Vellvm `malloc` that breaks `MallocBound`**, the `malloc` part of `ExcusedV4` (H2; the F4
counterpart of `RunHypF3.MemBoundFails`). -/
def MallocBoundFails (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VSteps4 q F x y ∧ SegAt F cv y ∧ BadBoundMalloc F y

/-- **A `puts` of a non-`i8` byte**, the `puts` part of `ExcusedV4` (D-0049). -/
def PutsPoisonV (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VSteps4 q F x y ∧ SegAt F cv y ∧ BadPutsByte F y

theorem mallocBoundFails_excused {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : MallocBoundFails q F x cv) : ExcusedV4 q F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, hxy, hs, .inr (.inr (.inl hb))⟩

theorem putsPoisonV_excused {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : PutsPoisonV q F x cv) : ExcusedV4 q F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, hxy, hs, .inr (.inr (.inr (.inl hb)))⟩

/-- **A bad memory-intrinsic access**, the intrinsic part of `ExcusedV4` (D-0045, D-0026, D-0008;
`CodeSim4.MemIntrExcusedI` at the instruction). -/
def IntrAccessV (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VSteps4 q F x y ∧ SegAt F cv y ∧ BadIntrAccess q F y

theorem intrAccessV_excused {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : IntrAccessV q F x cv) : ExcusedV4 q F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, hxy, hs, .inr (.inr (.inr (.inr (.inl hb))))⟩

/-- **A `free` of a pointer that is not a live heap block's start**, the `free` part of `ExcusedV4`
(D-0042's run-time forms, `BadFree`). -/
def BadFreeV (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VSteps4 q F x y ∧ SegAt F cv y ∧ BadFree F y

theorem badFreeV_excused {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : BadFreeV q F x cv) : ExcusedV4 q F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, hxy, hs, .inr (.inr (.inr (.inr (.inr hb))))⟩

/-- **`FreeOk` refutes `BadFreeV` along `p`'s run** (as `mallocBound_not_excused`). -/
theorem freeOk_not_excused {p : Equiv.Fragment.Prog} (h : FreeOk p) {F : FTab} {x : VPos}
    {cv : SegV} (hx : Reach4 p F x) : ¬ BadFreeV (Equiv.Corr.lower p) F x cv :=
  fun ⟨_, hxy, _, hb⟩ => h F _ (hx.steps hxy) hb

/-- **`MallocBound` refutes `MallocBoundFails` along `p`'s run** (the `malloc` analogue of
`RunHypF3.memBound_not_excused`): the witness of `MallocBoundFails` is
reached from the segment's own start by `VSteps4`, so it is a reachable position of the run. -/
theorem mallocBound_not_excused {p : Equiv.Fragment.Prog} (h : MallocBound p) {F : FTab} {x : VPos}
    {cv : SegV} (hx : Reach4 p F x) : ¬ MallocBoundFails (Equiv.Corr.lower p) F x cv :=
  fun ⟨_, hxy, _, hb⟩ => h F _ (hx.steps hxy) hb

/-- **The excused Vellvm alternative is refuted along `p`'s run** (`GlueF3.runHyp_not_excused` for
F4): at a position `x` of `p`'s run, under `RunHypF4 p`, no segment starting there is excused. -/
theorem runHypF4_not_excused {p : Equiv.Fragment.Prog} (h : RunHypF4 p) {F : FTab} {x : VPos}
    {cv : SegV} (hx : Reach4 p F x) : ¬ ExcusedV4 (Equiv.Corr.lower p) F x cv :=
  fun ⟨_, hxy, _, hb⟩ => runHypF4_not_bad h (hx.steps hxy) hb

/-- **An excused LLVM2Lean segment, F4: a library failure the oracle chooses** (D-0047). LLVM2Lean's
library calls fail only through the oracle's answers: `malloc` returns null when `allocSucceeds`
(`Libc/Base.lean:136`, `(← chooseInt) != 1`) answers `1` (for a size `< Mem.maxAlloc`); an output
built-in traps or hangs when `outEnd?` reads a non-`ret` environment answer (`outAct`, `:606`), and
writes a strict prefix when `writeOrFail` reads an odd one (`:203`). `ExcusedL4 o cl` holds when `o`
gives such an answer: an internal answer `1` or a non-zero environment answer.

**Conservative, as `LibOk`** (`Whole/Defs.lean`): the definition is pointwise over `o`, so it does
not read which positions of `cl`'s run are library choices; it is exactly the negation of `LibOk`'s
two conjuncts. A step that uses this alternative therefore says nothing at a `LibOk` oracle
(`libOk_not_excusedL4`), which is where `equiv_F4` (`E1ok`) is stated; at the other oracles `E1ok`
claims nothing. The position-exact version would read only the D-0047 choices of `cl`'s run and be
`LibOk'`. Failures that read no answer (a size
`≥ 2^63`, `oom`) are not here: they are Vellvm's excused segment `MallocBoundFails` (in `ExcusedV4`),
excluded by `MallocBound` (module docstring, 5). -/
def ExcusedL4 (o : Orc) (_cl : SegL) : Prop :=
  (∃ n, o.int n = 1) ∨ (∃ n, o.env n ≠ 0)

/-- **`LibOk` rules out LLVM2Lean's library failures**, at every segment. `ExcusedL4` holds only the
oracle-chosen failures, so no run hypothesis is needed. The failures that read no answer (`malloc` of
`≥ 2^63` bytes, `oom`) are Vellvm-side
excuses (`MallocBoundFails`, `RunHypF3.MemBoundFails`), refuted by `runHypF4_not_excused`. -/
theorem libOk_not_excusedL4 {m : LLVM2Lean.IR.Module} {file : String}
    {o : Orc} (h : LibOk m file o) (cl : SegL) : ¬ ExcusedL4 o cl := by
  rintro (⟨n, hn⟩ | ⟨n, hn⟩)
  · exact h.1 n hn
  · exact hn (h.2 n)

/-! ## The global environment at F4 -/

/-- **The globals' pointers are related** at `μ.ι`: global `i` of `q` is bound in Vellvm's global
environment `genv` to a pointer related to LLVM2Lean's `s.addrs.globals[i]` (fixed by
`initModule`, so it can be read at any state of the run). -/
def GlobalsInv (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (s : St) : Prop :=
  ∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
    RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
    s.addrs.globals[i]? = some pl ∧ PtrRel μ.ι pv (.val pl)

/-- **The globals' entries of `RunF3On4`'s Bad log hold**: `logG`'s overlay entry of each global
(`globalLogE`: address, `Store_size g_typ`,
`declAlign g_typ []`) matches LLVM2Lean's block (`MemInvInitF4.GlobalsLog`: `μ` maps the global's
aid to a block at the pointer's address, of that size, whose alignment every divisor of
`declAlign` divides); Vellvm places each global at a multiple of its `declAlign`
(`GlobalsAligned`); distinct globals carry distinct aids (`GlobalsAidInj`), so the
`findSome?` hit of `globalLogE` is the global the pointer came from. `GlobalsAligned` and
`GlobalsAidInj` read only `genv`, which no step changes; `GlobalsLog` is stated at the function's
entry memory (`cl.s0.mem`, as `GlobalsInv` at `cl.s0`), and a step keeps the block's alignment
and size (`GlueF3.FixedKept`, `MemMap.Le`). At `@main`'s entry it is
`memInv_init_F4_main0_log`/`_argc_log`'s `GlobalsLog`/`GlobalsAidInj` conjuncts with
`globalsAligned_of_vpre` (the glue's discharge). -/
def GlobalsLogInv (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem) : Prop :=
  Equiv.Ops.MemInvInitF4.GlobalsLog μ q genv mem ∧ Equiv.Ops.MemInvInitF4.GlobalsAligned q genv ∧
    Equiv.Ops.MemInvInitF4.GlobalsAidInj q genv

/-- **`InF4D` gives `GlobalsNoTail`** (the premise of `memInv_init_F4_main0_log`/`_argc_log`):
`globalOkD`'s `allocEqD` clause. -/
theorem globalsNoTail_of_inF4D {q : mcfg dtyp} (hD : Equiv.Corr.InF4D q) :
    Equiv.Ops.MemInvInitF4.GlobalsNoTail q := by
  intro g hg
  have h := List.all_eq_true.1 (Equiv.Corr.f4frD?_globalOk hD) g hg
  simp only [Equiv.Corr.globalOkD, Bool.and_eq_true] at h
  simpa [Equiv.Corr.allocEqD] using h.2

/-- `GlobalsLogInv` is monotone in the map (`MemMap.Le` keeps `blockOf` and `size`). -/
theorem globalsLogInv_mono {μ μ' : MemMap} (hle : μ.Le μ') {q : mcfg dtyp} {genv : rmap dvalue}
    {mem : Mem} (h : GlobalsLogInv μ q genv mem) : GlobalsLogInv μ' q genv mem := by
  obtain ⟨hL, hA, hI⟩ := h
  refine ⟨fun g hg pv hpv => ?_, hA, hI⟩
  obtain ⟨aid, b, k, ha, hb, hk, hs, hal, hks⟩ := hL g hg pv hpv
  exact ⟨aid, b, k, ha, hle.ι _ _ hb, hk, by rw [hle.size _ _ hb]; exact hs, hal,
    by rw [hle.size _ _ hb]; exact hks⟩

/-- **Constant blocks are constant globals**: every `μ`-mapped allocation whose LLVM2Lean block has
kind `.const` is the `genv` pointer of a
global of `q` with `g_constant = true`. LLVM2Lean's `BlockExcused` excuses a write to a `.const`
block; `RunF3On4`'s `BadConstWrite` reads Vellvm's `g_constant` at the global the pointer came from.
This links the two, so that `excused4_global` turns the excuse into `BadConstWrite`. It holds at
entry because `initModule` makes a `.const` block only for a global with `isConst`
(`MemInvInitF4A.global_block`), which the correspondence relates to `g_constant`
(`Corr.GlobalRel`), and `argv`'s blocks are `allocGlobal`'s (kind `.global`). A step keeps it: no
block record changes kind (`CodeKeep`'s metadata clause, `FixedKept`), `MemMap.Le` keeps the old
entries, and a newly mapped block is a stack or heap block (`constGlobals_step`). It is indexed by
`q`/`genv`, so it is a conjunct of `AtBlockF4`/`MidBlockF4`/`AtTermF4`, not of `InvF4`. -/
def ConstGlobals (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem) : Prop :=
  ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind = .const →
    ∃ g ∈ q.m_globals, ∃ pv, RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      Equiv.Bridge.VPtr.aid? pv = some aid ∧ g.g_constant = true

/-- **A step keeps `ConstGlobals`**: the old map's entries stay (`MemMap.Le`), an old mapped block
keeps its record (`hmeta`; it exists by `MemRel.mapped`), and a newly mapped allocation's block is
not `.const` (`hnew`: an `alloca`'s or `malloc`'s block). -/
theorem constGlobals_step {μ μ' : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {mem mem' : Mem}
    (h : ConstGlobals μ q genv mem) (hle : μ.Le μ')
    (hmapped : ∀ aid b r, μ.ι.blockOf aid = some (b, r) → ∃ k, mem.meta? b = some k)
    (hmeta : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k)
    (hnew : ∀ aid b r, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, r) →
      ∃ k, mem'.meta? b = some k ∧ k.kind ≠ .const) :
    ConstGlobals μ' q genv mem' := by
  intro aid b r k hb hk hc
  cases ho : μ.ι.blockOf aid with
  | none =>
    obtain ⟨k', hk', hc'⟩ := hnew aid b r ho hb
    rw [hk] at hk'; cases hk'; exact absurd hc hc'
  | some e =>
    have he := hle.ι aid e ho
    rw [hb] at he; cases he
    obtain ⟨k0, hk0⟩ := hmapped aid b r ho
    have e : k = k0 := Option.some.inj (hk.symm.trans (hmeta b k0 hk0))
    subst e
    exact h aid b r k ho hk0 hc

/-- **`ConstGlobals` gives `RelF4Walk.ConstBlocksGlobal`**: `memIntrExcusedI_bad` takes
`hK : ConstBlocksGlobal q μ s.mem genv`, whose
statement is the conclusion below verbatim (stated inline: this file cannot import `RelF4Walk`). It is
`ConstGlobals` with `gv := DVALUE_Pointer pv` and `gaddr := pv.1` (`Maps.lookup` is `RM.find`, `ptrOf`
reads `aid?`), so at the consumer `hK` is the relation's `ConstGlobals` conjunct and no separate entry
or preservation argument for `ConstBlocksGlobal` is needed. -/
theorem constBlocksGlobal_of_constGlobals {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {mem : Mem}
    (h : ConstGlobals μ q genv mem) :
    ∀ (aid : N) (b : BlockId) (r : Z) (k : BlockMeta),
      μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind = .const →
      ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
        g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident genv = some gv ∧
        ptrOf gv = some (gaddr, aid) := by
  intro aid b r k hb hk hc
  obtain ⟨g, hg, pv, hf, ha, hcst⟩ := h aid b r k hb hk hc
  exact ⟨g, _, pv.1, hg, hcst, hf, by simp [ptrOf, ha]⟩

/-- `ConstGlobals` reads only the metadata: equal metadata keeps it. -/
theorem constGlobals_of_meta {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {mem mem' : Mem}
    (h : ConstGlobals μ q genv mem) (hmeta : ∀ b, mem'.meta? b = mem.meta? b) :
    ConstGlobals μ q genv mem' :=
  fun aid b r k hb hk hc => h aid b r k hb (by rw [← hmeta]; exact hk) hc
/-- **No fragment byte in a global's block** (LLVM2Lean only): no byte of a block named by
`s.addrs.globals` (`@g`'s block) is a pointer fragment. `NoFrag4`'s first clause
(`InstrF4Mem.NoFrag4`, conjunct of `RelF4.InvF4`) at `@main`'s entry, where
`@main` has no pointer local other than `argv`. `initModule` gives it at F4 (`memTyOk 4`: no `ptr` in
a global's type or initialiser), the entry's obligation, with the entry's
`Mem.Wf`). -/
def NoFragG (s : St) : Prop :=
  ∀ b o q j as, s.mem.byteAt b o = .frag q j as →
    ∀ (g : Nat) (pl : LLVM2Lean.IR.Ptr), s.addrs.globals[g]? = some pl → pl.blk ≠ b

/-- **Global and constant blocks survive a call alive, visible and of the same kind** (see
`GlobKept` for `CalleeKeep4`, here so that `CalleeKeep4` can name it): a callee neither frees
(`free` takes only heap roots) nor hides (`tail` hides only the caller's empty top frame) a global or constant block. -/
def GlobsKept (m1 m2 : Mem) : Prop :=
  ∀ b k, m1.meta? b = some k → (k.kind = .global ∨ k.kind = .const) → k.live = .alive →
    k.hidden = false → ∃ k', m2.meta? b = some k' ∧ k'.kind = k.kind ∧ k'.live = .alive ∧
      k'.hidden = false

theorem GlobsKept.refl (m : Mem) : GlobsKept m m := fun _ k hk _ hl hh => ⟨k, hk, rfl, hl, hh⟩

theorem GlobsKept.trans {a b c : Mem} (h1 : GlobsKept a b) (h2 : GlobsKept b c) : GlobsKept a c := by
  intro x k hk hg hl hh
  obtain ⟨k1, hk1, hkk, hl1, hh1⟩ := h1 x k hk hg hl hh
  obtain ⟨k2, hk2, hkk2, hl2, hh2⟩ := h2 x k1 hk1 (hkk ▸ hg) hl1 hh1
  exact ⟨k2, hk2, hkk2.trans hkk, hl2, hh2⟩

/-- **What a callee keeps, F4** (`StepF3G`'s `keepG` at F4):
from the caller's state `s1` at the call to its state `s2` after the callee's `ret` pops,

* no new pointer-fragment byte appears (`NoFrag4Code.NoNewFrag s1.mem s2.mem`, stated inline since
  `NoFrag4Code` imports this file; the two are the same proposition by `Iff.rfl`). Every F4 step
  writes only fragment-free bytes or copies existing ones (`store` at `memTyD`, `memset`, `alloca`,
  `malloc`, `free`, `memcpy`/`memmove` from fragment-free sources), so the callee's run meets it;
  the caller's `NoFrag4` (`InvF4`'s 4th conjunct) survives the call with it
  (`noFrag4_resume`);
* the global addresses are unchanged (`s2.addrs.globals = s1.addrs.globals`; a call does not run
  `initModule`), and the global and constant blocks stay alive and visible (`GlobsKept`), which
  `call_step4`'s resume needs for the caller's global pointers.

F3 takes `keepG := fun _ _ => True`, so F3's statements are unchanged. -/
def CalleeKeep4 (s1 s2 : St) : Prop :=
  (∀ b o q j as, s2.mem.byteAt b o = .frag q j as → s1.mem.byteAt b o = .frag q j as) ∧
    s2.addrs.globals = s1.addrs.globals ∧ GlobsKept s1.mem s2.mem

/-- **What a callee keeps, F4, with the OS state** (`StepF4`'s `keepG`): `CalleeKeep4`, and the OS
state stays unstarted if it was
(`s1.os.started = false → s2.os.started = false`). `putchar`/`puts` write to stream 1 only
while `started = false` (`Libc.outTarget`, llvm2lean `IR/Sem/Libc/Base.lean:222-234`), and the caller's
`R_F4` carries that fact at its block state (`RelF4.MidBlockF4Os`), which the resume re-establishes from
this clause. The callee's run meets it by its own `R_F4` at its `ret` (`AtTermF4`'s last conjunct,
carried to the state after the pop by `RelF4.atTerm_ret4`). An implication, so that it holds of every
state pair whose OS states agree, and no call needs `Module.noOsCalls` for it. A separate definition so
that `CalleeKeep4`, which `InvF4` names, keeps its text. -/
def CalleeKeep4Os (s1 s2 : St) : Prop :=
  CalleeKeep4 s1 s2 ∧ (s1.os.started = false → s2.os.started = false)

/-- `CalleeKeep4Os` forgets to `CalleeKeep4`. -/
theorem CalleeKeep4Os.toKeep {s1 s2 : St} (h : CalleeKeep4Os s1 s2) : CalleeKeep4 s1 s2 := h.1

/-- `GlobalsInv` is `MemInvInitF4.GlobalsRel`, its textual copy on the entry side (`memInv_init_F4_*`,
`memF3_init_F4_*`), so a change to either breaks this. -/
theorem globalsInv_iff_globalsRel (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (s : St) :
    GlobalsInv μ q genv s ↔ Equiv.Ops.MemInvInitF4.GlobalsRel μ q genv s := Iff.rfl

/-- **The return's pop keeps `CalleeKeep4`** (`InvF4`'s 5th conjunct at `ret`, used by
`atTerm_step4`; the F4 analogue of `GlueF3.StackKept.pop`/`FixedKept.pop`): `popFrame` keeps the byte
store (`Mem.popFrame_eq_ok`), so no fragment byte appears, and it kills only the top frame's blocks
(`Mem.meta?_popFrame`), which are stack blocks (`Mem.Wf.owned`), so no global or constant block. The
state `s'` after the pop has the memory `mem'` and `s0`'s address table (`leaveU_ret_F1`). -/
theorem CalleeKeep4.pop {s0 s' : St} {mem mem' : Mem} (h : CalleeKeep4 s0 (s0.setMem mem))
    (hW : mem.Wf) (hp : mem.popFrame = .ok mem') (hm : s'.mem = mem')
    (ha : s'.addrs.globals = s0.addrs.globals) : CalleeKeep4 s0 s' := by
  obtain ⟨hF, -, hG⟩ := h
  obtain ⟨fr, frs, hf, -, -, -, hc, -⟩ := Mem.popFrame_eq_ok hp
  refine ⟨fun b o q j as hb => hF b o q j as ?_, ha, fun b k hk hg hl hh => ?_⟩
  · rw [hm] at hb
    simpa [StG.setMem, Mem.byteAt, hc] using hb
  · obtain ⟨k1, hk1, hkk, hl1, hh1⟩ := hG b k hk hg hl hh
    have hk1' : mem.meta? b = some k1 := hk1
    have hnot : b ∉ fr.blks := fun hin => by
      obtain ⟨k2, hk2, hs, -⟩ := hW.owned fr (by rw [hf]; exact List.mem_cons_self ..) b hin
      rw [hk1'] at hk2; cases hk2
      rcases hg with hg | hg <;> rw [← hkk, hs] at hg <;> cases hg
    refine ⟨k1, ?_, hkk, hl1, hh1⟩
    rw [hm, Mem.meta?_popFrame hf hp, hk1']
    simp [hnot]

/-- **Every heap block is logged** (`StepF3G`'s `logK` at F4): each aid of `μ` placed in a heap
block of `mem` (`malloc`'s) has an entry in the run
machine's log (`logAfterLib` adds it at the `malloc`, `LogExt` keeps it), and its block is visible,
has positive alignment and holds at least Vellvm's `μ.size aid` bytes. It is `RelF4.LiveF4`'s
`HeapLogged` conjunct (excused4_heap reads it); the callee's `ret` gives it at the returning
position, so the caller's resume rebuilds `LiveF4` with it. F3 takes `logK := fun _ _ _ => True`. -/
def HeapLogged (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ aid b base k fam, μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
    k.kind = .heap fam → (x.log aid).isSome = true ∧ k.hidden = false ∧ 0 < k.align ∧
      μ.size aid ≤ k.size

/-- **`ConstGlobals` at a return** (third part of `StepF3G`'s `logK` at F4, `HeapRetLog4`):
whatever state `y`'s
`ret` terminator ends in, every `.const` block of LLVM2Lean's memory `mem` after the pop that `μ`
(the callee's final map `μ'`) maps is a `constant` global's block of `q`, read in that state's
global environment. The callee can map new aids, and `CalleeKeep4`'s `GlobsKept`/`FixedKept` keep only
the old block records, so they do not exclude a new aid on a `.const` block. This conjunct does.
`keepG` (`CalleeKeep4 : St → St → Prop`) has no `μ'`, `q` or `genv`, so the conjunct sits in the
`μ'`-indexed `logK`, next to `RetMemInLogG`, which is stated the same way. `RelF4.atTerm_ret4`
discharges it from `AtTermF4`'s `ConstGlobals`: `popFrame` changes only `live`
(`constGlobals_popFrame`), an F4 `ret` runs from `st` to `st`, and `RunsTo.det` makes that the only
run. `RelF4.call_step4_def`'s resume reads it at the state `st2` its `RunsTo` premise ends in, whose
globals are the caller's `genv`. F3 and F3fr keep `logK := True`. -/
def RetConstGlobals (q : mcfg dtyp) (F : FTab) (μ : MemMap) (y : VPos) (mem : Mem) : Prop :=
  ∀ (v : dvalue) (st' : FusedS), RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
    ConstGlobals μ q (globals st') mem

/-- `ConstGlobals` survives `popFrame`: the pop marks the frame's blocks dead
(`Mem.meta?_popFrame`) and keeps every kind. -/
theorem constGlobals_popFrame {μ : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {m m' : Mem}
    (h : ConstGlobals μ q genv m) (hp : m.popFrame = .ok m') : ConstGlobals μ q genv m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro aid b r k hb hk hc
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hp] at hk
  obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.1 hk
  by_cases hm : b ∈ fr.blks
  · simp only [hm, if_true] at hc; exact h aid b r k0 hb hk0 hc
  · simp only [hm, if_false] at hc; exact h aid b r k0 hb hk0 hc

/-- `BlockSane4` survives `popFrame`: the pop marks the frame's blocks dead
(`Mem.meta?_popFrame`) and keeps every alignment, kind and visibility. -/
theorem blockSane4_popFrame {μ : MemMap} {m m' : Mem} (h : Equiv.Sim.BlockSane4.BlockSane4 μ m)
    (hp : m.popFrame = .ok m') : Equiv.Sim.BlockSane4.BlockSane4 μ m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro aid b base k hb hk
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hp] at hk
  obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.1 hk
  by_cases hm : b ∈ fr.blks
  · simp only [hm, if_true]; exact h aid b base k0 hb hk0
  · simp only [hm, if_false]; exact h aid b base k0 hb hk0

/-- **`StepF3G`'s `logK` at F4**: at the returning position `y`, every heap block is logged
(`HeapLogged`, LLVM2Lean's memory after the pop), `y`'s `ret` ends in a Vellvm memory whose
logged blocks hold only logged aids (`RetMemInLogG`), and every mapped `.const` block is a constant
global's (`RetConstGlobals`), and LLVM2Lean's memory after the pop has sane mapped blocks
(`BlockSane4`): `InvF4`'s 6th conjunct at the caller's resume).
F3 and F3fr keep `logK := True`. -/
def HeapRetLog4 (q : mcfg dtyp) (F : FTab) (μ : MemMap) (y : VPos) (mem : Mem) : Prop :=
  HeapLogged μ y mem ∧ RetMemInLogG q F y ∧ RetConstGlobals q F μ y mem ∧
    Equiv.Sim.BlockSane4.BlockSane4 μ mem

/-! ## One step -/

/-- **Declared callees pinned to their meaning**: the oracle
`X` with every call of a declaration (`Code.decl`, the library functions) replaced by LLVM2Lean's
`Module.call`. `R_F4`'s run clauses quantify over approximants `X` of `Module.call` (the glue's
fixpoint induction), but a library call (`malloc`, `free`, `llvm.mem*`, `puts`, `putchar`) is an
in-block step that the lock reads at its real meaning, so the clauses run under `declFix m X`.
At `X := Module.call {} m` it is the identity (`declFix_call`). -/
def declFix (m : Module) (X : CallTarget → M Ret) (c : CallTarget) : M Ret :=
  match c.code with
  | .decl _ => (haveI : Who := Who.main; Module.call {} m c)
  | _ => X c

/-- `declFix` at the real meaning of calls is the identity. -/
theorem declFix_call (m : Module) :
    declFix m (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m) := by
  funext c
  unfold declFix
  split <;> rfl

/-- **LLVM2Lean's entry segment, F4**: `GlueF1.entryL` with its block run under `declFix m X`
(`StepF3G`'s alternative 4 at `κ := declFix m`). -/
def entryL4 (m : Module) (o : Orc) (g : FnId) (fng : Func) (vs : List Val) (s1 : St) (n : Nat) :
    SegL :=
  { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (declFix m X) }

/-- `entryL4`'s rest is `entryL`'s (`declFix_call`). -/
theorem restL_entryL4 (m : Module) (o : Orc) (g : FnId) (fng : Func) (vs : List Val) (s1 : St)
    (n : Nat) :
    Equiv.Whole.GlueF1.restL m o (entryL4 m o g fng vs s1 n) =
      Equiv.Whole.GlueF1.restL m o (entryL m o g fng vs s1 n) := by
  unfold Equiv.Whole.GlueF1.restL entryL4
  simp only
  rw [declFix_call]

/-- `declFix` on a declaration's call. -/
@[simp] theorem declFix_decl (m : Module) (X : CallTarget → M Ret) (d : DeclId) (vs : List Val)
    (tys : List Ty) (site : FnAttrs) :
    declFix m X ⟨.decl d, vs, tys, site⟩ = (haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩) :=
  rfl

/-- `declFix` on a defined function's call. -/
@[simp] theorem declFix_fn (m : Module) (X : CallTarget → M Ret) (g : FnId) (vs : List Val)
    (tys : List Ty) (site : FnAttrs) :
    declFix m X ⟨.fn g, vs, tys, site⟩ = X ⟨.fn g, vs, tys, site⟩ :=
  rfl

section DeclFixInduct
open Lean.Order

/-- `declFix` is monotone in the oracle: a declaration's call is constant, others are `X`'s. -/
theorem declFix_mono (m : Module) {X Y : CallTarget → M Ret} (h : X ⊑ Y) : declFix m X ⊑ declFix m Y := by
  intro c
  unfold declFix
  split
  · exact PartialOrder.rel_refl
  · exact h c

/-- An approximant below the real meaning of calls stays below after `declFix`. -/
theorem declFix_le_call (m : Module) {X : CallTarget → M Ret}
    (h : X ⊑ (haveI : Who := Who.main; Module.call {} m)) :
    declFix m X ⊑ (haveI : Who := Who.main; Module.call {} m) := by
  have := declFix_mono m h
  rwa [declFix_call] at this

/-- **Fixpoint induction for LLVM2Lean's calls through `declFix`** (route C's glue lemma,
`callBig = lfp (Φ ∘ declFix)`): to prove an admissible `P` of `Module.call`, it suffices that `P`
passes from an approximant `X ⊑ Module.call` to the frame loop whose calls mean `declFix m X`.
`Module.call` is a fixpoint of `Φ ∘ declFix` (`declFix_call`) and below each of its prefixed
points (by `callBig_induct_le`: a declaration's call is already `Module.call`'s), so it is that
map's least fixpoint, and `Lean.Order.fix_induct` applies. This is the induction the glue's
divergence lemmas run when `R_F4`'s run clauses are stated under `declFix m X`. -/
theorem callBig_induct_declFix (m : Module) (P : (CallTarget → M Ret) → Prop) (hadm : admissible P)
    (h : ∀ X, X ⊑ (haveI : Who := Who.main; Module.call {} m) → P X →
      P (haveI : Who := Who.main;
        fun c => (sem {} m).init c >>= iter (bigStep (sem {} m) (declFix m X)))) :
    P (haveI : Who := Who.main; Module.call {} m) := by
  letI : Who := Who.main
  let C : CallTarget → M Ret := Module.call {} m
  let Ψ : (CallTarget → M Ret) → CallTarget → M Ret :=
    fun X c => (sem {} m).init c >>= iter (bigStep (sem {} m) (declFix m X))
  have hΨ : monotone Ψ := fun X Y hXY c =>
    MonoBind.bind_mono_right fun fr =>
      iter_mono_step (fun s' => bigStep_mono (sem {} m) (declFix_mono m hXY) s') fr
  have hC : Ψ C = C := by
    funext c
    show _ = callBig (sem {} m) c
    rw [callBig_unfold]
    show (sem {} m).init c >>= iter (bigStep (sem {} m) (declFix m C)) = _
    rw [show declFix m C = C from declFix_call m]
    rfl
  -- `fix Ψ ⊑ C`: `C` is a fixpoint of `Ψ`
  have hle1 : fix Ψ hΨ ⊑ C :=
    fix_induct hΨ (fun X => X ⊑ C) (fun _ hc hall => csup_le hc hall)
      fun X hX => by rw [← hC]; exact hΨ _ _ hX
  -- `C ⊑ fix Ψ`: by `callBig`'s own induction, a declaration's call being `C`'s
  have hle2 : C ⊑ fix Ψ hΨ := by
    show callBig (sem {} m) ⊑ _
    refine callBig_induct_le (sem {} m) (fun X => X ⊑ fix Ψ hΨ) (fun _ hc hall => csup_le hc hall) ?_
    intro X hXC hXL c
    rw [fix_eq hΨ]
    refine MonoBind.bind_mono_right fun fr => iter_mono_step (fun s' => bigStep_mono (sem {} m) ?_ s') fr
    intro c'
    unfold declFix
    split
    · exact hXC c'
    · exact hXL c'
  have hfix : fix Ψ hΨ = C := PartialOrder.rel_antisymm hle1 hle2
  show P C
  rw [← hfix]
  refine (fix_induct hΨ (fun X => P X ∧ X ⊑ C)
    (admissible_and _ _ hadm fun _ hc hall => csup_le hc hall)
    fun X ⟨hP, hX⟩ => ⟨h X hX hP, ?_⟩).1
  rw [← hC]; exact hΨ _ _ hX

/-- `callBig_induct_declFix` is `GlueF3.CallInduct` at `κ := declFix m`: the divergence lemmas
(`GlueF3.callL_divR_gen`, `GlueF3.runBM_divR_gen`) run under `declFix`. -/
theorem callInduct_declFix (m : Module) : Equiv.Whole.GlueF3.CallInduct m (declFix m) :=
  fun P hadm h => callBig_induct_declFix m P hadm h

end DeclFixInduct

/-- **A library call with output** (alternative 6). Vellvm's segment, from the position `x`, reaches
the call of the library function `ld` (`puts` or `putchar`, bound at `fv` in `F`), whose tree emits
`IO_stdout bs` and returns `v`; LLVM2Lean's calls the declaration `d` (`Decl.builtin?` the same
function), emitting `Event.out 1 (Equiv.V.bytes bs)` and returning `w`. Both resume related at some
`μ' ≥ μ`, at a position `x'` of the same frame that F4's run machine reaches from `x` (through the
`LibCallStep.io` step), so the glue keeps `Reach4 p F x'`. The call writes no memory; `μ'` and the
log's extension come from the call-free stretch before it, which `R_F4`'s block lock folds into
the step (`RelF4.stepF4_pre`, as `StepF3G`'s jump alternative 3). -/
def LibStep (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 st2 : FusedS)
      (ld : function_denotation) (bs : List Vellvm.Semantics.VellvmIntegers.int8) (v : dvalue)
      (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty) (site : FnAttrs) (w : Val)
      (s1 s2 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    -- Vellvm: the segment reaches the call, and the call emits `bs` and returns `v`
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
          (Vis (.inl1 (IO_stdout bs)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) ∧
    lookup_defn fv F = some ld ∧
    (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
    -- LLVM2Lean: the call of the built-in `d` emits the same bytes and returns `w`
    m.decls[d]? = some dc ∧
    (dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) ∧
    (∀ X, cl.run X = thenL ((haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1) (kL X)) ∧
    (haveI : Who := Who.main;
      (Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1 =
        .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) ∧
    -- the resumed pair is related, with fewer calls left, at a position after the call, in the
    -- same frame (`x'.callers = x.callers`, log extended), at some `μ' ≥ μ`: the call itself writes
    -- no memory, but the call-free stretch before it may `alloca`/`malloc` (`RelF4.stepF4_pre`)
    ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      ∃ n < cl.fuel, R μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }

/-- **UB inside a library call, F4**.
`StepF3G`'s alternative 2 (UB on both sides) for runners that also have the
call-UB law (`VInstr.CallUbLaw`): Vellvm's UB raised by a library body behind a call event (`puts`
reading past its string's object in `i8_str_index`, `putchar` of `poison`). `MemUbLaw`/`IntrUbLaw`
and `Runner.call`/`LibCallLaw` constrain only memory events and returning calls, so alternative 2
does not cover it (a runner equal to `VRun` except at UB-raising calls is a counter-model, as
`not_memUbLaw_swap`). The glue's runners have the law (`callUbLaw_rK`, `callUbLaw_main`), so it adds
no premise to `equiv_F4`. F4-only: `StepF3G` (shared with F3/F3fr) is unchanged. -/
def CallUb4 (F : FTab) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r →
      IntrUbLaw r → CallUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))

/-- **One step of a related pair of segments, F4.** `GlueF3.StepF3G`, F3's alternatives 1-5
generic in the run machine, over F4's machine (`VSteps4 q F`/`VStep4 q F`), so F4 follows every
change to F3's step (the invariants carried at a return and a resume: `MemInv`, `SizeBound`,
`PtrFragCanon`). F3's alternative 5 there is `ExcusedVG` (F3's `Bad` along F4's machine). F4 adds:
an excused Vellvm segment `ExcusedV4 q F x cv` (5'; `Bad4`: F3's `Bad`, a store to a constant,
a `malloc` over the budget, a non-`i8` byte read by `puts`), a library call with output
(`LibStep`, 6), an excused LLVM2Lean library failure the oracle chooses (`ExcusedL4`, 7) and UB
inside a library call on both sides (`CallUb4`, 8; terminal, as alternative 2).
There is no exhaustion alternative: a `malloc` breaking `MallocBound` is `ExcusedV4`'s
`MallocBoundFails`, an `alloca` breaking `MemBound` is F3's `MemBoundFails`, both Vellvm-side.
`malloc`, `free` and the memory intrinsics are in-block code steps
(`LibCallStep.intr`).

The e1ok glue reads `StepF4` through F4's own copy `EndsF4`/`EndsF4.sem`/`NoEndF4` (not
`GlueF3.EndsF3`), whose jump/call segments `jumpL4`/`entryL4` run under `declFix m`, i.e. at
alternatives 1-5's `κ`. `Ss := VSteps4 q F` is transitive
and contains `S1 := VStep4 q F` (`VSteps4.trans`/`VSteps4.single`). The `κ`-generic
`GlueF3.EndsF3`/`NoEndF3`/`noEndF3_step`/`DivStepLr` have the `declFix` instances
`noEndF3_step_F4`/`runBM_divR_F4` below, with `hκ := declFix_call m` and `callInduct_declFix`
(silent divergence only; divergence with output is `noEndF4_div`). -/
def StepF4 (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  -- 1-5. F3's step over F4's machine; `logK := HeapRetLog4 q F` (`HeapLogged` and `RetMemInLogG`
  -- at the callee's returning position)
  StepF3G (VSteps4 q F) (VStep4 q F) F m o R μ x cv cl (declFix m) CalleeKeep4Os (HeapRetLog4 q F) ∨
  -- 5'. excused: from `x`, Vellvm's run reaches an instruction that violates F4's run hypotheses
  ExcusedV4 q F x cv ∨
  -- 6. a library call with output
  LibStep q F m o R μ x cv cl ∨
  -- 7. an LLVM2Lean library failure chosen by the oracle (D-0047)
  ExcusedL4 o cl ∨
  -- 8. UB inside a library call, on both sides (runners with the call-UB law)
  CallUb4 F cv cl

/-! ## F3's divergence machinery at `κ := declFix m` -/

/-- **`noEndF3_step` over F4's machine**: a related pair that
does not end, whose relation steps by `StepF3G` at `κ := declFix m` (`StepF4`'s first disjunct),
steps on both sides, and LLVM2Lean's step is a `DivStepLr` at `κ := declFix m`. -/
theorem noEndF3_step_F4 {q : mcfg dtyp} (F : FTab) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF3G (VSteps4 q F) (VStep4 q F) F m o R μ x cv cl (declFix m) CalleeKeep4Os (HeapRetLog4 q F))
    (hPs : ∀ {a b}, P a → VSteps4 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3.ExcusedVG (VSteps4 q F) F a cv)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : Equiv.Whole.GlueF3.NoEndF3 (VSteps4 q F) (VStep4 q F) F m o R P μ x cv cl (declFix m) CalleeKeep4Os (HeapRetLog4 q F)) :
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ μ' x' cv' cl' K',
      Equiv.Whole.GlueF3.NoEndF3 (VSteps4 q F) (VStep4 q F) F m o R P μ' x' cv' cl' (declFix m) CalleeKeep4Os (HeapRetLog4 q F) ∧
      TauTo (Equiv.Whole.GlueF1.tv F cv K) (ITree.Tau (Equiv.Whole.GlueF1.tv F cv' K'))) ∧
    Equiv.Whole.GlueF3.DivStepLr m o
      (fun cl => ∃ μ x cv, Equiv.Whole.GlueF3.NoEndF3 (VSteps4 q F) (VStep4 q F) F m o R P μ x cv cl
        (declFix m) CalleeKeep4Os (HeapRetLog4 q F)) cl (declFix m) :=
  Equiv.Whole.GlueF3.noEndF3_step (Ss := VSteps4 q F) (S1 := VStep4 q F) VSteps4.trans VSteps4.single
    F m o R P
    (declFix_call m) hR hPs hPx h

/-- **LLVM2Lean's block loop diverges silently, F4** (`GlueF3.runBM_divR_gen` at `κ := declFix m`). -/
theorem runBM_divR_F4 (m : Module) (o : Orc) (D : SegL → Prop)
    (hD : ∀ cl, D cl → Equiv.Whole.GlueF3.DivStepLr m o D cl (declFix m))
    {f : FnId} {fn : Func} {j : Label × Env} {s : St} {cl : SegL} (hcl : D cl) (hf : cl.f = f)
    (hfn : cl.fn = fn) (hrun : cl.run = fun X => blockL m o f fn j s (declFix m X)) :
    (haveI : Who := Who.main; (runBM (fnBody {} m (Module.call {} m) f fn) j).run o s) = .div Str.empty :=
  Equiv.Whole.GlueF3.runBM_divR_gen m o D (callInduct_declFix m) (declFix_call m) hD hcl hf hfn hrun

/-! ## The glue's runners have the library-call law -/

/-- The glue's runner of a callee body (`GlueF1.rK`) has the library-call law
(`VInstr.LibCallLaw`), so `LibStep`'s and `LibCallStep.io`'s premise adds none to `equiv_F4`. -/
theorem libCallLaw_rK (F : FTab) {T : Type} (K : exc ⊕ dvalue → CFGtop T) :
    LibCallLaw (Equiv.Whole.GlueF1.rK F K) :=
  LibCallLaw.exc (libCallLaw_VRunner (mcfg_ctx F) T) K

/-- The runner of `@main`'s body (`bindRunner` with `mainK`, under `run_exc`) has the library-call
law. -/
theorem libCallLaw_main (F : FTab) {A : Type} (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    LibCallLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  LibCallLaw.exc (LibCallLaw.bind (libCallLaw_VRunner (mcfg_ctx F) _) mainK) K

/-- The glue's runner of a callee body (`GlueF1.rK`) has the call-UB law (`VInstr.CallUbLaw`), so
`CallUb4`'s premise adds none to `equiv_F4`. -/
theorem callUbLaw_rK (F : FTab) {T : Type} (K : exc ⊕ dvalue → CFGtop T) :
    CallUbLaw (Equiv.Whole.GlueF1.rK F K) :=
  CallUbLaw.exc (callUbLaw_VRunner (mcfg_ctx F) T) K

/-- The runner of `@main`'s body has the call-UB law. -/
theorem callUbLaw_main (F : FTab) {A : Type} (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    CallUbLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  CallUbLaw.exc (CallUbLaw.bind (callUbLaw_VRunner (mcfg_ctx F) _) mainK) K

/-! ## Ends and divergence with output (G2)

`OutTo` is `TauTo` that may also emit `IO_stdout`; `EndsF4`/`SemF4` are `GlueF3`'s `EndsF3`/`SemF3`
with the output written on the way (library calls through `LibStep`). -/

section G2
open Equiv.Whole.GlueF1 (tv tv_eq rK rK_ret rK_jump rK_call rK_resume restL restL_blockL callee_enter DivV)
open Equiv.Whole.GlueF3 (LogMatch StackLogged AlignInv StackKept FixedKept callL_eqR ArgsOKrP DivStepLr runBM_divR)

theorem Out.append_assoc' (a b c : Out) : a ++ b ++ c = a ++ (b ++ c) := by
  show Out.append (Out.append a b) c = Out.append a (Out.append b c)
  unfold Out.append; rw [List.append_assoc, List.append_assoc]

@[simp] theorem Out.append_empty' (a : Out) : a ++ ({} : Out) = a := by
  show Out.append a {} = a
  unfold Out.append; simp

inductive OutTo {X : Type} : MCFGbot X → Out → MCFGbot X → Prop where
  | refl (t : MCFGbot X) : OutTo t {} t
  | tau {t u : MCFGbot X} {w : Out} : OutTo t w u → OutTo (Tau t) w u
  | out {bs : List Vellvm.Semantics.VellvmIntegers.int8} {k : Unit → MCFGbot X} {w : Out}
      {u : MCFGbot X} : OutTo (k ()) w u → OutTo (Vis (.inl1 (IO_stdout bs)) k) ({ out := V.bytes bs } ++ w) u

theorem OutTo.of_TauTo {X : Type} {t u : MCFGbot X} (h : TauTo t u) : OutTo t {} u := by
  induction h with
  | refl => exact .refl _
  | tau _ ih => exact .tau ih

theorem OutTo.trans {X : Type} {t u v : MCFGbot X} {w1 w2 : Out} (h1 : OutTo t w1 u)
    (h2 : OutTo u w2 v) : OutTo t (w1 ++ w2) v := by
  induction h1 with
  | refl => simpa using h2
  | tau _ ih => exact .tau (ih h2)
  | out _ ih => rw [Out.append_assoc']; exact .out (ih h2)

theorem OutTo.pre {X : Type} {t u v : MCFGbot X} {w : Out} (h1 : TauTo t u) (h2 : OutTo u w v) :
    OutTo t w v := by simpa using (OutTo.of_TauTo h1).trans h2

theorem OutTo.post {X : Type} {t u v : MCFGbot X} {w : Out} (h1 : OutTo t w u) (h2 : TauTo u v) :
    OutTo t w v := by simpa using h1.trans (OutTo.of_TauTo h2)

theorem OutTo.bind_left {X Y : Type} {t u : MCFGbot X} {w : Out} (h : OutTo t w u)
    (k : X → MCFGbot Y) : OutTo (ITree.bind t k) w (ITree.bind u k) := by
  induction h with
  | refl => exact .refl _
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | out _ ih => rw [bind_vis]; exact .out ih

theorem ObsV_OutTo {t u : V.Tree} {w : Out} (h : OutTo t w u) {o : Out} {e : End dvalue}
    (hu : ObsV u (.fin o e)) : ObsV t (.fin (w ++ o) e) := by
  induction h with
  | refl => simpa using hu
  | tau _ ih => exact (ObsV_Tau _ _ _).mpr (ih hu)
  | out _ ih => exact (ObsV_Vis_stdout _ _ _ _).mpr ⟨_, Out.append_assoc' _ _ _, ih hu⟩

theorem L.events_append {l1 : List Event} {o1 : Out} (h : L.events l1 = (o1, none))
    (l2 : List Event) : L.events (l1 ++ l2) = (o1 ++ (L.events l2).1, (L.events l2).2) := by
  induction l1 generalizing o1 with
  | nil => simp [L.events] at h; subst h; simp
  | cons e l ih =>
    simp only [L.events] at h
    simp only [List.cons_append, L.events]
    split at h
    · cases h
    · rename_i w hw
      have hl : L.events l = ((L.events l).1, none) := by
        have := congrArg Prod.snd h; simp only at this; rw [← this]
      rw [ih hl]
      have h1 := congrArg Prod.fst h; simp only at h1
      simp only [← h1, Out.append_assoc']

/-- The finite outcomes of a related pair, F4: `GlueF3.ResF3` with the output `wo` written on the way. -/
inductive ResF4 where
  | ret (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos) (wo : Out)
  | ub (msg : string) (msg' : String) (s' : St) (wo : Out)

/-- `res` after first writing `w`. -/
def ResF4.pre (w : Out) : ResF4 → ResF4
  | .ret v w' st' s' μ' y wo => .ret v w' st' s' μ' y (w ++ wo)
  | .ub msg msg' s' wo => .ub msg msg' s' (w ++ wo)

/-- `jump` of LLVM2Lean's segment under `declFix` (`StepF3G`'s alternative 3 at `κ := declFix m`). -/
abbrev jumpL4 (m : Module) (o : Orc) (cl : SegL) (j' : Label × Env) (s' : St) (n : Nat) : SegL :=
  { cl with run := fun X => blockL m o cl.f cl.fn j' s' (declFix m X), fuel := n }

theorem restL_jumpL4 (m : Module) (o : Orc) (cl : SegL) (j' : Label × Env) (s' : St) (n : Nat) :
    restL m o (jumpL4 m o cl j' s' n) = restL m o { cl with run := blockL m o cl.f cl.fn j' s', fuel := n } := by
  unfold restL jumpL4
  simp only
  rw [declFix_call]

/-- **A related pair that ends**, F4: `GlueF3.EndsF3` over `StepF4`'s alternatives 1-4 and 6 (jumps
under `declFix`, calls entering at `entryL4`, and library calls with output, `LibStep`). -/
inductive EndsF4 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc) :
    MemMap → VPos → SegV → SegL → ResF4 → Prop
  | ret {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS}
      {s' : St} {μ' : MemMap} {y : VPos} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) →
      Glue.RetFrame cv.s0 st' → st'.2.2 = cv.s0.2.2 →
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      FrameBack cl.s0 s' → μ.Le μ' → ValRel μ'.ι cv.dt v w →
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) →
      StackKept cl.s0.mem s'.mem → FixedKept cl.s0.mem s'.mem → CalleeKeep4Os cl.s0 s' →
      s'.accessFree = true →
      VSteps4 q F x y → y.callers = x.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
      Equiv.Whole.RunHypF3.LogExt x.log y.log → LogMatch μ' y s'.mem → StackLogged μ' y s'.mem →
      (AlignInv μ' y s'.mem ∧ HeapRetLog4 q F μ' y s'.mem) → EndsF4 q F m o μ x cv cl (.ret v w st' s' μ' y {})
  | ub {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {msg : string} {msg' : String} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        CallUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) →
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) →
      EndsF4 q F m o μ x cv cl (.ub msg msg' s' {})
  | jump {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {tgt : block_id} {b : block dtyp}
      {st' : FusedS} {j' : Label × Env} {s' : St} {n : Nat} {res : ResF4} :
      RM.find tgt cv.bmap = some b →
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) →
      (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) → μ.Le μ' →
      VSteps4 q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF4 q F m o μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res →
      EndsF4 q F m o μ x cv cl res
  | callRet {μ μ1 μ' : MemMap} {x x1 y x2 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n n' : Nat} {v : dvalue} {w : Val} {st2 : FusedS} {s2 : St}
      {fm : Vellvm.Semantics.Implementations.Memory.Frame} {wc : Out} {res : ResF4} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).1 = [] →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → VSteps4 q F x x1 → x1.callers.length = x.callers.length + 1 →
      Equiv.Whole.RunHypF3.LogExt x.log x1.log →
      EndsF4 q F m o μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ret v w st2 s2 μ' y wc) →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      VStep4 q F y x2 → x2.callers = x.callers → Equiv.Whole.RunHypF3.LogExt y.log x2.log →
      EndsF4 q F m o μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res →
      EndsF4 q F m o μ x cv cl (res.pre wc)
  | callUB {μ μ1 : MemMap} {x x1 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {msg : string} {msg' : String} {s2 : St} {wc : Out} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → VSteps4 q F x x1 →
      EndsF4 q F m o μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ub msg msg' s2 wc) →
      EndsF4 q F m o μ x cv cl (.ub msg msg' s2 wc)
  | lib {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv} {fv : dvalue}
      {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 st2 : FusedS}
      {bs : List Vellvm.Semantics.VellvmIntegers.int8} {v : dvalue}
      {d : DeclId} {vs : List Val} {tys : List Ty} {site : FnAttrs} {w : Val} {s1 s2 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {res : ResF4} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
        ∃ k' : Unit → MCFGbot O,
          TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
            (Vis (.inl1 (IO_stdout bs)) k') ∧
          TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) →
      (∀ X, cl.run X = thenL ((haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1) (kL X)) →
      (haveI : Who := Who.main;
        (Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1 =
          .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) →
      μ.Le μ' → VSteps4 q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF4 q F m o μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } res →
      EndsF4 q F m o μ x cv cl (res.pre { out := Equiv.V.bytes bs })

/-- What an ending pair means on both sides, F4: `GlueF3.SemF3`, with the output `wo` written by
both sides on the way (`OutTo` on Vellvm's side, the events of LLVM2Lean's trace). -/
def SemF4 (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : ResF4 → Prop
  | .ret v w st' s' μ' y wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (VRun (mcfg_ctx F) (K (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∃ l, restL m o cl = .ret l (.ok (.ret w), s') ∧ L.events l = (wo, none)) ∧ FrameBack cl.s0 s' ∧
    μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧ StackKept cl.s0.mem s'.mem ∧
    FixedKept cl.s0.mem s'.mem ∧ CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
    VSteps4 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
    (AlignInv μ' y s'.mem ∧ HeapRetLog4 q F μ' y s'.mem)
  | .ub msg msg' s' wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (raiseUB msg)) ∧
    ∃ l, restL m o cl = .ret l (.error (.ub msg'), s') ∧ L.events l = (wo, none)


/-- LLVM2Lean's rest after a call that returns `r` after the events `l`: the events, then the rest of
the caller. -/
theorem restL_thenL (m : Module) (o : Orc) {cl : SegL} {l : List Event} {r : Ret} {s2 : St}
    {A : (CallTarget → M Ret) → FVM.T Event (Except Outcome Ret × St)}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hL : ∀ X, cl.run X = thenL (A X) (kL X))
    (hA : A (haveI : Who := Who.main; Module.call {} m) = .ret l (.ok r, s2)) (n : Nat) :
    restL m o cl = T.prepend l (restL m o { cl with run := fun X => kL X r s2, fuel := n }) := by
  unfold restL; rw [hL, thenL, hA, T.ret_bind, T.prepend_bind]

/-- `restL` after events `l₁` and a run that ends after `l₂`. -/
theorem events_prepend {l1 l2 : List Event} {o1 o2 : Out} {r : Except Outcome Ret × St}
    {t : FVM.T Event (Except Outcome Ret × St)} (h1 : L.events l1 = (o1, none))
    (ht : t = .ret l2 r) (h2 : L.events l2 = (o2, none)) :
    ∃ l, T.prepend l1 t = .ret l r ∧ L.events l = (o1 ++ o2, none) :=
  ⟨l1 ++ l2, by rw [ht]; rfl, by rw [L.events_append h1, h2]⟩

theorem events_out1 (b : List UInt8) : L.events [Event.out 1 b] = ({ out := b }, none) := by
  simp only [L.events, L.event, Out.append_empty']

/-- **Soundness of `EndsF4`** (`GlueF3.EndsF3.sem` with output). -/
theorem EndsF4.sem {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {res : ResF4}
    (h : EndsF4 q F m o μ x cv cl res) : SemF4 F m o q μ x cv cl res := by
  induction h with
  | ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI =>
    refine ⟨fun K => ?_, hRF, hgl, ⟨[], ?_, rfl⟩, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI⟩
    · rw [tv_eq]; refine OutTo.of_TauTo ((hV (rK F K) rfl _).trans (.of_eq ?_)); exact rK_ret F K _ _ _ _ _
    · unfold restL; rw [hL]; rfl
  | ub hV hL =>
    refine ⟨fun K => ?_, [], ?_, rfl⟩
    · rw [tv_eq]
      exact OutTo.of_TauTo (hV (rK F K) rfl (Equiv.Whole.GlueF3.memUbLaw_rK F K)
        (Equiv.Whole.GlueF3.intrUbLaw_rK F K) (callUbLaw_rK F K) _)
    · unfold restL; rw [hL]; rfl
  | @jump μ μ' x x' cv cl tgt b st' j' s' n res hb hV hL hle hxx hxc hxl _ ih =>
    have hrest : restL m o cl = restL m o (jumpL4 m o cl j' s' n) := by
      rw [restL_jumpL4, restL_blockL]; unfold restL; rw [hL]; simp only [T.ret_bind, T.prepend_nil]; rfl
    have hVj : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)) (w : Out),
        OutTo (tv F (jumpV cv tgt b st') K) w t → OutTo (tv F cv K) w t := by
      intro T K t w ht
      rw [tv_eq]
      refine OutTo.pre (hV (rK F K) rfl _) ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau ht
    cases res with
    | ret v w st2 s2 μ2 y wo =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hRF, hgl, hrest ▸ hL', hFB, hle.trans hle', hval, hMI, hSK,
        hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s2 wo =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hrest ▸ hL'⟩
  | @callRet μ μ1 μ' x x1 y x2 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n n' v w st2 s2
      fm wc res hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 _ hxl1 _ hfm hyx2 hx2c
      hyl2 _ ihc ih =>
    obtain ⟨hVc, ⟨⟨fm', hfm'⟩, hls⟩, -, ⟨lc, hLc, hEc⟩, -, hlec, -, -, -, -, -, -, hx1y, -, -, -, hl1y, -, -, -⟩ := ihc
    have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.ok (.ret w), s2) := by
      rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
    have hrest := restL_thenL m o (cl := cl) hL hcall n'
    have hVc' : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
        OutTo (tv F cv K) wc (ITree.Tau (tv F { cv with seg := kV (.inr v), st := retSt st1 st2 fm } K)) := by
      intro T K
      rw [tv_eq]
      refine OutTo.pre (hV (rK F K) rfl _) ?_
      rw [rK_call]
      refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
        (OutTo.post (hVc _) ?_))
      refine (Run_retK (VRunner (mcfg_ctx F) T) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans (.of_eq ?_)
      exact rK_resume F K cv kV (.inr v) _
    have hxx2 : VSteps4 q F x x2 := hxx1.trans (hx1y.trans (VSteps4.single hyx2))
    cases res with
    | ret v' w' st' s' μ2 y' wo =>
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hRF, hgl,
        hrest ▸ events_prepend hEc hL' hE', hFB,
        hle1.trans (hlec.trans hle'), hval, hMI, hSK, hFK, hKG, hAF, hxx2.trans hxy, hyc.trans hx2c, hyt, hrt,
        (hxl1.trans (hl1y.trans hyl2)).trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hrest ▸ events_prepend hEc hL' hE'⟩
  | @callUB μ μ1 x x1 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n msg msg' s2 wc
      hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL _ _ _ ihc =>
    obtain ⟨hVc, lc, hLc, hEc⟩ := ihc
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]
      refine OutTo.pre (hV (rK F K) rfl _) ?_
      rw [rK_call]
      exact .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _) (hVc _))
    · have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.error (.ub msg'), s2) := by
        rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
      refine ⟨lc, ?_, hEc⟩
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_ret, List.append_nil]
      show T.prepend lc (T.ret [] _) = _
      rw [T.prepend_ret, List.append_nil]
  | @lib μ μ' x x' cv cl dt' cc fv args kV st1 st2 bs v d vs tys site w s1 s2 kL n res hV hL hcall hle hxx
      hxc hxl _ ih =>
    have hrest := restL_thenL m o (cl := cl) hL hcall n
    have hVl : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)) (wo : Out),
        OutTo (tv F { cv with seg := kV (.inr v), st := st2 } K) wo t →
        OutTo (tv F cv K) ({ out := Equiv.V.bytes bs } ++ wo) t := by
      intro T K t wo ht
      obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) rfl (libCallLaw_rK F K) _
      rw [tv_eq]
      refine OutTo.pre (h1.trans h2) (.out (OutTo.pre h3 ?_))
      rw [tv_eq] at ht; exact ht
    cases res with
    | ret v' w' st' s' μ2 y wo =>
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hRF, hgl, hrest ▸ events_prepend (events_out1 _) hL' hE', hFB,
        hle.trans hle', hval, hMI, hSK, hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE,
        hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hrest ▸ events_prepend (events_out1 _) hL' hE'⟩


/-! ### Pairs that never end (G2) and their divergence with output (G3) -/

/-- **A related pair that does not end**, F4 (`GlueF3.NoEndF3` over `EndsF4`), at a position
satisfying `P` (`Reach4 p F` in the glue). -/
def NoEndF4 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  R μ x cv cl ∧ P x ∧ ¬ ∃ res, EndsF4 q F m o μ x cv cl res

/-- F3's excused alternative along F4's machine (`StepF3G`'s alternative 5 inside `StepF4`) is
F4's (`Bad4`'s first disjunct), so `runHypF4_not_excused` refutes both. -/
theorem excusedVG_excusedV4 {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : Equiv.Whole.RunHypF3.ExcusedVG (VSteps4 q F) F x cv) : ExcusedV4 q F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, hxy, hs, .inl (bad_withLogG hb)⟩



end G2

/-! ## G3: divergence with output, Vellvm side

Pieces of `GlueF4.noEndF4_div`. `ObsV_div_of_chain`: a tree at the start of an infinite chain of
productive `OutTo`s (each crossing at least one node) diverges, with an output chain cofinal with
the chain's (every chain prefix is reached exactly, every output prefix is below a chain prefix). -/

namespace G3
open ITree Vellvm.Semantics.LLVMEvents Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
attribute [local instance] IPZ IPZTheory

set_option autoImplicit false

/-- A productive `OutTo`: at least one node (a `Tau` or an `IO_stdout`) is crossed. -/
inductive OutToP {X : Type} : MCFGbot X → Out → MCFGbot X → Prop where
  | tau {t u : MCFGbot X} {w : Out} : OutTo t w u → OutToP (Tau t) w u
  | out {bs : List Vellvm.Semantics.VellvmIntegers.int8} {k : Unit → MCFGbot X} {w : Out}
      {u : MCFGbot X} :
      OutTo (k ()) w u → OutToP (Vis (.inl1 (IO_stdout bs)) k) ({ out := V.bytes bs } ++ w) u

theorem OutToP.toOutTo {X : Type} {t u : MCFGbot X} {w : Out} (h : OutToP t w u) : OutTo t w u := by
  cases h with
  | tau h => exact .tau h
  | out h => exact .out h

/-- An `OutTo` that ends at a `Tau` is productive up to under the `Tau`. -/
theorem OutToP.of_tau {X : Type} {t u : MCFGbot X} {w : Out} (h : OutTo t w (Tau u)) :
    OutToP t w u := by
  generalize hv : Tau u = v at h
  induction h with
  | refl t => subst hv; exact .tau (.refl _)
  | tau _ ih => exact .tau (ih hv).toOutTo
  | out _ ih => exact .out (ih hv).toOutTo

theorem OutToP.pre {X : Type} {t u v : MCFGbot X} {w : Out} (h1 : TauTo t u) (h2 : OutToP u w v) :
    OutToP t w v := by
  induction h1 with
  | refl => exact h2
  | tau _ ih => exact .tau (ih h2).toOutTo

theorem OutToP.bind_left {X Y : Type} {t u : MCFGbot X} {w : Out} (h : OutToP t w u)
    (k : X → MCFGbot Y) : OutToP (ITree.bind t k) w (ITree.bind u k) := by
  cases h with
  | tau h => rw [bind_tau]; exact .tau (h.bind_left k)
  | out h => rw [bind_vis]; exact .out (h.bind_left k)

/-- The first node of a productive `OutTo`: what it writes, and the rest. -/
theorem OutToP.node {t u : V.Tree} {w : Out} (h : OutToP t w u) :
    ∃ w0 t' w1, V.node t = .inl (w0, t') ∧ OutTo t' w1 u ∧ w = w0 ++ w1 := by
  cases h with
  | tau h => exact ⟨{}, _, _, V.node_Tau _, h, by simp⟩
  | out h => exact ⟨_, _, _, by simp [V.node, observe_Vis], h, rfl⟩

/-- An `OutTo` is either empty-and-equal or productive. -/
theorem OutTo.cases_p {t u : V.Tree} {w : Out} (h : OutTo t w u) :
    (t = u ∧ w = {}) ∨ OutToP t w u := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | tau h => exact .inr (.tau h)
  | out h => exact .inr (.out h)


/-- `OutTo` with its number of nodes. -/
inductive OutToL : Nat → V.Tree → Out → V.Tree → Prop where
  | refl (t : V.Tree) : OutToL 0 t {} t
  | tau {n : Nat} {t u : V.Tree} {w : Out} : OutToL n t w u → OutToL (n + 1) (Tau t) w u
  | out {n : Nat} {bs : List Vellvm.Semantics.VellvmIntegers.int8} {k : Unit → V.Tree} {w : Out}
      {u : V.Tree} : OutToL n (k ()) w u →
      OutToL (n + 1) (Vis (.inl1 (IO_stdout bs)) k) ({ out := V.bytes bs } ++ w) u

theorem outTo_toL {t u : V.Tree} {w : Out} (h : OutTo t w u) : ∃ n, OutToL n t w u := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tau _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .tau h⟩
  | out _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .out h⟩

theorem OutToL.zero {t u : V.Tree} {w : Out} (h : OutToL 0 t w u) : t = u ∧ w = {} := by
  cases h; exact ⟨rfl, rfl⟩

theorem OutToL.succ_node {n : Nat} {t u : V.Tree} {w : Out} (h : OutToL (n + 1) t w u) :
    ∃ w0 t' w1, V.node t = .inl (w0, t') ∧ OutToL n t' w1 u ∧ w = w0 ++ w1 := by
  cases h with
  | tau h => exact ⟨{}, _, _, V.node_Tau _, h, by simp⟩
  | out h => exact ⟨_, _, _, by simp [V.node, observe_Vis], h, rfl⟩

theorem OutToP.nodeL {t u : V.Tree} {w : Out} (h : OutToP t w u) :
    ∃ w0 t' w1 n, V.node t = .inl (w0, t') ∧ OutToL n t' w1 u ∧ w = w0 ++ w1 := by
  obtain ⟨w0, t', w1, hn, ho, hw⟩ := h.node
  obtain ⟨n, hl⟩ := outTo_toL ho
  exact ⟨w0, t', w1, n, hn, hl, hw⟩

/-- A position of the walk along a productive chain: tree `t`, heading for `T i`, with `w` left to
write in `n` nodes. -/
structure WPos where
  t : V.Tree
  i : Nat
  w : Out
  n : Nat

section Walk
variable (T : Nat → V.Tree) (W : Nat → Out) (hT : ∀ i, OutToP (T i) (W i) (T (i + 1)))

def WInv (s : WPos) : Prop := OutToL s.n s.t s.w (T s.i)

/-- One node of the walk. -/
def WStep (W : Nat → Out) (s : WPos) (w0 : Out) (s' : WPos) : Prop :=
  V.node s.t = .inl (w0, s'.t) ∧
  (s.n = 0 → s'.i = s.i + 1 ∧ w0 ++ s'.w = W s.i) ∧
  (0 < s.n → s'.i = s.i ∧ s'.n < s.n ∧ w0 ++ s'.w = s.w)

theorem winv_zero {s : WPos} (h : WInv T s) (hz : s.n = 0) : s.w = {} := by
  unfold WInv at h; rw [hz] at h; exact h.zero.2

include hT in
theorem wstep_ex (s : WPos) (h : WInv T s) : ∃ w0 s', WInv T s' ∧ WStep W s w0 s' := by
  unfold WInv at h
  cases hn : s.n with
  | zero =>
    rw [hn] at h
    obtain ⟨e1, e2⟩ := h.zero
    obtain ⟨w0, t', w1, n, hnode, hl, hw⟩ := (hT s.i).nodeL
    exact ⟨w0, ⟨t', s.i + 1, w1, n⟩, hl, e1 ▸ hnode, fun _ => ⟨rfl, hw.symm⟩, fun h => absurd hn (by omega)⟩
  | succ n =>
    rw [hn] at h
    obtain ⟨w0, t', w1, hnode, hl, hw⟩ := h.succ_node
    exact ⟨w0, ⟨t', s.i, w1, n⟩, hl, hnode, fun h => absurd h (by omega),
      fun _ => ⟨rfl, by show n < s.n; omega, hw.symm⟩⟩

noncomputable def wnext (s : {s : WPos // WInv T s}) : {s : WPos // WInv T s} × Out :=
  let h := wstep_ex T W hT s.1 s.2
  (⟨Classical.choose (Classical.choose_spec h), (Classical.choose_spec (Classical.choose_spec h)).1⟩,
    Classical.choose h)

theorem wnext_spec (s : {s : WPos // WInv T s}) :
    WStep W s.1 (wnext T W hT s).2 (wnext T W hT s).1.1 :=
  (Classical.choose_spec (Classical.choose_spec (wstep_ex T W hT s.1 s.2))).2

noncomputable def wseq (s0 : {s : WPos // WInv T s}) : Nat → {s : WPos // WInv T s}
  | 0 => s0
  | k + 1 => (wnext T W hT (wseq s0 k)).1

end Walk

theorem Out.append_assoc'' (a b c : Out) : a ++ b ++ c = a ++ (b ++ c) := Equiv.Out.append_assoc a b c

/-- **Divergence with output along a productive chain** (G3's Vellvm side): the tree at the start
of a chain of productive `OutTo`s diverges, and its output chain is cofinal with the chain's. -/
theorem ObsV_div_of_chain (T : Nat → V.Tree) (W : Nat → Out)
    (hT : ∀ i, OutToP (T i) (W i) (T (i + 1))) :
    ∃ ws : Nat → Out, ObsV (T 0) (.div fun k => .ok (V.pathOut ws k)) ∧
      (∀ i, ∃ k, V.pathOut ws k = V.pathOut W i) ∧
      (∀ k, ∃ i, (V.pathOut ws k).Prefix (V.pathOut W i)) := by
  let s0 : {s : WPos // WInv T s} := ⟨⟨T 0, 0, {}, 0⟩, .refl _⟩
  let sq := wseq T W hT s0
  let ws : Nat → Out := fun k => (wnext T W hT (sq k)).2
  have hsq : ∀ k, sq (k + 1) = (wnext T W hT (sq k)).1 := fun _ => rfl
  -- the accounting invariant
  have hacc : ∀ k, V.pathOut ws k ++ (sq k).1.w = V.pathOut W (sq k).1.i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨-, h0, h1⟩ := wnext_spec T W hT (sq k)
      rw [hsq]
      show V.pathOut ws k ++ ws k ++ _ = _
      rcases Nat.eq_zero_or_pos (sq k).1.n with hz | hp
      · obtain ⟨hi, hw⟩ := h0 hz
        have hw0 : (sq k).1.w = {} := winv_zero T (sq k).2 hz
        rw [hi, Out.append_assoc'', hw, V.pathOut, ← ih, hw0, Equiv.Out.append_nil]
      · obtain ⟨hi, -, hw⟩ := h1 hp
        rw [hi, Out.append_assoc'', hw, ih]
  refine ⟨ws, ObsV.div (fun k => (sq k).1.t) ws rfl fun k => ?_, ?_, fun k => ⟨(sq k).1.i, ?_⟩⟩
  · rw [hsq]; exact (wnext_spec T W hT (sq k)).1
  · -- every chain index is reached at a position with nothing left
    have reach : ∀ i, ∃ k, (sq k).1.i = i ∧ (sq k).1.n = 0 := by
      have down : ∀ k, ∃ k', (sq k').1.i = (sq k).1.i ∧ (sq k').1.n = 0 := by
        intro k
        induction h : (sq k).1.n using Nat.strongRecOn generalizing k with
        | _ n ih =>
          rcases Nat.eq_zero_or_pos n with hz | hp
          · exact ⟨k, rfl, h.trans hz⟩
          · obtain ⟨-, -, h1⟩ := wnext_spec T W hT (sq k)
            obtain ⟨hi, hlt, -⟩ := h1 (h ▸ hp)
            obtain ⟨k', e1, e2⟩ := ih _ (h ▸ hlt) (k + 1) rfl
            exact ⟨k', e1.trans hi, e2⟩
      intro i
      induction i with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ i ih =>
        obtain ⟨k, hi, hz⟩ := ih
        obtain ⟨-, h0, -⟩ := wnext_spec T W hT (sq k)
        obtain ⟨hi', -⟩ := h0 hz
        obtain ⟨k', e1, e2⟩ := down (k + 1)
        exact ⟨k', e1.trans (hi' ▸ hi ▸ rfl), e2⟩
    intro i
    obtain ⟨k, hi, hz⟩ := reach i
    refine ⟨k, ?_⟩
    have hw0 : (sq k).1.w = {} := winv_zero T (sq k).2 hz
    have := hacc k
    rw [hw0, Equiv.Out.append_nil, hi] at this
    exact this
  · rw [← hacc k]; exact Equiv.Out.prefix_append _ _

/-! ## LLVM2Lean side: the limit stream along a chain of steps

`Lim nx l a` is the concatenation of the events `l a`, `l (nx a)`, ... of the orbit of `a` under the
next-pair choice `nx`; `Lim_eq` unfolds it by one step, which is what the LLVM2Lean bound
(`restL cl = prepend l (restL (nx cl))`) is compared against. -/

section Lim
variable {α : Type _} {E : Type} (nx : α → α) (l : α → List E)

/-- The events of the first `k` steps from `a`. -/
def Lp : Nat → α → List E
  | 0, _ => []
  | k + 1, a => l a ++ Lp k (nx a)

theorem Lp_succ_prefix : ∀ (k : Nat) (a : α), Lp nx l k a <+: Lp nx l (k + 1) a
  | 0, _ => List.nil_prefix
  | k + 1, a => by
    show l a ++ Lp nx l k (nx a) <+: l a ++ Lp nx l (k + 1) (nx a)
    exact (List.prefix_append_right_inj (l a)).mpr (Lp_succ_prefix k (nx a))

theorem Lp_mono (a : α) {j k : Nat} (h : j ≤ k) : Lp nx l j a <+: Lp nx l k a := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (Lp_succ_prefix nx l _ a)

theorem Lp_get (a : α) {j k n : Nat} {e : E} (hj : (Lp nx l j a)[n]? = some e)
    (hn : n < (Lp nx l k a).length) : (Lp nx l k a)[n]? = some e := by
  rcases Nat.le_total j k with h | h
  · obtain ⟨t, ht⟩ := Lp_mono nx l a h
    have hlt : n < (Lp nx l j a).length := by
      rcases Nat.lt_or_ge n (Lp nx l j a).length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hj; cases hj
    rw [← ht, List.getElem?_append_left hlt, hj]
  · obtain ⟨t, ht⟩ := Lp_mono nx l a h
    rw [← ht, List.getElem?_append_left hn] at hj; exact hj

open Classical in
/-- The limit stream of the events along `nx`'s orbit from `a`. -/
noncomputable def Lim (a : α) (n : Nat) : Option E :=
  if h : ∃ k, n < (Lp nx l k a).length then (Lp nx l (Classical.choose h) a)[n]? else none

theorem Lim_some (a : α) (n : Nat) (e : E) :
    Lim nx l a n = some e ↔ ∃ k, (Lp nx l k a)[n]? = some e := by
  unfold Lim
  split
  · rename_i h
    constructor
    · intro he; exact ⟨_, he⟩
    · rintro ⟨k, hk⟩; exact Lp_get nx l a hk (Classical.choose_spec h)
  · rename_i h
    constructor
    · intro he; cases he
    · rintro ⟨k, hk⟩
      exact absurd ⟨k, (List.getElem?_eq_some_iff.mp hk).1⟩ h

/-- The limit unfolds by one step. -/
theorem Lim_eq (a : α) : Lim nx l a = Str.prepend (l a) (Lim nx l (nx a)) := by
  funext n
  apply Option.ext
  intro e
  rw [Lim_some, Str.prepend_apply]
  split
  · rename_i hn
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => cases hk
      | succ k =>
        show (l a)[n]? = some e
        have : (l a ++ Lp nx l k (nx a))[n]? = some e := hk
        rwa [List.getElem?_append_left hn] at this
    · intro he
      refine ⟨1, ?_⟩
      show (l a ++ Lp nx l 0 (nx a))[n]? = some e
      rw [List.getElem?_append_left hn]; exact he
  · rename_i hn
    have hn' : (l a).length ≤ n := Nat.le_of_not_lt hn
    rw [Lim_some]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => cases hk
      | succ k =>
        have : (l a ++ Lp nx l k (nx a))[n]? = some e := hk
        rw [List.getElem?_append_right hn'] at this
        exact ⟨k, this⟩
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      show (l a ++ Lp nx l k (nx a))[n]? = some e
      rw [List.getElem?_append_right hn']; exact hk

end Lim
end G3

/-! ## One step of a pair that never ends, with output -/

namespace G3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Whole.GlueF1 (SegV SegL blockL jumpV entryV entryL thenL tv tv_eq rK rK_jump rK_call
  rK_resume restL restL_blockL callee_enter)
open Equiv.Whole.GlueF3 (callL_eqR ArgsOKrP StepF3G)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Lean.Order

/-- **LLVM2Lean's side of one step** of a pair that never ends, writing the events `l`: a jump
(under `declFix`), entering a defined function's call (`entryL4`), or a call that returns after `l`
(a defined function's, `A X = (X c).run o s1`, or a built-in library call's, `A` constant) and the
resume with fewer calls left. The entry's argument check is `GlueF6ArgsW.ArgsOKrP6 · · wild`
(`StepF6G`'s `argsOk`); at `wild := false` it is `ArgsOKrP` (`OutLk`). -/
def OutLkW (m : Module) (o : Orc) (κ : (CallTarget → M Ret) → CallTarget → M Ret) (wild : Bool) (cl : SegL)
    (l : List Event) (cl' : SegL) : Prop :=
  (∃ (j' : Label × Env) (s' : St) (n : Nat), (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) ∧
    cl' = { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } ∧ l = []) ∨
  (∃ (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) (n : Nat)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    m.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧ rootsNeeded {} fng {} vs = false ∧
    Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild ∧ NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    cl' = { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) } ∧ l = []) ∨
  (∃ (A : (CallTarget → M Ret) → FVM.T Event (Except Outcome Ret × St))
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St))
      (w : Val) (s2 : St) (n : Nat),
    (∀ X, cl.run X = thenL (A X) (kL X)) ∧
    (∀ X, X ⊑ (haveI : Who := Who.main; Module.call {} m) → A X ⊑ A (haveI : Who := Who.main; Module.call {} m)) ∧
    A (haveI : Who := Who.main; Module.call {} m) = .ret l (.ok (.ret w), s2) ∧ n < cl.fuel ∧
    cl' = { cl with run := fun X => kL X (.ret w) s2, fuel := n })

/-- `OutLkW` at `wild := false`: the entry's argument check is `ArgsOKrP` (F4 to F6a). -/
abbrev OutLk (m : Module) (o : Orc) (κ : (CallTarget → M Ret) → CallTarget → M Ret) :
    SegL → List Event → SegL → Prop := OutLkW m o κ false

/-- `OutLk` at `κ := declFix m`: F4's jumps (`jumpL4`) and entries (`entryL4`). -/
abbrev OutL (m : Module) (o : Orc) : SegL → List Event → SegL → Prop := OutLk m o (declFix m)

/-- `OutLkW` at `κ := declFix m`: `OutL` with the entry's argument check at `wild` (`EndsF6`). -/
abbrev OutLW (m : Module) (o : Orc) (wild : Bool) : SegL → List Event → SegL → Prop :=
  OutLkW m o (declFix m) wild

theorem L.events_nil : L.events [] = ({}, none) := rfl

/-- **A pair that never ends steps** to another that never ends, on both sides with the same
output (`GlueF3.noEndF3_step` with output): Vellvm's tree crosses at least one node writing `w`,
LLVM2Lean's segment steps (`OutL`) writing events whose output is `w`. -/
theorem noEndF4_step {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv)
    (hLo : ∀ cl, ¬ ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4 q F m o R P μ x cv cl) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF4 q F m o R P μ' x' cv' cl' ∧ OutL m o cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') := by
  obtain ⟨hRc, hPx0, hne⟩ := h
  rcases hR μ x cv cl hRc with
    ((⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI⟩ |
    ⟨msg, msg', s', hV, hL⟩ |
    ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
      hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
    hex) | hex4 | hlib | hexl | ⟨msg, msg', s', hVu, hLu⟩)
  · exact absurd ⟨_, EndsF4.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI⟩
      hne
  · exact absurd ⟨_, EndsF4.ub (fun r hr h1 h2 _ => hV r hr h1 h2) hL⟩ hne
  · have hne' : ¬ ∃ res, EndsF4 q F m o μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res :=
      fun ⟨res, he⟩ => hne ⟨res, EndsF4.jump hb hV hL hle hxx hxc hxl he⟩
    refine ⟨_, _, _, _, [], {}, ⟨hRt, hPs hPx0 hxx, hne'⟩, .inl ⟨j', s', n, hL, rfl, rfl⟩, rfl,
      fun K => ⟨K, ?_⟩⟩
    rw [tv_eq]
    refine OutToP.pre (hV (rK F K) rfl _) ?_
    rw [rK_jump F K cv tgt b st' hb]
    exact .tau (.refl _)
  · have hPx1 : P x1 := hPs hPx0 hxx1
    by_cases hE : ∃ res, EndsF4 q F m o μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n0) res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ub msg msg' s2 wc =>
        exact absurd ⟨_, EndsF4.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
      | ret v w st2 s2 μ' y wc =>
        obtain ⟨hVc, ⟨⟨fm, hfm⟩, hls⟩, hgl, ⟨lc, hLc, hEc⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hx1y,
          hyc, hyt, hrt, hLE, hLM, hSL, hAI⟩ := hE.sem
        obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
          hres μ' v w st2 fm s2 y hle' hval hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
            hLE hLM hSL hAI.1 hAI.2
        have hne' : ¬ ∃ res, EndsF4 q F m o μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res :=
          fun ⟨res, he⟩ => hne ⟨_, EndsF4.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
            hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
        have hcall : (haveI : Who := Who.main; Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1 =
            .ret lc (.ok (.ret w), s2) := by
          show Equiv.Whole.GlueF1.callL m o g vs tys s1 = _
          rw [callL_eqR m o n0 hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
        refine ⟨_, _, _, _, lc, wc, ⟨hR', hPs hPx1 (hx1y.trans (VSteps4.single hyx2)), hne'⟩,
          .inr (.inr ⟨fun X => (X ⟨.fn g, vs, tys, {}⟩).run o s1, kL, w, s2, n', hL,
            fun X hX => SemM.run_le (hX _) o s1, hcall, hn', rfl⟩), hEc, fun K => ⟨K, ?_⟩⟩
        refine OutToP.of_tau ?_
        rw [tv_eq]
        refine OutTo.pre (hV (rK F K) rfl _) ?_
        rw [rK_call]
        refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
          (OutTo.post (hVc _) ?_))
        refine (Run_retK (VRunner (mcfg_ctx F) _) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans
          (.of_eq ?_)
        exact rK_resume F K cv kV (.inr v) _
    · refine ⟨_, _, _, _, [], {}, ⟨hent, hPx1, hE⟩,
        .inr (.inl ⟨g, fng, vs, tys, s1, n0, kL, hg, hok, hrn, hA, hnr, hL, rfl, rfl⟩), rfl,
        fun K => ?_⟩
      have h1 := hV (rK F K) rfl (fun x => ITree.bind (Equiv.Whole.GlueF1.ocfgK cv.bmap cv.va cv.cur x)
        Equiv.Whole.GlueF1.cfgK)
      rw [rK_call, ← tv_eq] at h1
      exact ⟨_, OutToP.pre h1 (.tau (OutTo.of_TauTo
        (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)))⟩
  · exact absurd (excusedVG_excusedV4 hex) (hPx cv hPx0)
  · exact absurd hex4 (hPx cv hPx0)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, hV, hfv,
      hld, hdc, hbi, hL, hcall, μ', x', hle, hxx, hxc, hxl, n, hn, hR'⟩ := hlib
    have hne' : ¬ ∃ res, EndsF4 q F m o μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } res :=
      fun ⟨res, he⟩ => hne ⟨_, EndsF4.lib hV hL hcall hle hxx hxc hxl he⟩
    refine ⟨_, _, _, _, _, _, ⟨hR', hPs hPx0 hxx, hne'⟩,
      .inr (.inr ⟨fun _ => _, kL, w, s2, n, hL, fun _ _ => PartialOrder.rel_refl, hcall, hn, rfl⟩),
      events_out1 _, fun K => ⟨K, ?_⟩⟩
    obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) rfl (libCallLaw_rK F K) _
    rw [tv_eq]
    have := OutToP.pre (h1.trans h2) (.out (w := {}) (OutTo.pre h3 (.refl _)))
    rw [Out.append_empty'] at this
    rw [tv_eq]; exact this
  · exact absurd hexl (hLo cl)
  · exact absurd ⟨_, EndsF4.ub hVu hLu⟩ hne


/-! ## LLVM2Lean's bound along an orbit of `OutLk` steps

The output-bounded counterpart of `GlueF3.loopL_divR`/`callL_good_divR`, in the same
`κ`-generic shape: calls run under `κ` with the fixpoint induction `GlueF3.CallInduct m κ` (`hind`)
and `κ` fixing the real meaning of calls (`hκ`, as `GlueF3.restL_kappa`). Where their lemmas bound
by `.div Str.empty` (silent divergence), `segStep`/`loopStep`/`callStep`/`restL_le` bound by
`.div (Lim nx l a)`, the limit of the events the orbit writes. G3 uses `κ := declFix m`
(`callInduct_declFix`, `declFix_call`); F3 would use `κ := id` (`callInduct_id`, `rfl`). -/

section Loop
variable {m : Module} {o : Orc} {α : Type _} (seg : α → SegL) (nx : α → α) (l : α → List Event)
variable {κ : (CallTarget → M Ret) → CallTarget → M Ret} (hind : Equiv.Whole.GlueF3.CallInduct m κ)
  (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
  {wild : Bool}

theorem map_prepend {β γ : Type} (f : β → γ) (l : List Event) (y : FVM.T Event β) :
    f <$> T.prepend l y = T.prepend l (f <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind, T.prepend_bind]

theorem map_div' {β γ : Type} (f : β → γ) (s : Str Event) : f <$> (T.div s : FVM.T Event β) = .div s := by
  rw [map_eq_pure_bind]; rfl

theorem thenL_ret {β : Type} (l : List Event) (r : Ret) (s : St)
    (kL : Ret → St → FVM.T Event (Except Outcome β × St)) :
    thenL (.ret l (.ok r, s)) kL = T.prepend l (kL r s) := by
  simp only [thenL, T.ret_bind]

theorem le_div_cases {β : Type} {x : FVM.T Event β} {s : Str Event} (h : x ⊑ .div s) :
    ∃ s', x = .div s' ∧ s' ⊑ s := by
  cases x with
  | ret l a => cases h
  | div s' => exact ⟨s', rfl, T.div_le_div.mp h⟩

/-- The entries (call, state) of the orbit's entered calls. -/
def EntryOf (e : CallTarget × St) (a : α) : Prop :=
  ∃ g fng vs tys n, e.1 = ⟨.fn g, vs, tys, {}⟩ ∧ m.funcs[g]? = some fng ∧
    entryOKr {} fng vs {} = true ∧ rootsNeeded {} fng {} vs = false ∧
    Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 e.2.mem (argPairs fng.paramAttrs vs) wild ∧ NorecOK m g e.2 ∧
    seg a = { entryL m o g fng vs e.2 n with run := fun X => (entryL m o g fng vs e.2 n).run (κ X) }

variable (hstep : ∀ a, OutLkW m o κ wild (seg a) (l a) (seg (nx a)))
include hind hκ hstep

/-- One segment of the orbit, under an approximant `X` that is bounded at the orbit's entries and
a loop `Y` bounded at the orbit's jumps. -/
theorem segStep (X : CallTarget → M Ret) (hXle : X ⊑ (haveI : Who := Who.main; Module.call {} m))
    (hPX : ∀ e a, EntryOf (m := m) (o := o) (κ := κ) (wild := wild) seg e a →
      (haveI : Who := Who.main; (X e.1).run o e.2) ⊑ .div (Lim nx l a))
    (g : FnId) (fng : Func) {β : Type} (Y : (Label × Env) × St → FVM.T Event (Except Outcome Ret × St))
    (hY : ∀ p a, (seg a).f = g → (seg a).fn = fng →
      (seg a).run = (fun X => blockL m o g fng p.1 p.2 (κ X)) → Y p ⊑ .div (Lim nx l a)) :
    ∀ a, (seg a).f = g → (seg a).fn = fng →
      ((route <$> (seg a).run X) >>= kont Y) ⊑ .div (Lim nx l a) := by
  intro a
  induction hfu : (seg a).fuel using Nat.strongRecOn generalizing a with
  | _ k ih =>
  intro hf hfn
  rw [Lim_eq nx l a]
  rcases hstep a with ⟨j', s', n, hr, hnx, hl⟩ | ⟨g', fng', vs', tys', s1', n', kL, hg', hok', hrn', hA', hnr',
    hr, hnx, hl⟩ | ⟨A, kL, w, s2, n', hr, hAle, hA, hn', hnx⟩
  · rw [hr X, hl]
    simp only [T.map_ret, route, T.ret_bind, kont_inl, T.prepend_nil, Str.prepend_nil]
    refine hY _ _ ?_ ?_ ?_ <;> rw [hnx]
    · exact hf
    · exact hfn
    · simp only [hf, hfn]
  · rw [hr X, hl, Str.prepend_nil]
    have h1 := hPX (⟨.fn g', vs', tys', {}⟩, s1') (nx a) ⟨g', fng', vs', tys', n', rfl, hg', hok', hrn', hA', hnr', hnx⟩
    obtain ⟨s, hs, hsle⟩ := le_div_cases h1
    simp only at hs
    rw [hs]; simp only [thenL, T.div_bind, map_div']
    exact T.div_le_div.mpr hsle
  · rw [hr X]
    have hle := hAle X hXle
    rw [hA] at hle
    cases hx : A X with
    | div s =>
      rw [hx] at hle
      have : s ⊑ Str.ofList (l a) := T.div_le_ret.mp hle
      simp only [thenL, T.div_bind, map_div']
      exact T.div_le_div.mpr (PartialOrder.rel_trans this (Str.ofList_le_prepend _ _))
    | ret l' r =>
      rw [hx] at hle
      have := T.eq_of_ret_le hle
      cases this
      rw [thenL_ret, map_prepend, T.prepend_bind, ← T.prepend_div]
      refine T.prepend_mono _ ?_
      have hnf : (seg (nx a)).fuel < k := by rw [hnx]; exact hfu ▸ hn'
      have := ih _ hnf (nx a) rfl (by rw [hnx]; exact hf) (by rw [hnx]; exact hfn)
      rw [hnx] at this
      exact this


/-- The block loop of `g` at an approximant `X` (calls under `declFix m X`) is bounded by the
orbit's limit from every orbit point at a jump of `g`. -/
theorem loopStep (X : CallTarget → M Ret) (hXle : X ⊑ (haveI : Who := Who.main; Module.call {} m))
    (hPX : ∀ e a, EntryOf (m := m) (o := o) (κ := κ) (wild := wild) seg e a →
      (haveI : Who := Who.main; (X e.1).run o e.2) ⊑ .div (Lim nx l a))
    (g : FnId) (fng : Func) :
    ∀ p : (Label × Env) × St, ∀ a, (seg a).f = g → (seg a).fn = fng →
      (seg a).run = (fun X => blockL m o g fng p.1 p.2 (κ X)) →
      (haveI : Who := Who.main;
        iter (SemM.cstep (fun j => blockStep (fnBody {} m (κ X) g fng j)) o) p) ⊑
        .div (Lim nx l a) := by
  letI : Who := Who.main
  let BS : ((Label × Env) × St) → α → Prop := fun p a =>
    (seg a).f = g ∧ (seg a).fn = fng ∧ (seg a).run = (fun X => blockL m o g fng p.1 p.2 (κ X))
  suffices H : ∀ p a, BS p a →
      iter (SemM.cstep (fun j => blockStep (fnBody {} m (κ X) g fng j)) o) p ⊑
        (T.div (Lim nx l a) : T Event (Except Outcome Ret × St)) from
    fun p a hf hfn hr => H p a ⟨hf, hfn, hr⟩
  refine iter.fixpoint_induct _ (fun Y => ∀ p a, BS p a → Y p ⊑ (T.div (Lim nx l a) : T Event (Except Outcome Ret × St)))
    (admissible_pi _ fun p =>
      adm_at p (P := fun x : T Event _ => ∀ a, BS p a → x ⊑ .div (Lim nx l a))
        fun c hc h a hs => csup_le hc fun y hy => h y hy a hs) ?_
  intro Y hY p a ⟨hf, hfn, hrun⟩
  show (SemM.cstep _ o p >>= kont Y) ⊑ _
  have hstep' : (blockStep (fnBody {} m (κ X) g fng p.1)).run o p.2 = (seg a).run X := by
    rw [hrun]; rfl
  simp only [SemM.cstep, hstep']
  exact segStep seg nx l hind hκ hstep X hXle hPX g fng (β := Unit) Y (fun p' a' hf' hfn' hr' => hY p' a' ⟨hf', hfn', hr'⟩)
    a hf hfn

/-- **Fixpoint induction**: LLVM2Lean's calls at the orbit's entries are bounded by the orbit's
limit. -/
theorem callStep :
    ∀ e a, EntryOf (m := m) (o := o) (κ := κ) (wild := wild) seg e a →
      (haveI : Who := Who.main; (Module.call {} m e.1).run o e.2) ⊑ .div (Lim nx l a) := by
  letI : Who := Who.main
  let P : (CallTarget → M Ret) → Prop := fun X =>
    ∀ e a, EntryOf (m := m) (o := o) (κ := κ) (wild := wild) seg e a → (X e.1).run o e.2 ⊑ .div (Lim nx l a)
  show P (Module.call {} m)
  refine hind P ?_ ?_
  · refine admissible_pi _ fun e => ?_
    refine admissible_pi _ fun a => ?_
    exact adm_at e.1 (P := fun x : M Ret => EntryOf (m := m) (o := o) (κ := κ) (wild := wild) seg e a → x.run o e.2 ⊑ .div (Lim nx l a))
      fun c hc h hge => SemM.adm_run (Q := fun y => y ⊑ .div (Lim nx l a))
        (fun c' hc' h' => csup_le hc' h') o e.2 c hc (fun x hx => h x hx hge)
  · intro X hXle hPX e a ⟨g, fng, vs, tys, n, he, hg, hok, hrn, hA, hnr, hent⟩
    obtain ⟨c, s1⟩ := e
    simp only at he hA hnr hent ⊢
    subst he
    rw [init_iter_fn {} m (κ X) hg vs tys {}, run_bind_ret (Equiv.Whole.GlueF6ArgsW.enterFn_run_rP6 hg hok hrn hA hnr),
      runBM, SemM.run_iter]
    exact loopStep seg nx l hind hκ hstep X hXle hPX g fng _ a (by rw [hent]; rfl) (by rw [hent]; rfl)
      (by rw [hent]; rfl)

theorem contL_eq {f : FnId} {fn : Func} (x : FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)) :
    (x >>= Equiv.Whole.GlueF1.contL m o f fn) =
      ((route <$> x) >>= kont (fun p => (haveI : Who := Who.main;
        (runBM (fnBody {} m (Module.call {} m) f fn) p.1).run o p.2))) := by
  rw [map_eq_pure_bind, bind_assoc]
  congr 1; funext p
  obtain ⟨r, s'⟩ := p
  cases r with
  | error e => rfl
  | ok a => cases a <;> simp only [Equiv.Whole.GlueF1.contL, route, pure_bind, kont_inl] <;> rfl

/-- **LLVM2Lean's rest along the orbit is bounded by its limit.** -/
theorem restL_le (a : α) : restL m o (seg a) ⊑ .div (Lim nx l a) := by
  letI : Who := Who.main
  unfold restL
  rw [contL_eq seg nx l hind hκ hstep]
  have hc := callStep seg nx l hind hκ hstep
  refine segStep seg nx l hind hκ hstep (Module.call {} m) PartialOrder.rel_refl hc (seg a).f (seg a).fn (β := Unit) _
    ?_ a rfl rfl
  intro p a' hf hfn hr
  have := loopStep seg nx l hind hκ hstep (Module.call {} m) PartialOrder.rel_refl hc (seg a).f (seg a).fn p a' hf hfn hr
  rw [hκ] at this
  show SemM.run (runBM (fnBody {} m (Module.call {} m) (seg a).f (seg a).fn) p.1) o p.2 ⊑ _
  rw [runBM, SemM.run_iter]; exact this

end Loop

/-! ## Cofinality of the limit stream with the output chain -/

section Cofinal
variable {α : Type _} (nx : α → α) (l : α → List Event) (W : α → Out)

/-- The orbit of `a` under `nx`. -/
def orb : α → Nat → α
  | a, 0 => a
  | a, i + 1 => orb (nx a) i

theorem orb_succ' : ∀ (i : Nat) (a : α), orb nx a (i + 1) = nx (orb nx a i)
  | 0, _ => rfl
  | i + 1, a => orb_succ' i (nx a)

theorem pathOut_succ' (f : Nat → Out) :
    ∀ i, V.pathOut f (i + 1) = f 0 ++ V.pathOut (fun j => f (j + 1)) i
  | 0 => by simp only [V.pathOut, Equiv.Out.nil_append, Equiv.Out.append_nil]
  | i + 1 => by
    rw [V.pathOut, pathOut_succ' f i, Equiv.Out.append_assoc]; rfl

variable (hev : ∀ a, L.events (l a) = (W a, none))
include hev

theorem events_Lp : ∀ (i : Nat) (a : α),
    L.events (Lp nx l i a) = (V.pathOut (fun j => W (orb nx a j)) i, none)
  | 0, _ => rfl
  | i + 1, a => by
    show L.events (l a ++ Lp nx l i (nx a)) = _
    rw [Equiv.L.events_append, hev a]
    simp only
    rw [events_Lp i (nx a), pathOut_succ']
    rfl

omit hev in
theorem Lim_of_lt {i n : Nat} {a : α} (h : n < (Lp nx l i a).length) :
    Lim nx l a n = (Lp nx l i a)[n]? := by
  have e : (Lp nx l i a)[n]? = some (Lp nx l i a)[n] := List.getElem?_eq_getElem h
  rw [e]; exact (Lim_some nx l a n _).mpr ⟨i, e⟩

omit hev in
theorem Lim_none {n : Nat} {a : α} (h : ∀ k, (Lp nx l k a).length ≤ n) : Lim nx l a n = none := by
  cases hl : Lim nx l a n with
  | none => rfl
  | some e =>
    obtain ⟨k, hk⟩ := (Lim_some nx l a n e).mp hl
    rw [List.getElem?_eq_none (h k)] at hk; cases hk

omit hev in
theorem sp_take (i : Nat) (a : α) :
    ∀ n, n ≤ (Lp nx l i a).length → L.streamPrefix (Lim nx l a) n = (Lp nx l i a).take n
  | 0, _ => rfl
  | n + 1, h => by
    rw [L.streamPrefix, sp_take i a n (by omega), Lim_of_lt nx l (i := i) (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega)]
    rfl

omit hev in
theorem exists_max (a : α) : ∀ d, (∀ i, (Lp nx l i a).length < d) →
    ∃ i0, ∀ i, (Lp nx l i a).length ≤ (Lp nx l i0 a).length
  | 0, h => absurd (h 0) (Nat.not_lt_zero _)
  | d + 1, h => by
    by_cases hc : ∃ i, (Lp nx l i a).length = d
    · obtain ⟨i, hi⟩ := hc
      exact ⟨i, fun j => by have := h j; omega⟩
    · refine exists_max a d fun i => ?_
      have := h i
      have : (Lp nx l i a).length ≠ d := fun e => hc ⟨i, e⟩
      omega

omit hev in
theorem sp_prefix (a : α) (k : Nat) : ∃ i, L.streamPrefix (Lim nx l a) k <+: Lp nx l i a := by
  by_cases hc : ∃ i, k ≤ (Lp nx l i a).length
  · obtain ⟨i, hi⟩ := hc
    exact ⟨i, by rw [sp_take nx l i a k hi]; exact List.take_prefix _ _⟩
  · have h : ∀ i, (Lp nx l i a).length < k := fun i => Nat.lt_of_not_le fun h' => hc ⟨i, h'⟩
    obtain ⟨i0, hmax⟩ := exists_max nx l a k h
    have hL : ∀ d, L.streamPrefix (Lim nx l a) ((Lp nx l i0 a).length + d) = Lp nx l i0 a := by
      intro d
      induction d with
      | zero => rw [Nat.add_zero, sp_take nx l i0 a _ (Nat.le_refl _), List.take_length]
      | succ d ih =>
        rw [← Nat.add_assoc, L.streamPrefix, ih,
          Lim_none nx l (fun j => Nat.le_trans (hmax j) (Nat.le_add_right _ _))]
        exact List.append_nil _
    refine ⟨i0, ?_⟩
    have hk : k = (Lp nx l i0 a).length + (k - (Lp nx l i0 a).length) := by have := h i0; omega
    rw [hk, hL]; exact List.prefix_refl _

theorem events_prefix {a : α} {i : Nat} {ls : List Event} (h : ls <+: Lp nx l i a) :
    ∃ o, L.events ls = (o, none) ∧ o.Prefix (V.pathOut (fun j => W (orb nx a j)) i) := by
  obtain ⟨t, ht⟩ := h
  have e := events_Lp nx l W hev i a
  rw [← ht, Equiv.L.events_append] at e
  cases he : L.events ls with
  | mk o sc =>
    rw [he] at e
    cases sc with
    | some sc => cases e
    | none =>
      have e1 := congrArg Prod.fst e
      simp only at e1
      exact ⟨o, rfl, e1 ▸ Equiv.Out.prefix_append _ _⟩

theorem streamOut_Lim_ok (a : α) (k : Nat) : ∃ w, L.streamOut (Lim nx l a) k = .ok w := by
  obtain ⟨i, hp⟩ := sp_prefix nx l a k
  obtain ⟨o, he, -⟩ := events_prefix nx l W hev hp
  exact ⟨o, by unfold L.streamOut; rw [he]⟩

theorem sameLimit_Lim (a : α) (ws : Nat → Out)
    (h1 : ∀ i, ∃ k, V.pathOut ws k = V.pathOut (fun j => W (orb nx a j)) i)
    (h2 : ∀ k, ∃ i, (V.pathOut ws k).Prefix (V.pathOut (fun j => W (orb nx a j)) i)) :
    Out.SameLimit (fun k => .ok (V.pathOut ws k)) (L.streamOut (Lim nx l a)) := by
  refine Equiv.Sim.OutDiv.sameLimit_of_cofinal ws _ (fun k => ?_) (fun k' o ho => ?_)
  · obtain ⟨i, hi⟩ := h2 k
    refine ⟨(Lp nx l i a).length, _, ?_, hi⟩
    unfold L.streamOut
    rw [sp_take nx l i a _ (Nat.le_refl _), List.take_length, events_Lp nx l W hev]
  · obtain ⟨i, hp⟩ := sp_prefix nx l a k'
    obtain ⟨o', he, hpre⟩ := events_prefix nx l W hev hp
    unfold L.streamOut at ho
    rw [he] at ho
    cases ho
    obtain ⟨k, hk⟩ := h1 i
    exact ⟨k, hk ▸ hpre⟩

end Cofinal

/-! ## LLVM2Lean's rest along the orbit is its limit -/

section RestEq
variable {m : Module} {o : Orc} {α : Type _} (seg : α → SegL) (nx : α → α) (l : α → List Event)
variable {κ : (CallTarget → M Ret) → CallTarget → M Ret} (hind : Equiv.Whole.GlueF3.CallInduct m κ)
  (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
  {wild : Bool}
variable (hstep : ∀ a, OutLkW m o κ wild (seg a) (l a) (seg (nx a)))
include hind hκ hstep

/-- `restL` along one `OutL` step, when the next rest diverges. -/
theorem restL_step (a : α) {s' : Str Event} (h' : restL m o (seg (nx a)) = .div s') :
    restL m o (seg a) = .div (Str.prepend (l a) s') := by
  letI : Who := Who.main
  rcases hstep a with ⟨j', s1, n, hr, hnx, hl⟩ | ⟨g, fng, vs, tys, s1, n, kL, hg, hok, hrn, hA, hnr,
    hr, hnx, hl⟩ | ⟨A, kL, w, s2, n, hr, -, hA, -, hnx⟩
  · rw [hnx, Equiv.Whole.GlueF3.restL_kappa hκ { seg a with fuel := n } (blockL m o (seg a).f (seg a).fn j' s1),
      restL_blockL] at h'
    rw [hl, Str.prepend_nil, ← h']
    unfold restL; rw [hr]; simp only [T.ret_bind, T.prepend_nil]; rfl
  · rw [hnx, Equiv.Whole.GlueF3.restL_kappa hκ (entryL m o g fng vs s1 n) (entryL m o g fng vs s1 n).run,
      ← Equiv.Whole.GlueF6ArgsW.callL_eqR6 m o n hg hok hrn hA hnr (tys := tys)] at h'
    rw [hl, Str.prepend_nil]
    unfold restL; rw [hr, thenL]
    unfold Equiv.Whole.GlueF1.callL at h'
    rw [h']; rfl
  · rw [restL_thenL m o hr hA n, ← hnx, h']; rfl

theorem restL_eq_div (a : α) : ∃ s, restL m o (seg a) = .div s ∧ s = Lim nx l a := by
  have hd : ∀ a, ∃ s, restL m o (seg a) = .div s ∧ s ⊑ Lim nx l a :=
    fun a => le_div_cases (restL_le seg nx l hind hκ hstep a)
  let S : α → Str Event := fun a => Classical.choose (hd a)
  have hS : ∀ a, restL m o (seg a) = .div (S a) := fun a => (Classical.choose_spec (hd a)).1
  have hSle : ∀ a, S a ⊑ Lim nx l a := fun a => (Classical.choose_spec (hd a)).2
  have heq : ∀ a, S a = Str.prepend (l a) (S (nx a)) := fun a => by
    have := restL_step seg nx l hind hκ hstep a (hS (nx a))
    rw [hS a] at this; injection this
  refine ⟨S a, hS a, PartialOrder.rel_antisymm (hSle a) ?_⟩
  rw [Str.le_iff]
  intro n e he
  obtain ⟨k, hk⟩ := (Lim_some nx l a n e).mp he
  clear he
  induction k generalizing a n with
  | zero => cases hk
  | succ k ih =>
    have hk' : (l a ++ Lp nx l k (nx a))[n]? = some e := hk
    rw [heq a, Str.prepend_apply]
    split
    · rename_i hn; rwa [List.getElem?_append_left hn] at hk'
    · rename_i hn
      rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hk'
      exact ih (nx a) _ hk'

end RestEq

/-- **G3** (`GlueF4.noEndF4_div`, proved): a pair that never ends diverges on both sides, with the
same output limit. -/
theorem noEndF4_div' {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv)
    (hLo : ∀ cl, ¬ ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4 q F m o R P μ x cv cl) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) := by
  let β : Type _ := {t : MemMap × VPos × SegV × SegL // NoEndF4 q F m o R P t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hst : ∀ a : β, ∃ (a' : β) (l : List Event) (w : Out),
      OutL m o a.1.2.2.2 l a'.1.2.2.2 ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F a.1.2.2.1 K) w (tv F a'.1.2.2.1 K') := fun a => by
    obtain ⟨μ', x', cv', cl', l, w, hN, hO, he, hV⟩ := noEndF4_step hR hPs hPx hLo a.2
    exact ⟨⟨(μ', x', cv', cl'), hN⟩, l, w, hO, he, hV⟩
  let nx : β → β := fun a => Classical.choose (hst a)
  let l : β → List Event := fun a => Classical.choose (Classical.choose_spec (hst a))
  let W : β → Out := fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hst a)))
  have hsp := fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hst a)))
  have hO : ∀ a, OutL m o a.1.2.2.2 (l a) (nx a).1.2.2.2 := fun a => (hsp a).1
  have hev : ∀ a, L.events (l a) = (W a, none) := fun a => (hsp a).2.1
  have hV : ∀ a {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
      OutToP (tv F a.1.2.2.1 K) (W a) (tv F (nx a).1.2.2.1 K') := fun a => (hsp a).2.2
  let a0 : β := ⟨(μ, x, cv, cl), h⟩
  obtain ⟨s, hs, rfl⟩ := restL_eq_div (fun a : β => a.1.2.2.2) nx l (callInduct_declFix m) (declFix_call m) hO a0
  refine ⟨_, hs, streamOut_Lim_ok nx l W hev a0, fun {T} K k => ?_⟩
  let Ks : Nat → (exc ⊕ dvalue → CFGtop T) := fun i =>
    Nat.rec K (fun j Kj => Classical.choose (hV (orb nx a0 j) Kj)) i
  have hT : ∀ i, OutToP (ITree.bind (tv F (orb nx a0 i).1.2.2.1 (Ks i)) k) (W (orb nx a0 i))
      (ITree.bind (tv F (orb nx a0 (i + 1)).1.2.2.1 (Ks (i + 1))) k) := fun i => by
    rw [orb_succ']
    exact (Classical.choose_spec (hV (orb nx a0 i) (Ks i))).bind_left k
  obtain ⟨ws, hObs, h1, h2⟩ := ObsV_div_of_chain _ _ hT
  exact ⟨_, hObs, sameLimit_Lim nx l W hev a0 ws h1 h2⟩

end G3

section G3use
open Equiv.Whole.GlueF1 (tv restL)
/-- **G3 (proved in `G3`): a pair that never ends diverges on
both sides with the same output.** LLVM2Lean's rest of the segment diverges with some stream `s`
in scope, and Vellvm's tree, under any continuation, diverges with an output chain of the same
limit (`Agree`'s `.div` clause).

Proof (in `G3`): each
`StepF4` alternative of a non-ending pair is a jump, a call (entered, or returned and resumed:
`EndsF4.sem` gives the callee's output on both sides), or a `LibStep` (the same bytes on both sides);
alternatives 1-2 end (`EndsF4.ret`/`.ub`), 5/5' are refuted by `hPx` (`excusedVG_excusedV4`), 7 by
`hLo`. Vellvm's side is `ObsV.div` along the steps (`OutTo` per step, `V.pathOut`). LLVM2Lean's
side runs under `κ := declFix m` by `callBig_induct_declFix`, like the `κ`-generic divergence forms
(`noEndF3_step_F4`, `runBM_divR_F4`), but those bound by `.div Str.empty` (silent divergence
only); here the bound is `.div Lim`, the limit of the stream that grows by the events of each step
(`Lim_eq`); the two chains are cofinal (`OutDiv.sameLimit_of_cofinal`). -/
theorem noEndF4_div {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv)
    (hLo : ∀ cl, ¬ ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4 q F m o R P μ x cv cl) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) := by
  exact G3.noEndF4_div' hR hPs hPx hLo h

end G3use

end Equiv.Whole.GlueF4
