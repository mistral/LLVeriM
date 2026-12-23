import Equiv.Whole.GlueF1
import Equiv.Ops.PlaceOk
import Equiv.Ops.EntryBound
import Equiv.Ops.MemInvInitMain

/-!
# The run hypotheses of `equiv_F3`, over Vellvm's run

`equiv_F3` is E1 under `GlueF3.RunHypF3 p`: four conditions on **Vellvm's** run of `p`
(D-0045 `AccessInRange`, D-0007 `InboundsInObject`, D-0009 `AlignedRun`, and the memory budget
`MemBound`). They cannot be stated on Vellvm's events: an `align` annotation leaves no trace in
them once the access passes Vellvm's own check (`assert_alignment`), so `load … align 4` and
`load … align 8` at an 8-aligned address give the same interpreted tree. They range over the
**syntactic positions** of Vellvm's run instead.

**The run machine.** A position `VPos` is Vellvm's current function frame `VFrm` (block map,
varargs pointer, current block, the code left in it and its terminator), the callers' frames
(each with the continuation of its `call` instruction and the state at the call), the fused
state, and the **alloca log**: for each allocation id that an `alloca` of the run created, its
base address, its size in bytes (Vellvm's count, `n × Store_size_dtyp t`) and its *declared*
alignment (the `alloca`'s `align`, else the type's preferred alignment, as `handle_memoryM`
chooses it, `Memory.lean:209`). A step (`VStep F`) runs one instruction, a call, a jump with its
`φ`s, or a return with the caller's resumption, each **for every runner** whose call handler is
`mcfg_ctx F` (the `StepF3` form: `TauTo` is deterministic, so the real runner fixes the result).
`Reach p F` is the reflexive-transitive closure from `@main`'s entry as `interpreter` builds it
(`VInit`: the `TauTo` of `runV p` into `denote_mcfg F`, then `Run_function_va`'s varargs
allocation `σ2`, `va`).

**Definitions are pinned to the program**.
The machine is indexed by the lowered program `q` (`Reach p` uses
`lower p`): `VMainEntry`'s `df` is a definition of `q` named `main`, and `VStep.call`'s `dfg` is
the definition of `q` that the global environment names by the callee `fv`, at a `call`
instruction (`isCall i = true`, as `VStep.instr` has `isCall i = false`). Without the pin both
were fixed only up to `denote_function` equality, so a proof over every reachable position could
not read the syntax (the `align` annotations) of the code being walked.

**The clauses** read the instruction at the head of a reachable position (`Bad…`); the
operands are evaluated with `EvalTo` (Vellvm's expression, for every runner, without a state
change). A pointer outside the log (none in F3 but `argv`, which the `ArgvUnused` decider clause
keeps unused) is not constrained.

* `AlignedRun` (D-0009): a `load`/`store` with access alignment `k` (its `align`, else the type's
  ABI alignment, as LLVM2Lean's `alignOr`) into a logged allocation of base `b` and declared
  alignment `al`: `k ∣ al` and `k ∣ addr − b`. Layout-independent, like LLVM2Lean's
  `BlockMeta.alignsAt` (`Mem.lean:611`).
* `AccessInRange` (D-0045, D-0026): every byte a `load`/`store` touches is in `[0, 2^64)`
  (`BadRange`) and, when the address is in a logged allocation, inside Vellvm's logged size
  (`BadAllocEnd`).
* `InboundsInObject` (D-0007, D-0020): a top-level flagged `getelementptr` (`inbounds`, `nusw` or
  `nuw`) whose base is in a logged allocation of `size` bytes keeps the base offset and every
  partial sum in `[0, size]` (LLVM2Lean's check, `gepInObject`). (A nested constant-expression
  `gep` is an operand, not a step; F3's decider admits none.)
* `MemBound`: at each `alloca`, the request `n × store_size` is
  `< 2^63`, Vellvm's live bytes plus the request are at most `BV = PlaceOk.B / 2 = 2^21`, and the
  declared alignment is at most `PlaceOk.B`. The transport (`LiveBound.liveBytes_le`:
  `liveBytes m ≤ 2 · VLive σ` under `MemRel`, `SizeBound`, `NoCopy`) turns it
  into `PlaceOk.alloca_ne_oom`'s hypothesis; the factor 2 covers D-0026's padding and argv's
  16 vs 8 bytes, so no additive constant `E` is needed. `vlive` here is `LiveBound.VLive`.
  Zero-size blocks need no count conjunct: LLVM2Lean's `Layout.Disjoint`
  (`Layout.lean:74-76`) makes a zero-size block overlap nothing, so `PlaceOk.count_blocked` charges
  it no candidate address and `PlaceOk.alloc_ne_oom` holds for any number of `alloca {}`.

**Excused segments.** `ExcusedV F x cv` (StepF3's alternative 5) holds when the run machine goes
from `x`, the position where the segment `cv` starts, to a position inside `cv` whose next
instruction is `Bad`. The relation of the lockstep carries `x` (`R μ x cv cl`, `GlueF3.StepF3`),
and the glue keeps `Reach p F x` along the run (`Reach.steps`), so `GlueF3.runHyp_not_bad`
refutes alternative 5 under `RunHypF3 p`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Vellvm.Utils.ListUtil (find_option)
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Equiv.Whole.GlueF1 (SegV)

namespace Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

abbrev FTab := Vellvm.Utils.IntMaps.IntMap function_denotation
abbrev VInstrT := (instr_id × instr dtyp) × List (metadata dtyp)
abbrev VTermT := (instr_id × terminator dtyp) × List (metadata dtyp)

/-! ## Runs for every runner -/

/-- `t` from `s` returns `x` in `s'`, for every runner with call handler `mcfg_ctx F`. -/
def RunsTo {X : Type} (F : FTab) (t : CFGtop X) (s : FusedS) (x : X) (s' : FusedS) : Prop :=
  ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
    ∀ k : X → CFGtop T, TauTo (r.run (ITree.bind t k) s) (r.run (k x) s')

/-- Vellvm's expression `e` at type `t` evaluates to `v` in `s`, with no state change. -/
def EvalTo (F : FTab) (t : Option dtyp) (e : exp dtyp) (s : FusedS) (v : dvalue) : Prop :=
  RunsTo F (denote_exp' t e) s v s

/-! ## Positions -/

/-- A Vellvm function frame of the run machine. -/
structure VFrm where
  bmap : rmap (block dtyp)
  va : Option ptr
  cur : block_id
  code : code dtyp
  term : VTermT

/-- A caller: its frame (the code after the `call`), the rest of the `call` instruction, and its
state at the call. -/
structure VCaller where
  frm : VFrm
  kV : exc ⊕ dvalue → CFGtop Unit
  st : FusedS

/-- An entry of the alloca log: base address, size in bytes, declared alignment. -/
structure LogE where
  base : Z
  size : N
  align : N

/-- A position of Vellvm's run (module docstring). -/
structure VPos where
  top : VFrm
  callers : List VCaller
  st : FusedS
  log : N → Option LogE

/-- The allocation id and address of a Vellvm pointer value. -/
def ptrOf : dvalue → Option (Z × N)
  | DVALUE_Base (DVALUE_Pointer a) => (Equiv.Bridge.VPtr.aid? a).map fun aid => (a.1, aid)
  | _ => none

/-- The frame at the entry block `b0` of `dfg`'s body, with varargs pointer `va`. -/
def entryFrm (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) (va : Option ptr) : VFrm :=
  ⟨ocfg_map (blks (df_instrs dfg)), va, init (df_instrs dfg), b0.blk_code, b0.blk_term⟩

/-- The declared alignment of an `alloca` of `t` (`handle_memoryM`, `Memory.lean:209`). -/
def declAlign (t : dtyp) (anns : List (annotation dtyp)) : N :=
  (Vellvm.Semantics.Attributes.explicit_alignment anns).getD
    (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t))

/-- The access alignment of a `load`/`store` of `t` (its `align`, else the ABI alignment). -/
def accAlign (t : dtyp) (anns : List (annotation dtyp)) : N :=
  (Vellvm.Semantics.Attributes.explicit_alignment anns).getD
    (Vellvm.Semantics.Interfaces.Sizeof.abi_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t))

/-- The element count of an `alloca` with annotations `anns`, in state `s`. -/
def AllocaCount (F : FTab) (anns : List (annotation dtyp)) (s : FusedS) (n : N) : Prop :=
  match find_option ann_num_elements anns with
  | none => n = 1
  | some (t, e) => ∃ v vb, EvalTo F (some t) e s v ∧
      dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb ∧
      n = Z.to_N (dvalue_base_int_unsigned vb)

/-- `i` is a `call` instruction. -/
def isCall (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Call _ _ _ _ => true
  | _ => false

/-- The log after the instruction `i` ran from `s` to `s'`: an `alloca` of `n` elements records
its result's allocation. -/
def logAfter (F : FTab) (i : VInstrT) (s s' : FusedS) (log : N → Option LogE)
    (log' : N → Option LogE) : Prop :=
  match i.1 with
  | (IId x, INSTR_Alloca t anns) =>
      ∃ n v base aid, AllocaCount F anns s n ∧ Maps.lookup x (locals s') = some v ∧
        ptrOf v = some (base, aid) ∧
        log' = fun a => if a = aid then some ⟨base, n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, declAlign t anns⟩ else log a
  | _ => log' = log

/-! ## Steps -/

/-- One step of the run machine (module docstring). -/
inductive VStep (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  /-- A non-call instruction. -/
  | instr (fr : VFrm) (i : VInstrT) (c : code dtyp) (cs : List VCaller) (s s' : FusedS)
      (log log' : N → Option LogE) :
      fr.code = i :: c → isCall i = false → RunsTo F (denote_instr i fr.va) s () s' →
      logAfter F i s s' log log' →
      VStep q F ⟨fr, cs, s, log⟩ ⟨{ fr with code := c }, cs, s', log'⟩
  /-- A call of a defined function: its entry block. -/
  | call (fr : VFrm) (i : VInstrT) (c : code dtyp) (cs : List VCaller) (s s1 : FusedS)
      (log : N → Option LogE) (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop Unit) (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) :
      fr.code = i :: c → isCall i = true →
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : Unit → CFGtop T, TauTo (r.run (ITree.bind (denote_instr i fr.va) k) s)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)) →
      lookup_defn fv F = some (denote_function dfg) →
      dfg ∈ q.m_definitions → Maps.lookup (dc_name (df_prototype dfg)) s.2.2 = some fv →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      VStep q F ⟨fr, cs, s, log⟩
        ⟨entryFrm dfg b0 (some (callVa s1)), ⟨{ fr with code := c }, kV, s1⟩ :: cs,
          callSt s1 dfg args, log⟩
  /-- A jump to `tgt`, then `tgt`'s `φ`s. -/
  | jump (fr : VFrm) (cs : List VCaller) (s s' s'' : FusedS) (log : N → Option LogE)
      (tgt : block_id) (b : block dtyp) :
      fr.code = [] → RunsTo F (denote_terminator fr.term) s (.inl tgt) s' →
      RM.find tgt fr.bmap = some b → RunsTo F (denote_phis fr.cur b.blk_phis) s' () s'' →
      VStep q F ⟨fr, cs, s, log⟩ ⟨⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩, cs, s'', log⟩
  /-- A return to a caller, and the rest of its `call` instruction. -/
  | ret (fr : VFrm) (c : VCaller) (cs : List VCaller) (s s2 s3 : FusedS) (log : N → Option LogE)
      (v : dvalue) (fm : Frame) :
      fr.code = [] → RunsTo F (denote_terminator fr.term) s (.inr v) s2 →
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
      RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 →
      VStep q F ⟨fr, c :: cs, s, log⟩ ⟨c.frm, cs, s3, log⟩

/-- Reflexive-transitive closure of `VStep q F`. -/
inductive VSteps (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : VSteps q F x x
  | step {x y z : VPos} : VStep q F x y → VSteps q F y z → VSteps q F x z

/-! ## The call pin

`VStep.call` ties its callee `fv`, arguments `args`, state `s1` and continuation `kV` to the
instruction only through one `TauTo` of `denote_instr`, for every runner with `mcfg_ctx F`. Under
`VRunner` the call event itself reduces (`VRun_call_event`), so that `TauTo` also holds at points
past the event, and `F` is pinned only at `@main`'s address (`VMainEntry`): a step may enter a
definition other than the one the instruction names, with other arguments. `CallPin` pins the
whole call step syntactically: the callee is the definition the instruction names, the arguments
are the instruction's operands evaluated in `x.st` (`EvalTo`), the call state is `x.st` and the
caller's continuation is `callPost` (the rest of `denote_instr`'s `call`). The lockstep already has
each of these facts at its `VStep.call` (`call_sim3`: `hdvs`, `hfv`, `hpst`, `post = callPost`). -/

/-- **The call pin**: if `x`'s next instruction is a call, `y` is the entry of the definition
it names, with its operands' values, from `x.st`. Vacuous for every other step. -/
def CallPin (q : mcfg dtyp) (F : FTab) (x y : VPos) : Prop :=
  ∀ (i : VInstrT) (c : code dtyp), x.top.code = i :: c → isCall i = true →
    ∃ (id : instr_id) (dt : dtyp) (argsE : List ((dtyp × exp dtyp) × List param_attr))
        (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
        (dvs : List dvalue) (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp),
      i = ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs), md) ∧
      dfg ∈ q.m_definitions ∧
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
      Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 x.st dv) argsE dvs ∧
      y = ⟨entryFrm dfg b0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, Equiv.Sim.Call.callPost id dt anns md, x.st⟩ :: x.callers,
        callSt x.st dfg (Equiv.Sim.Call.callArgs argsE dvs), x.log⟩

/-- **One step of the pinned run machine**: a `VStep` whose call steps are pinned. -/
def VStepN (q : mcfg dtyp) (F : FTab) (x y : VPos) : Prop := VStep q F x y ∧ CallPin q F x y

/-- Reflexive-transitive closure of `VStepN q F`. -/
inductive VStepsN (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : VStepsN q F x x
  | step {x y z : VPos} : VStepN q F x y → VStepsN q F y z → VStepsN q F x z

/-- **Forget the pin.** -/
theorem VStepsN.vsteps {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStepsN q F x y) : VSteps q F x y := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step h.1 ih

theorem VStepsN.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VStepsN q F x y)
    (h2 : VStepsN q F y z) : VStepsN q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

/-- The pin is vacuous unless the next instruction is a call. -/
theorem callPin_of_not_call {q : mcfg dtyp} {F : FTab} {x y : VPos}
    (h : ∀ i c, x.top.code = i :: c → isCall i = false) : CallPin q F x y :=
  fun i c hc hi => by rw [h i c hc] at hi; cases hi

/-- **Cost 0 for the non-call steps**: `instr`, `jump` and `ret` steps are pinned. -/
theorem VStep.vstepN_of_not_call {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y)
    (hn : ∀ i c, x.top.code = i :: c → isCall i = false) : VStepN q F x y :=
  ⟨h, callPin_of_not_call hn⟩

/-- A step at a non-call head instruction is pinned. -/
theorem VStep.pin {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : VInstrT} {c : code dtyp}
    (h : VStep q F x y) (hc : x.top.code = i :: c) (hi : isCall i = false) : VStepN q F x y :=
  h.vstepN_of_not_call fun i' c' hc' => by rw [hc] at hc'; cases hc'; exact hi

/-- `VStepsN` of a single pinned step. -/
theorem VStepN.one {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStepN q F x y) : VStepsN q F x y :=
  .step h (.refl _)

/-- A step from an empty code (a `jump` or a `ret`) is pinned. -/
theorem VStep.vstepN_of_nil {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y)
    (hn : x.top.code = []) : VStepN q F x y :=
  h.vstepN_of_not_call fun i c hc => by rw [hn] at hc; cases hc

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α} {a b : α}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: l, a, b, hnd, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact (hnd.1 (List.mem_map.2 ⟨b, h2, he.symm⟩)).elim
    · subst h2; exact (hnd.1 (List.mem_map.2 ⟨a, h1, he⟩)).elim
    · exact nodup_map_inj hnd.2 h1 h2 he

theorem forall2_det {α β : Type} {R : α → β → Prop} (h : ∀ {a b1 b2}, R a b1 → R a b2 → b1 = b2) :
    ∀ {as : List α} {bs1 bs2 : List β}, Equiv.Corr.Forall2 R as bs1 → Equiv.Corr.Forall2 R as bs2 → bs1 = bs2
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 r1, .cons h2 r2 => by rw [h h1 h2, forall2_det @h r1 r2]

/-- **A pinned call step is a `VStep.call`'s target, and is unique** given the definitions'
names are distinct: two pinned successors of `x` at a call are equal (the operands evaluate
deterministically, `EvalTo`'s `TauTo`). This is what the unpinned machine lacks. -/
theorem CallPin.det {q : mcfg dtyp} {F : FTab} {x y1 y2 : VPos} {i : VInstrT} {c : code dtyp}
    (hnd : (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup)
    (hc : x.top.code = i :: c) (hi : isCall i = true)
    (h1 : CallPin q F x y1) (h2 : CallPin q F x y2)
    (hdet : ∀ {t : Option dtyp} {e : exp dtyp} {v1 v2 : dvalue},
      EvalTo F t e x.st v1 → EvalTo F t e x.st v2 → v1 = v2) : y1 = y2 := by
  obtain ⟨id, dt, argsE, anns, obs, md, dvs, dfg, b0, hi1, hd1, hb1, hv1, rfl⟩ := h1 i c hc hi
  obtain ⟨id', dt', argsE', anns', obs', md', dvs', dfg', b0', hi2, hd2, hb2, hv2, rfl⟩ := h2 i c hc hi
  rw [hi1] at hi2
  simp only [Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hi2
  obtain ⟨⟨rfl, ⟨rfl, hn⟩, rfl, rfl, rfl⟩, rfl⟩ := hi2
  have hdd : dfg = dfg' := nodup_map_inj hnd hd1 hd2 hn
  subst hdd
  rw [hb1] at hb2; cases hb2
  rw [forall2_det (fun h1 h2 => hdet h1 h2) hv1 hv2]

/-- **`@main`'s entry** as `interpreter` builds it from `F` and `s0` (`Run_function_va`): the
varargs block of `vs` allocated (`σ1`, `va`) and stored (`σ2`). -/
def VMainEntry (q : mcfg dtyp) (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS) (x : VPos) : Prop :=
  ∃ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (bs : List (local_id × (dtyp × dvalue)))
      (vs : List (dtyp × dvalue)) (σ1 σ2 : state) (va : ptr),
    df ∈ q.m_definitions ∧ dc_name (df_prototype df) = Name (string.ofString "main") ∧
    lookup_defn fv F = some (denote_function df) ∧
    RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 ∧
    combine_lists_varargs (df_args df) a = Vellvm.Semantics.EOU.raise_ret (bs, vs) ∧
    memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Struct true (List.map Prod.fst vs)) 1 none))
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
    memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst vs))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst vs)) (List.map Prod.snd vs)))) σ1
      = Ret (σ2, ()) ∧
    x = ⟨entryFrm df b0 (some va), [], callStV s0 σ2 bs, fun _ => none⟩

/-- A position reachable from some `@main` entry of `F`. -/
def ReachF (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  ∃ fv a s0 x0, VMainEntry q F fv a s0 x0 ∧ VSteps q F x0 x

/-! ## The entry state `s0`

`TauTo (runV p) (… s0)` alone does not fix `s0`'s memory when `denote_mcfg F` ignores it, so
`Reach` also asks for the facts `interpreter_main_entry_F3` proves at the real `s0`
(`MemInvInitMain`): `VEntryF3` (Vellvm's entry memory: `MemInv` against `Mem.empty`, one frame,
`build_main_args`' bytes, no byte at 0, and `EntryBound`: keys `< 16 · prov`, live bytes
`≤ 8 · prov`) and the provenance counter bounded by the module's size (`2` for `build_main_args`,
one per slot; `2 + |definitions|` exactly in F3, where globals and declarations are empty). -/

open Equiv.Ops.MemInvInitMain (VEntryF3)

/-- **The entry state is `interpreter`'s**: `VEntryF3` and the provenance counter at most
`2 + |definitions| + |declarations| + |globals|` (one slot each; F4's entry stays under the same
bound, so it needs no second pin). -/
def EntryPin (q : mcfg dtyp) (s0 : FusedS) : Prop :=
  (∃ μ, VEntryF3 μ s0.1) ∧
    s0.1.state_provenance.toNat ≤ 2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length

/-- **`@main`'s arguments are `interpreter`'s**: `argc = 1` and one `argv` pointer
(`Equiv.Sim.VInstr.mainArgs`, what `interpreter_main_entry_F3` concludes, with `pa = (8, some [1])`).
Without it, `a` is free: `VMainEntry` passes the arguments beyond `@main`'s parameters to the
varargs block (`Alloca (DTYPE_Struct true (map fst vs))`), whose size, and so every later
`nextAddr`, would then be unbounded. -/
def ArgsPin (a : List (dtyp × dvalue)) : Prop := ∃ pa, a = Equiv.Sim.VInstr.mainArgs pa

/-- A position of **`p`'s** run: from the entry that `interpreter` reaches on `p`, at its entry
state (`EntryPin`) and with its arguments (`ArgsPin`). -/
def Reach (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop :=
  ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
    VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧ VStepsN (Equiv.Corr.lower p) F x0 x ∧
    EntryPin (Equiv.Corr.lower p) s0 ∧ ArgsPin a

/-! ## The clauses -/

/-- The memory access at the head of `x`: type, access alignment and address operand. -/
def headAccess (x : VPos) : Option (dtyp × N × dtyp × exp dtyp) :=
  match x.top.code with
  | ((IId _, INSTR_Load t (du, e) anns), _) :: _ => some (t, accAlign t anns, du, e)
  | ((IVoid _, INSTR_Store (t, _) (du, e) anns), _) :: _ => some (t, accAlign t anns, du, e)
  | _ => none

/-- **Misaligned access** (D-0009) at the head of `x`. -/
def BadAlign (F : FTab) (x : VPos) : Prop :=
  ∃ t k du e v addr aid le, headAccess x = some (t, k, du, e) ∧ EvalTo F (some du) e x.st v ∧
    ptrOf v = some (addr, aid) ∧ x.log aid = some le ∧
    ¬ (k.toNat ∣ le.align.toNat ∧ (k.toNat : Int) ∣ addr.toInt - le.base.toInt)

/-- **Access outside `[0, 2^64)`** (D-0045) at the head of `x`. -/
def BadRange (F : FTab) (x : VPos) : Prop :=
  ∃ t k du e v addr aid, headAccess x = some (t, k, du, e) ∧ EvalTo F (some du) e x.st v ∧
    ptrOf v = some (addr, aid) ∧
    ¬ (0 ≤ addr.toInt ∧
      addr.toInt + ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat : Int) ≤ 2 ^ 64)

/-- The access of `sz` bytes at offset `off` lies inside an allocation of `size` bytes. -/
def inAlloc (off : Int) (sz size : Nat) : Bool := 0 ≤ off && off + sz ≤ size

/-- **Access past Vellvm's allocation** (D-0026; `ExcusedRest`) at the head of `x`.
The address points into the logged allocation `le`
(`ptrOf`, then `x.log`), but the accessed bytes `[off, off + Store_size t)` leave
`[0, le.size)`. `le.size` is Vellvm's own logged size `n · Store_size`. Vellvm allocates the store
size and gives UB past it, while LLVM2Lean's block has the alloc size (`n · allocSize`), so the
access can succeed there. Example: `alloca <3 x i8>` (3 bytes for Vellvm, 4 for LLVM2Lean), a
flagless `gep i8, ptr %p, i64 3`, then `store i8` (`RunHypF3Examples.d0026_vec_bad`). An address
outside the log is not constrained. Part of `AccessInRange`'s family (`BadAccess`), not a new
top-level conjunct. -/
def BadAllocEnd (F : FTab) (x : VPos) : Prop :=
  ∃ t k du e v addr aid le, headAccess x = some (t, k, du, e) ∧ EvalTo F (some du) e x.st v ∧
    ptrOf v = some (addr, aid) ∧ x.log aid = some le ∧
    inAlloc (addr.toInt - le.base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat le.size.toNat = false

/-- **A bad access** (`AccessInRange`'s family): outside `[0, 2^64)` (D-0045, `BadRange`) or past
Vellvm's allocation (D-0026, `BadAllocEnd`). -/
def BadAccess (F : FTab) (x : VPos) : Prop := BadRange F x ∨ BadAllocEnd F x

/-- `gep`'s flags under which LLVM2Lean checks the object (`Sem/Gep.lean`, `flagged`):
`inbounds`, `nusw` or `nuw` (D-0020). -/
def gepFlagged (fl : gep_flags) : Bool := fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw

/-- The partial sums `t₁, t₁ + t₂, …` of a list of offsets (LLVM2Lean's `partialSums`,
`Sem/Gep.lean:81`). -/
def psums (ts : List Int) : List Int := (ts.scanl (· + ·) 0).drop 1

/-- **The `inbounds` condition of LLVM2Lean's `gep`** (`Sem/Gep.lean:199-203`), on Vellvm's
`gep_steps` (pairs index × stride, `Operations/Gep.lean:127`), for a base at offset `off` in an
object of `size` bytes: unless every index is 0 (`allZero`), the base offset and every partial
sum `off + t₁ + … + tᵢ` lie in `[0, size]`; under `nuw`, so do the partial sums of the indices
read unsigned (`k mod 2^64`, as `gep_nuw_ok` and LLVM2Lean's `us`). `true`: in bounds. -/
def gepInObject (nuw allZero : Bool) (off : Int) (size : Nat) (steps : List (Z × Z)) : Bool :=
  let inb (s : Int) : Bool := 0 ≤ s && s ≤ size
  let ts := steps.map fun (k, sz) => k.toInt * sz.toInt
  let us := steps.map fun (k, sz) => (k.toInt % 2 ^ 64) * sz.toInt
  allZero || (inb off && (psums ts).all (fun s => inb (off + s)) &&
    (!nuw || (psums us).all (fun s => inb (off + s))))

/-- **A flagged `getelementptr` out of its object** (D-0007; D-0020 for `nusw`/`nuw`) at the head
of `x`: the base operand
points into the logged allocation `le` at offset `off = a − base`, the indices evaluate to `vs`
with Vellvm's steps `steps`, and LLVM2Lean's `inbounds` condition (`gepInObject`) fails. It reads
every partial sum, not only the final pointer: `gep inbounds [10 x i32], ptr %a, i64 2, i64 -10`
ends inside `%a` but passes offset 80 of 40 on the way, which LLVM2Lean makes poison
(`RunHypF3Examples`). A base outside the log is constrained only when its provenance is empty
(`BadInboundsNull`).

**Flags** (D-0020; `ExcusedRest`): every flagged gep,
i.e. `inbounds ∨ nusw ∨ nuw` (`gepFlagged`), not only `inbounds`, with the same `gepInObject` test
(unsigned sums under `nuw`). For `nusw`/`nuw` without `inbounds`, LLVM2Lean gives poison off the
object only when the address computation wraps (`Sem/Gep.lean:204-212`), which depends on the
block's placement. So the clause is stricter than LLVM2Lean there. That is sound and keeps F3 at
E1 without a decider clause, which would cost F6 its `nusw`/`nuw` corpus files. Flagless geps are
never `BadInbounds`.

The bound is Vellvm's logged size `n · Store_size`, which is at most LLVM2Lean's block size
(`n · allocSize`). So every LLVM2Lean poison case is `Bad`, but the converse fails for types with
`allocSize > Store_size` (e.g. `i24`, `LiveBoundExamples`): a gep past Vellvm's store size but
inside LLVM2Lean's block is excused although LLVM2Lean gives no poison. This is sound (only stricter
than needed) and loses only such runs. -/
def BadInboundsLog (F : FTab) (x : VPos) : Prop :=
  ∃ (id : raw_id) (fl : gep_flags) (t du : dtyp) (e : exp dtyp) (idxs : List (dtyp × exp dtyp))
      (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue) (vs : List dvalue) (a : Z) (aid : N)
      (le : LogE) (steps : List (Z × Z)),
    x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs)), md) :: c ∧
    gepFlagged fl = true ∧ EvalTo F (some du) e x.st v ∧ ptrOf v = some (a, aid) ∧
    x.log aid = some le ∧
    idxs.length = vs.length ∧ (∀ ie w, (ie, w) ∈ idxs.zip vs → EvalTo F (some ie.1) ie.2 x.st w) ∧
    Vellvm.Semantics.Operations.Gep.gep_steps t vs = Vellvm.Semantics.EOU.raise_ret (some steps) ∧
    gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
      (a.toInt - le.base.toInt) le.size.toNat steps = false

/-- **An `inbounds` `getelementptr` off a null-provenance address** (`GepExcused`'s second
disjunct; a D-0007-kind V-deviation): the base operand is
a pointer `(a, some [])` (`null`, or a gep off it) at a nonzero address `a`, the gep is `inbounds`,
and its indices are not all zero. Vellvm checks `inbounds` only at address 0
(`gep_flags_violated`, `Operations/Gep.lean:204-208`), so it gives a value; LLVM2Lean's `.val p`
with `p.blk = 0` is the null block, out of every object, so `inbounds` makes it poison
(`Sem/Gep.lean:186-195`). Example: `%q = getelementptr i8, ptr null, i64 5` then
`%r = getelementptr inbounds i8, ptr %q, i64 1`. Not `Bad`: address 0 (poison on both sides), a
flagless gep, `nusw`/`nuw` without `inbounds` (both sides agree off wrap), all-zero indices
(`RunHypF3Examples`, section G3). -/
def BadInboundsNull (F : FTab) (x : VPos) : Prop :=
  ∃ (id : raw_id) (fl : gep_flags) (t du : dtyp) (e : exp dtyp) (idxs : List (dtyp × exp dtyp))
      (md : List (metadata dtyp)) (c : code dtyp) (a : Z) (vs : List dvalue) (steps : List (Z × Z)),
    x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs)), md) :: c ∧
    fl.gep_inbounds = true ∧ EvalTo F (some du) e x.st (Equiv.Ops.vptr (a, some [])) ∧
    a.toInt ≠ 0 ∧
    idxs.length = vs.length ∧ (∀ ie w, (ie, w) ∈ idxs.zip vs → EvalTo F (some ie.1) ie.2 x.st w) ∧
    Vellvm.Semantics.Operations.Gep.gep_steps t vs = Vellvm.Semantics.EOU.raise_ret (some steps) ∧
    (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false

/-- **A flagged `getelementptr` that LLVM2Lean makes poison and Vellvm does not**: out of its logged
object (`BadInboundsLog`, D-0007/D-0020) or `inbounds` off a nonzero null-provenance address
(`BadInboundsNull`, G3). -/
def BadInbounds (F : FTab) (x : VPos) : Prop := BadInboundsLog F x ∨ BadInboundsNull F x

/-- Every `BadInbounds` position has a `getelementptr` at its head (for controls that refute
`BadInbounds` from the head instruction). -/
theorem badInbounds_head {F : FTab} {x : VPos} (h : BadInbounds F x) :
    ∃ (id : raw_id) (fl : gep_flags) (t du : dtyp) (e : exp dtyp) (idxs : List (dtyp × exp dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs)), md) :: c := by
  rcases h with ⟨id, fl, t, du, e, idxs, md, c, -, -, -, -, -, -, h, -⟩ |
    ⟨id, fl, t, du, e, idxs, md, c, -, -, -, h, -⟩
  · exact ⟨id, fl, t, du, e, idxs, md, c, h⟩
  · exact ⟨id, fl, t, du, e, idxs, md, c, h⟩

/-- Vellvm's live bytes: the bindings of its memory map (`LiveBound.VLive`). -/
def vlive (σ : state) : Nat :=
  (Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (state_memory_stack σ))).length

/-- Vellvm's live-byte budget in `MemBound`: `PlaceOk.B / 2 = 2^21` (`LiveBound.BV`). -/
def BV : Nat := Equiv.Ops.PlaceOk.B / 2

/-- **An allocation within the budget**: three separate
conjuncts over Vellvm's live bytes `live` *before* the allocation, the requested size `req` and the
declared alignment `al`: (1) `req < 2^63` (D-0036's bound); (2) `live + req ≤ BV`, with
`BV = PlaceOk.B / 2` and `PlaceOk.B` the named bound derived from LLVM2Lean's layout top `2^47`
(`Target.layout`, `IR/Memory/Mem.lean:302`); (3) `al ≤ PlaceOk.B`; (4) `addr + req < 2^62`, with
`addr` Vellvm's address for this allocation (`nextAddr`): it gives `MemF3.VAddrBound`'s
`base + k.size < 2^63` at the new block from
`SizeBound` (`k.size ≤ 2·req`) without a layout invariant on Vellvm's greatest key. Its corpus
cost, with `bound = ¬AllocOk`, is measured 0 on the corpus and every generated set.
It reads only the request and the state before the allocation, so
deciding it never needs Vellvm to perform the allocation (`RunHypF3Examples.big_not_allocOk`).
The live count is raw bytes, with no block count and no `max size 1`: LLVM2Lean's `Layout.Disjoint`
(`IR/Memory/Layout.lean:74-76`) is `s = 0 ∨ r.size = 0 ∨ …`, so zero-size blocks and requests block
no candidate address (`PlaceOk.count_blocked`'s `r.size = 0` case), and `PlaceOk.alloc_ne_oom` holds
for every memory (`RunHypF3Examples.zeros_2p23_alloca_ne_oom`: `2^23` zero-size blocks).
F3 has no `malloc`; F4's run hypotheses apply the same predicate at `malloc`'s request. -/
def AllocOk (live req al : Nat) (addr : Int) : Prop :=
  req < 2 ^ 63 ∧ live + req ≤ BV ∧ al ≤ Equiv.Ops.PlaceOk.B ∧ addr + req < 2 ^ 62

instance (live req al : Nat) (addr : Int) : Decidable (AllocOk live req al addr) := by
  unfold AllocOk; infer_instance

/-- **Vellvm's address for the next allocation** at alignment `al`: `next_key_with_alignment` of
its memory map, the answer `memM_interp` gives to `Cnext_key` (`Handlers/Memory.lean:71-89`,
reached from `alloca` through `allocate_bytes` → `get_free_block`). It is read in the state
*before* the allocation. -/
def nextAddr (σ : state) (al : Nat) : Int :=
  (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (Memory_stack_memory (state_memory_stack σ)) (N.ofNat al)).toInt

/-- **An `alloca` over the budget** at the head of `x` (`MemBound`), at the state *before* the
allocation: the request is `n × Store_size t` (`n` from the `num_elements` operand). -/
def BadBound (F : FTab) (x : VPos) : Prop :=
  ∃ (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp) (n : N),
    x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c ∧ AllocaCount F anns x.st n ∧
    ¬ AllocOk (vlive x.st.1) (n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
      (declAlign t anns).toNat (nextAddr x.st.1 (declAlign t anns).toNat)

/-- Any of the four. -/
def Bad (F : FTab) (x : VPos) : Prop :=
  BadAccess F x ∨ BadInbounds F x ∨ BadAlign F x ∨ BadBound F x

/-- **AccessInRange** (D-0045 and D-0026): no access outside `[0, 2^64)` or past Vellvm's
allocation (`BadAccess`). -/
def AccessInRange (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach p F x → ¬ BadAccess F x
/-- **InboundsInObject** (D-0007, D-0020, G3). -/
def InboundsInObject (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach p F x → ¬ BadInbounds F x
/-- **AlignedRun** (D-0009). -/
def AlignedRun (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach p F x → ¬ BadAlign F x
/-- **MemBound**. -/
def MemBound (p : Equiv.Fragment.Prog) : Prop := ∀ F x, Reach p F x → ¬ BadBound F x

/-! ## Excused segments -/

/-- The segment `cv` runs to the head of position `x`. -/
def SegAt (F : FTab) (cv : SegV) (x : VPos) : Prop :=
  cv.bmap = x.top.bmap ∧ cv.va = x.top.va ∧
  ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
    ∀ k : block_id ⊕ dvalue → CFGtop T,
    TauTo (r.run (ITree.bind cv.seg k) cv.st)
      (r.run (ITree.bind (ITree.bind (denote_code x.top.code x.top.va)
        (fun _ => denote_terminator x.top.term)) k) x.st)

/-- **An excused segment** (StepF3's alternative 5), at the position `x` where the segment `cv`
starts: the run machine goes from `x` to a position `y` inside `cv` (`SegAt`) whose next
instruction is `Bad`. The position is the relation's (`R μ x cv cl`), not a witness of the lock's
choosing, so the glue, which keeps `Reach p F x`, gets `Reach p F y` by `Reach.steps` and refutes
it with `runHyp_not_bad` (an existential position could carry a log that
`p`'s run never builds). -/
def ExcusedV (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VStepsN q F x y ∧ SegAt F cv y ∧ Bad F y

/-- `ExcusedV` over any run machine `S` (reflexive-transitive steps), for fragments whose machine
extends F3's (F4: library calls). `ExcusedVG (VStepsN q F) F` is `ExcusedV q F` (`excusedVG_vstepsN`). -/
def ExcusedVG (S : VPos → VPos → Prop) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, S x y ∧ SegAt F cv y ∧ Bad F y

theorem excusedVG_vstepsN {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV} :
    ExcusedVG (VStepsN q F) F x cv ↔ ExcusedV q F x cv := Iff.rfl

/-- **MemBoundFails**, the `MemBound` part of `ExcusedV` (for `InstrF3.ExcusedI3`). -/
def MemBoundFails (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VStepsN q F x y ∧ SegAt F cv y ∧ BadBound F y

theorem memBoundFails_excused {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV} (h : MemBoundFails q F x cv) :
    ExcusedV q F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, hxy, hs, .inr (.inr (.inr hb))⟩

theorem VSteps.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VSteps q F x y) (h2 : VSteps q F y z) :
    VSteps q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

/-- The positions of `p`'s run are closed under the run machine. -/
theorem Reach.steps {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (h : Reach p F x)
    (hxy : VStepsN (Equiv.Corr.lower p) F x y) : Reach p F y :=
  let ⟨fv, a, s0, x0, ht, he, hs, hpin, hargs⟩ := h; ⟨fv, a, s0, x0, ht, he, hs.trans hxy, hpin, hargs⟩

/-- `p`'s positions are positions of `F`. -/
theorem Reach.reachF {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach p F x) : ReachF (Equiv.Corr.lower p) F x :=
  let ⟨fv, a, s0, x0, _, he, hs, _, _⟩ := h; ⟨fv, a, s0, x0, he, hs.vsteps⟩

/-! ## The pin's consequences (rule 6) -/

/-- **Every key of the entry memory is below `16 · (2 + |module|)`**. -/
theorem EntryPin.key_lt {q : mcfg dtyp} {s0 : FusedS} (h : EntryPin q s0) (k : Z)
    (hk : Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none) :
    k.toInt < 16 * ((2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length : Nat) : Int) := by
  obtain ⟨⟨_, hV⟩, hp⟩ := h
  have := hV.bound.keys k hk
  omega

/-- **Mutation**: an entry state with a byte at or above `16 · (2 + |module|)` (for example a bogus
`s0` whose memory holds a byte at `2^62`) is not pinned, so no `Reach` position starts from it. -/
theorem not_entryPin_of_far_key {q : mcfg dtyp} {s0 : FusedS} (k : Z)
    (hk : Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none)
    (hfar : 16 * ((2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length : Nat) : Int) ≤ k.toInt) :
    ¬ EntryPin q s0 := fun h => by have := h.key_lt k hk; omega

/-- **Mutation**: an entry state whose provenance counter exceeds the module's slots is not pinned. -/
theorem not_entryPin_of_prov {q : mcfg dtyp} {s0 : FusedS}
    (hp : 2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length < s0.1.state_provenance.toNat) :
    ¬ EntryPin q s0 := fun h => by have := h.2; omega

/-- **`ArgsPin` at `interpreter`'s entry**: `interpreter_main_entry_F3`
(and `_F1`) run `denote_mcfg F _ fv (mainArgs p)`, so the pin is this lemma at their `p`. -/
theorem argsPin_mainArgs (pa : ptr) : ArgsPin (Equiv.Sim.VInstr.mainArgs pa) := ⟨pa, rfl⟩

/-- An oversized extra argument: `[2^62 x i8]` (its value is irrelevant to the block's size). -/
def bigArg : dtyp × dvalue :=
  (DTYPE_Array false 4611686018427387904 (DTYPE_Base (DTYPE_I 8)), DVALUE_Array false [])

/-- `@main`'s arguments with one oversized vararg appended. -/
def bigArgs (pa : ptr) : List (dtyp × dvalue) := Equiv.Sim.VInstr.mainArgs pa ++ [bigArg]

/-- **Mutation** (condition on `ArgsPin`): appending an oversized vararg to
`interpreter`'s arguments fails the pin. -/
theorem not_argsPin_bigArgs (pa : ptr) : ¬ ArgsPin (bigArgs pa) := by
  rintro ⟨pa', h⟩
  have := congrArg List.length h
  simp [bigArgs, Equiv.Sim.VInstr.mainArgs] at this

/-- Without the pin the conjunct is needed: for `@main (i32, ptr)`, `VMainEntry` passes `bigArg`
to the varargs block (`combine_lists_varargs`)… -/
theorem bigArgs_varargs {A : Type} (x y : A) (pa : ptr) :
    ∃ bs, combine_lists_varargs [x, y] (bigArgs pa) = Vellvm.Semantics.EOU.raise_ret (bs, [bigArg]) :=
  ⟨_, rfl⟩

/-- …whose packed-struct `alloca` is `2^62` bytes, so the `nextAddr` after it is at least `2^62`,
which `MemBound`/`AllocOk` (`nextAddr + req < 2^62`) reject. -/
theorem bigArg_block_size :
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
      (DTYPE_Struct true (List.map Prod.fst [bigArg])) = 4611686018427387904 := by
  decide +kernel

/-- **The pin from `interpreter_main_entry_F3`'s conclusions** (`VEntryF3` and
`prov(s0) = 2 + |definitions|`, with its `bound` field) for an F3 module (no globals, no
declarations). -/
theorem entryPin_of_entry {q : mcfg dtyp} {s0 : FusedS} (hg : q.m_globals = []) (hd : q.m_declarations = [])
    (hV : ∃ μ, VEntryF3 μ s0.1) (hp : s0.1.state_provenance.toNat = 2 + q.m_definitions.length) :
    EntryPin q s0 :=
  ⟨hV, by rw [hp, hg, hd]; simp⟩

end Equiv.Whole.RunHypF3
