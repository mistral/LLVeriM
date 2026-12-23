import Equiv.Whole.UBFreeF4VecPadOnlyRetR
import Equiv.Whole.KVPostCallPost
import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# `KVPostRet` of the lock's head caller (`kvPostRet_lock`)

The caller half of `ctxE_lock`: at a lock position `z` simulating a `Reach4`
position `x` (`SimPos`), the lock's head caller `c'` satisfies `KVPostRet F c' z.top z.st`.

Route: `SimPos` gives `CallerSim F c c'` with `x`'s real head caller `c` (same frame, same call-time
state, and two `CallPrem`s at the call site the frame is suspended at, one for each continuation).
At an actual return from `z.top = x.top`:

* the call's `CallSpecOut` at that return (`RetSpecAt`, the fact `PrefixLockRetResume.retResumeN5`
  proves inside its body through `frame_decomp`/`frame_callSpec`/`pinned_callData`);
* the real continuation is `callPost` at that site, with its attribute side conditions
  (`RealPostAt`, from `frame_decomp`, `realCallPrem_reach4` and `pinned_callData`);
* `kV_out_of_prems` turns `c'.kV`'s run into an output run of `callPost` to the same end, which is
  `callWrite` (`Sim.Call.VRun_call_post`), so `KVPostCallPost.callWrite_kvPost` gives the clause.

`RetSpecAt` and `RealPostAt` are named hypotheses: their proofs need additional lemmas. The helpers
`CallSpecOut`, `OutTo_cmp`, `OutTo_from_ret`, `OutTo_to_ret`, `prem_out`, `kV_out_of_prems`
correspond to `PrefixLockRetSpec` / `PrefixLockCallSideKV` (same text; `OutTo_cmp` calls the local
`vis_inj_k`). `OutTo_ret_det` has the `PrefixLockRetSpec.OutTo_ret_det` statement and is proved
through `OutTo_to_ret` (2 lines).
-/

namespace Equiv.Whole.KVPostRetLock

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller RunsTo VInstrT)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.VNormRunner (CallPrem)
open Equiv.Whole.UBFreeF4VecPadOnly (KVPostRet)
open Equiv.Whole.UBFreePrefixLockProofF4 (CallerSim CallersSim SimPos)
open Equiv.Whole.GlueExamples (ret_inj' tau_inj' ret_ne_tau tau_ne_ret ret_ne_vis tau_ne_vis)

set_option autoImplicit false

/-! ## Helpers for `PrefixLockRetSpec` and `PrefixLockCallSideKV` -/

/-- `PrefixLockRetSpec.CallSpecOut`. -/
def CallSpecOut (ctx : CallE ~> CFGtop) (c : CallE (exc ⊕ dvalue)) (s : FusedS) (y : exc ⊕ dvalue)
    (s' : FusedS) : Prop :=
  ∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T),
    ∃ w, OutTo (VRun ctx (ITree.bind (ctx c) k) s) w (VRun ctx (k y) s')

private theorem vis_inj_k {E : Type → Type} {A X : Type} {e e' : E X} {k k' : X → itree E A}
    (h : (Vis e k : itree E A) = Vis e' k') : k = k' := by
  have h' := congrArg observe h
  simp only [observe_Vis] at h'
  cases h'
  rfl

/-- `PrefixLockCallSideKV.OutTo_cmp`. -/
theorem OutTo_cmp {X : Type} {t a b : MCFGbot X} {w1 w2 : Equiv.Out}
    (h1 : OutTo t w1 a) (h2 : OutTo t w2 b) :
    (∃ w, OutTo a w b) ∨ (∃ w, OutTo b w a) := by
  induction h1 generalizing w2 with
  | refl t => exact .inl ⟨_, h2⟩
  | @tau t0 u0 w0 h ih =>
    generalize ht : (Tau t0 : MCFGbot X) = t' at h2
    cases h2 with
    | refl => subst ht; exact .inr ⟨_, .tau h⟩
    | tau h2' => have e := tau_inj' ht; subst e; exact ih h2'
    | out => exact absurd ht (tau_ne_vis _ _ _)
  | @out bs k w0 u0 h ih =>
    generalize ht : (Vis (.inl1 (IO_stdout bs)) k : MCFGbot X) = t' at h2
    cases h2 with
    | refl => subst ht; exact .inr ⟨_, .out h⟩
    | tau => exact absurd ht.symm (tau_ne_vis _ _ _)
    | out h2' => have e := vis_inj_k ht; subst e; exact ih h2'

/-- `PrefixLockCallSideKV.OutTo_from_ret`. -/
theorem OutTo_from_ret {X : Type} {a : X} {u : MCFGbot X} {w : Equiv.Out}
    (h : OutTo (Ret a) w u) : u = Ret a := by
  generalize ht : (Ret a : MCFGbot X) = t at h
  cases h with
  | refl => rfl
  | tau => exact absurd ht (ret_ne_tau _ _)
  | out => exact absurd ht (ret_ne_vis _ _ _)

/-- `PrefixLockCallSideKV.OutTo_to_ret`. -/
theorem OutTo_to_ret {X : Type} {t u : MCFGbot X} {a : X} {w1 w2 : Equiv.Out}
    (h1 : OutTo t w1 (Ret a)) (h2 : OutTo t w2 u) : ∃ w, OutTo u w (Ret a) := by
  rcases OutTo_cmp h1 h2 with ⟨w, h⟩ | h
  · rw [OutTo_from_ret h]; exact ⟨_, .refl _⟩
  · exact h

/-- `PrefixLockRetSpec.OutTo_ret_det`, through `OutTo_to_ret`. -/
theorem OutTo_ret_det {X : Type} {t : MCFGbot X} {w w' : Equiv.Out} {a b : X}
    (h1 : OutTo t w (Ret a)) (h2 : OutTo t w' (Ret b)) : a = b := by
  obtain ⟨_, h⟩ := OutTo_to_ret h1 h2
  exact ret_inj' (OutTo_from_ret h)

/-- `PrefixLockCallSideKV.prem_out`. -/
theorem prem_out {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop Unit}
    (hp : CallPrem F t s dt cc fv args K s1) {y : exc ⊕ dvalue} {s' : FusedS}
    (hy : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s') :
    ∃ w, OutTo (VRun (mcfg_ctx F) (ITree.bind t Ret) s) w (VRun (mcfg_ctx F) (ITree.bind (K y) Ret) s') := by
  have e1 := hp (VRunner (mcfg_ctx F) Unit) rfl Ret
  simp only [VRunner] at e1
  rw [VRun_call_event] at e1
  obtain ⟨w, hw⟩ := hy (fun y => ITree.bind (K y) Ret)
  exact ⟨w, OutTo.pre e1 (.tau hw)⟩

/-- `PrefixLockCallSideKV.kV_out_of_prems` (deduplicated). -/
theorem kV_out_of_prems {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt cc fv args K' s1)
    {y : exc ⊕ dvalue} {s' s'' : FusedS} (hy : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s')
    (h3 : RunsTo F (K y) s' () s'') :
    ∃ w, OutTo (VRun (mcfg_ctx F) (K' y) s') w (Ret (s'', ())) := by
  obtain ⟨w1, h1⟩ := prem_out hg hy
  obtain ⟨w2, h2⟩ := prem_out hr hy
  have e3 := h3 (VRunner (mcfg_ctx F) Unit) rfl Ret
  simp only [VRunner, VRun_ret] at e3
  have := OutTo_to_ret (h1.post e3) h2
  simpa only [bind_ret_r] using this

/-! ## The two n5spec facts, as named hypotheses -/

/-- **The call's `CallSpecOut` at an actual return** from a `Reach4` position, for the call site
its head caller is suspended at (`PrefixLockRetResume.retResumeN5`'s inner `hy`). -/
def RetSpecAt (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ (x : VPos) (c : VCaller) (cs : List VCaller) (v : dvalue) (s2 : FusedS) (fm : Frame),
    Equiv.Whole.GlueF4.Reach4 p F x → x.callers = c :: cs → x.top.code = [] →
    RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 →
    s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
    ∀ (b : block dtyp) (pre : code dtyp) (i : VInstrT) dt cc fv args,
      RM.find c.frm.cur c.frm.bmap = some b → b.blk_code = pre ++ i :: c.frm.code →
      CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c.kV c.st →
      CallSpecOut (mcfg_ctx F) (Call dt cc fv args) c.st (.inr v) (retSt c.st s2 fm)

/-- **The real continuation at the head caller's call site is `callPost`** (from `frame_decomp`,
`site_unique` (the pinned site is the pushing call), `callPrem_state`, `realCallPrem_reach4` and
`pinned_callData`), with the same call data and call-time state. -/
def RealPostAt (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ (x : VPos) (c : VCaller) (cs : List VCaller),
    Equiv.Whole.GlueF4.Reach4 p F x → x.callers = c :: cs →
    ∀ (b : block dtyp) (pre : code dtyp) (i : VInstrT) dt cc fv args,
      RM.find c.frm.cur c.frm.bmap = some b → b.blk_code = pre ++ i :: c.frm.code →
      CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c.kV c.st →
      ∃ (id : instr_id) (dt' : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
        ann_fun_attributes anns = [] ∧ (ann_ret_attributes anns).isEmpty = true ∧
        metadata_range md = none ∧
        CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args
          (Equiv.Sim.Call.callPost id dt' anns md) c.st

/-! ## Assembly -/

/-- A run of `callPost` on `.inr v` to a returned tree ends at `callWrite`. -/
theorem outTo_callPost_inr {F : FTab} (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    {v : dvalue} {s s' : FusedS} {w : Equiv.Out}
    (h : OutTo (VRun (mcfg_ctx F) (Equiv.Sim.Call.callPost id dt anns md (.inr v)) s) w (Ret (s', ()))) :
    s' = Equiv.Sim.Call.callWrite id v s := by
  have h2 := Equiv.Sim.Call.VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd Ret s v
  simp only [VRunner, VRun_ret, bind_ret_r] at h2
  have := OutTo_ret_det h (OutTo.of_TauTo h2)
  simp only [Prod.mk.injEq, and_true] at this
  exact this

/-- **`KVPostRet` of a simulated caller** `c'` (`CallerSim F c c'`), given the real caller's
`CallSpecOut` at the return and its real `callPost` continuation at the same site. -/
theorem kvPostRet_of_callerSim {F : FTab} {c c' : VCaller} {fr : VFrm} {s : FusedS}
    (hsim : CallerSim F c c')
    (hspec : ∀ (v : dvalue) (s2 : FusedS) (fm : Frame), fr.code = [] →
      RunsTo F (denote_terminator fr.term) s (.inr v) s2 →
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
      ∀ (b : block dtyp) (pre : code dtyp) (i : VInstrT) dt cc fv args,
        RM.find c.frm.cur c.frm.bmap = some b → b.blk_code = pre ++ i :: c.frm.code →
        CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c.kV c.st →
        CallSpecOut (mcfg_ctx F) (Call dt cc fv args) c.st (.inr v) (retSt c.st s2 fm))
    (hreal : ∀ (b : block dtyp) (pre : code dtyp) (i : VInstrT) dt cc fv args,
      RM.find c.frm.cur c.frm.bmap = some b → b.blk_code = pre ++ i :: c.frm.code →
      CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c.kV c.st →
      ∃ (id : instr_id) (dt' : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
        ann_fun_attributes anns = [] ∧ (ann_ret_attributes anns).isEmpty = true ∧
        metadata_range md = none ∧
        CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args
          (Equiv.Sim.Call.callPost id dt' anns md) c.st) :
    KVPostRet F c' fr s := by
  obtain ⟨-, hst, b, pre, i, dt, cc, fv, args, hb, hbc, hp, hp', -⟩ := hsim
  intro v s2 s3 fm hc hr hfm hk
  rw [← hst] at hp' hfm hk ⊢
  obtain ⟨id, dt', anns, md, hfa, hra, hmd, hR⟩ := hreal b pre i dt cc fv args hb hbc hp
  obtain ⟨w, hw⟩ := kV_out_of_prems hp' hR (hspec v s2 fm hc hr hfm b pre i dt cc fv args hb hbc hp) hk
  rw [outTo_callPost_inr id dt' anns md hfa hra hmd hw]
  exact (Equiv.Whole.KVPostCallPost.callWrite_kvPost id v _).2

/-- **The caller half of `ctxE_lock`**: at a lock position `z` simulating a `Reach4` position `x`,
the lock's head caller satisfies `KVPostRet` at `z`'s top frame and state. -/
theorem kvPostRet_lock {p : Equiv.Fragment.Prog} {F : FTab} (hS : RetSpecAt p F) (hP : RealPostAt p F)
    {x z : VPos} (hx : Equiv.Whole.GlueF4.Reach4 p F x) (hsim : SimPos F x z) :
    ∀ c' cs', z.callers = c' :: cs' → KVPostRet F c' z.top z.st := by
  intro c' cs' hz
  obtain ⟨htop, hst, -, hcs⟩ := hsim
  rcases hxc : x.callers with _ | ⟨c, cs⟩
  · rw [hxc, hz] at hcs; exact hcs.elim
  · rw [hxc, hz] at hcs
    rw [← htop, ← hst]
    exact kvPostRet_of_callerSim hcs.1
      (fun v s2 fm hc hr hfm => hS x c cs v s2 fm hx hxc hc hr hfm)
      (hP x c cs hx hxc)

end Equiv.Whole.KVPostRetLock
