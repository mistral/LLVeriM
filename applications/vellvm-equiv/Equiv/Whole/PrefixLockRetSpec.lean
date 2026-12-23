import Equiv.Whole.PrefixLockL4
import Equiv.Whole.PrefixLockLocalsStep
import Equiv.Whole.CallPremState

/-!
# Layer 4: the callee's `CallSpec` from its frame run

This file
states the fact the return leg R needs at a `VStep.ret` (`callerSim_ret_runsTo`'s `hy`): the callee
entered by a `VStep.call` with call data `dt cc fv args` from the call-time state `s1`, run in its
own frame (every position keeps the caller stack `c :: cs` as a suffix, nested calls allowed) to a
`ret` of `v` in `s2`, has the output-tolerant specification `CallSpecOut` of `Call dt cc fv args` from
`s1` to `(.inr v, retSt s1 s2 fm)` (a callee may print, so the run to the
return is an `OutTo`, not a `TauTo`). Nested calls on the frame run need `callee_spec`'s side
conditions, carried by `hside` (`CallSide`) and discharged on `Reach4` by `callSide_reach4`.

**Status: `frame_callSpec` and `frameSteps_locals` are proved (`frame_main`, below, carries the
locals stack's tail) from the one-step locals lemmas of `PrefixLockLocalsStep`, all proved
(`libCallStep_io_locals` included); `pinned_callData` and the `OutTo` consumers
(`OutTo_ret_det`, `vstep_call_kV_runsTo_out`, `callerSim_ret_runsTo_out`) are proved; `callSide_reach4`
is proved in `PrefixLockRetResume`, below its inputs.** The proof is by induction on the
frame path, strengthened to every intermediate position): the invariant is
`OutTo` (some output) ` (VRun (mcfg_ctx F) (bind (mcfg_ctx F (Call dt cc fv args)) k) s1) (tv F cv_y (retK dfg dt args k))`
for the segment `cv_y` of `y`'s frame. It holds at the entry by `GlueF1.callee_enter`. Non-call
steps and jumps advance it by `RunsTo` (`Runner` laws of `rK`). A nested call advances it from its
call position to its resume by this lemma at a strictly shorter path (the nested callee's frame
run), through `Runner.call` and `rK_resume`. At the `ret`, `GlueF1.callee_spec`'s last step
(`rK_ret`, `Run_retK`) closes it.
-/

namespace Equiv.Whole.PrefixLockRetSpec

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VCaller VStep RunsTo entryFrm)
open Equiv.Whole.GlueF4 (VStep4 OutTo LibTable)
open Equiv.Whole.VNormRunner (CallPrem)
open Equiv.Whole.PrefixLockLocalsStep (isInvoke runsTo_instr_locals runsTo_intr_locals runsTo_term_locals
  runsTo_phis_locals libCallStep_io_locals)
open Equiv.Whole.GlueExamples (ret_inj' tau_inj' ret_ne_tau tau_ne_ret ret_ne_vis tau_ne_vis)

set_option autoImplicit false

/-- **A call's output-tolerant specification**: from `s`,
the call `c` returns `y` in `s'` after writing some output `w`, whatever the caller does next. A
callee that calls `puts`/`putchar` (`LibCallStep.io`) crosses `Vis (IO_stdout bs)` before its `ret`,
so `CallSpec`'s `TauTo` is false for it; this is the `OutTo` that `GlueF4.EndsF4.callRet` uses. -/
def CallSpecOut (ctx : CallE ~> CFGtop) (c : CallE (exc ⊕ dvalue)) (s : FusedS) (y : exc ⊕ dvalue)
    (s' : FusedS) : Prop :=
  ∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T),
    ∃ w, OutTo (VRun ctx (ITree.bind (ctx c) k) s) w (VRun ctx (k y) s')

/-- **The callee side conditions at a call head**: at a position `x` whose
head is a `call`, every `VStep.call` datum (`CallPrem`, the callee `dfg` bound at `fv` by `F` and
by `x`'s global environment) satisfies `GlueF1.callee_spec`'s side conditions, which
`VStep.call` itself does not check (Vellvm's `denote_function` raises on a cconv mismatch, too
few arguments, or return/parameter attributes). -/
def CallSide (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (s1 : FusedS) (dt : dtyp) (cc : cconv)
    (fv : dvalue) (args : List (dtyp × dvalue)) (kV : exc ⊕ dvalue → CFGtop Unit)
    (dfg : definition dtyp (cfg dtyp)),
    x.top.code = i :: c → Equiv.Whole.RunHypF3.isCall i = true →
    CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1 →
    lookup_defn fv F = some (denote_function dfg) → dfg ∈ q.m_definitions →
    Maps.lookup (dc_name (df_prototype dfg)) x.st.2.2 = some fv →
    Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
    cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true ∧
    (dc_param_attrs (df_prototype dfg)).1 = [] ∧
    (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true ∧
    (df_args dfg).length = args.length ∧
    (∀ b0 : block dtyp, RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      b0.blk_phis = []) ∧
    s1 = x.st ∧
    (∀ (y : exc ⊕ dvalue) (s' s'' : FusedS), CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s' →
      RunsTo F (kV y) s' () s'' → s''.2.1.2 = s'.2.1.2)

/-- **A run inside one frame and its callees**: `VStep4`s whose every position keeps the caller
stack `cs` as a suffix (so the frame entered with callers `cs` is never popped on the way). -/
inductive FrameSteps (q : mcfg dtyp) (F : FTab) (cs : List VCaller) : VPos → VPos → Prop where
  | refl (x : VPos) : FrameSteps q F cs x x
  | step {x y z : VPos} : VStep4 q F x y → (∃ ext, y.callers = ext ++ cs) →
      FrameSteps q F cs y z → FrameSteps q F cs x z

/-- The callee's entry position after a `VStep.call` from `s1` with caller cell `c`. -/
def calleeEntry (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) (c : VCaller) (cs : List VCaller)
    (s1 : FusedS) (args : List (dtyp × dvalue)) (log : N → Option Equiv.Whole.RunHypF3.LogE) : VPos :=
  ⟨entryFrm dfg b0 (some (callVa s1)), c :: cs, callSt s1 dfg args, log⟩

/-! ## The frame-run induction (proof of `frame_callSpec`) -/

/-- `FrameSteps` with its length, for the strong induction over nested calls. -/
inductive FrameStepsN (q : mcfg dtyp) (F : FTab) (cs : List VCaller) : Nat → VPos → VPos → Prop where
  | refl (x : VPos) : FrameStepsN q F cs 0 x x
  | step {n : Nat} {x y z : VPos} : VStep4 q F x y → (∃ ext, y.callers = ext ++ cs) →
      FrameStepsN q F cs n y z → FrameStepsN q F cs (n + 1) x z

theorem FrameStepsN.toFS {q : mcfg dtyp} {F : FTab} {cs : List VCaller} {n : Nat} {x y : VPos}
    (h : FrameStepsN q F cs n x y) : FrameSteps q F cs x y := by
  induction h with
  | refl => exact .refl _
  | step h1 h2 _ ih => exact .step h1 h2 ih

theorem FrameSteps.toN {q : mcfg dtyp} {F : FTab} {cs : List VCaller} {x y : VPos}
    (h : FrameSteps q F cs x y) : ∃ n, FrameStepsN q F cs n x y := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step h1 h2 _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step h1 h2 hn⟩

theorem FrameSteps.trans {q : mcfg dtyp} {F : FTab} {cs : List VCaller} {x y z : VPos}
    (h1 : FrameSteps q F cs x y) (h2 : FrameSteps q F cs y z) : FrameSteps q F cs x z := by
  induction h1 with
  | refl => exact h2
  | step ha hb _ ih => exact .step ha hb (ih h2)

/-- A frame run keeps the global environment (`VStep4`'s last conjunct). -/
theorem FrameSteps.genv_eq {q : mcfg dtyp} {F : FTab} {cs : List VCaller} {x y : VPos}
    (h : FrameSteps q F cs x y) : y.st.2.2 = x.st.2.2 := by
  induction h with
  | refl => rfl
  | step ha _ _ ih => exact ih.trans ha.2

/-- A frame run of a callee is a frame run of its caller. -/
theorem FrameSteps.weaken {q : mcfg dtyp} {F : FTab} {d : VCaller} {cs : List VCaller} {x y : VPos}
    (h : FrameSteps q F (d :: cs) x y) : FrameSteps q F cs x y := by
  induction h with
  | refl => exact .refl _
  | step ha hb _ ih =>
    obtain ⟨ext, he⟩ := hb
    exact .step ha ⟨ext ++ [d], by rw [he]; simp⟩ ih

/-- A `VStep4` keeps, pushes onto or pops the callers. -/
theorem vstep4_callers {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4 q F x y) :
    y.callers = x.callers ∨ (∃ d, y.callers = d :: x.callers) ∨ (∃ d, x.callers = d :: y.callers) := by
  obtain ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩ := h
  · cases hv with
    | instr => exact .inl rfl
    | call => exact .inr (.inl ⟨_, rfl⟩)
    | jump => exact .inl rfl
    | ret => exact .inr (.inr ⟨_, rfl⟩)
  · cases hl <;> exact .inl rfl

/-- A `VStep4` from callers `c :: D` to callers `D` is `VStep.ret` to `c`. -/
theorem vstep4_pop {q : mcfg dtyp} {F : FTab} {z z' : VPos} {c : VCaller} {D : List VCaller}
    (h : VStep4 q F z z') (hz : z.callers = c :: D) (hz' : z'.callers = D) :
    ∃ (v : dvalue) (s2 : FusedS) (fm : Frame) (s3 : FusedS),
      z.top.code = [] ∧ RunsTo F (denote_terminator z.top.term) z.st (.inr v) s2 ∧
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 ∧ z' = ⟨c.frm, D, s3, z.log⟩ := by
  have hne : ∀ {l : List VCaller}, l = c :: l → False := fun h => by
    have := congrArg List.length h; simp at this
  obtain ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩ := h
  · cases hv with
    | instr => simp only at hz hz'; subst hz'; exact (hne hz).elim
    | call =>
      simp only at hz hz'; subst hz'
      have := congrArg List.length hz; simp at this; omega
    | jump => simp only at hz hz'; subst hz'; exact (hne hz).elim
    | ret fr c0 cs0 s s2 s3 log v fm hc hr hfm hk =>
      simp only [List.cons.injEq] at hz hz'
      obtain ⟨rfl, rfl⟩ := hz
      exact ⟨v, s2, fm, s3, hc, hr, hfm, hk, rfl⟩
  · cases hl <;> (simp only at hz hz'; subst hz'; exact (hne hz).elim)

/-- **Splitting a frame run at the return of a nested call**: a run at depth `D` from a position
inside a callee `c'` (callers `ext ++ c' :: D`) to depth `D` passes through the `VStep.ret` that pops
`c'`, from a position at depth `c' :: D` reached by a frame run of `c'`. -/
theorem frameStepsN_split {q : mcfg dtyp} {F : FTab} {c' : VCaller} {D : List VCaller} :
    ∀ {n : Nat} {x y : VPos}, FrameStepsN q F D n x y → ∀ ext, x.callers = ext ++ c' :: D →
      y.callers = D →
      ∃ (z z' : VPos) (n1 n2 : Nat), FrameStepsN q F (c' :: D) n1 x z ∧ z.callers = c' :: D ∧
        VStep4 q F z z' ∧ z'.callers = D ∧ FrameStepsN q F D n2 z' y ∧ n1 + 1 + n2 = n := by
  intro n x y h
  induction h with
  | refl x =>
    intro ext hx hy
    rw [hy] at hx
    have := congrArg List.length hx; simp at this; omega
  | @step n x x1 y hxy hy1 hrest ih =>
    intro ext hx hyD
    obtain ⟨ext1, hx1⟩ := hy1
    by_cases hD : x1.callers = D
    · have hext : ext = [] := by
        rcases vstep4_callers hxy with h | ⟨d, h⟩ | ⟨d, h⟩
        · rw [hD, hx] at h; have := congrArg List.length h
          simp only [List.length_append, List.length_cons] at this; omega
        · rw [hD, hx] at h; have := congrArg List.length h
          simp only [List.length_append, List.length_cons] at this; omega
        · rw [hD, hx] at h; have := congrArg List.length h
          simp only [List.length_append, List.length_cons] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
      subst hext
      exact ⟨x, x1, 0, n, .refl _, by simpa using hx, hxy, hD, hrest, by omega⟩
    · have hx1' : ∃ ext', x1.callers = ext' ++ c' :: D := by
        rcases vstep4_callers hxy with h | ⟨d, h⟩ | ⟨d, h⟩
        · exact ⟨ext, by rw [h, hx]⟩
        · exact ⟨d :: ext, by rw [h, hx]; rfl⟩
        · rw [hx] at h
          cases ext with
          | nil => simp only [List.nil_append, List.cons.injEq] at h; exact absurd h.2.symm hD
          | cons e ext'' => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨ext'', h.2.symm⟩
      obtain ⟨ext', hx1'⟩ := hx1'
      obtain ⟨z, z', n1, n2, h1, hzc, hzz, hz'c, h2, hn⟩ := ih ext' hx1' hyD
      exact ⟨z, z', n1 + 1, n2, .step hxy ⟨ext', hx1'⟩ h1, hzc, hzz, hz'c, h2, by omega⟩

/-- The rest of a frame's function body: its code, its terminator, then the graph after the block. -/
def body (fr : Equiv.Whole.RunHypF3.VFrm) : CFGtop dvalue :=
  ITree.bind (ITree.bind (denote_code fr.code fr.va) (fun _ => denote_terminator fr.term))
    (fun r => ITree.bind (Equiv.Whole.GlueF1.ocfgK fr.bmap fr.va fr.cur r) Equiv.Whole.GlueF1.cfgK)

/-- Vellvm's tree at a frame position, the function's result going to `K` (`GlueF1.tv` of the
position's segment). -/
def Tx (F : FTab) {T : Type} (K : exc ⊕ dvalue → CFGtop T) (x : VPos) : MCFGbot (FusedS × T) :=
  (Equiv.Whole.GlueF1.rK F K).run (body x.top) x.st

theorem body_cons {fr : Equiv.Whole.RunHypF3.VFrm} {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (h : fr.code = i :: c) :
    body fr = ITree.bind (denote_instr i fr.va) (fun _ => body { fr with code := c }) := by
  simp only [body, h, denote_code_cons, bind_bind]

theorem body_nil {fr : Equiv.Whole.RunHypF3.VFrm} (h : fr.code = []) :
    body fr = ITree.bind (denote_terminator fr.term)
      (fun r => ITree.bind (Equiv.Whole.GlueF1.ocfgK fr.bmap fr.va fr.cur r) Equiv.Whole.GlueF1.cfgK) := by
  simp only [body, h, denote_code_nil, bind_ret_l]

theorem Tx_ret {F : FTab} {T : Type} (K : exc ⊕ dvalue → CFGtop T) {y : VPos} {v : dvalue}
    {s2 : FusedS} (hyt : y.top.code = [])
    (hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) s2) :
    TauTo (Tx F K y) (VRun (mcfg_ctx F) (K (.inr v)) s2) := by
  unfold Tx; rw [body_nil hyt]
  exact (hr (Equiv.Whole.GlueF1.rK F K) rfl _).trans (.of_eq (Equiv.Whole.GlueF1.rK_ret F K _ _ _ _ _))

theorem jump_eq {F : FTab} {T : Type} (K : exc ⊕ dvalue → CFGtop T) {bmap : rmap (block dtyp)}
    {va : Option ptr} {cur tgt : block_id} {b : block dtyp} (hb : RM.find tgt bmap = some b)
    (s : FusedS) :
    (Equiv.Whole.GlueF1.rK F K).run
        (ITree.bind (Equiv.Whole.GlueF1.ocfgK bmap va cur (.inl tgt)) Equiv.Whole.GlueF1.cfgK) s =
      Tau ((Equiv.Whole.GlueF1.rK F K).run (ITree.bind (denote_phis cur b.blk_phis)
        (fun _ => body ⟨bmap, va, tgt, b.blk_code, b.blk_term⟩)) s) := by
  simp only [Equiv.Whole.GlueF1.ocfgK, bind_tau, (Equiv.Whole.GlueF1.rK F K).tau]
  rw [Equiv.Whole.GlueF1.ocfg_some_eq _ _ _ _ _ hb]
  simp only [body, denote_block_eq, bind_bind]

/-- The callee's entry segment (`GlueF1.entryV`) is the frame tree at `calleeEntry` once the entry
block has no `φ`. -/
theorem tv_entry {F : FTab} {T : Type} (K : exc ⊕ dvalue → CFGtop T) {dfg : definition dtyp (cfg dtyp)}
    {b0 : block dtyp} {dt : dtyp} {args : List (dtyp × dvalue)} {s1 : FusedS} {c : VCaller}
    {cs : List VCaller} {log : N → Option Equiv.Whole.RunHypF3.LogE} (hphi : b0.blk_phis = []) :
    Equiv.Whole.GlueF1.tv F (Equiv.Whole.GlueF1.entryV dfg b0 dt args s1) K =
      Tx F K (calleeEntry dfg b0 c cs s1 args log) := by
  rw [Equiv.Whole.GlueF1.tv_eq]
  simp only [Tx, body, Equiv.Whole.GlueF1.entryV, calleeEntry, entryFrm, denote_block_eq, hphi,
    denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l, Vellvm.Utils.ListUtil.map_monad]

/-- A callee's `CallSpecOut` from its frame tree's `OutTo` to the `ret` (`GlueF1.callee_spec`'s
composition: `callee_enter`, the frame run, `Run_retK`). -/
theorem callSpecOut_of_frame {F : FTab} {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {s1 : FusedS} {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    {c : VCaller} {cs : List VCaller} {log : N → Option Equiv.Whole.RunHypF3.LogE}
    {v : dvalue} {s2 : FusedS} {fm : Frame}
    (hfv : lookup_defn fv F = some (denote_function dfg))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true)
    (hra : (dc_param_attrs (df_prototype dfg)).1 = [])
    (hpa : (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args dfg).length = args.length)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hphi : b0.blk_phis = [])
    (hm : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
      ∃ w, OutTo (Tx F K (calleeEntry dfg b0 c cs s1 args log)) w (VRun (mcfg_ctx F) (K (.inr v)) s2))
    (hls : s2.2.1.2 = s1.2.1.1 :: s1.2.1.2)
    (hfm : s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc s1.1.state_memory_stack.Memory_stack_frame_stack fm) :
    CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 (.inr v) (retSt s1 s2 fm) := by
  intro T k
  obtain ⟨w, hw⟩ := hm (Equiv.Sim.VInstr.retK dfg dt args k)
  refine ⟨w, OutTo.pre (Equiv.Whole.GlueF1.callee_enter F dt cc fv args s1 dfg b0 hfv hchk hcc hpa hlen hb0 k) ?_⟩
  rw [tv_entry _ hphi (c := c) (cs := cs) (log := log)]
  exact OutTo.post hw
    (Equiv.Sim.VInstr.Run_retK (VRunner (mcfg_ctx F) T) dfg dt args s1 s2 v fm hra hfa hfm hls k)

/-- **The frame-run induction**: along a frame run at depth `D` from a position of depth `D`, the
tail of the locals stack is kept (the callers' local frames; at a callee's `ret` this is
`Run_retK`'s `hls`), and if the run ends at a `ret` of `v` in `s2`, the
position's tree runs to the function's continuation at `v` in `s2`, after some output. Strong
induction on the run's length: a nested call is this lemma at the nested callee's (strictly
shorter) frame run, then `callSpecOut_of_frame`; its locals are restored by `retSt` and
`CallSide`'s `kV` conjunct. -/
theorem frame_main {q : mcfg dtyp} {F : FTab} (n : Nat) :
    ∀ (D : List VCaller) (x y : VPos), FrameStepsN q F D n x y →
      x.callers = D → y.callers = D →
      (∀ x', FrameSteps q F D x x' → CallSide q F x') →
      (∀ x', FrameSteps q F D x x' → isInvoke x'.top.term = false) →
      LibTable q F x.st.2.2 →
      y.st.2.1.2 = x.st.2.1.2 ∧
      ∀ (v : dvalue) (s2 : FusedS), y.top.code = [] →
        RunsTo F (denote_terminator y.top.term) y.st (.inr v) s2 →
        ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
          ∃ w, OutTo (Tx F K x) w (VRun (mcfg_ctx F) (K (.inr v)) s2) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro D x y hN hx hy hside hinv hL
  cases hN with
  | refl => exact ⟨rfl, fun v s2 hyt hr T K => ⟨{}, OutTo.of_TauTo (Tx_ret K hyt hr)⟩⟩
  | @step m _ x1 _ hst hx1 hrest =>
    have hside1 : ∀ x', FrameSteps q F D x1 x' → CallSide q F x' :=
      fun x' h => hside x' (.step hst hx1 h)
    have hinv1 : ∀ x', FrameSteps q F D x1 x' → isInvoke x'.top.term = false :=
      fun x' h => hinv x' (.step hst hx1 h)
    have hL1 : LibTable q F x1.st.2.2 := hst.2.symm ▸ hL
    have cont : x1.callers = D → x1.st.2.1.2 = x.st.2.1.2 →
        (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ w0, OutTo (Tx F K x) w0 (Tx F K x1)) →
        y.st.2.1.2 = x.st.2.1.2 ∧
        ∀ (v : dvalue) (s2 : FusedS), y.top.code = [] →
          RunsTo F (denote_terminator y.top.term) y.st (.inr v) s2 →
          ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
            ∃ w, OutTo (Tx F K x) w (VRun (mcfg_ctx F) (K (.inr v)) s2) := fun hc hl0 h0 => by
      obtain ⟨hl, ho⟩ := ih m (by omega) D x1 y hrest hc hy hside1 hinv1 hL1
      refine ⟨hl.trans hl0, fun v s2 hyt hr T K => ?_⟩
      obtain ⟨w0, hw0⟩ := h0 K
      obtain ⟨w, hw⟩ := ho v s2 hyt hr K
      exact ⟨w0 ++ w, hw0.trans hw⟩
    obtain ⟨⟨hv, -⟩ | ⟨hl, hH⟩, -⟩ := id hst
    · cases hv with
      | instr fr i c cs s s' log log' hc hic hrun hlog =>
        refine cont hx (runsTo_instr_locals hic hrun) (fun K => ⟨{}, OutTo.of_TauTo ?_⟩)
        unfold Tx; rw [body_cons hc]
        exact hrun (Equiv.Whole.GlueF1.rK F K) rfl _
      | jump fr cs s s' s'' log tgt b hc hrun hb hphis =>
        refine cont hx ((runsTo_phis_locals hphis).trans (runsTo_term_locals (hinv _ (.refl _)) hrun))
          (fun K => ⟨{}, OutTo.of_TauTo ?_⟩)
        unfold Tx; rw [body_nil hc]
        refine (hrun (Equiv.Whole.GlueF1.rK F K) rfl _).trans ?_
        rw [jump_eq K hb]
        exact .tau (hphis (Equiv.Whole.GlueF1.rK F K) rfl _)
      | ret fr c cs s s2' s3 log v' fm _ _ _ _ =>
        exfalso
        obtain ⟨ext, he⟩ := hx1
        simp only at hx he
        subst hx
        have := congrArg List.length he; simp at this; omega
      | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hic htau hfv hdm hname hb0 =>
        simp only at hx
        subst hx
        obtain ⟨z, z', n1, n2, h1, hzc, hzz, hz'c, h2, hn⟩ := frameStepsN_split hrest [] rfl hy
        obtain ⟨v', s2', fm', s3, hzt, hzr, hzfm, hzk, rfl⟩ := vstep4_pop hzz hzc hz'c
        obtain ⟨hchk, hcc, hra, hpa, hfa, hlen, hph, hs1, hkV⟩ :=
          hside _ (.refl _) i c s1 dt cc fv args kV dfg hc hic htau hfv hdm hname
        have hsideN : ∀ x', FrameSteps q F (⟨{ fr with code := c }, kV, s1⟩ :: cs)
            (calleeEntry dfg b0 ⟨{ fr with code := c }, kV, s1⟩ cs s1 args log) x' → CallSide q F x' :=
          fun x' h => hside x' (.step hst ⟨[_], rfl⟩ h.weaken)
        have hinvN : ∀ x', FrameSteps q F (⟨{ fr with code := c }, kV, s1⟩ :: cs)
            (calleeEntry dfg b0 ⟨{ fr with code := c }, kV, s1⟩ cs s1 args log) x' →
            isInvoke x'.top.term = false :=
          fun x' h => hinv x' (.step hst ⟨[_], rfl⟩ h.weaken)
        obtain ⟨hzl, hzo⟩ := ih n1 (by omega) _ _ z h1 rfl hzc hsideN hinvN hL1
        have hls : s2'.2.1.2 = s1.2.1.1 :: s1.2.1.2 :=
          (runsTo_term_locals (hinvN z h1.toFS) hzr).trans hzl
        have hspec : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 (.inr v') (retSt s1 s2' fm') :=
          callSpecOut_of_frame hfv hchk hcc hra hpa hfa hlen hb0 (hph b0 hb0)
            (fun K => hzo v' s2' hzt hzr K) hls hzfm
        have hside2 : ∀ x', FrameSteps q F cs ⟨{ fr with code := c }, cs, s3, z.log⟩ x' →
            CallSide q F x' :=
          fun x' h => hside x' (.step hst ⟨[_], rfl⟩
            (h1.toFS.weaken.trans (.step hzz ⟨[], hz'c⟩ h)))
        have hinv2 : ∀ x', FrameSteps q F cs ⟨{ fr with code := c }, cs, s3, z.log⟩ x' →
            isInvoke x'.top.term = false :=
          fun x' h => hinv x' (.step hst ⟨[_], rfl⟩
            (h1.toFS.weaken.trans (.step hzz ⟨[], hz'c⟩ h)))
        have hL2 : LibTable q F s3.2.2 := (hzz.2.trans h1.toFS.genv_eq).symm ▸ hL1
        obtain ⟨hl2, ho2⟩ := ih n2 (by omega) cs _ y h2 rfl hy hside2 hinv2 hL2
        have hs3 : s3.2.1.2 = s.2.1.2 := by
          rw [hkV _ _ _ hspec hzk]; show s1.2.1.2 = s.2.1.2; rw [hs1]
        refine ⟨hl2.trans hs3, fun v s2 hyt hr T K => ?_⟩
        obtain ⟨w2, hw2⟩ := ho2 v s2 hyt hr K
        obtain ⟨w1, hw1⟩ := hspec (fun y => ITree.bind (Tau (run_exc (ITree.bind (kV y)
          (fun _ => body { fr with code := c })))) K)
        refine ⟨w1 ++ w2, OutTo.trans ?_ hw2⟩
        unfold Tx
        rw [body_cons hc]
        refine OutTo.pre (htau (Equiv.Whole.GlueF1.rK F K) rfl _) ?_
        rw [Equiv.Whole.GlueF1.rK_call]
        refine .tau (OutTo.post hw1 ?_)
        simp only [bind_tau, VRun_tau]
        exact .tau (hzk (Equiv.Whole.GlueF1.rK F K) rfl _)
    · have hl0 := hl
      cases hl with
      | intr fr i c cs s s' log log' nm hc hn hrun hlog =>
        refine cont hx (runsTo_intr_locals hn hrun) (fun K => ⟨{}, OutTo.of_TauTo ?_⟩)
        unfold Tx; rw [body_cons hc]
        exact hrun (Equiv.Whole.GlueF1.rK F K) rfl _
      | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hlaw hnone hld hputs =>
        have hni : Equiv.Whole.GlueF4.NoIntrHead ⟨fr, cs, s, log⟩ := fun i' c' h' => by
          simp only at h'; rw [hc] at h'; cases h'; exact hnone
        refine cont hx (libCallStep_io_locals hl0 hni hH hL) (fun K => ?_)
        obtain ⟨h1, k', h2, h3⟩ := hlaw (Equiv.Whole.GlueF1.rK F K) rfl
          (Equiv.Whole.GlueF4.libCallLaw_rK F K) (fun _ => body { fr with code := c })
        refine ⟨{ out := Equiv.V.bytes bs } ++ {}, ?_⟩
        unfold Tx; rw [body_cons hc]
        exact OutTo.pre (h1.trans h2) (.out (OutTo.of_TauTo h3))

/-- **The locals stack at the callee's `ret`**: a frame run at the callee's
own depth keeps the locals stack `callSt` pushed (`Run_retK`'s `hls`, `RetFrame`'s second
conjunct). Non-call steps keep it, and a nested call's `retSt` restores its caller's
(`frame_main`'s first conjunct). -/
theorem frameSteps_locals {q : mcfg dtyp} {F : FTab} {dfg : definition dtyp (cfg dtyp)}
    {b0 : block dtyp} {c : VCaller} {cs : List VCaller} {s1 : FusedS} {args : List (dtyp × dvalue)}
    {log : N → Option Equiv.Whole.RunHypF3.LogE} {y : VPos}
    (hS : FrameSteps q F (c :: cs) (calleeEntry dfg b0 c cs s1 args log) y)
    (hside : ∀ x, FrameSteps q F (c :: cs) (calleeEntry dfg b0 c cs s1 args log) x → CallSide q F x)
    (hinv : ∀ x, FrameSteps q F (c :: cs) (calleeEntry dfg b0 c cs s1 args log) x →
      isInvoke x.top.term = false)
    (hL : LibTable q F s1.2.2)
    (hyc : y.callers = c :: cs) {v : dvalue} {s2 : FusedS}
    (hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) s2) :
    s2.2.1.2 = s1.2.1.1 :: s1.2.1.2 := by
  obtain ⟨n, hN⟩ := hS.toN
  exact (runsTo_term_locals (hinv y hS) hr).trans (frame_main n _ _ y hN rfl hyc hside hinv hL).1

/-- **N5**: a callee's frame run from its entry to a `ret` gives the call's
output-tolerant specification (`CallSpecOut`). The entry is the `VStep.call` target
(`calleeEntry`); the outer callee's side conditions are `GlueF1.callee_spec`'s, and every nested
call on the frame run satisfies them too (`hside`, discharged on `Reach4` by `callSide_reach4`). -/
theorem frame_callSpec {q : mcfg dtyp} {F : FTab} {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {s1 : FusedS} {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    {c : VCaller} {cs : List VCaller} {log : N → Option Equiv.Whole.RunHypF3.LogE} {y : VPos}
    {v : dvalue} {s2 : FusedS} {fm : Frame}
    (hfv : lookup_defn fv F = some (denote_function dfg))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true)
    (hra : (dc_param_attrs (df_prototype dfg)).1 = [])
    (hpa : (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args dfg).length = args.length)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hphi : b0.blk_phis = [])
    (hS : FrameSteps q F (c :: cs) (calleeEntry dfg b0 c cs s1 args log) y)
    (hside : ∀ x, FrameSteps q F (c :: cs) (calleeEntry dfg b0 c cs s1 args log) x → CallSide q F x)
    (hinv : ∀ x, FrameSteps q F (c :: cs) (calleeEntry dfg b0 c cs s1 args log) x →
      isInvoke x.top.term = false)
    (hL : LibTable q F s1.2.2)
    (hyc : y.callers = c :: cs) (hyt : y.top.code = [])
    (hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) s2)
    (hfm : s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc s1.1.state_memory_stack.Memory_stack_frame_stack fm) :
    CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 (.inr v) (retSt s1 s2 fm) := by
  obtain ⟨n, hN⟩ := hS.toN
  exact callSpecOut_of_frame hfv hchk hcc hra hpa hfa hlen hb0 hphi
    (fun K => (frame_main n _ _ y hN rfl hyc hside hinv hL).2 v s2 hyt hr K)
    (frameSteps_locals hS hside hinv hL hyc hr) hfm

/-! ## The discharge pieces of `PrefixLockRetLeg.RetResumeN5` -/

/-- Tail induction for `VSteps4` (helper of `frame_decomp`). -/
theorem vsteps4_tail_ind {q : mcfg dtyp} {F : FTab} {x0 : VPos} (P : VPos → Prop) (h0 : P x0)
    (hs : ∀ y z, Equiv.Whole.GlueF4.VSteps4 q F x0 y → P y → VStep4 q F y z → P z) :
    ∀ z, Equiv.Whole.GlueF4.VSteps4 q F x0 z → P z := by
  suffices H : ∀ x z, Equiv.Whole.GlueF4.VSteps4 q F x z → ∀ (P : VPos → Prop), P x →
      (∀ y z, Equiv.Whole.GlueF4.VSteps4 q F x y → P y → VStep4 q F y z → P z) → P z from
    fun z hz => H x0 z hz P h0 hs
  intro x z h
  induction h with
  | refl _ => exact fun _ h0 _ => h0
  | @step x y z hxy _ ih =>
    intro P h0 hs
    exact ih P (hs x y (.refl x) h0 hxy) (fun y' z' hy' hP hst => hs y' z' (.step hxy hy') hP hst)

/-- Append a step to a frame run. -/
theorem frameSteps_snoc {q : mcfg dtyp} {F : FTab} {cs : List VCaller} {x y z : VPos}
    (h : FrameSteps q F cs x y) (hyz : VStep4 q F y z) (hz : ∃ ext, z.callers = ext ++ cs) :
    FrameSteps q F cs x z := by
  induction h with
  | refl _ => exact .step hyz hz (.refl z)
  | step hxy hy _ ih => exact .step hxy hy (ih hyz)

/-- A library call keeps the callers. -/
theorem libCallStep_callers_eq {F : FTab} {y z : VPos} (h : Equiv.Whole.GlueF4.LibCallStep F y z) :
    z.callers = y.callers := by
  cases h <;> rfl

/-- `frame_decomp`'s conclusion at `z`, for runs from `x0` (helper). -/
def Decomp (q : mcfg dtyp) (F : FTab) (x0 : VPos) (c : VCaller) (cs : List VCaller) (z : VPos) :
    Prop :=
  ∃ (y : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (code : code dtyp) (dt : dtyp) (cc : cconv)
    (fv : dvalue) (args : List (dtyp × dvalue)) (dfg : definition dtyp (cfg dtyp))
    (b0 : block dtyp),
    Equiv.Whole.GlueF4.VSteps4 q F x0 y ∧ y.callers = cs ∧ y.top.code = i :: code ∧
    Equiv.Whole.RunHypF3.isCall i = true ∧ c.frm = { y.top with code := code } ∧
    CallPrem F (denote_instr i y.top.va) y.st dt cc fv args c.kV c.st ∧
    lookup_defn fv F = some (denote_function dfg) ∧
    dfg ∈ q.m_definitions ∧
    Maps.lookup (dc_name (df_prototype dfg)) y.st.2.2 = some fv ∧
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
    Equiv.Whole.GlueF4.VStep4 q F y (calleeEntry dfg b0 c cs c.st args y.log) ∧
    FrameSteps q F (c :: cs) (calleeEntry dfg b0 c cs c.st args y.log) z

/-- The invariant of `frame_decomp`: along a run from a position without callers, every split
`pre ++ c :: cs` of the callers has its pushing step and frame run. -/
theorem frame_decomp_aux {q : mcfg dtyp} {F : FTab} {x0 : VPos} (h0 : x0.callers = []) :
    ∀ z, Equiv.Whole.GlueF4.VSteps4 q F x0 z → ∀ (pre : List VCaller) (c : VCaller)
      (cs : List VCaller), z.callers = pre ++ c :: cs → Decomp q F x0 c cs z := by
  refine vsteps4_tail_ind _ ?_ ?_
  · intro pre c cs h
    rw [h0] at h
    cases pre <;> cases h
  · intro y z hy ih hyz pre c cs hz
    have extend : ∀ pre', y.callers = pre' ++ c :: cs → Decomp q F x0 c cs z := fun pre' hy' => by
      obtain ⟨w, i, code, dt, cc, fv, args, dfg, b0, hw, hwc, hwi, hwk, hwf, hwp, hfv, hdm, hnm,
        hb0, hwe, hfs⟩ := ih pre' c cs hy'
      exact ⟨w, i, code, dt, cc, fv, args, dfg, b0, hw, hwc, hwi, hwk, hwf, hwp, hfv, hdm, hnm, hb0,
        hwe, frameSteps_snoc hfs hyz ⟨pre, hz⟩⟩
    have hyz0 := hyz
    obtain ⟨hst | hlib, hg⟩ := hyz
    · obtain ⟨hst, hnl⟩ := hst
      cases hst with
      | instr fr i c' cs' s s' log log' _ _ _ _ => exact extend pre hz
      | jump fr cs' s s' s'' log tgt b _ _ _ _ => exact extend pre hz
      | ret fr d cs' s s2 s3 log v fm _ _ _ _ =>
        exact extend (d :: pre) (by simp only at hz ⊢; rw [hz]; rfl)
      | call fr i c' cs' s s1 log dt cc fv args kV dfg b0 hcode hcall htau hfv hdm hname hb0 =>
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hz
          obtain ⟨rfl, rfl⟩ := hz
          exact ⟨⟨fr, cs', s, log⟩, i, c', dt, cc, fv, args, dfg, b0, hy, rfl, hcode, hcall, rfl,
            htau, hfv, hdm, hname, hb0, hyz0, .refl _⟩
        | cons d pre' =>
          simp only [List.cons_append, List.cons.injEq] at hz
          exact extend pre' hz.2
    · rw [libCallStep_callers_eq hlib.1] at hz
      exact extend pre hz

/-- **Frame decomposition**: at a `Reach4` position whose head caller is `c`, there is the reachable
position `y` whose `VStep.call` pushed `c` (with its call data, callee and entry block), and the run
from that callee's entry to `x` keeps `c :: cs` as a suffix (`FrameSteps`). It also returns the
pushing `VStep4 y (calleeEntry …)`, so `Reach4` of the callee entry and of every `FrameSteps`
position follows. By induction on `VSteps4` from `@main`'s entry, where `callers = []`. -/
theorem frame_decomp {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {c : VCaller}
    {cs : List VCaller} (hx : Equiv.Whole.GlueF4.Reach4 p F x) (hc : x.callers = c :: cs) :
    ∃ (y : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (code : code dtyp) (dt : dtyp) (cc : cconv)
      (fv : dvalue) (args : List (dtyp × dvalue)) (dfg : definition dtyp (cfg dtyp))
      (b0 : block dtyp),
      Equiv.Whole.GlueF4.Reach4 p F y ∧ y.callers = cs ∧ y.top.code = i :: code ∧
      Equiv.Whole.RunHypF3.isCall i = true ∧ c.frm = { y.top with code := code } ∧
      CallPrem F (denote_instr i y.top.va) y.st dt cc fv args c.kV c.st ∧
      lookup_defn fv F = some (denote_function dfg) ∧
      dfg ∈ (Equiv.Corr.lower p).m_definitions ∧
      Maps.lookup (dc_name (df_prototype dfg)) y.st.2.2 = some fv ∧
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
      Equiv.Whole.GlueF4.VStep4 (Equiv.Corr.lower p) F y (calleeEntry dfg b0 c cs c.st args y.log) ∧
      FrameSteps (Equiv.Corr.lower p) F (c :: cs) (calleeEntry dfg b0 c cs c.st args y.log) x := by
  obtain ⟨fv0, a, s0, x0, ht, he, hs, hp, hg, ha, hP⟩ := hx
  have h0 : x0.callers = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := he
    rfl
  obtain ⟨y, i, code, dt, cc, fv, args, dfg, b0, hy, hyc, hyi, hyk, hyf, hyp, hfv, hdm, hnm, hb0,
    hye, hfs⟩ := frame_decomp_aux h0 x hs [] c cs (by simpa using hc)
  exact ⟨y, i, code, dt, cc, fv, args, dfg, b0, ⟨fv0, a, s0, x0, ht, he, hy, hp, hg, ha, hP⟩, hyc,
    hyi, hyk, hyf, hyp, hfv, hdm, hnm, hb0, hye, hfs⟩

/-- **Call-data identification at a pinned site**: at a reachable call head `y`, a call datum read
off the block code at `y`'s block (the `CallerSim` pin: some `i'` with
`b.blk_code = pre ++ i' :: code`, from the call-time state `s1`) is the real call's datum. Route:
the code-suffix invariant on `Reach4` gives `i' = i` (`List.append_inj`); `callPrem_state`
(`callArgs_run`, F4 call heads) gives `y.st = s1`; `nwalkOneCall_of_okD4` and `vstep_call_real`
identify the data. -/
theorem pinned_callData {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab} {y : VPos}
    {i i' : Equiv.Whole.RunHypF3.VInstrT} {code : code dtyp} {b : block dtyp} {pre : Vellvm.Syntax.LLVMAst.code dtyp}
    {dt dt' : dtyp} {cc cc' : cconv} {fv fv' : dvalue} {args args' : List (dtyp × dvalue)}
    {K K' : exc ⊕ dvalue → CFGtop Unit} {s1 : FusedS}
    (hy : Equiv.Whole.GlueF4.Reach4 p F y) (hcode : y.top.code = i :: code)
    (hi : Equiv.Whole.RunHypF3.isCall i = true)
    (hreal : CallPrem F (denote_instr i y.top.va) y.st dt cc fv args K s1)
    (hfind : RM.find y.top.cur y.top.bmap = some b) (hblk : b.blk_code = pre ++ i' :: code)
    (hpin : CallPrem F (denote_instr i' y.top.va) s1 dt' cc' fv' args' K' s1) :
    dt = dt' ∧ cc = cc' ∧ fv = fv' ∧ args = args' := by
  obtain ⟨b0, pre0, hb0, hbc0⟩ := (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix hy).1
  rw [hfind] at hb0; cases hb0
  rw [hcode] at hbc0
  obtain ⟨rfl, -⟩ := Equiv.Whole.PrefixLockCodeSuffix.site_unique hbc0 hblk
  have hs1 : s1 = y.st := Equiv.Whole.CallPremState.callPrem_state hs hy hcode hi hreal
  subst hs1
  obtain ⟨d, hdm, vb, hvb, hiv⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hy hcode
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hs.1
  have hNW : Equiv.Whole.VNormRunner.NWalkOneCall F (denote_instr i y.top.va) y.st := by
    obtain ⟨⟨id, ins⟩, md⟩ := i
    cases ins with
    | INSTR_Call fn as anns obs =>
      exact Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
        (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD d) hi
        (Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hiv ⟨fn, as, anns, obs, rfl⟩) _ _
    | _ => simp [Equiv.Whole.RunHypF3.isCall] at hi
  obtain ⟨h1, h2, h3, h4, -⟩ := Equiv.Whole.VNormRunner.vstep_call_real hreal hpin hNW
  exact ⟨h1, h2, h3, h4⟩

/-! ## The `OutTo` forms of the return-state equation -/

private theorem vis_inj_k {E : Type → Type} {A X : Type} {e e' : E X} {k k' : X → itree E A}
    (h : (Vis e k : itree E A) = Vis e' k') : k = k' := by
  have h' := congrArg observe h
  simp only [observe_Vis] at h'
  cases h'
  rfl

/-- `OutTo` towards a returned tree is deterministic in the result. -/
theorem OutTo_ret_det {X : Type} {t : MCFGbot X} {w w' : Equiv.Out} {a b : X}
    (h1 : OutTo t w (Ret a)) (h2 : OutTo t w' (Ret b)) : a = b := by
  generalize hu : (Ret a : MCFGbot X) = u at h1
  induction h1 generalizing w' with
  | refl t =>
    subst hu
    generalize ht : (Ret a : MCFGbot X) = t' at h2
    cases h2 with
    | refl => exact ret_inj' ht
    | tau => exact absurd ht (ret_ne_tau _ _)
    | out => exact absurd ht.symm (ret_ne_vis _ _ _).symm
  | @tau t0 u0 w0 _ ih =>
    generalize ht : (Tau t0 : MCFGbot X) = t' at h2
    cases h2 with
    | refl => subst hu; exact absurd ht (tau_ne_ret _ _)
    | tau h2' => have e := tau_inj' ht; subst e; exact ih h2' hu
    | out => exact absurd ht (tau_ne_vis _ _ _)
  | @out bs k w0 u0 _ ih =>
    generalize ht : (Vis (.inl1 (IO_stdout bs)) k : MCFGbot X) = t' at h2
    cases h2 with
    | refl => subst hu; exact absurd ht.symm (ret_ne_vis _ _ _)
    | tau => exact absurd ht.symm (tau_ne_vis _ _ _)
    | out h2' => have e := vis_inj_k ht; subst e; exact ih h2' hu

/-- **N1 with output**: `VNormRunner.vstep_call_kV_runsTo` with the call's `CallSpecOut`. -/
theorem vstep_call_kV_runsTo_out {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp}
    {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt cc fv args K' s1)
    {y : exc ⊕ dvalue} {s' : FusedS} (hy : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s')
    {s3 s3' : FusedS} (h3 : RunsTo F (K y) s' () s3) (h3' : RunsTo F (K' y) s' () s3') :
    s3 = s3' := by
  have run : ∀ {K : exc ⊕ dvalue → CFGtop Unit} {s3 : FusedS}, CallPrem F t s dt cc fv args K s1 →
      RunsTo F (K y) s' () s3 →
      ∃ w, OutTo (VRun (mcfg_ctx F) (ITree.bind t Ret) s) w (Ret (s3, ())) := by
    intro K s3 hp h3
    have e1 := hp (VRunner (mcfg_ctx F) Unit) rfl Ret
    have e3 := h3 (VRunner (mcfg_ctx F) Unit) rfl Ret
    simp only [VRunner, VRun_ret] at e1 e3
    rw [VRun_call_event] at e1
    obtain ⟨w, hw⟩ := hy (fun y => ITree.bind (K y) Ret)
    exact ⟨w, OutTo.pre e1 (.tau (OutTo.post hw e3))⟩
  obtain ⟨w, hw⟩ := run hg h3
  obtain ⟨w', hw'⟩ := run hr h3'
  exact congrArg Prod.fst (OutTo_ret_det hw hw')

/-- **The return leg's state equation with output**: `UBFreePrefixLockCallRet.callerSim_ret_runsTo`
with `CallSpecOut`, the form `PrefixLockRetLeg.RetResumeN5` is discharged through. -/
theorem callerSim_ret_runsTo_out {F : FTab} {c c' : VCaller}
    (h : Equiv.Whole.UBFreePrefixLockProofF4.CallerSim F c c') {y : exc ⊕ dvalue} {s' : FusedS}
    (hy : ∀ (b : block dtyp) (pre : code dtyp) (i : Equiv.Whole.RunHypF3.VInstrT) dt cc fv args,
      RM.find c.frm.cur c.frm.bmap = some b → b.blk_code = pre ++ i :: c.frm.code →
      CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c.kV c.st →
      CallSpecOut (mcfg_ctx F) (Call dt cc fv args) c.st y s')
    {s3 s3' : FusedS} (h3 : RunsTo F (c.kV y) s' () s3) (h3' : RunsTo F (c'.kV y) s' () s3') :
    s3 = s3' := by
  obtain ⟨-, hst, b, pre, i, dt, cc, fv, args, hb, hbc, hp, hp', -⟩ := h
  rw [← hst] at hp'
  exact vstep_call_kV_runsTo_out hp hp' (hy b pre i dt cc fv args hb hbc hp) h3 h3'

end Equiv.Whole.PrefixLockRetSpec
