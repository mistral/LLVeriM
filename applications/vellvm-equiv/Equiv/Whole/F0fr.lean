import Equiv.Whole.Glue
import Equiv.Whole.Entry
import Equiv.Sim.VFreeze
import Equiv.Sim.InstrFr
import Equiv.Corr.Lower
import Equiv.Whole.Rel

/-!
# `equiv_F0fr` (F0 with `freeze`, E2 at `Orc.zero`)

**Status: proved (no `sorry`; axioms propext, Classical.choice, Quot.sound).**

```
equiv_F0fr' : InF0fr p → CorrP p m → FileOk file → E2 ι p m file
```

The route is `equiv_F0`'s with two changes.

* **The Vellvm block step quantifies over runners with a draw law.** `BlockLock`'s Vellvm step
  holds for **every** `Runner`, and `Runner` says nothing of `Draw` events, so no block with a
  `freeze` of poison satisfies it. `DrawLaw r` says that `r` answers `Draw dt` with
  `default_dvalue_of_dtyp dt` after `Tau`s (Vellvm's `handle_draw`; `VFreeze.VRun_draw`).
  `BlockLockFr` is `BlockLock` with the Vellvm step only over such runners, and `drawLaw_main`
  shows that the runner under which `e2_main0_fr`/`e2_main_argc_fr` place `@main`'s blocks has
  the law.
* **One oracle.** LLVM2Lean's `freeze` consumes an oracle choice (`freezeVal`, `chooseInts`), which
  `Orc.zero` answers with 0 (`Ops.Freeze.freeze_agree_zero`). So the block lock is required at
  `Orc.zero` only, and the conclusion is `E2`. E1 fails in F0fr (`ExamplesRun.not_E1_frz`, D-0037).

`entry_of_F0fr` is `Entry.entry_of_F0` for `InF0fr`/`InF0frD` (`sigF0L_of_protoRel_fr`,
`lower_F0fr`): `freeze`'s block addresses are its operand's (`exp_ba_op_fr`).

The block lock itself (`blockLockFr_of_sim`) comes from `code_sim`/`term_sim` with
`freeze_sim` at `Orc.zero`, under the relation `R` built from `EnvRel` in `Equiv/Whole/Rel.lean`,
and mirrors `Rel.blockLock_of_sim` with `InstrFr.code_sim_fr` for the code:
LLVM2Lean's state after the code differs only in its choice counters (`s.setTicks tk`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.VFreeze Equiv.Whole.Glue
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap)
open Equiv.Corr
open Vellvm.Semantics.Handlers.Intrinsics (interp_intrinsics)

namespace Equiv.Whole.F0fr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Runners that answer `freeze`'s choice as Vellvm's handler does -/

/-- The draw law is `Equiv.Sim.InstrFr.DrawLaw` (shared with `code_sim_fr`). -/
abbrev DrawLaw {T O : Type} (r : Runner T O) : Prop := Equiv.Sim.InstrFr.DrawLaw r

/-- The runner of `@main`'s body in `e1_main0`/`e1_main_argc` has the draw law. -/
theorem drawLaw_main (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {A : Type}
    (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    DrawLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) := by
  intro dt k s v h
  simp only [excRunner, bindRunner, VRunner, run_exc_vis, show exc_of_event (drawE dt) = none from rfl, bind_vis]
  rw [VRun_draw _ _ _ _ v h]
  simp only [bind_tau, VRun_tau]
  exact .tau (.tau (.tau (.tau (.refl _))))

/-- **`BlockLock` for F0fr**: as `Glue.BlockLock`, with the Vellvm step only over runners with
the draw law. -/
def BlockLockFr (ι : PtrMap) (bmap : rmap (block dtyp)) (va : Option ptr) (s0 : FusedS)
    (body : Label × Env → BMl Ret) (o : Orc) (R : BCfgV → (Label × Env) × St → Prop) :
    BCfgV → Label × Env → St → Prop
  | (fr, cur, st), j, s => ∃ b, RM.find cur bmap = some b ∧
    ((∃ (v : dvalue) (w : Val) (l : List Event) (st' : FusedS) (s' : St),
        (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inr v)) st')) ∧
        RetFrame s0 st' ∧
        (blockStep (body j)).run o s = .ret l (.ok (.inr (.ret w)), s') ∧ L.events l = ({}, none) ∧
        s'.atexit.handlers = [] ∧ RetRel ι v w) ∨
     (∃ (msg : string) (msg' : String) (l : List Event) (s' : St),
        (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (raiseUB msg)) ∧
        (blockStep (body j)).run o s = .ret l (.error (.ub msg'), s') ∧ L.events l = ({}, none)) ∨
     (∃ (tgt : block_id) (st' : FusedS) (j' : Label × Env) (s' : St), R (cur, tgt, st') (j', s') ∧
        (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inl tgt)) st')) ∧
        (blockStep (body j)).run o s = .ret [] (.ok (.inl j'), s')))

/-- `BlockLock` implies `BlockLockFr` (the F0 block locks are F0fr block locks). -/
theorem BlockLock.fr {ι bmap va s0 body o R cv j s}
    (h : BlockLock ι bmap va s0 body o R cv j s) : BlockLockFr ι bmap va s0 body o R cv j s := by
  obtain ⟨fr, cur, st⟩ := cv
  obtain ⟨b, hb, ⟨v, w, l, st', s', hV, h2⟩ | ⟨msg, msg', l, s', hV, h2⟩ | ⟨tgt, st', j', s', hR, hV, h2⟩⟩ := h
  · exact ⟨b, hb, .inl ⟨v, w, l, st', s', fun r _ k => hV r k, h2⟩⟩
  · exact ⟨b, hb, .inr (.inl ⟨msg, msg', l, s', fun r _ k => hV r k, h2⟩)⟩
  · exact ⟨b, hb, .inr (.inr ⟨tgt, st', j', s', hR, fun r _ k => hV r k, h2⟩)⟩

/-! ## Entry: `Entry.entry_of_F0` for F0fr -/

section EntryFr
open Equiv.Corr LLVM2Lean.IR Equiv.Whole.Entry

theorem exp_ba_op_fr {fr : Bool} {e : exp dtyp} (h : opOkD fr e = true) : exp_block_addresses e = [] := by
  cases e <;> simp only [opOkD, Bool.and_eq_true] at h
  case OP_IBinop => simp [exp_block_addresses, exp_ba_atom h.1.2, exp_ba_atom h.2]
  case OP_ICmp => simp [exp_block_addresses, exp_ba_atom h.1.2, exp_ba_atom h.2]
  case OP_Conversion c t a t' =>
    rw [exp_block_addresses]
    rcases c with _ | c | c
    · simp at h
    · cases c <;> simp_all [exp_ba_atom]
    · simp at h
  case OP_Select fm c x y =>
    rcases c with ⟨_, c⟩; rcases x with ⟨_, x⟩; rcases y with ⟨_, y⟩
    simp only [intAtomD, Bool.and_eq_true] at h
    simp only [exp_block_addresses, List.append_eq_nil_iff]
    exact ⟨exp_ba_atom h.1.1.2, exp_ba_atom h.1.2.2, exp_ba_atom h.2.2⟩
  case OP_Freeze x =>
    rcases x with ⟨_, x⟩
    simp only [intAtomD, Bool.and_eq_true] at h
    simp [exp_block_addresses, exp_ba_atom h.2.2]
  all_goals simp_all

theorem block_ba_fr {fr : Bool} {b : block dtyp} (h : blockOkD fr none b = true) : block_block_addresses b = [] := by
  rcases b with ⟨_, _, _, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  unfold block_block_addresses
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, ⟨fm, t, args⟩⟩, md⟩ hm
    have := (hph _ hm)
    simp only [phiOkD, Bool.and_eq_true, List.all_eq_true] at this
    intro a ha; exact exp_ba_atom (this.1.2 a ha)
  · rintro ⟨⟨id, i⟩, md⟩ hm
    have := (hcode _ hm).1
    cases i <;> cases id <;> simp_all [instrOkD, instr_block_addresses]
    all_goals exact exp_ba_op_fr this
  · cases t <;> simp_all [termOkD, term_block_addresses, texps_block_addresses, intAtomD, exp_ba_atom]

theorem mcfg_ba_F0fr {q : VProg} (h : InF0frD q) : mcfg_block_addresses q = [] := by
  unfold InF0frD f0frD? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hg, -⟩, -⟩, hdefs⟩, -⟩ := h
  unfold mcfg_block_addresses
  rw [hg]
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro d hdm b hb
  have := hdefs d hdm
  simp only [defOkD, Bool.and_eq_true, List.all_eq_true] at this
  exact block_ba_fr (this.2 b hb)

/-- `Entry.entry_of_F0` for F0fr: the syntactic hypotheses of `e2_main0_fr`/`e2_main_argc_fr`. -/
theorem entry_of_F0fr (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF0fr p) (hc : CorrP p m) (hd : InF0frD (lower p)) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_globals = [] ∧ (lower p).m_declarations = [] ∧ (lower p).m_definitions = [df] ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.globals = #[] ∧ m.kernels = [] ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) := by
  have hsig := sigF0L_of_protoRel_fr hp hc.2
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hf3 := hcw.funcs
  have hba := mcfg_ba_F0fr hd
  unfold InF0frD f0frD? at hd
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨⟨hg, hdc⟩, hnm⟩, hdefs⟩, -⟩ := hd
  have hgl : m.globals.size = 0 := by
    have h := hcw.globals
    rw [hg] at h
    cases hg' : m.globals.toList with
    | nil => simpa using hg'
    | cons => rw [hg'] at h; cases h
  -- the one definition
  obtain ⟨df, hdf⟩ : ∃ df, (lower p).m_definitions = [df] := by
    have := congrArg List.length hnm
    simp only [defNamesD, List.length_map, List.length_singleton] at this
    exact List.length_eq_one_iff.1 this
  have hnm' : df.df_prototype.dc_name = Name (string.ofString "main") := by
    have := hnm; simp only [defNamesD, hdf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
    rw [this]; exact congrArg Name string_main
  rw [hdf] at hf3
  -- the one function
  obtain ⟨fn, w, hfl, hfr⟩ : ∃ fn w, m.funcs.toList = [fn] ∧ FuncRel m w df fn := by
    generalize m.funcs.toList = l at hf3
    cases hf3 with
    | cons h h' => cases h'; exact ⟨_, _, rfl, h⟩
  have hdok := hdefs df (by simp [hdf])
  simp only [defOkD, Bool.and_eq_true, List.isEmpty_iff] at hdok
  have hpa1 : df.df_prototype.dc_param_attrs.1 = [] := hdok.1.1.1.1
  have hpa2 : df.df_prototype.dc_param_attrs.2.all List.isEmpty = true := hdok.1.1.1.2
  have hname := hfr.name
  have hlen := hfr.len
  have hlpa := hfr.paramAttrs_empty hpa2
  have hat : df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := hdok.1.1.2
  obtain ⟨_, _, _, _, _, hfat⟩ := (inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hfuncs : m.funcs = #[fn] := by
    have := Array.toArray_toList (xs := m.funcs); rw [hfl] at this; exact this.symm
  have hfnm : fn.name = "main" := by
    rw [hname] at hnm'; injection hnm' with h; exact Equiv.Corr.ofString_inj h
  have hsigfn : mainSigL fn.ty = true := by
    unfold sigF0L sigL? at hsig
    simp only [hfuncs, Bool.and_eq_true, Array.all_eq_true'] at hsig
    have := hsig.2 fn (by simp)
    simpa [hfnm] using this
  refine ⟨df, 0, fn, hg, hdc, hdf, hnm', hba, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk, ?_⟩
  · rw [hcc]; rfl
  · exact hpa1
  · exact hpa2
  · exact hat
  · simp [mainIdx, hfuncs, hfnm]
  · simp [hfuncs]
  · exact Array.eq_empty_of_size_eq_zero hgl
  · unfold mainSigL at hsigfn
    simp only [decide_eq_true_eq] at hsigfn
    rcases hsigfn with hty | hty
    · left
      rw [hty] at hlen
      refine ⟨List.eq_nil_of_length_eq_zero hlen, hty, ?_⟩
      simp [entryOK, hfuncs, hfat, hty, FnAttrs.unchecked, FnAttrs.meet]
    · right
      rw [hty] at hlen
      refine ⟨hlen, hty, ?_, ?_, ?_, ?_⟩
      · simpa using hlpa
      · simp [hfuncs, hfat]
      · simp [hfat, FnAttrs.meet]
      · simp [hfat, FnAttrs.meet, MemEffects.meet]

end EntryFr

/-! ## Whole programs at `Orc.zero` -/

/-- **E2 by lockstep, `i32 main()`**: `Glue.e1_main0` with `BlockLockFr` at `Orc.zero`. -/
theorem e2_main0_fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = [])
    (f : FnId) (fn : Func) (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hlock : ∀ (s0 : FusedS) (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callStV s0 σ2 [])
          ((0, #[]), haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLockFr ι (ocfg_map (blks (df_instrs df))) (some va) s0 (mainBody m f fn) Orc.zero R cv j s) :
    E2 ι p m file := by
  letI : Who := Who.main
  generalize ho : Orc.zero = o at hlock
  -- at `Orc.zero`, an observation of Vellvm's run that agrees with LLVM2Lean's
  have key : ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := by
    obtain ⟨F, dt, fv, a, s0, h1, hdt, hfv, hchk, hfs0, hls0, pa, hp, -⟩ :=
      interpreter_main_entry (link_all [p] []) q df hq hg hd hdefs hn hba
    subst hdt hp
    obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    obtain ⟨_, s1, hi, hh1, ha1⟩ := Equiv.Sim.L.QT.initModule_of_globals
      (I := fun s : St => s.atexit.handlers = [] ∧ s.active = []) hgl hk
      (fun s _ h => h) (fun s _ h => h) (fun s _ h => h) o { mem := Mem.empty } ⟨rfl, rfl⟩
    obtain ⟨R, hR0, hRs⟩ := hlock s0 σ2 va f' s1 hfs0 hls0 hh1 ha1 hf'
    let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa) σ1 σ2 va
      hcc hpa (by rw [hargs]; rfl) hal hst Ret
    obtain ⟨X, hX, hXr⟩ : ∃ X, denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some va) =
        ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (init (df_instrs df), init (df_instrs df))) X ∧
        ∀ v, X (.inr v) = Ret v :=
      ⟨_, denote_cfg_map_eq _ _ _, fun _ => rfl⟩
    rw [hX] at hK
    let tv : BCfgV → V.Tree := fun cv =>
      (excRunner r0 K).run (ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (cv.1, cv.2.1)) X) cv.2.2
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
    have h0 : TauTo (runV p) (tv (init (df_instrs df), init (df_instrs df), callStV s0 σ2 [])) := by
      have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
        congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
      rw [hrv]; exact h1.trans hK
    let Q : Out → End dvalue → List Event → Except Outcome Ret → St → Prop := fun w e l y s' =>
      L.events l = (w, none) ∧
        ((∃ v w', e = .ret v ∧ y = .ok (.ret w') ∧ s'.atexit.handlers = [] ∧ RetRel ι v w') ∨
         (e = .ub ∧ ∃ msg, y = .error (.ub msg)))
    have hstep : ∀ cv j s, R cv (j, s) →
        (∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
          ObsV (tv cv) (.fin w e) ∧ (blockStep (mainBody m f fn j)).run o s = .ret l (endOf y, s') ∧
          Q w e l y s') ∨
        (∃ cv' j' s', R cv' (j', s') ∧ TauTo (tv cv) (Tau (tv cv')) ∧
          (blockStep (mainBody m f fn j)).run o s = .ret [] (.ok (.inl j'), s')) := by
      rintro ⟨fr, cur, st⟩ j s hR
      obtain ⟨b, hb, hret | hub | hjmp⟩ := hRs _ j s hR
      · obtain ⟨v, w, l, st', s', hV, ⟨⟨fm, hfs⟩, hls⟩, hL, hev, hh, hrel⟩ := hret
        refine .inl ⟨{}, .ret v, l, .ok (.ret w), s', ?_, hL, ?_, .inl ⟨v, w, rfl, rfl, hh, hrel⟩⟩
        · have t1 := Run_ocfg_ret (excRunner r0 K) _ (some va) fr cur b hb st st' v (fun k => hV _ (drawLaw_main F K) k) X
          rw [ObsV_TauTo t1, hXr]
          show ObsV (r0.run (ITree.bind (run_exc (Ret v)) K) st') _
          rw [run_exc_ret, bind_ret_l]
          rw [ObsV_TauTo (Run_retK r0 df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfs hls Ret)]
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
            and_self]
        · exact hev
      · obtain ⟨msg, msg', l, s', hV, hL, hev⟩ := hub
        refine .inl ⟨{}, .ub, l, .error (.ub msg'), s', ?_, hL, hev, .inr ⟨rfl, msg', rfl⟩⟩
        show ObsV ((excRunner r0 K).run (ITree.bind (denote_ocfg_map _ (some va) (fr, cur)) X) st) _
        rw [denote_ocfg_map_some _ _ fr cur b hb, bind_bind, ObsV_TauTo (hV _ (drawLaw_main F K) _)]
        exact ObsV_raiseUB msg
      · obtain ⟨tgt, st', j', s', hR', hV, hL⟩ := hjmp
        exact .inr ⟨(cur, tgt, st'), j', s', hR', Run_ocfg_jump (excRunner r0 K) _ (some va) fr cur tgt b hb st st' (fun k => hV _ (drawLaw_main F K) k) X, hL⟩
    have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 =
        (runBM (mainBody m f fn) (0, #[])).run o (enterSt {} f (fn.attrs.meet {}) s1) :=
      Equiv.Sim.L.run_call_fn hf hok (by simp [ha1]) (by simp [FrameRoom])
    rw [runL_nil]
    rcases lockstep_body tv (mainBody m f fn) o R Q hstep hR0 _ h0 with
      ⟨w, e, l, y, s', hV, hL, hev, hend⟩ | ⟨hV, hL⟩
    · refine ⟨_, hV, ?_⟩
      rcases hend with ⟨v, w', rfl, rfl, hh, hrel⟩ | ⟨rfl, msg, rfl⟩
      · rw [Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
        simp only [Equiv.ObsL, List.nil_append, hev, L.finish, Agree, End.Agree, true_and]
        exact hrel
      · rw [runAt_of_call_err hi (hcall.trans hL)]
        simp only [Equiv.ObsL, List.nil_append, hev, L.finish, Agree, End.Agree, and_self]
    · refine ⟨_, hV, ?_⟩
      rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runAt_of_call_div hi (hcall.trans hL))]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, hA⟩ := key
  subst ho
  exact ⟨f, _, startL_main0 hmi hf hty, oV, hV, hA⟩

/-- **E2 by lockstep, `i32 main(i32, ptr)`**: `Glue.e1_main_argc` with `BlockLockFr` at
`Orc.zero`. -/
theorem e2_main_argc_fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2)
    (f : FnId) (fn : Func) (hfile : FileOk file)
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hlock : ∀ (s0 : FusedS) (pv : ptr) (pl : Ptr) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callSt s0 df (mainArgs pv))
          ((0, #[.int 32 (.val 1), .ptr (.val pl)]),
            haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLockFr ι (ocfg_map (blks (df_instrs df))) (some (callVa s0)) s0 (mainBody m f fn) Orc.zero R cv j s) :
    E2 ι p m file := by
  letI : Who := Who.main
  generalize ho : Orc.zero = o at hlock
  -- at `Orc.zero`, an observation of Vellvm's run that agrees with LLVM2Lean's
  have key : ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o)) := by
    obtain ⟨F, dt, fv, a, s0, h1, hdt, hfv, hchk, hfs0, hls0, pa, hp, hpv⟩ :=
      interpreter_main_entry (link_all [p] []) q df hq hg hd hdefs hn hba
    subst hdt hp
    obtain ⟨pl, s1, hs1, hh1, ha1, hm1, htg⟩ := Equiv.Sim.L.mainSetupL_argc1 f file hfile hgl hk o
    obtain ⟨R, hR0, hRs⟩ := hlock s0 pa pl s1 hfs0 hls0 hh1 ha1 hm1 hpv htg
    let va := callVa s0
    let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hK := Run_function_enter r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
      hcc hpa (by simp [mainArgs, hlen]) Ret
    obtain ⟨X, hX, hXr⟩ : ∃ X, denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some va) =
        ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (init (df_instrs df), init (df_instrs df))) X ∧
        ∀ v, X (.inr v) = Ret v :=
      ⟨_, denote_cfg_map_eq _ _ _, fun _ => rfl⟩
    rw [hX] at hK
    let tv : BCfgV → V.Tree := fun cv =>
      (excRunner r0 K).run (ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (cv.1, cv.2.1)) X) cv.2.2
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
    have h0 : TauTo (runV p) (tv (init (df_instrs df), init (df_instrs df), callSt s0 df (mainArgs pa))) := by
      have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
        congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
      rw [hrv]; exact h1.trans hK
    let Q : Out → End dvalue → List Event → Except Outcome Ret → St → Prop := fun w e l y s' =>
      L.events l = (w, none) ∧
        ((∃ v w', e = .ret v ∧ y = .ok (.ret w') ∧ s'.atexit.handlers = [] ∧ RetRel ι v w') ∨
         (e = .ub ∧ ∃ msg, y = .error (.ub msg)))
    have hstep : ∀ cv j s, R cv (j, s) →
        (∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
          ObsV (tv cv) (.fin w e) ∧ (blockStep (mainBody m f fn j)).run o s = .ret l (endOf y, s') ∧
          Q w e l y s') ∨
        (∃ cv' j' s', R cv' (j', s') ∧ TauTo (tv cv) (Tau (tv cv')) ∧
          (blockStep (mainBody m f fn j)).run o s = .ret [] (.ok (.inl j'), s')) := by
      rintro ⟨fr, cur, st⟩ j s hR
      obtain ⟨b, hb, hret | hub | hjmp⟩ := hRs _ j s hR
      · obtain ⟨v, w, l, st', s', hV, ⟨⟨fm, hfs⟩, hls⟩, hL, hev, hh, hrel⟩ := hret
        refine .inl ⟨{}, .ret v, l, .ok (.ret w), s', ?_, hL, ?_, .inl ⟨v, w, rfl, rfl, hh, hrel⟩⟩
        · have t1 := Run_ocfg_ret (excRunner r0 K) _ (some va) fr cur b hb st st' v (fun k => hV _ (drawLaw_main F K) k) X
          rw [ObsV_TauTo t1, hXr]
          show ObsV (r0.run (ITree.bind (run_exc (Ret v)) K) st') _
          rw [run_exc_ret, bind_ret_l]
          rw [ObsV_TauTo (Run_retK r0 df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfs hls Ret)]
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
            and_self]
        · exact hev
      · obtain ⟨msg, msg', l, s', hV, hL, hev⟩ := hub
        refine .inl ⟨{}, .ub, l, .error (.ub msg'), s', ?_, hL, hev, .inr ⟨rfl, msg', rfl⟩⟩
        show ObsV ((excRunner r0 K).run (ITree.bind (denote_ocfg_map _ (some va) (fr, cur)) X) st) _
        rw [denote_ocfg_map_some _ _ fr cur b hb, bind_bind, ObsV_TauTo (hV _ (drawLaw_main F K) _)]
        exact ObsV_raiseUB msg
      · obtain ⟨tgt, st', j', s', hR', hV, hL⟩ := hjmp
        exact .inr ⟨(cur, tgt, st'), j', s', hR', Run_ocfg_jump (excRunner r0 K) _ (some va) fr cur tgt b hb st st' (fun k => hV _ (drawLaw_main F K) k) X, hL⟩
    have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
        (runBM (mainBody m f fn) (0, #[.int 32 (.val 1), .ptr (.val pl)])).run o (enterSt {} f (fn.attrs.meet {}) s1) :=
      Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1
    rw [runL_argv]
    rcases lockstep_body tv (mainBody m f fn) o R Q hstep hR0 _ h0 with
      ⟨w, e, l, y, s', hV, hL, hev, hend⟩ | ⟨hV, hL⟩
    · refine ⟨_, hV, ?_⟩
      rcases hend with ⟨v, w', rfl, rfl, hh, hrel⟩ | ⟨rfl, msg, rfl⟩
      · rw [Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
        simp only [Equiv.ObsL, hev, L.finish, Agree, End.Agree, true_and]
        exact hrel
      · rw [runMainL_of_call_err hs1 (hcall.trans hL)]
        simp only [Equiv.ObsL, hev, L.finish, Agree, End.Agree, and_self]
    · refine ⟨_, hV, ?_⟩
      rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runMainL_of_call_div hs1 (hcall.trans hL))]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, hA⟩ := key
  subst ho
  exact ⟨f, _, startL_argv hmi hf hty, oV, hV, hA⟩

end Equiv.Whole.F0fr

namespace Equiv.Whole.F0fr
open Equiv.Whole.Entry
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The block locks at `Orc.zero`

The relation is `Rel.R` (`Equiv/Whole/Rel.lean`), unchanged: it does not mention the
fragment, and its frame part (`Rel.Frames`) does not read LLVM2Lean's choice counters, which are
all that `freeze` changes on LLVM2Lean's side (`code_sim_fr`: `s.setTicks tk`). The F0fr part is in
`BlockLockFr` (runners with the draw law) and in `hD` (blocks in F0fr, `blockOkD true none`). -/

/-- `BlockLockP` at the draw law is `BlockLockFr`. -/
theorem BlockLockP.toFr {ι bmap va s0 body o R cv j s}
    (h : Rel.BlockLockP DrawLaw ι bmap va s0 body o R cv j s) :
    BlockLockFr ι bmap va s0 body o R cv j s := by
  obtain ⟨fr, cur, st⟩ := cv
  exact h

/-- `BlockLockFr` is `BlockLockP` at the draw law (definitional, converse of `toFr`). -/
theorem BlockLockP.ofFr {ι bmap va s0 body o R cv j s}
    (h : BlockLockFr ι bmap va s0 body o R cv j s) :
    Rel.BlockLockP DrawLaw ι bmap va s0 body o R cv j s := by
  obtain ⟨fr, cur, st⟩ := cv
  exact h

/-- `BlockLockFr` reads its `PtrMap` only in `RetRel`, which does not depend on it (as
`Rel.blockLock_indep`). -/
theorem blockLockFr_indep (ι ι' : PtrMap) (bmap : rmap (block dtyp)) (va : Option ptr) (s0 : FusedS)
    (body : Label × Env → BMl Ret) (o : Orc) (R : BCfgV → (Label × Env) × St → Prop)
    (cv : BCfgV) (j : Label × Env) (s : St) :
    BlockLockFr ι' bmap va s0 body o R cv j s → BlockLockFr ι bmap va s0 body o R cv j s := fun h =>
  BlockLockP.toFr (Rel.blockLockP_indep DrawLaw ι ι' bmap va s0 body o R cv j s (BlockLockP.ofFr h))

/-- `code_sim_fr` (F0fr) as a `Rel.CodeSimP`: runners with the draw law, at `Orc.zero`. -/
theorem codeSimP_F0fr (ι : PtrMap) (m : Module) (f : FnId) (fn : Func) :
    Rel.CodeSimP DrawLaw true ι m f fn Orc.zero := by
  letI : Who := Who.main
  intro sc Γ l ρ c is lb t k hE hC hF hN hw s
  exact Equiv.Sim.InstrFr.code_sim_fr (cfg := {}) (call := Module.call {} m) (f := f) (fn := fn)
    lb t k hE hC hF hN hw s

/-- **The block step, F0fr.** `Rel.blockLock_of_sim` with the blocks in F0fr (`blockOkD true`), at
`Orc.zero`, for runners with the draw law: `Rel.blockLockP_of_sim` at `DrawLaw`, with
`code_sim_fr` (`codeSimP_F0fr`) for the code. `hA` (no parameter or return attribute) is
`main_noAttrs`. -/
theorem blockLockFr_of_sim (ι : PtrMap) (m : Module) (w : FnWit) (d : VDef) (f : FnId) (fn : Func)
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hD : d.df_instrs.blks.all (blockOkD true none) = true) (hret : fn.ty.ret = .int 32)
    (hA : d.df_prototype.dc_param_attrs.1 = [] ∧
      d.df_prototype.dc_param_attrs.2.all List.isEmpty = true ∧
      d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true)
    (va : Option ptr) (s0 : FusedS) :
    ∀ cv j s, Rel.R ι w d fn f s0 cv (j, s) →
      BlockLockFr ι (ocfg_map d.df_instrs.blks) va s0 (mainBody m f fn) Orc.zero
        (Rel.R ι w d fn f s0) cv j s :=
  fun cv j s h => BlockLockP.toFr
    (Rel.blockLockP_of_sim DrawLaw true Orc.zero ι m w d f fn (codeSimP_F0fr ι m f fn) hR hW hD
      hret hA va s0 cv j s h)

/-- `R` at `@main`'s entry, from `RelInit.BlockAt` and the frames: `Rel.R_entry`, once `BlockAt`'s
scope is the arguments' (`RelInit.entry_block`). -/
theorem R_entry {ι : PtrMap} {m : Module} {w : FnWit} {d : VDef} {fn : Func} {f : FnId}
    {s0 st : FusedS} {ρ : Env} {s : St}
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hB : RelInit.BlockAt ι w d fn 0 d.df_instrs.init (locals st) ρ) (hF : Rel.Frames s0 f st s) :
    Rel.R ι w d fn f s0 (d.df_instrs.init, d.df_instrs.init, st) ((0, ρ), s) := by
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := hB
  obtain ⟨b', vb', hb', hvb', -, -, -, -, -, hpar, hin, -, hsc'⟩ := RelInit.entry_block hR hW
  rw [hvb] at hvb'
  obtain rfl := Option.some.inj hvb'
  rw [hb] at hb'
  obtain rfl := Option.some.inj hb'
  rw [hsc] at hsc'
  obtain rfl := List.append_cancel_right (Option.some.inj hsc')
  rw [hin, hpar, Array.empty_append] at hE
  exact Rel.R_entry ι f hR hW s0 st ρ s hE hF

/-- The premises of `blockLockFr_of_sim` for `@main` under `equiv_F0fr`'s hypotheses
(`Rel.main_factsD` at `fr = true`). -/
theorem main_facts (p : Equiv.Fragment.Prog) (m : Module) (hp : Equiv.Fragment.InF0fr p)
    (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (hdefs : (lower p).m_definitions = [df])
    (f : FnId) (fn : Func) (hf : m.funcs[f]? = some fn) :
    ∃ w, FuncRel m w df fn ∧ Func.wf m fn = .ok () ∧
      df.df_instrs.blks.all (blockOkD true none) = true :=
  Rel.main_factsD true p m (lower_F0fr p hp) hc df f fn hdefs hf

/-- `@main`'s definition in F0fr has no return or parameter attribute (`defOkD`), as
`Rel.main_noAttrs` (`Rel.main_noAttrsD` at `fr = true`). -/
theorem main_noAttrs (p : Equiv.Fragment.Prog) (hp : Equiv.Fragment.InF0fr p)
    (df : definition dtyp (cfg dtyp)) (hdefs : (lower p).m_definitions = [df]) :
    df.df_prototype.dc_param_attrs.1 = [] ∧
      df.df_prototype.dc_param_attrs.2.all List.isEmpty = true ∧
      df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true :=
  Rel.main_noAttrsD true p (lower_F0fr p hp) df hdefs

/-- **The block lock of `i32 main()`, F0fr**: the `hlock` hypothesis of `e2_main0_fr`, from
`blockLockFr_of_sim`, with `R = Rel.R` and `RelInit.R_init0` at the entry. -/
theorem lock_main0_fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF0fr p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp))
    (hdefs : (lower p).m_definitions = [df]) (hargs : df_args df = [])
    (f : FnId) (fn : Func) (_hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (s0 : FusedS) (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callStV s0 σ2 [])
          ((0, #[]), haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLockFr ι (ocfg_map (blks (df_instrs df))) (some va) s0 (mainBody m f fn) Orc.zero R cv j s := by
  intro s0 σ2 va f' s1 _ _ hh1 _ hσ2
  obtain ⟨w, hR, hW, hD⟩ := main_facts p m hp hc df hdefs f fn hf
  refine ⟨Rel.R ι w df fn f s0, R_entry hR hW
    (RelInit.R_init0 ι hR hW hargs (by rw [hty]) s0 σ2) ?_, ?_⟩
  · exact ⟨⟨⟨f', hσ2⟩, rfl⟩, ⟨_, _, rfl⟩, ⟨_, rfl⟩, ⟨_, _, rfl⟩, hh1⟩
  · exact blockLockFr_of_sim ι m w df f fn hR hW hD (by rw [hty]) (main_noAttrs p hp df hdefs) (some va) s0

/-- **The block lock of `i32 main(i32, ptr)`, F0fr**: the `hlock` hypothesis of
`e2_main_argc_fr`, from `blockLockFr_of_sim` at `R`'s own map (`RelInit.R_init_argc'`, which
relates `argv`), and `blockLockFr_indep` back to `ι`. -/
theorem lock_main_argc_fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF0fr p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp))
    (hdefs : (lower p).m_definitions = [df]) (hlen : (df_args df).length = 2)
    (f : FnId) (fn : Func) (_hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    ∀ (s0 : FusedS) (pv : ptr) (pl : Ptr) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callSt s0 df (mainArgs pv))
          ((0, #[.int 32 (.val 1), .ptr (.val pl)]),
            haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLockFr ι (ocfg_map (blks (df_instrs df))) (some (callVa s0)) s0 (mainBody m f fn) Orc.zero R cv j s := by
  intro s0 pv pl s1 _ _ hh1 _ _ hpv hpl
  obtain ⟨w, hR, hW, hD⟩ := main_facts p m hp hc df hdefs f fn hf
  obtain ⟨x0, x1, hargs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
    match h : df_args df, hlen with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  obtain ⟨ι', hB⟩ := RelInit.R_init_argc' ι hR hW hargs (by rw [hty]) s0 pv pl hpv hpl
  refine ⟨Rel.R ι' w df fn f s0, R_entry hR hW hB ?_, ?_⟩
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, ⟨_, _, rfl⟩, ⟨_, rfl⟩, ⟨_, _, rfl⟩, hh1⟩
  · intro cv j s h
    exact blockLockFr_indep ι ι' _ _ s0 _ _ _ cv j s
      (blockLockFr_of_sim ι' m w df f fn hR hW hD (by rw [hty]) (main_noAttrs p hp df hdefs)
        (some (callVa s0)) s0 cv j s h)

/-! ## The theorem -/

/-- **`equiv_F0fr`, proved from the parts above**: F0 with `freeze`, E2 at `Orc.zero`. The
statement is `Equiv.Whole.equiv_F0fr`'s (`Equiv/Whole/F0.lean`), which is proved by this theorem. -/
theorem equiv_F0fr' (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF0fr p) (hc : CorrP p m) (hfile : FileOk file) : E2 ι p m file := by
  obtain ⟨df, f, fn, hg, hd, hdefs, hn, hba, hcc, hra, hpa, hfa, hmi, hf, hgl, hk, har⟩ :=
    entry_of_F0fr p m hp hc (lower_F0fr p hp)
  rcases har with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact e2_main0_fr ι p m file _ df rfl hg hd hdefs hn hba hcc hra hpa hfa hargs f fn hmi hf hty hok hgl hk
      (lock_main0_fr ι p m hp hc df hdefs hargs f fn hmi hf hty)
  · exact e2_main_argc_fr ι p m file _ df rfl hg hd hdefs hn hba hcc hra hpa hfa hlen f fn hfile hmi hf hty
      hlpa hnr hsp hmem hgl hk (lock_main_argc_fr ι p m hp hc df hdefs hlen f fn hmi hf hty)

end Equiv.Whole.F0fr
