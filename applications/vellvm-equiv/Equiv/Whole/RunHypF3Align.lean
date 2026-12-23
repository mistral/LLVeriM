import Equiv.Whole.RunHypF3
import Equiv.Sim.VMem
import Equiv.Ops.MemAgg

/-!
# The alloca log is aligned (D-0050)

Every entry of the run machine's alloca log (`RunHypF3.logAfter`) sits at a multiple of its
declared alignment: `le.align ∣ le.base` (`LogAligned`). Vellvm places an `alloca` of alignment
`a` at `next_key_with_alignment mem a = pad_to a (…)` (Handlers/Memory.lean:71-76), with
`a = declAlign t anns` (`handle_memoryM`'s `Alloca`, Implementations/Memory.lean:205-218), so
the logged base is `alignTo _ a`.

Use (`VAlignFails`, D-0050): `AlignedRun` gives `k ∣ le.align` and
`k ∣ addr - le.base`; with `reach_logAligned`, `k ∣ addr`.

An alignment of 0 (`align 0`, which LLVM's and LLVM2Lean's parsers reject) places the block
anywhere (`pad_to 0 x = x`): `LogAligned` says nothing about such an entry.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment pad_to)
open Equiv.Sim.VInstr Equiv.Sim
open Vellvm.Numeric Vellvm.Semantics.DynamicValues

namespace Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The log is aligned**: each entry's base is a multiple of its (nonzero) declared alignment. -/
def LogAligned (log : N → Option LogE) : Prop :=
  ∀ aid le, log aid = some le → 0 < le.align.toNat → (le.align.toNat : Int) ∣ le.base.toInt

/-! ## Vellvm's `alloca` address -/

/-- `allocate_dtyp` returns a pointer at `next_key_with_alignment` of its alignment. -/
theorem allocate_dtyp_addr (t : dtyp) (n al : N) (σ σ' : Equiv.Bridge.VState) (p : ptr)
    (h : Equiv.Ops.runMemE (allocate_dtyp t n al) σ = .raise_ret (σ', p)) :
    p.1 = next_key_with_alignment σ.state_memory_stack.Memory_stack_memory al := by
  unfold allocate_dtyp at h
  split at h
  · cases h
  simp only [allocate_bytes] at h
  simp only [memS_bind_eq, memS_bind_assoc, fresh_prov, Mfresh_prov,
    allocate_bytes_with_pr, Allocate_bytes_with_pr, get_free_block, memS_pure_eq, memS_bind_Mret] at h
  simp only [Equiv.Ops.runMemE, Vellvm.Semantics.Interfaces.Memory.next_key, Mnext_key,
    Vellvm.Semantics.Interfaces.Memory.lift, Vellvm.Semantics.Interfaces.Pointer.int_to_ptr, Vellvm.Semantics.Interfaces.IPtr.from_Z,
    Equiv.Sim.EOU_bind_ret, Equiv.Sim.EOU_pure_eq, memS_pure_eq, Equiv.Ops.runMemE_bind, memS_bind_Mret] at h
  generalize Equiv.Ops.runMemE _ _ = A at h
  cases A with
  | raise_ret x =>
    try simp only [Equiv.Sim.EOU_bind_ret] at h
    generalize Equiv.Ops.runMemE (add_block_to_stack _ _ _ _) _ = B at h
    cases B <;> cases h <;> rfl
  | _ => cases h

/-- `next_key_with_alignment … a` is a multiple of `a`. -/
theorem next_key_dvd {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) (a : N) (ha : 0 < a.toNat) :
    (a.toNat : Int) ∣ (next_key_with_alignment mem a).toInt := by
  have e : ∀ x : N, (Z.of_N (pad_to a x)).toInt = (LLVM2Lean.IR.alignTo x.toNat a.toNat : Nat) := by
    intro x
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    rw [show (pad_to a x).toNat = LLVM2Lean.IR.alignTo x.toNat a.toNat from Equiv.Ops.pad_to_toNat _ _]
  unfold next_key_with_alignment
  split <;> rw [e] <;> exact Int.natCast_dvd_natCast.mpr (LLVM2Lean.IR.alignTo_dvd _ _ ha)

/-- Vellvm's `Alloca` event returns a pointer at a multiple of `declAlign`'s alignment. -/
theorem alloca_handler_addr (t : dtyp) (n : N) (al : Option N) (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (h : Equiv.Ops.runMemE (handle_memoryM (Alloca t n al)) σ = .raise_ret (σ', v)) :
    ∃ p : ptr, v = DVALUE_Base (DVALUE_Pointer p) ∧
      p.1 = next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
        (al.getD (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
          (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t))) := by
  simp only [handle_memoryM, memS_bind_eq, Equiv.Ops.runMemE_bind] at h
  cases al <;>
  · generalize hA : Equiv.Ops.runMemE (allocate_dtyp t n _) σ = A at h
    cases A with
    | raise_ret x =>
      obtain ⟨σ1, p⟩ := x
      exact ⟨p, by cases h; rfl, allocate_dtyp_addr _ _ _ _ _ _ hA⟩
    | _ => cases h

/-! ## Runs that return -/

section Det
variable {E : Type → Type} {A : Type}

private theorem tau_ne_ret' (t : itree E A) (a : A) : Tau t ≠ Ret a := fun h => by
  have := congrArg observe h; simp at this
private theorem vis_ne_ret' {X : Type} (e : E X) (k : X → itree E A) (a : A) : Vis e k ≠ Ret a := fun h => by
  have := congrArg observe h; simp at this
private theorem vis_ne_tau' {X : Type} (e : E X) (k : X → itree E A) (t : itree E A) : Vis e k ≠ Tau t := fun h => by
  have := congrArg observe h; simp at this
private theorem ret_inj'' {a b : A} (h : (Ret a : itree E A) = Ret b) : a = b := by
  have := congrArg observe h; simpa using this
private theorem tau_inj'' {t u : itree E A} (h : Tau t = Tau u) : t = u := by
  have := congrArg observe h; simpa using this

/-- A tree that reaches `u` and the final `Ret a` reaches `Ret a` from `u`. -/
theorem TauTo.ret_of {t u : itree E A} {a : A} (h1 : TauTo t u) (h2 : TauTo t (Ret a)) : TauTo u (Ret a) := by
  induction h1 with
  | refl => exact h2
  | tau _ ih =>
    rename_i t0 _ _
    generalize hx : Tau t0 = x at h2
    cases h2 with
    | refl => exact absurd hx (tau_ne_ret' _ _)
    | tau h => exact ih (tau_inj'' hx ▸ h)

/-- A `Vis` does not reach a `Ret`. -/
theorem TauTo.not_vis_ret {X : Type} {e : E X} {k : X → itree E A} {a : A} (h : TauTo (Vis e k) (Ret a)) : False := by
  generalize hx : Vis e k = x at h
  cases h with
  | refl => exact vis_ne_ret' _ _ _ hx
  | tau _ => exact vis_ne_tau' _ _ _ hx

/-- `Ret`s reached from `Tau`s are equal. -/
theorem TauTo.ret_ret {a b : A} (h : TauTo (Ret a : itree E A) (Ret b)) : a = b := by
  generalize hx : (Ret a : itree E A) = x at h
  cases h with
  | refl => exact ret_inj'' hx
  | tau _ => exact absurd hx.symm (tau_ne_ret' _ _)

theorem TauTo.tau_inv {t : itree E A} {a : A} (h : TauTo (Tau t) (Ret a)) : TauTo t (Ret a) := by
  generalize hx : Tau t = x at h
  cases h with
  | refl => exact absurd hx (tau_ne_ret' _ _)
  | tau h => exact tau_inj'' hx ▸ h
end Det

/-- A memory event under `VRun`: its handler's tree, then the continuation. -/
theorem VRun_mem_bind (ctx : CallE ~> CFGtop) {R X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS) :
    VRun ctx (Vis (memE e) k) s = ITree.bind (Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM e) s.1)
      (fun p => Tau (Tau (Tau (VRun ctx (k p.2) (p.1, s.2))))) := by
  obtain ⟨m, rest⟩ := s
  simp only [VRun, memE, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_memory, on_mem, Vellvm.Semantics.Handlers.Memory.handle_memory,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]

/-- **A returning `alloca` binds `x` to a pointer at Vellvm's aligned next key.** -/
theorem alloca_run_ret (ctx : CallE ~> CFGtop) (x : local_id) (t : dtyp) (n : N) (al : Option N)
    (s s' : FusedS)
    (h : TauTo (VRun ctx (ITree.bind (alloca t n al : CFGtop dvalue) (fun v => ITree.bind (lwrite x v) (fun _ => Ret ()))) s)
      (Ret (s', ()))) :
    ∃ p : ptr, Maps.lookup x (locals s') = some (DVALUE_Base (DVALUE_Pointer p)) ∧
      p.1 = next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory
        (al.getD (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
          (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t))) := by
  rw [alloca_eq, VRun_bind, VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h
  generalize hR : Equiv.Ops.runMemE (handle_memoryM (Alloca t n al)) s.1 = R at h
  cases R with
  | raise_ret r =>
    obtain ⟨σ', v⟩ := r
    obtain ⟨p, rfl, hp⟩ := alloca_handler_addr t n al _ _ _ hR
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, bind_tau, VRun_ret, lwrite_eq] at h
    have h3 := TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h))
    rw [bind_vis] at h3
    rw [VRun_write] at h3
    simp only [bind_ret_l, VRun_ret] at h3
    have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h3)))
    refine ⟨p, ?_, hp⟩
    cases this
    simp [Equiv.Sim.RMLaw.lookup_add_eq]
  | _ =>
    simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h
    exact (TauTo.not_vis_ret h).elim

/-- **A returning `alloca` binds `x` to a pointer of the fresh allocation id**
`next_provenance` of the counter, and advances the counter to it. -/
theorem alloca_run_ret_aid (ctx : CallE ~> CFGtop) (x : local_id) (t : dtyp) (n : N) (al : Option N)
    (s s' : FusedS)
    (h : TauTo (VRun ctx (ITree.bind (alloca t n al : CFGtop dvalue) (fun v => ITree.bind (lwrite x v) (fun _ => Ret ()))) s)
      (Ret (s', ()))) :
    ∃ a : Z, Maps.lookup x (locals s') = some (DVALUE_Base (DVALUE_Pointer
        (a, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance]))) ∧
      s'.1.state_provenance = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance := by
  rw [alloca_eq, VRun_bind, VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h
  cases hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) with
  | true =>
    obtain ⟨m, hm⟩ : ∃ m, Equiv.Ops.runMemE (handle_memoryM (Alloca t n al)) s.1 = .raise_ub m := by
      simp only [handle_memoryM, allocate_dtyp, hv, ite_true]; exact ⟨_, rfl⟩
    rw [hm] at h
    simp only [EOU_to_itree, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h
    exact (TauTo.not_vis_ret h).elim
  | false =>
    rw [Equiv.Ops.AllocaAux.alloca_run t n al s.1 hv] at h
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, bind_tau, VRun_ret, lwrite_eq] at h
    have h3 := TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h))
    rw [bind_vis] at h3
    rw [VRun_write] at h3
    simp only [bind_ret_l, VRun_ret] at h3
    have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h3)))
    cases this
    exact ⟨_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl⟩

/-- The pointer of a logged `alloca` result is at the aligned key. -/
private theorem logAligned_add (log : N → Option LogE) (hA : LogAligned log) (aid : N) (p : ptr) (sz al : N)
    (hd : 0 < al.toNat → (al.toNat : Int) ∣ p.1.toInt) (base : Z) (v : dvalue)
    (hv : v = DVALUE_Base (DVALUE_Pointer p)) (hptr : ptrOf v = some (base, aid)) :
    LogAligned (fun a => if a = aid then some ⟨base, sz, al⟩ else log a) := by
  subst hv
  have hb : base = p.1 := by
    simp only [ptrOf] at hptr
    cases h : Equiv.Bridge.VPtr.aid? p <;> simp [h] at hptr
    exact hptr.1.symm
  subst hb
  intro a le h hpos
  by_cases ha : a = aid
  · simp only [ha, ite_true] at h
    cases h
    exact hd hpos
  · simp only [ha, ite_false] at h
    exact hA a le h hpos

/-- **A non-call instruction keeps the log aligned.** -/
theorem logAfter_aligned (F : FTab) (i : VInstrT) (va : Option ptr) (s s' : FusedS)
    (log log' : N → Option LogE) (hr : RunsTo F (denote_instr i va) s () s')
    (hl : logAfter F i s s' log log') (hA : LogAligned log) : LogAligned log' := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  have h0 := hr (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  cases iid with
  | IVoid _ => simp only [logAfter] at hl; subst hl; exact hA
  | IId x =>
    cases ins with
    | INSTR_Alloca t anns =>
      simp only [logAfter] at hl
      obtain ⟨n, v, base, aid, hc, hlk, hptr, rfl⟩ := hl
      simp only [denote_instr, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l] at h0
      simp only [AllocaCount] at hc
      cases hf : Vellvm.Utils.ListUtil.find_option ann_num_elements anns with
      | none =>
        simp only [hf, bind_bind] at h0 hc
        obtain ⟨p, hp, hk⟩ := alloca_run_ret _ x t 1 _ s s' h0
        rw [hlk] at hp; cases hp
        exact logAligned_add log hA aid p _ _ (fun h => hk ▸ next_key_dvd _ _ h) base _ rfl hptr
      | some te =>
        obtain ⟨t', e⟩ := te
        simp only [hf, bind_bind] at h0 hc
        obtain ⟨v0, vb, hev, hvb, rfl⟩ := hc
        have h1 := TauTo.ret_of (hev (VRunner (mcfg_ctx F) Unit) rfl _) h0
        simp only [VRunner] at h1
        cases hpz : dvalue_is_poison v0
        · simp only [hpz, Bool.false_eq_true, ite_false, hvb, EOU_to_itree, ITree.pure_eq, bind_ret_l, bind_bind] at h1
          obtain ⟨p, hp, hk⟩ := alloca_run_ret _ x t _ _ s s' h1
          rw [hlk] at hp; cases hp
          exact logAligned_add log hA aid p _ _ (fun h => hk ▸ next_key_dvd _ _ h) base _ rfl hptr
        · simp only [hpz, ite_true] at h1
          rw [VRun_bind, VRun_raiseUB] at h1
          simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h1
          exact (TauTo.not_vis_ret h1).elim
    | _ => simp only [logAfter] at hl; subst hl; exact hA

/-! ## The log only grows

An `alloca` logs the fresh id `next_provenance` of Vellvm's counter (`alloca_run_ret_aid`). If that
id is not logged yet, no entry is overwritten: the log before the step is contained in the log
after it (`LogExt`). The glue gets freshness from `μ` (`RelF3.logAfter_ext_of_new`). -/

/-- **`l'` extends `l`**: every entry of `l` is in `l'`, unchanged. -/
def LogExt (l l' : N → Option LogE) : Prop :=
  ∀ aid le, l aid = some le → l' aid = some le

theorem LogExt.refl (l : N → Option LogE) : LogExt l l := fun _ _ h => h

theorem LogExt.trans {l l' l'' : N → Option LogE} (h : LogExt l l') (h' : LogExt l' l'') :
    LogExt l l'' := fun a le ha => h' a le (h a le ha)

private theorem logExt_add (log : N → Option LogE) (aid : N) (p : ptr) (e : LogE) (base : Z) (aid' : N)
    (v : dvalue) (hv : v = DVALUE_Base (DVALUE_Pointer p)) (hptr : ptrOf v = some (base, aid))
    (hp : Equiv.Bridge.VPtr.aid? p = some aid' ) (hfresh : log aid' = none) :
    LogExt log (fun a => if a = aid then some e else log a) := by
  subst hv
  have : aid = aid' := by
    simp only [ptrOf, hp] at hptr
    simp at hptr
    exact hptr.2.symm
  subst this
  intro a le h
  by_cases ha : a = aid
  · subst ha; rw [hfresh] at h; cases h
  · simp only [ha, ite_false]; exact h

/-- **A non-call instruction only adds fresh entries**: if Vellvm's next allocation id is not
logged, the log after the step extends the log before it. -/
theorem logAfter_ext (F : FTab) (i : VInstrT) (va : Option ptr) (s s' : FusedS)
    (log log' : N → Option LogE) (hr : RunsTo F (denote_instr i va) s () s')
    (hl : logAfter F i s s' log log')
    (hfresh : log (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance) = none) :
    LogExt log log' := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  have h0 := hr (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  cases iid with
  | IVoid _ => simp only [logAfter] at hl; subst hl; exact LogExt.refl _
  | IId x =>
    cases ins with
    | INSTR_Alloca t anns =>
      simp only [logAfter] at hl
      obtain ⟨n, v, base, aid, hc, hlk, hptr, rfl⟩ := hl
      simp only [denote_instr, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l] at h0
      simp only [AllocaCount] at hc
      cases hf : Vellvm.Utils.ListUtil.find_option ann_num_elements anns with
      | none =>
        simp only [hf, bind_bind] at h0 hc
        obtain ⟨a, hp, -⟩ := alloca_run_ret_aid _ x t 1 _ s s' h0
        rw [hlk] at hp; cases hp
        exact logExt_add log aid _ _ base _ _ rfl hptr rfl hfresh
      | some te =>
        obtain ⟨t', e⟩ := te
        simp only [hf, bind_bind] at h0 hc
        obtain ⟨v0, vb, hev, hvb, rfl⟩ := hc
        have h1 := TauTo.ret_of (hev (VRunner (mcfg_ctx F) Unit) rfl _) h0
        simp only [VRunner] at h1
        cases hpz : dvalue_is_poison v0
        · simp only [hpz, Bool.false_eq_true, ite_false, hvb, EOU_to_itree, ITree.pure_eq, bind_ret_l, bind_bind] at h1
          obtain ⟨a, hp, -⟩ := alloca_run_ret_aid _ x t _ _ s s' h1
          rw [hlk] at hp; cases hp
          exact logExt_add log aid _ _ base _ _ rfl hptr rfl hfresh
        · simp only [hpz, ite_true] at h1
          rw [VRun_bind, VRun_raiseUB] at h1
          simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h1
          exact (TauTo.not_vis_ret h1).elim
    | _ => simp only [logAfter] at hl; subst hl; exact LogExt.refl _

/-- **The two shapes of `logAfter`** (for `RelF3.logMatch_step3`): a non-`alloca` keeps the log;
an `alloca` of `y` binds `y` to a pointer of Vellvm's fresh id `next_provenance` of the counter, and
logs that id. -/
theorem logAfter_cases (F : FTab) (i : VInstrT) (va : Option ptr) (s s' : FusedS)
    (log log' : N → Option LogE) (hr : RunsTo F (denote_instr i va) s () s')
    (hl : logAfter F i s s' log log') :
    ((∀ y t anns, i.1 ≠ (IId y, INSTR_Alloca t anns)) ∧ log' = log) ∨
    ∃ (y : local_id) (t : dtyp) (anns : List (annotation dtyp)) (n : N) (base : Z) (aid : N),
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance ∧
      i.1 = (IId y, INSTR_Alloca t anns) ∧ AllocaCount F anns s n ∧
      Maps.lookup y (locals s') = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
      log' = fun a => if a = aid
        then some ⟨base, n * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, declAlign t anns⟩
        else log a := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  have h0 := hr (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  cases iid with
  | IVoid _ => simp only [logAfter] at hl; exact .inl ⟨fun _ _ _ h => by simp at h, hl⟩
  | IId x =>
    cases ins with
    | INSTR_Alloca t anns =>
      simp only [logAfter] at hl
      obtain ⟨n, v, base, aid, hc, hlk, hptr, rfl⟩ := hl
      have hc0 := hc
      simp only [denote_instr, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l] at h0
      simp only [AllocaCount] at hc
      have key : ∃ a : Z, Maps.lookup x (locals s') = some (DVALUE_Base (DVALUE_Pointer
          (a, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance]))) := by
        cases hf : Vellvm.Utils.ListUtil.find_option ann_num_elements anns with
        | none =>
          simp only [hf, bind_bind] at h0 hc
          obtain ⟨a, hp, -⟩ := alloca_run_ret_aid _ x t 1 _ s s' h0
          exact ⟨a, hp⟩
        | some te =>
          obtain ⟨t', e⟩ := te
          simp only [hf, bind_bind] at h0 hc
          obtain ⟨v0, vb, hev, hvb, rfl⟩ := hc
          have h1 := TauTo.ret_of (hev (VRunner (mcfg_ctx F) Unit) rfl _) h0
          simp only [VRunner] at h1
          cases hpz : dvalue_is_poison v0
          · simp only [hpz, Bool.false_eq_true, ite_false, hvb, EOU_to_itree, ITree.pure_eq, bind_ret_l, bind_bind] at h1
            obtain ⟨a, hp, -⟩ := alloca_run_ret_aid _ x t _ _ s s' h1
            exact ⟨a, hp⟩
          · simp only [hpz, ite_true] at h1
            rw [VRun_bind, VRun_raiseUB] at h1
            simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h1
            exact (TauTo.not_vis_ret h1).elim
      obtain ⟨a, hp⟩ := key
      rw [hlk] at hp; cases hp
      simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hptr
      obtain ⟨rfl, rfl⟩ := hptr
      exact .inr ⟨x, t, anns, n, a, _, rfl, rfl, hc0, hlk, rfl⟩
    | _ => simp only [logAfter] at hl; exact .inl ⟨fun _ _ _ h => by simp at h, hl⟩

/-- A step keeps the log aligned. -/
theorem VStep.logAligned {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y)
    (hA : LogAligned x.log) : LogAligned y.log := by
  cases h with
  | instr fr i c cs s s' log log' _ _ hr hl => exact logAfter_aligned F i fr.va s s' log log' hr hl hA
  | call => exact hA
  | jump => exact hA
  | ret => exact hA

theorem VSteps.logAligned {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps q F x y)
    (hA : LogAligned x.log) : LogAligned y.log := by
  induction h with
  | refl => exact hA
  | step h1 _ ih => exact ih (h1.logAligned hA)

/-- **Every logged `alloca` of a reachable position sits at a multiple of its declared alignment**
(`le.align ∣ le.base`). With `AlignedRun`'s `k ∣ le.align` and `k ∣ addr − le.base` this gives
`k ∣ addr`, which discharges D-0050's `VAlignFails`. -/
theorem reach_logAligned {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach p F x) :
    LogAligned x.log := by
  obtain ⟨_, _, _, x0, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, hs, -⟩ := h
  exact hs.vsteps.logAligned (fun _ _ h => by simp at h)

theorem reachF_logAligned {q : mcfg dtyp} {F : FTab} {x : VPos} (h : ReachF q F x) :
    LogAligned x.log := by
  obtain ⟨_, _, _, x0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, hs⟩ := h
  exact hs.logAligned (fun _ _ h => by simp at h)

/-! ## Discharge of D-0050 (`VAlignFails`, `ExcusedRest` disjunct)

Vellvm's `assert_alignment` checks the explicit `align` against its own address. Under
`AlignedRun`, `k ∣ le.align` and `k ∣ addr − le.base`; with `LogAligned`'s `le.align ∣ le.base`,
`k ∣ addr`, so Vellvm's check passes and `InstrF3.VAlignFails` is impossible at a reachable access
into a logged allocation. -/

/-- **Arithmetic core**: an address `AlignedRun`-aligned within an aligned log entry passes
Vellvm's `ptr_aligned_to`. -/
theorem ptrAligned_of_log (pv : ptr) (k : N) (le : LogE)
    (hA : 0 < le.align.toNat → (le.align.toNat : Int) ∣ le.base.toInt) (hpos : 0 < le.align.toNat)
    (h : k.toNat ∣ le.align.toNat ∧ (k.toNat : Int) ∣ pv.1.toInt - le.base.toInt) :
    ptr_aligned_to pv k = true := by
  have hk : (k.toNat : Int) ∣ pv.1.toInt := by
    have h1 : (k.toNat : Int) ∣ le.base.toInt :=
      Int.dvd_trans (Int.natCast_dvd_natCast.mpr h.1) (hA hpos)
    have := Int.dvd_add h.2 h1; simpa using this
  unfold ptr_aligned_to
  simp only [Bool.or_eq_true]
  right
  rw [Equiv.Bridge.Num.Z_eqb_toInt]
  change ((Z.modulo pv.1 (Z.of_N k)).toInt == Z.toInt 0) = true
  rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega),
    Equiv.Bridge.Num.Z_of_N_toInt]
  have : Z.toInt 0 = 0 := rfl
  rw [this, Int.emod_eq_zero_of_dvd hk]; rfl

/-- **D-0050 is excluded at a reachable access**: at a `Reach` position
whose head is a `load`/`store` with explicit `align al` through a pointer `pv` into a logged
allocation, `AlignedRun` and `reach_logAligned` give Vellvm's `ptr_aligned_to pv al = true`, the
negation of `InstrF3.VAlignFails`. The glue's wrapper: `VAlignFails (DVALUE_Base
(DVALUE_Pointer pv)) anns → False` by `find_option` injectivity. -/
theorem reach_vAligned {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach p F x)
    (hAR : AlignedRun p) {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    (hh : headAccess x = some (t, accAlign t anns, du, e)) {v : dvalue}
    (hv : EvalTo F (some du) e x.st v) {pv : ptr} (hpv : v = DVALUE_Base (DVALUE_Pointer pv))
    {aid : N} (haid : Equiv.Bridge.VPtr.aid? pv = some aid) {le : LogE} (hl : x.log aid = some le)
    (hpos : 0 < le.align.toNat) {al : int_syntax}
    (hal : Vellvm.Utils.ListUtil.find_option ann_align anns = some al) :
    ptr_aligned_to pv (Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al)) = true := by
  have hk : accAlign t anns = Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
    simp [accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hal,
      Vellvm.Numeric.Rocqlib.option_map]
  have hp : ptrOf v = some (pv.1, aid) := by subst hpv; simp [ptrOf, haid]
  refine hk ▸ ptrAligned_of_log pv _ le (reach_logAligned hR aid le hl) hpos ?_
  exact Classical.byContradiction fun hc => hAR F x hR ⟨t, _, du, e, v, pv.1, aid, le, hh, hv, hp, hl, hc⟩

end Equiv.Whole.RunHypF3
