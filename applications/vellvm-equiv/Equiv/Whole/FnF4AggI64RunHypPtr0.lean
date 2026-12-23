import Equiv.Whole.FnF4AggI64RunHypStep
import Equiv.Whole.RelF4Walk
import Equiv.Whole.AllocF4Off8
import Equiv.Whole.RunHypF3Loop

/-!
# Steps at `@h0`'s first seven instructions (`H0Ptr`)

The run-level facts behind `FnF4AggI64RunHypInv.ptr_step_0..6`: a `VStep4` at an `alloca`, a
`store`, a `load` or an `op` head of `@h0`, and what it does to the state.
-/

namespace Equiv.Whole.FnF4AggI64RunHypPtr0

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
open Equiv.Whole.FnF4AggI64RunHypStep
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.FnF4Examples.RecurseRH (StuckV VRun_read_none VRun_raise VRun_raiseOOM raiseUB_stuck bind_raise bind_raiseOOM)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## `%id = iop dt %x, %x` -/

theorem op_rs (F : FTab) (id x : raw_id) (iop : ibinop) (dt : dtyp) (md : List (metadata dtyp))
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) :
    RetOrStuck F ((IId id, INSTR_Op (OP_IBinop iop dt (EXP_Ident (ID_Local x)) (EXP_Ident (ID_Local x)))), md) va s := by
  cases hn : Maps.lookup x (locals s) with
  | none =>
    right
    refine ⟨_, ?_, .refl _⟩
    rw [denote_instr_op, denote_exp'_ibinop, bind_bind, denote_exp'_local, bind_vis]
    exact VRun_read_none _ _ _ s hn
  | some v1 =>
    have hop : opVal (locals s) (OP_IBinop iop dt (EXP_Ident (ID_Local x)) (EXP_Ident (ID_Local x))) =
        some (eval_iop iop dt v1 v1) := by
      simp only [opVal, atomVal, hn]; rfl
    cases hr : eval_iop iop dt v1 v1 with
    | raise_ret v =>
      left
      rw [hr] at hop
      refine ⟨withLocals s (Maps.add id v (locals s)), ?_⟩
      have := VRun_instr_op (VRunner (mcfg_ctx F) Unit) id _ md va Ret s v hop
      simpa only [bind_ret_r, VRunner, VRun_ret] using this
    | raise_ub m =>
      right
      rw [hr] at hop
      refine ⟨_, raiseUB_stuck m, ?_⟩
      have := VRun_instr_op_ub (VRunner (mcfg_ctx F) Unit) id _ md va Ret s m hop
      simpa only [bind_ret_r, VRunner] using this
    | raise_oom m =>
      right
      rw [hr] at hop
      refine ⟨_, ?_, (by rw [denote_instr_op]; exact VRun_op (VRunner (mcfg_ctx F) Unit) _ _ s _ hop)⟩
      simp only [VRunner, EOU_to_itree, bind_raiseOOM]
      exact VRun_raiseOOM _ m s
    | raise_error m =>
      right
      rw [hr] at hop
      refine ⟨_, ?_, (by rw [denote_instr_op]; exact VRun_op (VRunner (mcfg_ctx F) Unit) _ _ s _ hop)⟩
      simp only [VRunner, EOU_to_itree, bind_raise]
      exact VRun_raise _ m s

/-- **A `VStep4` at `%id = iop dt %x, %x`** only binds `%id`. -/
theorem op_step {q : mcfg dtyp} {F : FTab} {fr : VFrm} {id x : raw_id} {iop : ibinop} {dt : dtyp}
    {md : List (metadata dtyp)} {c : code dtyp} {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = ((IId id, INSTR_Op (OP_IBinop iop dt (EXP_Ident (ID_Local x)) (EXP_Ident (ID_Local x)))), md) :: c)
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ v, y.st = withLocals s (Maps.add id v (locals s)) := by
  obtain ⟨s', log', rfl, hr, -⟩ := vstep4_inv_rs hc rfl (op_rs F id x iop dt md fr.va s) h
  cases hx : Maps.lookup x (locals s) with
  | none =>
    exfalso
    have h1 := RunHypF3Reach.RunsTo.vrun hr
    rw [denote_instr_op, denote_exp'_ibinop, bind_bind, denote_exp'_local, bind_vis] at h1
    obtain ⟨X, e, k, hX, he⟩ := VRun_read_none (mcfg_ctx F) _ _ s hx
    rw [he] at h1
    exact TauTo.not_vis_ret h1
  | some v1 =>
    have hop : opVal (locals s) (OP_IBinop iop dt (EXP_Ident (ID_Local x)) (EXP_Ident (ID_Local x))) =
        some (eval_iop iop dt v1 v1) := by
      simp only [opVal, atomVal, hx]; rfl
    exact RunHypF3Loop.op_any hop hr

/-! ## Stuck error trees -/

theorem raiseOOM_stuck {T : Type} (m : string) : StuckV (raiseOOM m : MCFGbot T) := by
  simp only [raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

theorem raise_stuck {T : Type} (m : string) : StuckV (raise m : MCFGbot T) := by
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

/-- A memory event's run: a returning handler continues, a failing one is stuck. -/
theorem mem_rs {X : Type} (ctx : CallE ~> CFGtop) (e : MemoryE X) (k : X → CFGtop Unit) (s : FusedS)
    (hk : ∀ σ' x, Equiv.Ops.runMemE (handle_memoryM e) s.1 = .raise_ret (σ', x) →
      ∃ s1, TauTo (VRun ctx (k x) (σ', s.2)) (Ret (s1, ()))) :
    (∃ s1, TauTo (VRun ctx (Vis (memE e) k) s) (Ret (s1, ()))) ∨
      (∃ t, StuckV t ∧ TauTo (VRun ctx (Vis (memE e) k) s) t) := by
  rw [VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE]
  generalize hR : Equiv.Ops.runMemE (handle_memoryM e) s.1 = R
  cases R with
  | raise_ret r =>
    obtain ⟨σ', x⟩ := r
    obtain ⟨s1, h⟩ := hk σ' x hR
    left
    refine ⟨s1, ?_⟩
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
    exact .tau (.tau (.tau h))
  | raise_ub m =>
    right
    refine ⟨_, raiseUB_stuck m, ?_⟩
    simp only [EOU_to_itree]
    rw [show ∀ {Y Z : Type} (f : Y → MCFGbot Z), ITree.bind (raiseUB m : MCFGbot Y) f = raiseUB m from
      fun f => by simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast']; exact bind_void _ _]
    exact .refl _
  | raise_oom m =>
    right
    refine ⟨_, raiseOOM_stuck m, ?_⟩
    simp only [EOU_to_itree]
    rw [show ∀ {Y Z : Type} (f : Y → MCFGbot Z), ITree.bind (raiseOOM m : MCFGbot Y) f = raiseOOM m from
      fun f => by simp only [raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast']; exact bind_void _ _]
    exact .refl _
  | raise_error m =>
    right
    refine ⟨_, raise_stuck m, ?_⟩
    simp only [EOU_to_itree]
    rw [show ∀ {Y Z : Type} (f : Y → MCFGbot Z), ITree.bind (raise m : MCFGbot Y) f = raise m from
      fun f => by simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast']; exact bind_void _ _]
    exact .refl _

/-- Prefixing taus keeps returning-or-stuck. -/
theorem rs_trans {ctx : CallE ~> CFGtop} {t : CFGtop Unit} {s : FusedS} {u : MCFGbot (FusedS × Unit)}
    (h : TauTo (VRun ctx t s) u)
    (hu : (∃ s1, TauTo u (Ret (s1, ()))) ∨ (∃ t', StuckV t' ∧ TauTo u t')) :
    (∃ s1, TauTo (VRun ctx t s) (Ret (s1, ()))) ∨ (∃ t', StuckV t' ∧ TauTo (VRun ctx t s) t') := by
  rcases hu with ⟨s1, h1⟩ | ⟨t', h1, h2⟩
  · exact .inl ⟨s1, h.trans h1⟩
  · exact .inr ⟨t', h1, h.trans h2⟩

theorem write_ret (ctx : CallE ~> CFGtop) (id : raw_id) (v : dvalue) (s : FusedS) :
    ∃ s1, TauTo (VRun ctx (ITree.bind (lwrite id v) (fun _ => Ret ())) s) (Ret (s1, ())) := by
  refine ⟨withLocals s (Maps.add id v (locals s)), ?_⟩
  rw [lwrite_eq, bind_vis, VRun_write]
  simp only [bind_ret_l, VRun_ret]
  exact .tau (.tau (.tau (.refl _)))

/-- **A `load` whose address atom evaluates returns or is stuck.** -/
theorem load_rs (F : FTab) (id : raw_id) (t : dtyp) (p : exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) (a : dvalue)
    (hmd : Equiv.Corr.loadMdNone md = true)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (DTYPE_Base DTYPE_Pointer)) p = some a) :
    RetOrStuck F ((IId id, INSTR_Load t (DTYPE_Base DTYPE_Pointer, p) anns), md) va s := by
  unfold RetOrStuck
  rw [Equiv.Sim.InstrF3.denote_instr_load id t _ p anns md va hmd]
  refine rs_trans (Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner (mcfg_ctx F) Unit) _ p _ s a ha) ?_
  simp only [VRunner]
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.loadAlignMsg md) with hal | hal <;>
    rw [hal]
  · simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
    rw [Equiv.Sim.InstrF3.load_eq, bind_vis]
    exact mem_rs _ _ _ s (fun σ' v _ => by rw [bind_ret_l]; exact write_ret _ id v _)
  · exact .inr ⟨_, raiseUB_stuck _, .of_eq (VRun_EOU_ub (VRunner (mcfg_ctx F) Unit) _ _ s)⟩

/-- **A `store` whose atoms evaluate returns or is stuck.** -/
theorem store_rs (F : FTab) (n : int_ast) (t : dtyp) (v p : exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) (w a : dvalue)
    (hv : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some t) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (DTYPE_Base DTYPE_Pointer)) p = some a) :
    RetOrStuck F ((IVoid n, INSTR_Store (t, v) (DTYPE_Base DTYPE_Pointer, p) anns), md) va s := by
  unfold RetOrStuck
  rw [Equiv.Sim.InstrF3.denote_instr_store n t v p anns md va]
  refine rs_trans (Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner (mcfg_ctx F) Unit) _ v _ s w hv) ?_
  refine rs_trans (Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner (mcfg_ctx F) Unit) _ p _ s a ha) ?_
  simp only [VRunner]
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.storeAlignMsg md) with hal | hal <;>
    rw [hal]
  · simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
    by_cases hnp : a = DVALUE_Base DVALUE_Poison
    · subst hnp
      simp only [Equiv.Sim.InstrF3.storeV]
      rw [show ITree.bind (raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) : CFGtop Unit) (fun _ => Ret ()) =
        raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) from bind_void _ _, VRun_raiseUB]
      exact .inr ⟨_, raiseUB_stuck _, .refl _⟩
    rw [Equiv.Sim.InstrF3.storeV_ne md t a w hnp, Equiv.Sim.InstrF3.store_eq, bind_vis]
    exact mem_rs _ _ _ s (fun σ' u _ => ⟨(σ', s.2), by simp only [bind_ret_l, VRun_ret]; exact .refl _⟩)
  · exact .inr ⟨_, raiseUB_stuck _, .of_eq (VRun_EOU_ub (VRunner (mcfg_ctx F) Unit) _ _ s)⟩

/-! ## `alloca` -/

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
theorem nk_dvd {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) (al : N) (hal : 0 < al.toNat) :
    (al.toNat : Int) ∣ (next_key_with_alignment mem al).toInt := by
  have key : ∀ x : N, (al.toNat : Int) ∣ (Z.of_N (Vellvm.Semantics.Handlers.Memory.pad_to al x)).toInt := by
    intro x
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    have : (Vellvm.Semantics.Handlers.Memory.pad_to al x).toNat = LLVM2Lean.IR.alignTo x.toNat al.toNat :=
      Equiv.Ops.pad_to_toNat _ _
    rw [this]
    exact Int.natCast_dvd_natCast.2 (LLVM2Lean.IR.alignTo_dvd _ _ hal)
  unfold next_key_with_alignment
  split <;> exact key _

/-- **A `VStep4` at `%id = alloca t, align al`** binds `%id` to a fresh pointer at an aligned
address above the old keys, takes the next provenance, and adds `t`'s store size of bytes. -/
theorem alloca_step {q : mcfg dtyp} {F : FTab} {fr : VFrm} {id : raw_id} {t : dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp} {cs : List VCaller}
    {s : FusedS} {log : N → Option LogE} {y : VPos} {B : Nat} {al : N}
    (hc : fr.code = ((IId id, INSTR_Alloca t anns), md) :: c)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false)
    (hal : Vellvm.Semantics.Attributes.explicit_alignment anns = some al) (hal0 : 0 < al.toNat)
    (hB : 1 ≤ B) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s.1) B)
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ addr : Z,
      Maps.lookup id (locals y.st) = some (DVALUE_Base (DVALUE_Pointer
        (addr, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance]))) ∧
      (∀ x, x ≠ id → Maps.lookup x (locals y.st) = Maps.lookup x (locals s)) ∧
      y.st.1.state_provenance = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance ∧
      0 < addr.toInt ∧ addr.toInt ≤ B + al.toNat ∧ (al.toNat : Int) ∣ addr.toInt ∧
      Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV y.st.1)
        (B + al.toNat + (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat) := by
  have hA := Equiv.Ops.AllocaAux.alloca_run t 1 (Vellvm.Semantics.Attributes.explicit_alignment anns) s.1 hv
  rw [hal] at hA
  simp only at hA
  have hrs : RetOrStuck F ((IId id, INSTR_Alloca t anns), md) fr.va s := by
    left
    have := Equiv.Sim.InstrF3.VRun_alloca1 (VRunner (mcfg_ctx F) Unit) id t anns md fr.va Ret s _ _ hne
      (by rw [hal]; exact hA)
    exact ⟨_, by simpa only [bind_ret_r, VRunner, VRun_ret] using this⟩
  obtain ⟨s', log', rfl, hr, -⟩ := vstep4_inv_rs hc rfl hrs h
  obtain ⟨σ', v, hR, rfl⟩ := Equiv.Whole.RelF4.alloca_run_inv F id t anns md fr.va s s' hne hv hr
  rw [hal, hA] at hR
  injection hR with hR; injection hR with hσ hvv
  subst hσ hvv
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK al
  have hlen := Equiv.Ops.MainEntryF4.alloc_bytes_len t
  refine ⟨_, ?_, fun x hx => ?_, rfl, hn.1, hn.2, nk_dvd _ al hal0, ?_⟩
  · simp only [locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · simp only [locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hx)
  · intro z b hz
    simp only [withLocals] at hz
    rw [Equiv.Ops.MainEntryF4.read_alloc] at hz
    split at hz
    · rename_i hh
      have h2 := hh.2; rw [hlen] at h2
      have := hn.1; have := hn.2; have := hh.1
      simp only [Equiv.Ops.memV] at *
      omega
    · have := hK z b hz; omega

/-! ## `store` keeps the provenance counter -/

section Prov
open Equiv.Ops Equiv.Bridge
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (memM memS_bind)
open Vellvm.Semantics.MemoryBytes (memory_byte)

/-- A memory computation that, when it returns, keeps the provenance counter. -/
def KeepsProv {X : Type} (c : memM X) : Prop :=
  ∀ s s' x, runMemE c s = .raise_ret (s', x) → s'.state_provenance = s.state_provenance

theorem KeepsProv.pure {X : Type} (x : X) : KeepsProv (Pure.pure x : memM X) := by
  intro s s' y h; cases h; rfl

theorem KeepsProv.bind {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsProv c) (hk : ∀ x, KeepsProv (k x)) :
    KeepsProv (c >>= k) := by
  intro s s' y h
  rw [show (c >>= k) = memS_bind c k from rfl, runMemE_bind] at h
  revert h
  cases e : runMemE c s with
  | raise_ret p =>
    intro h
    exact (hk p.2 p.1 s' y h).trans (hc s p.1 p.2 e)
  | _ => intro h; cases h

theorem KeepsProv.lift {X : Type} (c : Vellvm.Semantics.EOU.EOU X) :
    KeepsProv (Vellvm.Semantics.Interfaces.Memory.lift c : memM X) := by
  intro s s' y h
  rw [runMemE_lift] at h
  revert h; cases c <;> intro h <;> cases h; rfl

theorem KeepsProv.loop {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsProv (f a)) :
    ∀ l : List A, KeepsProv (Vellvm.Utils.ListUtil.loop_monad f l)
  | [] => KeepsProv.pure ()
  | a :: l => KeepsProv.bind (hf a) fun _ => KeepsProv.loop hf l

theorem keepsProv_write_byte (p : VPtr) (b : memory_byte) : KeepsProv (Write_byte p b) := by
  intro s s' x h
  simp only [Write_byte, read_byte_raw, set_byte_raw, get_mem, upd_mem, app_mem,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq] at h
  simp only [runMemE, Vellvm.Semantics.Interfaces.Memory.memS_bind, Vellvm.Semantics.Interfaces.Memory.state_get_memory] at h
  revert h
  cases hb : read_byte_raw_mem (memV s) (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int p) with
  | none => intro h; cases h
  | some y =>
    obtain ⟨mb, al⟩ := y
    intro h
    simp only [memS_bind] at h
    split at h
    · simp only [runMemE] at h
      cases h; rfl
    · cases h

theorem keepsProv_write_bytes (p : VPtr) (bs : List memory_byte) : KeepsProv (write_bytes p bs) :=
  KeepsProv.bind (KeepsProv.lift _) fun _ =>
    KeepsProv.loop (fun x => by obtain ⟨q, b⟩ := x; exact keepsProv_write_byte q b) _

/-- **A returning `store` through `(a, [aid])` keeps the provenance counter.** -/
theorem store_prov (s : VState) (dt) (a : Z) (aid : N) (v) {s' : VState} {u : Unit}
    (h : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt (vptr (a, some [aid])) v)) s = .raise_ret (s', u)) :
    s'.state_provenance = s.state_provenance := by
  obtain ⟨bs, hb⟩ := runMemE_store_write s dt a aid v h
  exact keepsProv_write_bytes _ bs s s' u hb

end Prov

/-! ## `load` and `store` steps -/

/-- **A `VStep4` at `%id = load t, ptr p`** whose address evaluates keeps the memory and only
binds `%id`. -/
theorem load_step {q : mcfg dtyp} {F : FTab} {fr : VFrm} {id : raw_id} {t : dtyp} {p : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp} {cs : List VCaller}
    {s : FusedS} {log : N → Option LogE} {y : VPos} {a : dvalue}
    (hc : fr.code = ((IId id, INSTR_Load t (DTYPE_Base DTYPE_Pointer, p) anns), md) :: c)
    (hmd : Equiv.Corr.loadMdNone md = true)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (DTYPE_Base DTYPE_Pointer)) p = some a)
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ v, y.st = withLocals s (Maps.add id v (locals s)) := by
  obtain ⟨s', log', rfl, hr, -⟩ := vstep4_inv_rs hc rfl (load_rs F id t p anns md fr.va s a hmd ha) h
  obtain ⟨σ', v, hR, rfl⟩ := Equiv.Whole.RelF4.load_run_inv F id t _ p anns md fr.va s s' a hmd ha hr
  obtain ⟨rfl, -⟩ := Equiv.Whole.RelF4.load_keeps t a s.1 σ' v hR
  exact ⟨v, rfl⟩

/-- **A `VStep4` at `store t v, ptr p`** to a pointer `(a, [aid])` keeps the locals, the
provenance counter, and which addresses hold a byte. -/
theorem store_step {q : mcfg dtyp} {F : FTab} {fr : VFrm} {n : int_ast} {t : dtyp} {v p : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp} {cs : List VCaller}
    {s : FusedS} {log : N → Option LogE} {y : VPos} {w : dvalue} {a : Z} {aid : N}
    (hc : fr.code = ((IVoid n, INSTR_Store (t, v) (DTYPE_Base DTYPE_Pointer, p) anns), md) :: c)
    (hv : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some t) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (DTYPE_Base DTYPE_Pointer)) p =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    locals y.st = locals s ∧ y.st.1.state_provenance = s.1.state_provenance ∧
      (∀ z, (read_byte_raw_mem (Equiv.Ops.memV y.st.1) z).isSome = (read_byte_raw_mem (Equiv.Ops.memV s.1) z).isSome) := by
  obtain ⟨s', log', rfl, hr, -⟩ := vstep4_inv_rs hc rfl (store_rs F n t v p anns md fr.va s w _ hv ha) h
  obtain ⟨σ', hR, rfl⟩ := Equiv.Whole.RelF4.store_run_inv F n t _ v p anns md fr.va s s' w _ rfl hv ha hr
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store t (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) w)) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk s.1 σ' () hR).2
  refine ⟨rfl, store_prov s.1 t a aid w hR, fun z => ?_⟩
  have e := hown z
  cases h1 : read_byte_raw_mem (Equiv.Ops.memV σ') z <;> cases h2 : read_byte_raw_mem (Equiv.Ops.memV s.1) z <;>
    simp_all

end Equiv.Whole.FnF4AggI64RunHypPtr0
