import Equiv.Ops.MemRead
import Equiv.Sim.MemIntrSite

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.EOU (EOU)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Sim.MemTransferKept

theorem read_byte_src (s : VState) (a : Z) (pr : Option (List N)) {s' : VState} {mb : memory_byte}
    (h : runMemE (Read_byte (a, pr)) s = .raise_ret (s', mb)) :
    s' = s ∧ ∃ o, read_byte_raw_mem (memV s) a = some (mb, o) ∧
      Vellvm.Semantics.Interfaces.Provenance.access_allowed pr o = true := by
  cases hr : read_byte_raw_mem (memV s) a with
  | none =>
    simp only [read_byte_raw_mem] at hr
    simp [Read_byte, read_byte_raw, read_byte_raw_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
  | some q =>
    obtain ⟨mb0, o⟩ := q
    simp only [read_byte_raw_mem] at hr
    simp [Read_byte, read_byte_raw, read_byte_raw_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
    split at h
    · simp only [runMemE] at h
      cases h
      exact ⟨rfl, o, by simp [memV] at hr ⊢, by assumption⟩
    · simp [Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h


open Vellvm.Utils.ListUtil in
theorem loop_read_src (pr : Option (List N))
    (f : VPtr → Vellvm.Semantics.Interfaces.Memory.memM memory_byte)
    (hf : ∀ x, f x = Read_byte x) :
    ∀ (l : List VPtr) (s : VState) (acc : List memory_byte) {s' : VState} {bs : List memory_byte},
    (∀ p ∈ l, p.2 = pr) →
    runMemE (map_monad_acc.loop f acc l) s = .raise_ret (s', bs) →
    s' = s ∧ ∀ mb ∈ bs, mb ∈ acc ∨ ∃ z o, read_byte_raw_mem (memV s) z = some (mb, o) ∧
      Vellvm.Semantics.Interfaces.Provenance.access_allowed pr o = true
  | [], s, acc, s', bs, _, h => by
    simp [map_monad_acc.loop, runMemE] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun mb hm => .inl ?_⟩
    simpa [List.reverseAux_eq] using hm
  | y :: l, s, acc, s', bs, hp, h => by
    change runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f y) _) s = _ at h
    rw [runMemE_bind, hf] at h
    cases hw : runMemE (Read_byte y) s with
    | raise_ret q =>
      rw [hw] at h
      obtain ⟨s1, mb1⟩ := q
      obtain ⟨a, pr'⟩ := y
      have hpr : pr' = pr := hp _ (List.mem_cons_self ..)
      subst hpr
      obtain ⟨rfl, o, ho, hacc⟩ := read_byte_src s a pr' hw
      obtain ⟨rfl, hb⟩ := loop_read_src pr' f hf l s1 (mb1 :: acc)
        (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) h
      refine ⟨rfl, fun mb hm => ?_⟩
      rcases hb mb hm with h1 | h1
      · rcases List.mem_cons.1 h1 with rfl | h2
        · exact .inr ⟨a, o, ho, hacc⟩
        · exact .inl h2
      · exact .inr h1
    | _ => rw [hw] at h; cases h

open Vellvm.Utils.ListUtil in
/-- A returning `read_bytes` keeps the state, and every byte it returns is an old byte whose owner
the pointer's provenance may access. -/
theorem read_bytes_src (s : VState) (a : Z) (pr : Option (List N)) (n : N)
    {s' : VState} {bs : List memory_byte}
    (h : runMemE (read_bytes (a, pr) n) s = .raise_ret (s', bs)) :
    s' = s ∧ ∀ mb ∈ bs, ∃ z o, read_byte_raw_mem (memV s) z = some (mb, o) ∧
      Vellvm.Semantics.Interfaces.Provenance.access_allowed pr o = true := by
  simp only [read_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq] at h
  change runMemE (map_monad_acc.loop _ [] _) s = _ at h
  obtain ⟨h1, h2⟩ := loop_read_src pr Read_byte (fun _ => rfl) _ s [] (by simp) h
  exact ⟨h1, fun mb hm => (h2 mb hm).resolve_left (by simp)⟩

theorem write_byte_kept_t (s : Equiv.Bridge.VState) (p : VPtr) (b : memory_byte) {s' : Equiv.Bridge.VState} {u : Unit}
    (h : runMemE (Write_byte p b) s = .raise_ret (s', u)) :
    ∀ z x, read_byte_raw_mem (memV s') z = some x → read_byte_raw_mem (memV s) z = some x ∨ x.1 = b := by
  obtain ⟨a, pr⟩ := p
  cases hr : read_byte_raw_mem (memV s) a with
  | none =>
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
  | some q =>
    obtain ⟨mb, aid⟩ := q
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, set_byte_raw, read_byte_raw_mem, get_mem, upd_mem, app_mem, runMemE, hr,
          Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, Bind.bind, pure,
          Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
          Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
    split at h
    · simp only [runMemE] at h
      cases h
      intro z x hx
      simp only [memV, read_byte_raw_mem, set_byte_raw_mem, IM_find_add'] at hx ⊢
      split at hx
      · cases hx; exact .inr rfl
      · exact .inl hx
    · simp [Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h

theorem loop_write_kept_t (f : VPtr × memory_byte → Vellvm.Semantics.Interfaces.Memory.memM Unit)
    (hf : ∀ x, f x = Write_byte x.1 x.2) :
    ∀ (l : List (VPtr × memory_byte)) (s : Equiv.Bridge.VState) {s' : Equiv.Bridge.VState} {u : Unit},
    runMemE (Vellvm.Utils.ListUtil.loop_monad f l) s = .raise_ret (s', u) →
    ∀ z x, read_byte_raw_mem (memV s') z = some x →
      read_byte_raw_mem (memV s) z = some x ∨ x.1 ∈ l.map Prod.snd
  | [], s, s', u, h => by
    simp [Vellvm.Utils.ListUtil.loop_monad, runMemE] at h
    cases h; intro z x hx; exact .inl hx
  | y :: l, s, s', u, h => by
    simp only [Vellvm.Utils.ListUtil.loop_monad] at h
    change runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f y) _) s = _ at h
    rw [runMemE_bind, hf] at h
    cases hw : runMemE (Write_byte y.1 y.2) s with
    | raise_ret p =>
      rw [hw] at h
      obtain ⟨s1, u1⟩ := p
      intro z x hx
      rcases loop_write_kept_t f hf l s1 h z x hx with h1 | h1
      · rcases write_byte_kept_t s y.1 y.2 hw z x h1 with h2 | h2
        · exact .inl h2
        · exact .inr (by simp [h2])
      · exact .inr (by simp at h1 ⊢; obtain ⟨a, b, hb⟩ := h1; exact .inr ⟨a, b, hb⟩)
    | _ => rw [hw] at h; cases h

theorem write_bytes_kept_t (s : Equiv.Bridge.VState) (p : VPtr) (bs : List memory_byte) {s' : Equiv.Bridge.VState} {u : Unit}
    (h : runMemE (write_bytes p bs) s = .raise_ret (s', u)) :
    ∀ z x, read_byte_raw_mem (memV s') z = some x →
      read_byte_raw_mem (memV s) z = some x ∨ x.1 ∈ bs := by
  obtain ⟨a, pr⟩ := p
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq] at h
  change runMemE _ s = _ at h
  rw [Equiv.Ops.zip_acc_eq] at h
  intro z x hx
  rcases loop_write_kept_t _ (fun x => by cases x; rfl) _ s h z x hx with h1 | h1
  · exact .inl h1
  · right
    simp only [List.mem_map] at h1
    obtain ⟨⟨q, b⟩, hq, rfl⟩ := h1
    exact (List.of_mem_zip hq).2


/-- `read_bytes` then `write_bytes`: each byte after it is an old byte, or a copy of an old byte that
the source provenance may access. -/
theorem copy_kept (s : VState) (sp dp : VPtr) (n : N) {s' : VState} {u : Unit}
    (h : runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (read_bytes sp n) (write_bytes dp)) s =
      .raise_ret (s', u)) :
    ∀ z x, read_byte_raw_mem (memV s') z = some x → read_byte_raw_mem (memV s) z = some x ∨
      ∃ z' o, read_byte_raw_mem (memV s) z' = some (x.1, o) ∧
        Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true := by
  rw [runMemE_bind] at h
  cases hr : runMemE (read_bytes sp n) s with
  | raise_ret q =>
    rw [hr] at h
    obtain ⟨s1, bs⟩ := q
    obtain ⟨a, pr⟩ := sp
    obtain ⟨rfl, hb⟩ := read_bytes_src s a pr n hr
    intro z x hx
    rcases write_bytes_kept_t s1 dp bs h z x hx with h1 | h1
    · exact .inl h1
    · exact .inr (hb _ h1)
  | _ => rw [hr] at h; cases h

/-- **A returning `memcpy`/`memmove`** (`memHandler` at those families): each byte after it is an old
byte, or a copy of an old byte that the source pointer argument's provenance may access. -/
theorem memTransfer_kept (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hfam : fam = .Intr_memcpy ∨ fam = .Intr_memmove) (bs : List Vellvm.Semantics.DynamicValues.dvalue_base)
    (s : VState) {s' : VState} {u : Unit}
    (h : runMemE (Equiv.Sim.MemIntrSite.memHandler fam bs) s = .raise_ret (s', u)) :
    ∀ z x, read_byte_raw_mem (memV s') z = some x → read_byte_raw_mem (memV s) z = some x ∨
      ∃ sp, bs[1]? = some (.DVALUE_Pointer sp) ∧ ∃ z' o, read_byte_raw_mem (memV s) z' = some (x.1, o) ∧
        Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true := by
  intro z x hx
  have hcopy : ∀ (dp sp : VPtr) (n : N),
      runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (read_bytes sp n) (write_bytes dp)) s =
        .raise_ret (s', u) → bs[1]? = some (.DVALUE_Pointer sp) →
      read_byte_raw_mem (memV s) z = some x ∨
      ∃ sp, bs[1]? = some (.DVALUE_Pointer sp) ∧ ∃ z' o, read_byte_raw_mem (memV s) z' = some (x.1, o) ∧
        Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true := fun dp sp n hc hb =>
    (copy_kept s sp dp n hc z x hx).imp_right fun h => ⟨sp, hb, h⟩
  have hsame : s' = s → read_byte_raw_mem (memV s) z = some x := fun e => e ▸ hx
  have hmerr : ∀ {X} (e) (k : X → _), runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
      (Vellvm.Semantics.Interfaces.Memory.merr e) k) s ≠ .raise_ret (s', u) := by
    intro X e k h; simp [Vellvm.Semantics.Interfaces.Memory.merr, runMemE] at h
  rcases hfam with rfl | rfl <;>
  · obtain _ | ⟨dst, _ | ⟨src, _ | ⟨len, _ | ⟨vol, _ | ⟨_, _⟩⟩⟩⟩⟩ := bs
    all_goals try (simp [Equiv.Sim.MemIntrSite.memHandler, handle_memcpy, handle_memmove, handle_memtransfer, Vellvm.Semantics.Interfaces.Memory.merr, runMemE] at h; done)
    cases vol <;> try (simp [Equiv.Sim.MemIntrSite.memHandler, handle_memcpy, handle_memmove, handle_memtransfer, Vellvm.Semantics.Interfaces.Memory.merr, runMemE] at h; done)
    all_goals (cases len <;> try (simp [Equiv.Sim.MemIntrSite.memHandler, handle_memcpy, handle_memmove, handle_memtransfer, Vellvm.Semantics.Interfaces.Memory.merr, Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h; done))
    all_goals (cases dst <;> cases src <;> try (simp [Equiv.Sim.MemIntrSite.memHandler, handle_memcpy, handle_memmove, handle_memtransfer, Vellvm.Semantics.Interfaces.Memory.merr, Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h; done))
    all_goals (
      simp only [Equiv.Sim.MemIntrSite.memHandler, handle_memcpy, handle_memmove, handle_memtransfer,
        memcpy, memmove, Bool.false_eq_true, ite_false, ite_true, Equiv.Sim.memS_bind_eq] at h
      rw [runMemE_bind] at h
      change runMemE _ _ = _ at h
      try split at h
      all_goals first
        | exact hcopy _ _ _ h rfl
        | (simp [Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h; done)
        | (simp [runMemE] at h; exact .inl (hsame h.symm)))

theorem map_monad_base_inv : ∀ (L : List Vellvm.Semantics.DynamicValues.dvalue)
    (bs : List Vellvm.Semantics.DynamicValues.dvalue_base),
    Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base L = .raise_ret bs →
    L = bs.map .DVALUE_Base
  | [], bs, h => by cases h; rfl
  | v :: L, bs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad] at h
    cases v with
    | DVALUE_Base b =>
      cases hm : Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base L with
      | raise_ret bs' =>
        rw [hm] at h; cases h
        rw [map_monad_base_inv L bs' hm]; rfl
      | _ => rw [hm] at h; cases h
    | _ => cases h

/-- **A returning `llvm.memcpy`/`llvm.memmove` intrinsic event** (`handle_intrinsicM`): every byte after
it is an old byte, or a copy of an old byte that the provenance of the second argument (the source
pointer) may access. -/
theorem intrTransfer_kept (t : Vellvm.Syntax.DynamicTypes.dtyp) (n : string)
    (targs : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue)) (va)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove)
    (s : VState) {s' : VState} {r}
    (h : runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.Intrinsic t n targs va)) s =
      .raise_ret (s', r)) :
    ∀ z x, read_byte_raw_mem (memV s') z = some x → read_byte_raw_mem (memV s) z = some x ∨
      ∃ sp, (targs.map Prod.snd)[1]? = some (.DVALUE_Base (.DVALUE_Pointer sp)) ∧
        ∃ z' o, read_byte_raw_mem (memV s) z' = some (x.1, o) ∧
        Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true := by
  simp only [handle_intrinsicM] at h
  rw [Equiv.Ops.AllocaAux.runMemE_bind', Equiv.Ops.runMemE_lift] at h
  cases hm : Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (targs.map Prod.snd) with
  | raise_ret bs =>
    rw [hm] at h
    change runMemE _ s = _ at h
    have hbs : ∀ sp, bs[1]? = some (.DVALUE_Pointer sp) →
        (targs.map Prod.snd)[1]? = some (.DVALUE_Base (.DVALUE_Pointer sp)) := by
      intro sp hsp; rw [map_monad_base_inv _ _ hm, List.getElem?_map, hsp]; rfl
    have hrun : ∀ fam, (fam = .Intr_memcpy ∨ fam = .Intr_memmove) →
        runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (Equiv.Sim.MemIntrSite.memHandler fam bs)
          fun _ => pure (Sum.inr Vellvm.Semantics.Implementations.Memory.NONE : Vellvm.Semantics.LLVMEvents.exc ⊕ Vellvm.Semantics.DynamicValues.dvalue)) s = .raise_ret (s', r) →
    ∀ z x, read_byte_raw_mem (memV s') z = some x → read_byte_raw_mem (memV s) z = some x ∨
      ∃ sp, (targs.map Prod.snd)[1]? = some (.DVALUE_Base (.DVALUE_Pointer sp)) ∧
        ∃ z' o, read_byte_raw_mem (memV s) z' = some (x.1, o) ∧
        Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true :=
      fun fam hfam hr => by
        rw [runMemE_bind] at hr
        cases hh : runMemE (Equiv.Sim.MemIntrSite.memHandler fam bs) s with
        | raise_ret q =>
          rw [hh] at hr; obtain ⟨s1, u1⟩ := q
          simp [runMemE] at hr; obtain ⟨rfl, -⟩ := hr
          intro z x hx
          exact (memTransfer_kept fam hfam bs s hh z x hx).imp_right fun ⟨sp, h1, h2⟩ => ⟨sp, hbs sp h1, h2⟩
        | _ => rw [hh] at hr; cases hr
    rcases hn with hn | hn <;> rw [hn] at h
    · exact hrun _ (.inl rfl) h
    · exact hrun _ (.inr rfl) h
  | _ => rw [hm] at h; cases h

end Equiv.Sim.MemTransferKept
