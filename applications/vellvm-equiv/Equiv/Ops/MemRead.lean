import Equiv.Ops.MemWrite

/-!
# Vellvm's reads and `memcpy` under `MemRel μ`

`Read_byte`/`read_bytes` through an allocation's pointer (the bytes, or UB at the first byte not
of that allocation), Vellvm's `handle_memcpy` (`Implementations/Memory.lean:293`, `memcpy` `:242-252`: `no_overlap`
on the integer addresses, then `read_bytes`, then `write_bytes`), LLVM2Lean's `Mem.memcpy`
(`Mem.lean:1435`) by cases, and `memcpy_core`, which `memcpy_agree` in `MemHeap.lean` consumes.

The overlap rules correspond (`memcpy_core`'s `key`): in one allocation, Vellvm's
`no_overlap ∨ equal addresses` is LLVM2Lean's "same block, different offsets, overlapping"; across
two allocations both sides find no overlap, Vellvm because the bytes of two allocations are at
different addresses (`MemRel.bytesV`), LLVM2Lean because alive blocks are disjoint (`Mem.Wf`,
`Placed.disjoint`).
-/

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.EOU (EOU)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Ops

theorem read_byte_owned (s : VState) (a : Z) (aid : N) (mb : memory_byte)
    (h : read_byte_raw_mem (memV s) a = some (mb, some aid)) :
    runMemE (Read_byte (a, some [aid])) s = .raise_ret (s, mb) := by
  simp only [read_byte_raw_mem] at h
  simp [Read_byte, read_byte_raw, read_byte_raw_mem, runMemE, h,
    Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
    Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
    Vellvm.Semantics.Interfaces.Provenance.access_allowed,
    Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
  have hr : aid.eqb aid = true := by rw [Equiv.Bridge.Num.N_eqb_toNat]; simp
  rw [if_pos hr]; rfl

theorem read_byte_notOwned (s : VState) (a : Z) (aid : N)
    (h : NotOwned (memV s) aid a) : ∃ e, runMemE (Read_byte (a, some [aid])) s = .raise_ub e := by
  rcases h with h | ⟨mb, aid', h, hne⟩
  · simp only [read_byte_raw_mem] at h
    simp [Read_byte, read_byte_raw, read_byte_raw_mem, runMemE, h,
      Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
  · simp only [read_byte_raw_mem] at h
    have hr : aid'.eqb aid = false := by rw [Equiv.Bridge.Num.N_eqb_toNat]; simp; intro e; exact hne (Equiv.Bridge.Num.N_toNat_inj e)
    simp [Read_byte, read_byte_raw, read_byte_raw_mem, runMemE, h,
      Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
      Vellvm.Semantics.Interfaces.Provenance.access_allowed,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
    rw [hr]; exact ⟨_, rfl⟩


open Vellvm.Utils.ListUtil in
/-- **Vellvm's read loop** over the pointers of `aid` from `a`, every byte owned by `aid`: the bytes,
state unchanged. -/
theorem runMemE_loop_read (aid : N)
    (f : VPtr → Vellvm.Semantics.Interfaces.Memory.memM memory_byte)
    (hf : ∀ x, f x = Read_byte x) :
    ∀ (n : Nat) (a : Z) (s : VState) (acc : List memory_byte),
    (∀ i < n, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) →
    ∃ vbs : List memory_byte, ∃ hl : vbs.length = n,
      (∀ i (h : i < n), read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (vbs[i]'(hl ▸ h), some aid)) ∧
      runMemE (map_monad_acc.loop f acc (allocPtrs aid a n)) s = .raise_ret (s, acc.reverse ++ vbs)
  | 0, a, s, acc, _ => ⟨[], rfl, fun i h => absurd h (Nat.not_lt_zero _), by
      simp [allocPtrs, map_monad_acc.loop, List.reverseAux_eq]; rfl⟩
  | n + 1, a, s, acc, hown => by
    rw [allocPtrs_succ]
    obtain ⟨mb, hmb⟩ := hown 0 (by omega)
    have e0 : Z.ofInt (a.toInt + ((0 : Nat) : Int)) = Z.ofInt a.toInt := by simp
    rw [e0] at hmb
    have hsh : ∀ k : Nat, Z.ofInt ((Z.ofInt (a.toInt + 1)).toInt + (k : Int)) = Z.ofInt (a.toInt + ((k + 1 : Nat) : Int)) := by
      intro k; rw [Z.toInt_ofInt]; congr 1; push_cast; omega
    obtain ⟨vbs, hl, hv, hr⟩ := runMemE_loop_read aid f hf n (Z.ofInt (a.toInt + 1)) s (mb :: acc)
      (fun i hi => by rw [hsh]; exact hown (i + 1) (by omega))
    refine ⟨mb :: vbs, by simp [hl], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa using hmb
      | succ j => have := hv j (by omega); rw [hsh] at this; simpa using this
    · show runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f _) _) s = _
      rw [runMemE_bind, hf, read_byte_owned s _ aid mb hmb]
      show runMemE (map_monad_acc.loop f (mb :: acc) _) s = _
      rw [hr]; simp

open Vellvm.Utils.ListUtil in
/-- **Vellvm's read loop is UB** at the first byte that is not one of `aid`. -/
theorem runMemE_loop_read_ub (aid : N)
    (f : VPtr → Vellvm.Semantics.Interfaces.Memory.memM memory_byte)
    (hf : ∀ x, f x = Read_byte x) :
    ∀ (n : Nat) (a : Z) (s : VState) (acc : List memory_byte) (i : Nat), i < n →
    (∀ j < i, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + j)) = some (mb, some aid)) →
    NotOwned (memV s) aid (Z.ofInt (a.toInt + i)) →
    ∃ e, runMemE (map_monad_acc.loop f acc (allocPtrs aid a n)) s = .raise_ub e
  | 0, _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, a, s, acc, i, hi, hpre, hno => by
    rw [allocPtrs_succ]
    show ∃ e, runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f _) _) s = _
    rw [runMemE_bind, hf]
    have hsh : ∀ k : Nat, Z.ofInt ((Z.ofInt (a.toInt + 1)).toInt + (k : Int)) = Z.ofInt (a.toInt + ((k + 1 : Nat) : Int)) := by
      intro k; rw [Z.toInt_ofInt]; congr 1; push_cast; omega
    cases i with
    | zero =>
      rw [show ((0:Nat):Int) = 0 from rfl, Int.add_zero] at hno
      obtain ⟨e, he⟩ := read_byte_notOwned s _ aid hno
      rw [he]; exact ⟨e, rfl⟩
    | succ j =>
      obtain ⟨mb, hmb⟩ := hpre 0 (Nat.succ_pos _)
      rw [show ((0:Nat):Int) = 0 from rfl, Int.add_zero] at hmb
      rw [read_byte_owned s _ aid mb hmb]
      show ∃ e, runMemE (map_monad_acc.loop f (mb :: acc) _) s = _
      exact runMemE_loop_read_ub aid f hf n _ s _ j (by omega)
        (fun k hk => by rw [hsh]; exact hpre (k + 1) (by omega)) (by rw [hsh]; exact hno)

open Vellvm.Utils.ListUtil in
theorem runMemE_read_bytes (s : VState) (a : Z) (aid : N) (n : N)
    (hown : ∀ i < n.toNat, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    ∃ vbs : List memory_byte, ∃ hl : vbs.length = n.toNat,
      (∀ i (h : i < n.toNat), read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (vbs[i]'(hl ▸ h), some aid)) ∧
      runMemE (read_bytes (a, some [aid]) n) s = .raise_ret (s, vbs) := by
  obtain ⟨vbs, hl, hv, hr⟩ := runMemE_loop_read aid Read_byte (fun _ => rfl) n.toNat a s [] hown
  refine ⟨vbs, hl, hv, ?_⟩
  simp only [read_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift, get_consecutive_ptrs_eq]
  show runMemE (map_monad_acc.loop _ [] _) s = _
  have := hr; simp at this; exact this

open Vellvm.Utils.ListUtil in
theorem runMemE_read_bytes_ub (s : VState) (a : Z) (aid : N) (n : N)
    (hd : ∀ i < n.toNat, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)) ∨
      NotOwned (memV s) aid (Z.ofInt (a.toInt + i)))
    (hex : ∃ i < n.toNat, NotOwned (memV s) aid (Z.ofInt (a.toInt + i))) :
    ∃ e, runMemE (read_bytes (a, some [aid]) n) s = .raise_ub e := by
  obtain ⟨i0, hi0, hq0⟩ := hex
  obtain ⟨i, hi, hq, hp⟩ := first_notOwned
    (fun i => i < n.toNat → OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)))
    (fun i => i < n.toNat ∧ NotOwned (memV s) aid (Z.ofInt (a.toInt + i)))
    (fun i => by
      by_cases h : i < n.toNat
      · rcases hd i h with h' | h'
        · exact .inl fun _ => h'
        · exact .inr ⟨h, h'⟩
      · exact .inl fun h' => absurd h' h) i0 ⟨hi0, hq0⟩
  simp only [read_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift, get_consecutive_ptrs_eq]
  show ∃ e, runMemE (map_monad_acc.loop _ [] _) s = _
  exact runMemE_loop_read_ub aid Read_byte (fun _ => rfl) n.toNat a s [] i hq.1
    (fun j hj => hp j hj (by omega)) hq.2


open LLVM2Lean.IR (Mem) in
/-- **An `AccessOk` access of `n > 0` bytes through an allocation's pointer**: either LLVM2Lean's
check passes on an alive block that holds the range, and every byte of the range is a Vellvm byte
of the allocation; or the check is UB, and a byte of the range is not one of the allocation's. -/
theorem check_cases (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64) (n : Nat) (hn : 0 < n) (acc : LLVM2Lean.IR.Mem.Access)
    (hacc : AccessOk m (blockPtr b addr base) n 1 (μ.size aid) (acc == .write)) :
    (∃ k, m.meta? b = some k ∧ k.live = .alive ∧ m.check (blockPtr b addr base) n 1 acc = .ok k ∧
      (addr.toInt - base.toInt).toNat + n ≤ k.size ∧ (addr.toInt - base.toInt).toNat + n ≤ μ.size aid ∧
      ∀ i < n, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i))) ∨
    ((∃ why, m.check (blockPtr b addr base) n 1 acc = .error (.ub why)) ∧
      ∃ i < n, NotOwned (memV s) aid (Z.ofInt (addr.toInt + i))) := by
  have hb0 : b ≠ 0 := hmem.inj.1 _ _ _ hι
  obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hι
  have hofn := blockPtr_off_toNat b addr base (by omega) hoff
  generalize ho : (addr.toInt - base.toInt).toNat = o at hofn ⊢
  have hown := hmem.owned_or_not aid
  have hoffs : ∀ i : Nat, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) →
      o + i < μ.size aid ∧ k.live ≠ .freed ∧ (k.live = .alive → k.kind ≠ .func → o + i < k.size) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hmem.owned_offset hι hk hi
    rw [Z.toInt_ofInt] at h1 h2 h4
    have e : (addr.toInt + ↑i - base.toInt).toNat = o + i := by omega
    rw [e] at h2 h4
    exact ⟨h2, h3, h4⟩
  unfold LLVM2Lean.IR.Mem.check
  simp only [if_neg hb0, hk]
  rw [if_neg (Nat.pos_iff_ne_zero.mp hn)]
  by_cases hfr : k.live = .freed
  · rw [if_pos hfr]
    refine .inr ⟨⟨_, rfl⟩, 0, hn, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((0 : Nat) : Int))) with h | h
    · exact absurd hfr (hoffs 0 h).2.1
    · exact h
  rw [if_neg hfr]
  have hdead : k.live ≠ .dead := hacc.notDead k hk
  have hal : k.live = .alive := by cases h : k.live <;> simp_all
  have hhid := hacc.notHidden k hk hal
  have hfn := hacc.notFunc k hk
  have hali := hacc.aligned k hk hal
  have hreu : m.reused k = false := LLVM2Lean.IR.Mem.reused_of_live_ne hdead
  have hro : acc = .write → k.readOnly = false := fun h => hacc.writable k hk hal (by simp [h])
  have e1 : ¬ (acc = .write ∧ k.hidden = true) := by simp [hhid]
  have e2 : ¬ (acc = .write ∧ k.live = .dead) := by simp [hal]
  have e3 : ¬ (acc = .write ∧ k.readOnly = true) := by
    rintro ⟨h1, h2⟩; rw [hro h1] at h2; cases h2
  rw [if_neg e1, if_neg e2, if_neg e3]
  by_cases hsz : k.size < (blockPtr b addr base).off.toNat + n
  · rw [if_pos hsz]
    rw [hofn] at hsz
    refine .inr ⟨⟨_, rfl⟩, k.size - o, by omega, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((k.size - o : Nat) : Int))) with h | h
    · have := (hoffs _ h).2.2 hal hfn; omega
    · exact h
  rw [if_neg hsz]
  have hali1 : k.alignsAt (blockPtr b addr base).off 1 := ⟨hali.1, Nat.mod_one _, Nat.mod_one _⟩
  rw [if_neg (fun h => h ⟨hali1.1, .inl hali1.2.1, .inl hali1.2.2⟩)]
  have e4 : ¬ (k.hidden = true ∧ k.noModRef = true) := by simp [hhid]
  have e5 : ¬ (k.hidden = true) := by simp [hhid]
  have e6 : ¬ (acc = .read ∧ m.reused k = true) := by simp [hreu]
  rw [if_neg e4, if_neg e5, if_neg e6]
  rw [hofn] at hsz
  have hle : o + n ≤ μ.size aid := by
    have := hacc.size k hk (by rw [hofn]; omega); rwa [hofn] at this
  refine .inl ⟨k, rfl, hal, rfl, by omega, hle, fun i hi => ?_⟩
  have := hmem.own_range hι hk hal o n hle i hi
  have hao : (Z.ofInt (base.toInt + o)).toInt = addr.toInt := by rw [Z.toInt_ofInt]; omega
  rw [hao] at this; exact this


/-- Vellvm's `handle_memcpy` on two pointers and integer arguments: when the ranges are equal or
disjoint (`no_overlap`, on the integer addresses), `read_bytes` then `write_bytes`; otherwise UB. -/
theorem runMemE_memcpy (s : VState) (da sa : Z) (dpr spr)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (L : Nat)
    (hL : L = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) :
    ((da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + L - 1 ∧ sa.toInt ≤ da.toInt + L - 1)) →
      runMemE (handle_memcpy [.DVALUE_Pointer (da, dpr), .DVALUE_Pointer (sa, spr),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s =
      runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
        (read_bytes (sa, spr) (N.ofNat L)) (write_bytes (da, dpr))) s) ∧
    (¬ (da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + L - 1 ∧ sa.toInt ≤ da.toInt + L - 1)) →
      ∃ e, runMemE (handle_memcpy [.DVALUE_Pointer (da, dpr), .DVALUE_Pointer (sa, spr),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ub e) := by
  have hN : Z.to_N (Vellvm.Numeric.Integers.unsigned lsz len) = N.ofNat L := by
    apply Equiv.Bridge.Num.N_toNat_inj; rw [Equiv.Bridge.Num.Z_to_N_toNat, Equiv.Bridge.Num.N_toNat_ofNat, hL]
  have hZ : (Z.of_N (N.ofNat L)).toInt = L := by
    rw [Equiv.Bridge.Num.Z_of_N_toInt, Equiv.Bridge.Num.N_toNat_ofNat]
  have e : runMemE (handle_memcpy [.DVALUE_Pointer (da, dpr), .DVALUE_Pointer (sa, spr),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s =
      runMemE (memcpy (sa, spr) (da, dpr) (N.ofNat L)
        (Vellvm.Semantics.VellvmIntegers.equ vol Vellvm.Semantics.VellvmIntegers.one)) s := by
    rw [← hN]; rfl
  rw [e]; unfold memcpy
  have hc : (Vellvm.Semantics.Interfaces.Pointer.no_overlap (da, dpr) (N.ofNat L) (sa, spr) (N.ofNat L) ||
      sa.toInt == da.toInt) = true ↔
      (da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + L - 1 ∧ sa.toInt ≤ da.toInt + L - 1)) := by
    simp only [Vellvm.Semantics.Interfaces.Pointer.no_overlap, Vellvm.Semantics.Interfaces.Pointer.overlaps,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z,
      Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_sub_toInt,
      Equiv.Bridge.Num.Z_add_toInt, hZ]
    have h1 : ∀ x : Z, (x + Z.of_N (N.ofNat L) - 1).toInt = x.toInt + L - 1 := by
      intro x
      refine (Equiv.Bridge.Num.Z_sub_toInt _ _).trans ?_
      rw [show (x + Z.of_N (N.ofNat L)).toInt = x.toInt + (Z.of_N (N.ofNat L)).toInt from
        Equiv.Bridge.Num.Z_add_toInt _ _, hZ]; rfl
    rw [h1, h1]
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq]
    constructor
    · rintro (h | h)
      · right; intro ⟨a, b⟩; rcases h with h | h <;> exact h (by assumption)
      · left; exact h.symm
    · rintro (h | h)
      · right; exact h.symm
      · left; by_cases h' : da.toInt ≤ sa.toInt + ↑L - 1
        · right; intro h''; exact h ⟨h', h''⟩
        · left; exact h'
  have hc' : ((Vellvm.Semantics.Interfaces.Pointer.no_overlap (da, dpr) (N.ofNat L) (sa, spr) (N.ofNat L) ||
      (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int (sa, spr)).eqb
        (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int (da, dpr))) = true) ↔
      (da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + L - 1 ∧ sa.toInt ≤ da.toInt + L - 1)) := by
    rw [← hc]
    simp only [Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z,
      Equiv.Bridge.Num.Z_eqb_toInt]
  constructor
  · intro h
    rw [if_pos (hc'.mpr h)]; rfl
  · intro h
    rw [if_neg (fun h' => h (hc'.mp h'))]
    exact ⟨_, rfl⟩

theorem owned_notOwned_false {M : @memory ParamsV} {aid : N} {a : Z}
    (h1 : OwnedAt M aid a) (h2 : NotOwned M aid a) : False := by
  obtain ⟨mb, h⟩ := h1
  rcases h2 with h' | ⟨mb', aid', h', hne⟩
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'; exact hne rfl

/-- **Vellvm's `memcpy` is UB** when a byte of either range is not one of its allocation. -/
theorem runMemE_memcpy_ub {μ : MemMap} {m : LLVM2Lean.IR.Mem} (s : VState) (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (L : Nat)
    (hL : L = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hex : (∃ i < L, NotOwned (memV s) daid (Z.ofInt (da.toInt + i))) ∨
      (∃ i < L, NotOwned (memV s) said (Z.ofInt (sa.toInt + i)))) :
    ∃ e, runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ub e := by
  have hM := runMemE_memcpy s da sa (some [daid]) (some [said]) lsz len vsz vol L hL
  have hNL : (N.ofNat L).toNat = L := Equiv.Bridge.Num.N_toNat_ofNat L
  by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + L - 1 ∧ sa.toInt ≤ da.toInt + L - 1)
  · rw [hM.1 hc, runMemE_bind]
    by_cases hall : ∀ i < L, OwnedAt (memV s) said (Z.ofInt (sa.toInt + i))
    · obtain ⟨vbs, hl, -, hr⟩ := runMemE_read_bytes s sa said (N.ofNat L) (by rw [hNL]; exact hall)
      rw [hr]
      show ∃ e, runMemE (write_bytes (da, some [daid]) vbs) s = _
      rw [hNL] at hl
      refine runMemE_write_bytes_ub s da daid vbs (fun i _ => hmem.owned_or_not daid _) ?_
      rcases hex with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact ⟨i, by omega, h⟩
      · exact absurd (owned_notOwned_false (hall i hi) h) id
    · have : ∃ i < L, NotOwned (memV s) said (Z.ofInt (sa.toInt + i)) := by
        refine Classical.byContradiction fun hn => hall fun i hi => ?_
        rcases hmem.owned_or_not said (Z.ofInt (sa.toInt + i)) with h | h
        · exact h
        · exact absurd ⟨i, hi, h⟩ hn
      obtain ⟨e, he⟩ := runMemE_read_bytes_ub s sa said (N.ofNat L)
        (fun i _ => hmem.owned_or_not said _) (by rw [hNL]; exact this)
      rw [he]; exact ⟨e, rfl⟩
  · exact hM.2 hc

section MemcpyL
open LLVM2Lean.IR (Mem Ptr BlockMeta Outcome)

theorem memcpy_L_dst_ub (m : Mem) (d s : Ptr) (L : Nat) (hL : L ≠ 0) (w : String)
    (h : m.check d L 1 .write = .error (.ub w)) :
    ∃ w', m.memcpy (.val d) (.val s) L = .error (.ub w') := by
  unfold Mem.memcpy; simp only [if_neg hL, Mem.deref, h]; exact ⟨w, rfl⟩

theorem memcpy_L_src_ub (m : Mem) (d s : Ptr) (L : Nat) (hL : L ≠ 0) (kd : BlockMeta) (w : String)
    (hd : m.check d L 1 .write = .ok kd) (h : m.check s L 1 .read = .error (.ub w)) :
    ∃ w', m.memcpy (.val d) (.val s) L = .error (.ub w') := by
  obtain ⟨w', hw⟩ := Mem.copySrc_of_error_ub (kd := kd) (d := d) h
  unfold Mem.memcpy; simp only [if_neg hL, Mem.deref, hd, hw, bind, Except.bind]; exact ⟨w', rfl⟩

theorem memcpy_L_ov (m : Mem) (d s : Ptr) (L : Nat) (hL : L ≠ 0) (kd ks : BlockMeta)
    (hd : m.check d L 1 .write = .ok kd) (hs : m.check s L 1 .read = .ok ks)
    (hov : (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + L ∧ s.off.toNat < d.off.toNat + L) ∨
      Mem.addrOverlap ks kd d s L) :
    ∃ w', m.memcpy (.val d) (.val s) L = .error (.ub w') := by
  have hc := Mem.copySrc_of_ok (kd := kd) (d := d) hs
  unfold Mem.memcpy; simp only [if_neg hL, Mem.deref, hd, hc, bind, Except.bind]
  by_cases h1 : d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + L ∧ s.off.toNat < d.off.toNat + L
  · rw [if_pos h1]; exact ⟨_, rfl⟩
  · rw [if_neg h1]
    have h2 : Mem.addrOverlap ks kd d s L := hov.resolve_left h1
    rw [if_pos h2]; exact ⟨_, rfl⟩

theorem memcpy_L_ok (m : Mem) (d s : Ptr) (L : Nat) (hL : L ≠ 0) (kd ks : BlockMeta)
    (hd : m.check d L 1 .write = .ok kd) (hs : m.check s L 1 .read = .ok ks)
    (hov : ¬ ((d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + L ∧ s.off.toNat < d.off.toNat + L) ∨
      Mem.addrOverlap ks kd d s L)) :
    m.memcpy (.val d) (.val s) L = .ok (m.writeBytes d.blk d.off.toNat (m.bytesOf ks s L)) := by
  have hc := Mem.copySrc_of_ok (kd := kd) (d := d) hs
  unfold Mem.memcpy; simp only [if_neg hL, Mem.deref, hd, hc, bind, Except.bind]
  rw [if_neg (fun h => hov (.inl h)), if_neg (fun h => hov (.inr h))]; rfl

end MemcpyL

open LLVM2Lean.IR (Mem) in
/-- **The core of `memcpy`**: both sides' UB, or a related write of the source's bytes. -/
theorem memcpy_core (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) (hw : m.Wf)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < n → AccessOk m (blockPtr db da dbase) n 1 (μ.size daid) true)
    (hsacc : 0 < n → AccessOk m (blockPtr sb sa sbase) n 1 (μ.size said) false)
    (hnopad : ∀ i < n, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) := by
  have hM := runMemE_memcpy s da sa (some [daid]) (some [said]) lsz len vsz vol n hn
  have hNL : (N.ofNat n).toNat = n := Equiv.Bridge.Num.N_toNat_ofNat n
  by_cases h0 : n = 0
  · have eL : Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m := by
      unfold Mem.memcpy; rw [if_pos h0]
    rw [eL]
    have hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + n - 1 ∧ sa.toInt ≤ da.toInt + n - 1) := by
      right; omega
    rw [hM.1 hc, runMemE_bind]
    obtain ⟨vbs, hl, -, hr⟩ := runMemE_read_bytes s sa said (N.ofNat n) (by intro i hi; omega)
    rw [hr]
    have : vbs = [] := List.eq_nil_of_length_eq_zero (by rw [hl, hNL, h0])
    subst this
    show MemResultRel.Strict _ (runMemE (write_bytes (da, some [daid]) []) s) _
    rw [runMemE_write_bytes s da daid [] (fun i h => absurd h (Nat.not_lt_zero _))]
    simp only [setRange, setMem_memV]
    exact .val _ _ hmem
  have hpos : 0 < n := Nat.pos_of_ne_zero h0
  rcases check_cases μ s m hmem da daid db dbase hdι hdlo hdoff n hpos .write (hdacc hpos) with
    ⟨kd, hkd, hdal, hdc, hdsz, hdμ, hdown⟩ | ⟨⟨w, hdc⟩, hdno⟩
  rotate_left
  · obtain ⟨e, he⟩ := runMemE_memcpy_ub s hmem da sa daid said lsz len vsz vol n hn (.inl hdno)
    obtain ⟨w', hw'⟩ := memcpy_L_dst_ub m _ (blockPtr sb sa sbase) n h0 w hdc
    rw [he, hw']; exact .ub e w'
  rcases check_cases μ s m hmem sa said sb sbase hsι hslo hsoff n hpos .read (hsacc hpos) with
    ⟨ks, hks, hsal, hsc, hssz, hsμ, hsown⟩ | ⟨⟨w, hsc⟩, hsno⟩
  rotate_left
  · obtain ⟨e, he⟩ := runMemE_memcpy_ub s hmem da sa daid said lsz len vsz vol n hn (.inr hsno)
    obtain ⟨w', hw'⟩ := memcpy_L_src_ub m _ _ n h0 kd w hdc hsc
    rw [he, hw']; exact .ub e w'
  have hdo := blockPtr_off_toNat db da dbase (by omega) hdoff
  have hso := blockPtr_off_toNat sb sa sbase (by omega) hsoff
  have hnopad' : ∀ i < n, μ.pad sb ((sa.toInt - sbase.toInt).toNat + i) = false := by
    intro i hi; rw [← hso]; exact hnopad i hi
  generalize hD : blockPtr db da dbase = D at hdc hdo
  generalize hS : blockPtr sb sa sbase = S at hsc hso
  have hDb : D.blk = db := by rw [← hD]
  have hSb : S.blk = sb := by rw [← hS]
  have hoff_iff : D.off = S.off ↔ D.off.toNat = S.off.toNat :=
    ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩
  -- the overlap conditions correspond
  have key : (da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + n - 1 ∧ sa.toInt ≤ da.toInt + n - 1)) ↔
      ¬ ((D.blk = S.blk ∧ D.off ≠ S.off ∧ D.off.toNat < S.off.toNat + n ∧ S.off.toNat < D.off.toNat + n) ∨
        Mem.addrOverlap ks kd D S n) := by
    by_cases ha : daid = said
    · subst ha
      rw [hdι] at hsι; cases hsι
      rw [hkd] at hks; cases hks
      simp only [Mem.addrOverlap, hDb, hSb, ne_eq, hoff_iff, true_and, hdo, hso]
      omega
    · have hb : db ≠ sb := fun h => ha (hmem.inj.2 _ _ _ _ _ hdι (h ▸ hsι))
      have hdis := hw.placed.disjoint db sb kd ks hb hkd hks hdal hsal
      simp only [LLVM2Lean.IR.Layout.Disjoint, LLVM2Lean.IR.BlockMeta.range,
        LLVM2Lean.IR.Layout.Range.stop] at hdis
      have hV : ¬ (da.toInt ≤ sa.toInt + n - 1 ∧ sa.toInt ≤ da.toInt + n - 1) := by
        rintro ⟨h1, h2⟩
        by_cases hle : da.toInt ≤ sa.toInt
        · have := hdown (sa.toInt - da.toInt).toNat (by omega)
          have h' := hsown 0 hpos
          have e : Z.ofInt (da.toInt + ((sa.toInt - da.toInt).toNat : Int)) =
              Z.ofInt (sa.toInt + ((0 : Nat) : Int)) := by congr 1; omega
          rw [e] at this
          obtain ⟨_, h1⟩ := this; obtain ⟨_, h2⟩ := h'
          rw [h1] at h2; cases h2; exact ha rfl
        · have := hsown (da.toInt - sa.toInt).toNat (by omega)
          have h' := hdown 0 hpos
          have e : Z.ofInt (sa.toInt + ((da.toInt - sa.toInt).toNat : Int)) =
              Z.ofInt (da.toInt + ((0 : Nat) : Int)) := by congr 1; omega
          rw [e] at this
          obtain ⟨_, h1⟩ := this; obtain ⟨_, h2⟩ := h'
          rw [h1] at h2; cases h2; exact ha rfl
      refine ⟨fun _ => ?_, fun _ => .inr hV⟩
      rintro (⟨h, -⟩ | h)
      · rw [hDb, hSb] at h; exact hb h
      · simp only [Mem.addrOverlap] at h
        omega
  by_cases hv : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + n - 1 ∧ sa.toInt ≤ da.toInt + n - 1)
  · rw [memcpy_L_ok m D S n h0 kd ks hdc hsc (key.mp hv), hM.1 hv, runMemE_bind]
    obtain ⟨vbs, hl, hv', hr⟩ := runMemE_read_bytes s sa said (N.ofNat n) (by rw [hNL]; exact hsown)
    rw [hNL] at hl
    rw [hr]
    show MemResultRel.Strict _ (runMemE (write_bytes (da, some [daid]) vbs) s) _
    rw [runMemE_write_bytes s da daid vbs (by rw [hl]; exact hdown)]
    have hbo : m.bytesOf ks S n = m.readBytes sb (sa.toInt - sbase.toInt).toNat n := by
      simp only [Mem.bytesOf, hsal, hSb, hso]; rfl
    rw [hbo, hDb, hdo]
    refine .val _ _ ?_
    have hw' := hmem.writeRange hdι hkd hdal (da.toInt - dbase.toInt).toNat vbs
      (m.readBytes sb (sa.toInt - sbase.toInt).toNat n) (by simp [hl])
      (by simp; omega) (by simp; omega) (by
        intro i hi
        simp only [LLVM2Lean.IR.Mem.length_readBytes] at hi
        have hr1 := hv' i (by rw [hNL]; exact hi)
        obtain ⟨aid', b', base', k', e1, e2, e3, e4, e5, e6, -, -⟩ := hmem.bytesV' _ _ _ hr1 (VOnly.not_mapped hsι)
        cases e1; rw [hsι] at e2; cases e2; rw [hks] at e3; cases e3
        have e7 := e6 hsal
        rw [Z.toInt_ofInt] at e7
        have eo : (sa.toInt + (i : Int) - sbase.toInt).toNat = (sa.toInt - sbase.toInt).toNat + i := by omega
        rw [eo, if_pos (by omega)] at e7
        simp only [LLVM2Lean.IR.Mem.readBytes, List.getElem_map, List.getElem_range]
        rcases e7 with h | ⟨hp, -⟩
        · exact .inl h
        · rw [hnopad' i hi] at hp; cases hp)
    have e : dbase.toInt + ((da.toInt - dbase.toInt).toNat : Int) = da.toInt := by omega
    rw [e] at hw'; exact hw'
  · rw [hM.2 hv |>.choose_spec]
    obtain ⟨w', hw'⟩ := memcpy_L_ov m D S n h0 kd ks hdc hsc (Classical.byContradiction fun h => hv (key.mpr h))
    rw [hw']; exact .ub _ w'

end Equiv.Ops
