import LLVM2Lean.Tests.Bench.B2.SumCaller
import LLVM2Lean.Tests.Bench.OwnTests.Concrete
import LLVM2Lean.Tests.Bench.OwnTests.FragMem
import LLVM2Lean.Tests.Bench.OwnTests.StrLenConcrete
import LLVM2Lean.IR.Own.StoredInts

/-!
# Stored bytes read as `i32` values: the contracts apply at concrete states

`IR/Own/StoredInts.lean` owns an `i32` array as the bytes stored there, whatever they are, with a
fact that they read as its values (`ReadsInts`). Each contract and specification over them is shown
here to apply at a concrete state with a well-formed memory (`Applies`, `concrete_applies`):

* **a stored pointer read as two `i32`s** (`fragMem`): two global blocks of eight bytes aligned to
  4, the second holding a pointer to the first (address `0x10`), which loads read as `[0x10, 0]`
  (`fragMem_intArr`). Owned data bytes do not hold of it (`fragMem_not_ownInts`), so
  `sum_call_local` (over `ownInts`) says nothing of it; `sum_call_bytes` and `twice_call_bytes`
  apply, and the whole-state statements `sum_rel` and `twice_rel` give the sum (`0x10`) and its
  double;
* **the empty array at the null pointer** (`Ptr.null`, `IntArrOrNull`'s second case):
  `sum_call_nil` and `twice_call_nil` apply, and `sum_rel` returns `0`;
* **the loads** over the stored bytes: element-wise (`ltripleL_loadInt_ownArr`), with the guards in
  the state (`ltripleL_loadInt32_ownArr`) and off a snapshot (`ltripleL_loadInt32G_ownArr`);
* **the writers' originals** (`LLVM2Lean.Tests.Bench.B2.AddAll`'s `add_all_rel`, `add_all_spec`,
  `add_all_rel_spec`, through `triple_of_writer32R`, and the call-site forms `add_all_rel_call`,
  `add_all_call`) at `Concrete.lean`'s state, the array `[5, 7]`, its `IntArrW` from the owned
  array and its write guards (`intArrW_of_own`); and
  `str_len_spec` at `StrLenConcrete.lean`'s `"a"`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.OwnTests.StoredInts

open BenchProofs.B2 BenchProofs.B2.Sum BenchProofs.B2.SumCaller MProp MemModel

export FVM.Memory (Applies)

open BenchProofs.OwnTests.FragMem

theorem hovY : NoOv ys := by unfold NoOv; decide

theorem hov2Y : (psum ys ys.length).saddOverflow (psum ys ys.length) = false := by decide

section
variable {w : Who}

/-- The stored bytes are the pointer's fragments. -/
theorem fragBytes_eq : fragBytes = Ptr.frags (gptr 0) := by decide +kernel

/-- The stored bytes owned in full (`own_storedInts_of_intArr`, from the array as loads see it). -/
theorem own_frag_bytes : own (ownArr fragPtr Perm.full fragBytes) fragMem :=
  (own_storedInts_of_intArr (wd := 32) (by decide) fragMem_intArr (by decide) (by decide +kernel)).1

-- the stored bytes' reading at `fragMem`, for `concrete_applies`
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact fragMem_reads)

/-- **The pointer's bytes are not owned data bytes**: `sum_call_local` (over `ownInts`) says
nothing of `stFrag`, whose array `IntArr` reads. -/
theorem fragMem_not_ownInts (π : Perm) : ¬ own (ownInts 32 fragPtr π ys) fragMem := by
  rintro ⟨b, c, hj, hb⟩
  have h := Res.cell_of_join (μ := Mem) hj (hb.1 (2, 0) ⟨rfl, Nat.le_refl _, by decide⟩)
  revert h
  decide

/-! ## The contracts over stored bytes -/

/-- **`sum_call_bytes` applies at the stored pointer**: its bytes owned with their read guards off
`fragMem`, read as `[0x10, 0]`. -/
theorem sum_call_bytes_applies :
    Applies (sum_call_bytes (w := w) twiceMod 0 get_sum fragPtr Perm.full fragBytes ys 2#32
      (by decide) (by decide) hovY [] fragMem stFrag) stFrag := by
  concrete_applies

/-- **`twice_call_bytes` applies at the stored pointer.** -/
theorem twice_call_bytes_applies :
    Applies (twice_call_bytes (w := w) fragPtr Perm.full fragBytes ys 2#32 (by decide) (by decide)
      hovY hov2Y [] fragMem stFrag) stFrag := by
  concrete_applies

/-- `sum_rel` at the stored pointer: `sum` returns `0x10`. -/
example :
    wp (Module.call {} twiceMod ⟨.fn 0, [.ptr (.val fragPtr), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (psum ys ys.length))) ∧ St.KeptR stFrag s) ET
      Orc.zero stFrag [] :=
  (sum_rel twiceMod 0 get_sum fragPtr ys 2#32 (by decide) (by decide) hovY []
    stFrag).le_wp Orc.zero stFrag [] ⟨rfl, List.not_mem_nil,
      fun _ => .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
      .inl fragMem_intArr, fragMem_wf, by decide +kernel⟩

/-- `twice_rel` at the stored pointer: `twice` returns `0x20`. -/
example :
    wp (Module.call {} twiceMod ⟨.fn 1, [.ptr (.val fragPtr), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (psum ys ys.length + psum ys ys.length))) ∧
        St.KeptR stFrag s) ET Orc.zero stFrag [] :=
  (twice_rel fragPtr ys 2#32 (by decide) (by decide) hovY hov2Y [] stFrag).le_wp
    Orc.zero stFrag [] ⟨rfl, List.not_mem_nil, List.not_mem_nil,
      fun _ => .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
      .inl fragMem_intArr, fragMem_wf, by decide +kernel⟩

/-! ## The empty array at the null pointer -/

theorem nullBlk : NullBlk fragMem := ⟨_, rfl, rfl, rfl, rfl⟩

/-- **`sum_call_nil` applies at the null pointer.** -/
theorem sum_call_nil_applies :
    Applies (sum_call_nil (w := w) twiceMod 0 get_sum Ptr.null [] rfl 0#32 rfl [] stFrag)
      stFrag := by
  concrete_applies

/-- **`twice_call_nil` applies at the null pointer.** -/
theorem twice_call_nil_applies :
    Applies (twice_call_nil (w := w) Ptr.null [] rfl 0#32 rfl [] stFrag) stFrag := by
  concrete_applies

/-- `sum_rel` at the null pointer: `sum(NULL, 0)` returns `0`. -/
example :
    wp (Module.call {} twiceMod ⟨.fn 0, [.ptr (.val Ptr.null), .int 32 (.val 0#32)], [], {}⟩ :
        M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (psum [] 0))) ∧ St.KeptR stFrag s) ET
      Orc.zero stFrag [] :=
  (sum_rel twiceMod 0 get_sum Ptr.null [] 0#32 rfl (by decide) (by unfold NoOv; decide)
    [] stFrag).le_wp Orc.zero stFrag []
    ⟨rfl, List.not_mem_nil, fun h => absurd h (by decide), .inr ⟨rfl, rfl, nullBlk⟩, fragMem_wf, by decide +kernel⟩

/-! ## The loads -/

/-- What the loads take of the state: the guards of `fragMem`, the bytes read as `ys`. -/
def ΦF (s : St) : Prop :=
  GuardsKept fragMem s.mem ∧ ReadsInts 32 (globOf s.mem) fragPtr fragBytes ys

/-- **The guarded load of element 1 applies at `stFrag`** (`ltripleL_loadInt32G_ownArr`). -/
theorem loadInt32G_ownArr_applies :
    Applies (ltripleL_loadInt32G_ownArr (q := fragPtr) (π := Perm.full) (acc := .read)
      (bs := fragBytes) (xs := ys) ΦF (fun _ h => h.1) (fun _ h => h.2) 1 MProp.emp
      (fun _ _ _ _ => False) DivPost.total (by decide) rfl) stFrag :=
  fun _ _ => ⟨fragMem_wf,
    own_mono (fun _ h => ⟨⟨.refl _, fragMem_reads⟩, by decide +kernel, by rw [sep_emp]; exact h⟩)
      own_frag_bytes⟩

/-- **The load of element 1 with its guards in the state applies at `stFrag`**
(`ltripleL_loadInt32_ownArr`). -/
theorem loadInt32_ownArr_applies :
    Applies (ltripleL_loadInt32_ownArr (q := fragPtr) (π := Perm.full) (bs := fragBytes) (xs := ys)
      (fun s => (RangeOK (globOf s.mem) fragPtr (ys.length * 4) ∧
          AlignOK (globOf s.mem) fragPtr 4) ∧
        ReadsInts 32 (globOf s.mem) fragPtr fragBytes ys) (fun _ h => h) 1 MProp.emp
      (fun _ _ _ _ => False) DivPost.total (by decide)) stFrag :=
  fun _ _ => ⟨fragMem_wf,
    own_mono (fun _ h => ⟨⟨by decide +kernel, fragMem_reads⟩, by rw [sep_emp]; exact h⟩)
      own_frag_bytes⟩

/-- **The element-wise load applies at `stFrag`** (`ltripleL_loadInt_ownArr`, element 0). -/
theorem loadInt_ownArr_applies :
    Applies (ltripleL_loadInt_ownArr (wd := 32) (by decide) (q := fragPtr) (π := Perm.full)
      (bs := fragBytes) (xs := ys) (i := 0) (a := 4) (by decide)
      (fun s => AccessOK (globOf s.mem) (fragPtr.add (0 * (Ty.int 32).storeSize))
          (Ty.int 32).storeSize 4 .read ∧ ReadsInts 32 (globOf s.mem) fragPtr fragBytes ys ∧
        fragPtr.off.toNat + fragBytes.length < 2 ^ 64) (fun _ h => h) MProp.emp
      (fun _ _ _ _ => False) DivPost.total) stFrag :=
  fun _ _ => ⟨fragMem_wf,
    own_mono (fun _ h => ⟨⟨by decide +kernel, fragMem_reads, by decide⟩, by rw [sep_emp]; exact h⟩)
      own_frag_bytes⟩

/-! ## The writers' originals -/

/-- `[5, 7]` at `Concrete.lean`'s state is a writable array as loads see it (`intArrW_of_own`:
the owned data bytes, their write guards). -/
theorem arrMem_intArrW : IntArrW Concrete.arrMem 32 4 4 Concrete.a Concrete.xs :=
  intArrW_of_own (wd := 32) (by decide) Concrete.wf_arrMem Concrete.own_arr
    (intsOK_iff_arrW.2 Concrete.arrW) (readsInts_intBytes (by decide) _ _ _ (by decide))

/-- The re-derived `add_all_rel` at the concrete state: `add_all(a, 2, 1)` writes only the array,
which holds `[6, 8]`. -/
example :
    wp (Module.call {} AddAll.addMod
        ⟨.fn 0, [.ptr (.val Concrete.a), .int 32 (.val 2#32), .int 32 (.val 1#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (AddAll.wset Concrete.a Concrete.xs)
        Concrete.s₁ s ∧ IntArrW s.mem 32 4 4 Concrete.a (Concrete.xs.map (· + 1#32))) ET
      Orc.zero Concrete.s₁ [] :=
  (AddAll.add_all_rel AddAll.addMod 0 AddAll.addMod.get_f0 Concrete.a
    Concrete.xs 2#32 1#32 rfl (by decide) Concrete.hov [] Concrete.s₁).le_wp Orc.zero Concrete.s₁ []
    ⟨rfl, List.not_mem_nil, ⟨.of_untaggedFree rfl Concrete.ids rfl false,
      .of_untaggedFree rfl Concrete.ids rfl true⟩, arrMem_intArrW,
      Concrete.wf_arrMem, by decide +kernel⟩

/-- The re-derived `add_all_spec` at the concrete state. -/
example :
    wp (Module.call {} AddAll.addMod
        ⟨.fn 0, [.ptr (.val Concrete.a), .int 32 (.val 2#32), .int 32 (.val 1#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 Concrete.a (Concrete.xs.map (· + 1#32)))
      ET Orc.zero Concrete.s₁ [] :=
  (AddAll.add_all_spec Concrete.a rfl Concrete.xs 2#32 1#32 rfl
    (by decide) Concrete.hov []).le_wp Orc.zero Concrete.s₁ []
    ⟨List.not_mem_nil, ⟨rfl, Concrete.ids, rfl⟩, arrMem_intArrW,
      Concrete.wf_arrMem, by decide +kernel⟩

/-- The re-derived `add_all_rel_spec` at the concrete state, from its unattributed caller. -/
example :
    wp (Module.call {} AddAll.addMod
        ⟨.fn 0, [.ptr (.val Concrete.a), .int 32 (.val 2#32), .int 32 (.val 1#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (AddAll.wset Concrete.a Concrete.xs)
        Concrete.s₁ s ∧ IntArrW s.mem 32 4 4 Concrete.a (Concrete.xs.map (· + 1#32))) ET
      Orc.zero Concrete.s₁ [] :=
  (AddAll.add_all_rel_spec AddAll.addMod 0 AddAll.addMod.get_f0
    Concrete.a rfl Concrete.xs 2#32 1#32 rfl (by decide) Concrete.hov [] Concrete.s₁).le_wp Orc.zero Concrete.s₁ []
    ⟨rfl, List.not_mem_nil, ⟨rfl, Concrete.ids, rfl⟩, arrMem_intArrW,
      Concrete.wf_arrMem, by decide +kernel⟩

/-- The re-derived call-site forms `add_all_rel_call` and `add_all_call` at the concrete state, for
a caller that continues from any state the call leaves. -/
example :
    wp (Module.call {} AddAll.addMod
        ⟨.fn 0, [.ptr (.val Concrete.a), .int 32 (.val 2#32), .int 32 (.val 1#32)], [], {}⟩ : M Ret)
      (fun _ _ _ _ => True) ET Orc.zero Concrete.s₁ [] :=
  (AddAll.add_all_rel_call AddAll.addMod 0 AddAll.addMod.get_f0 Concrete.a
    Concrete.xs 2#32 1#32 rfl (by decide) Concrete.hov [] (fun _ _ _ _ => True)
    (fun _ _ _ => False)).le_wp Orc.zero Concrete.s₁ [] (by
      rw [meet_apply_3]
      exact ⟨⟨List.not_mem_nil, ⟨.of_untaggedFree rfl Concrete.ids rfl false,
        .of_untaggedFree rfl Concrete.ids rfl true⟩, arrMem_intArrW,
        Concrete.wf_arrMem, by decide +kernel⟩, fun _ _ _ _ => trivial⟩)

example :
    wp (Module.call {} AddAll.addMod
        ⟨.fn 0, [.ptr (.val Concrete.a), .int 32 (.val 2#32), .int 32 (.val 1#32)], [], {}⟩ : M Ret)
      (fun _ _ _ _ => True) ET Orc.zero Concrete.s₁ [] :=
  (AddAll.add_all_call AddAll.addMod 0 AddAll.addMod.get_f0 Concrete.a rfl
    Concrete.xs 2#32 1#32 rfl (by decide) Concrete.hov [] (fun _ _ _ _ => True)
    (fun _ _ _ => False)).le_wp Orc.zero Concrete.s₁ [] (by
      rw [meet_apply_3]
      exact ⟨⟨List.not_mem_nil, ⟨rfl, Concrete.ids, rfl⟩, arrMem_intArrW,
        Concrete.wf_arrMem, by decide +kernel⟩, fun _ _ _ _ => trivial⟩)

/-- `str_len_spec` at `"a"`: `str_len` returns 1. -/
example :
    wp (Module.call {} StrLen.lenMod ⟨.fn 0, [.ptr (.val StrLenConcrete.strPtr)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 64 (.val (BitVec.ofNat 64 [97#8].length))) ∧
        IntArr s.mem 8 1 1 StrLenConcrete.strPtr (StrLen.Str [97#8]) ∧
        St.KeptR StrLenConcrete.stStr s) ET Orc.zero StrLenConcrete.stStr [] :=
  (StrLen.str_len_spec StrLenConcrete.strPtr rfl [97#8] (by decide)
    (by decide) [] StrLenConcrete.stStr).le_wp Orc.zero StrLenConcrete.stStr []
    ⟨rfl, List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩,
      StrLenConcrete.strMem_intArr, StrLenConcrete.strMem_wf, by decide +kernel⟩

end

end BenchProofs.OwnTests.StoredInts
