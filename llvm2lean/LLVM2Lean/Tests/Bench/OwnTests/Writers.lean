import LLVM2Lean.Tests.Bench.B2.AddAll
import LLVM2Lean.Tests.Bench.B2.Copy
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.Writers
import LLVM2Lean.Tests.Bench.OwnTests.FragMem

/-!
# Writers over stored bytes: the contracts apply at concrete states

`IR/Own/Writers.lean` owns a writer's `i32` array by its values: the bytes stored there, whatever
they are, read as the values (`ownReadsG`). Each specification and contract over it is shown here to
apply at a concrete state with a well-formed memory (`Applies`, `concrete_applies`), at **an `i32`
array stored as a pointer** (`fragMem`: two global blocks of eight bytes aligned to 4, the second
holding a pointer to the first, address `0x10`, which loads read as `[0x10, 0]`), whose bytes are
not data bytes:

* the array owned by its values from `IntArrW` (`own_frag`), the store's splice (`ReadsInts.set`),
  the load and the store in the walk's form (`ltripleL_loadInt32R`, `ltripleL_storeInt32R`);
* B2 `add_all`'s native contract (`add_all_local`), its empty-array contract at the null pointer
  (`add_all_local_nil`), and the original `add_all_rel`, re-derived with `Mem.Wf` alone, at the
  pointer's bytes: `add_all(p, 2, 1)` leaves `[0x11, 1]` and writes nothing else;
* the two-array writer (`IR/Own/WriterPair.lean`), with `fragMem`'s first block as a destination
  whose cells hold nothing (`dstPtr`): its slots owned from `IntArrU` (`own_dst`), the store into
  them (`ltripleL_storeInt32S`), the two arrays owned together (`own_sep_blockPt`); B2 `copy`'s
  native contract (`copy_local`, its noted writes, `polPass_noted`), its empty contract
  (`copy_local_nil`), and the original `copy_rel`, re-derived with `Mem.Wf` alone
  (`triple_of_ltripleL_writer2`): `copy(dst, p, 2)` leaves the pointer's bytes' values
  `[0x10, 0]` in `dst` and writes nothing else.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MProp MemModel

namespace BenchProofs.OwnTests.Writers

open BenchProofs.B2 BenchProofs.B2.AddAll BenchProofs.OwnTests.FragMem

export FVM.Memory (Applies)

/-- The state's fact the specifications take: the snapshot's global records. -/
def ΦB (s : St) : Prop := (globOf s.mem).blocks = (globOf fragMem).blocks

instance (s : St) : Decidable (ΦB s) := inferInstanceAs (Decidable (_ = _))

section
variable {w : Who}

/-- **The pointer's bytes, owned by the values they read as**, with the write guards
(`own_ownReadsG_of_intArrW`). -/
theorem own_frag : own (ownReadsG fragMem 32 fragPtr Perm.full .write 4 ys) fragMem :=
  own_ownReadsG_of_intArrW fragMem_intArrW (by decide) (by decide +kernel)

/-- **The splice**: element 1 of the pointer's bytes written with `9` reads `[0x10, 9]`. -/
example : ReadsInts 32 (globOf fragMem) fragPtr
    ((storedBytes fragMem fragPtr 8).take 4 ++ encode (.int 32) (.int 32 (.val 9)) ++
      (storedBytes fragMem fragPtr 8).drop 8) [0x10, 9] :=
  (readsInts32_of_intArr fragMem_intArrW.1 (by decide) (by decide +kernel)).set (by decide) (i := 1) (by decide) 9
    (by decide +kernel)

theorem ΦB_keep (s : St) (m : Mem) (h : ΦB s) (hg : glob m = glob (stL.get s)) :
    ΦB (stL.set m s) :=
  (congrArg Glob.blocks hg).trans h

/-- The pointer's bytes owned by their values, without the guards. -/
theorem own_frag_vals : own (ownReads fragMem 32 fragPtr Perm.full ys) fragMem :=
  own_mono (fun _ h => h.2) own_frag

-- the pointer's bytes owned by their values, with their guards or alone
macro_rules | `(tactic| concrete_leaf) => `(tactic| first | exact own_frag | exact own_frag_vals)

/-- **The load of element 1** (byte offset 4) of the pointer's bytes by their values. -/
theorem loadInt32R_applies :
    Applies (ltripleL_loadInt32R (m₀ := fragMem) (a := fragPtr) (π := Perm.full)
      (acc := .write) ΦB (fun _ h => h) ys 4 MProp.emp (fun _ _ _ _ => False) DivPost.total
      (by decide) (by decide) rfl) stFrag := by
  concrete_applies

/-- **The store of `9` into element 1.** -/
theorem storeInt32R_applies :
    Applies (ltripleL_storeInt32R (m₀ := fragMem) (a := fragPtr) ΦB (fun _ h => h) ΦB_keep ys 4
      (.int 32 (.val 9)) MProp.emp (fun _ _ _ _ => False) DivPost.total (by decide) (by decide)
      rfl rfl) stFrag := by
  concrete_applies

theorem hovY : ∀ x ∈ ys, x.saddOverflow 1#32 = false := by simp [ys, BitVec.saddOverflow]

/-- **`add_all_local` applies at the pointer's bytes**, owned by their values. -/
theorem add_all_local_applies :
    Applies (add_all_local (w := w) addMod 0 addMod.get_f0 fragPtr ys 2#32 1#32 rfl (by decide)
      hovY [] fragMem stFrag) stFrag := by
  concrete_applies

/-- **`add_all_local_nil` applies at the null pointer.** -/
theorem add_all_local_nil_applies :
    Applies (add_all_local_nil (w := w) addMod 0 addMod.get_f0 Ptr.null [] rfl 0#32 1#32 rfl []
      stFrag) stFrag := by
  concrete_applies

/-- **The re-derived `add_all_rel` at the pointer's bytes**: `add_all(p, 2, 1)` writes only the
array, which then holds `[0x11, 1]`. -/
example :
    wp (Module.call {} addMod
        ⟨.fn 0, [.ptr (.val fragPtr), .int 32 (.val 2#32), .int 32 (.val 1#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset fragPtr ys) stFrag s ∧
        IntArrW s.mem 32 4 4 fragPtr (ys.map (· + 1#32))) ET Orc.zero stFrag [] :=
  (add_all_rel addMod 0 addMod.get_f0 fragPtr ys 2#32 1#32 rfl (by decide) hovY [] stFrag).le_wp
    Orc.zero stFrag [] ⟨rfl, List.not_mem_nil,
      ⟨.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
        .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true⟩,
      fragMem_intArrW, fragMem_wf, by decide +kernel⟩


/-! ## Two arrays: `copy` -/

/-- The destination: the first block, eight bytes holding nothing. -/
def dstPtr : Ptr := gptr 0

theorem dst_intArrU : IntArrU fragMem 32 4 4 dstPtr 2 := by
  refine ⟨by decide +kernel, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact ⟨_, rfl⟩
  | 1, _ => exact ⟨_, rfl⟩

/-- **The destination's slots, nothing written, owned** (`own_ownSlotsG_of_intArrU`): its cells
hold nothing. -/
theorem own_dst : own (ownSlotsG fragMem dstPtr 2 []) fragMem :=
  own_ownSlotsG_of_intArrU dst_intArrU (by decide)

theorem own_dst_slots : own (ownSlots dstPtr 2 []) fragMem := own_mono (fun _ h => h.2) own_dst

/-- **The two arrays owned together** (`own_sep_blockPt`). -/
theorem own_copy_pre :
    own (ownSlotsG fragMem dstPtr ys.length [] ∗
      ownStoredG fragMem 32 fragPtr Perm.full .read 4 ys.length fragBytes) fragMem :=
  own_mono (fun _ ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj,
      ⟨IntArrU.intsOK dst_intArrU, _, fun _ h => absurd h (by simp), ha⟩,
      ⟨IntArr.intsOK fragMem_intArr, hb⟩⟩)
    (own_sep_blockPt (by decide) (fun l h1 h2 => absurd (h1.1.symm.trans h2.1) (by decide))
      (own_cells_of_intArrU dst_intArrU (by decide))
      (own_storedInts_of_intArr (wd := 32) (by decide) fragMem_intArr (by decide)
        (by decide +kernel)).1)

-- the destination's slots, the two arrays, the source's reading
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  first | exact own_dst_slots | exact own_copy_pre | exact fragMem_reads)

/-- **The store of `9` into the destination's first slot**, its cells holding nothing. -/
theorem storeInt32S_applies :
    Applies (ltripleL_storeInt32S (m₀ := fragMem) (a := dstPtr) (n := 2) ΦB (fun _ h => .of_blocks h)
      ΦB_keep [] 0 (.int 32 (.val 9)) MProp.emp (fun _ _ _ _ => False) DivPost.total rfl rfl
      (by decide) rfl) stFrag := by
  concrete_applies

/-- **`copy_local` applies**: the destination's cells hold nothing, the source's bytes are a
pointer's fragments. -/
theorem copy_local_applies :
    Applies (Copy.copy_local (w := w) Copy.copyMod 0 Copy.copyMod.get_f0 dstPtr fragPtr ys 2#32 rfl
      (by decide) [] Perm.full fragBytes fragMem stFrag) stFrag := by
  concrete_applies

/-- **`copy_local_nil` applies** at the two blocks. -/
theorem copy_local_nil_applies :
    Applies (Copy.copy_local_nil (w := w) Copy.copyMod 0 Copy.copyMod.get_f0 dstPtr fragPtr [] rfl 0#32
      rfl [] stFrag) stFrag := by
  concrete_applies

/-- **The re-derived `copy_rel`**: `copy(dst, p, 2)` writes only `dst`, which then holds `[0x10, 0]`,
from a destination whose cells hold nothing, at `SemCfg.relaxed` (`Copy.copy_rel`'s). -/
example :
    wp (Module.call SemCfg.relaxed Copy.copyMod
        ⟨.fn 0, [.ptr (.val dstPtr), .ptr (.val fragPtr), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (Copy.wset dstPtr ys) stFrag s ∧
        IntArrW s.mem 32 4 4 dstPtr ys) ET Orc.zero stFrag [] :=
  (Copy.copy_rel Copy.copyMod 0 Copy.copyMod.get_f0 dstPtr fragPtr ys 2#32 rfl (by decide) (by decide)
    [] stFrag).le_wp Orc.zero stFrag [] ⟨rfl, List.not_mem_nil,
      ⟨.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true,
        .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false⟩,
      ⟨fragMem_intArr, dst_intArrU⟩, fragMem_wf, by decide +kernel⟩

end

end BenchProofs.OwnTests.Writers
