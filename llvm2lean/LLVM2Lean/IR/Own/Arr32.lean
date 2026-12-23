import LLVM2Lean.IR.Own.Arr
import LLVM2Lean.IR.Own.StoreSteps
import LLVM2Lean.IR.Own.PolicyCall

/-!
# Owned arrays of `i32`: the load and the store the native proofs name

The native proofs of B2's loops over memory (`AddAll`) read and write an array of `i32` owned in
full (`ownInts 32 a Perm.full ys`, `IR/Own/Bytes.lean`). The access guards are a fact on the
state, not owned: room for the array and the write guard of every element (`ArrW`), which reads
the global part's blocks only (`ArrW.of_globBlocks`): an owned store keeps it, and so does a call
that leaves `KeptG` (`keptGStable_arrW`). The specifications are keyed on the byte offset
`j` of a `getelementptr` result, element `j / 4`:

* `ltripleL_loadInt32`: the owned array's load (`ltripleL_loadInt_ownInts`) answers element `j / 4`
  and keeps the state;
* `ltripleL_storeInt32`: the store into the owned array (`ltripleL_storeInt_ownInts`,
  `IR/Own/Store.lean`) of any operand value `v` that is a defined `i32`, a side condition
  stated without an existential, so that the walk meets `add nsw`'s `poisonIf` result as it is and
  leaves no metavariable; the array then holds `ys.set (j / 4) (i32D v)`;
* `WriterInv`: the invariant a writer of such an array, passed as its first argument, keeps inside
  its call (`InCallG`, the activations' verdicts through the rooted argument, `ArrW`), with the
  walk's facts on it (`WriterInv.polR`, `WriterInv.polW`: the checks pass; `WriterInv.keep`: an
  owned store keeps it).

The step a store takes before the write, its effect check, is the policy's
(`ltripleL_checkStore_policed`, `IR/Own/Policy.lean`), the fast path a special case.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR MemInst

/-- An owned resource of LLVM's memory. -/
abbrev LRes := MProp BlockId (BlockId × Nat) (Option Byte) Live

section
variable [Who]

/-- **What an array of `L` `i32`s at `a` needs of the state**: room for it, and the write guard
of every element (a visible, writable block, in bounds, aligned to 4). -/
def ArrW (m : Mem) (a : Ptr) (L : Nat) : Prop :=
  Room m a (L * 4) ∧ ∀ i < L, AccessOK (globOf m) (a.add (i * 4)) 4 4 .write

/-- **A writer's invariant inside its call**: inside the call of `g` from `s₀` with the caller's
blocks kept (`InCallG`), the loads and the stores through `p`, its rooted first argument, passing
the activations (`ArgPassR`), and the guards of the array of `L` `i32`s at `p` (`ArrW`). A
writer's blocks keep it, and an owned store keeps it (`WriterInv.keep`). -/
structure WriterInv (g : FnId) (s₀ : St) (p : Ptr) (L : Nat) (s : St) : Prop where
  inG : InCallG g s₀ s
  passR : ArgPassR 0 false p s
  passW : ArgPassR 0 true p s
  arr : ArrW s.mem p L

/-- The bits of a defined `i32` (`0` for anything else): what an owned array of `i32` holds after
a store of `v`. -/
def i32D : Val → BitVec 32
  | .int _ (.val x) => x.setWidth 32
  | _ => 0

end

section
variable {w : Who}

@[simp] theorem i32D_int (x : BitVec 32) : i32D (.int 32 (.val x)) = x := by
  simp [i32D]

/-- A write guard gives the read guard. -/
theorem AccessOK.read_of_write {g : Glob} {q : Ptr} {n a : Nat} (h : AccessOK g q n a .write) :
    AccessOK g q n a .read :=
  let ⟨h0, k, hk, hh, _, hsz, hal, hoff⟩ := h
  ⟨h0, k, hk, hh, (fun h => nomatch h), hsz, hal, hoff⟩

/-- Room reads the blocks' sizes, which the global part's blocks keep. -/
theorem Room.of_globBlocks {m m' : Mem} {p : Ptr} {d : Nat} (h : Room m p d)
    (hg : (globOf m').blocks = (globOf m).blocks) : Room m' p d := by
  obtain ⟨h0, k, hk, h1, h2⟩ := h
  have hb := congrArg (·[p.blk]?) hg
  simp only [globOf, Array.getElem?_map] at hb
  rw [show m.blocks[p.blk]? = some k from hk] at hb
  obtain ⟨k', hk', hn⟩ := Option.map_eq_some_iff.mp hb
  have hs : (normLive k').size = (normLive k).size := by rw [hn]
  exact ⟨h0, k', hk', (show k'.size = k.size from hs) ▸ h1, h2⟩

/-- `ArrW` reads the global part's blocks: a write that keeps the global part keeps it, and so
does a call that leaves `KeptG`. -/
theorem ArrW.of_globBlocks {m m' : Mem} {a : Ptr} {L : Nat} (h : ArrW m a L)
    (hg : (globOf m').blocks = (globOf m).blocks) : ArrW m' a L :=
  ⟨Room.of_globBlocks h.1 hg, fun i hi => AccessOK.congr (h.2 i hi) hg⟩

/-- A successful write check is the write guard on the global part. -/
theorem AccessOK.of_check {m : Mem} {q : Ptr} {n a : Nat} {k : BlockMeta}
    (h : m.check q n a .write = .ok k) : AccessOK (globOf m) q n a .write := by
  obtain ⟨h0, hk, -, hh, hw, hsz, hal, hoff, -⟩ := Mem.check_eq_ok_iff.mp h
  refine ⟨h0, normLive k, ?_, hh, fun _ => (hw rfl).2, hsz, hal, hoff⟩
  simp only [globOf, Array.getElem?_map]
  rw [show m.blocks[q.blk]? = some k from hk]
  rfl

/-- **The whole-state array's guards give `ArrW`**: a writable `i32` array (`IntArrW`, the
original contracts' precondition) has room and every element's write guard. -/
theorem ArrW.of_intArrW {m : Mem} {a : Ptr} {xs : List (BitVec 32)}
    (h : IntArrW m 32 4 4 a xs) : ArrW m a xs.length :=
  ⟨h.1.1, fun i hi => let ⟨_, hk⟩ := h.2 i hi; AccessOK.of_check hk⟩

theorem keptGStable_arrW (a : Ptr) (L : Nat) : KeptGStable fun s => ArrW s.mem a L :=
  fun _ _ h hk => h.of_globBlocks hk.blocks

theorem WriterInv.top {g : FnId} {s₀ : St} {p : Ptr} {L : Nat} {s : St}
    (h : WriterInv g s₀ p L s) :
    TopFrameEmpty s.mem := h.inG.frame

theorem WriterInv.room {g : FnId} {s₀ : St} {p : Ptr} {L : Nat} {s : St} {i : BitVec 64}
    (h : WriterInv g s₀ p L s) (hi : i.toNat < L) : Room s.mem p (i.toNat * 4) :=
  h.arr.1.mono (by omega)

/-- The loads through the rooted `p` pass the policy with the state unchanged. -/
theorem WriterInv.polR {g : FnId} {s₀ : St} {p : Ptr} {L : Nat} {s : St}
    (h : WriterInv g s₀ p L s) (j n : Nat) : PolPass (WriterInv g s₀ p L) s (p.add j) n false :=
  polPass_of_passesPtr h n (h.passR.passesPtr rfl rfl)

/-- The stores through the rooted `p` pass the policy with the state unchanged. -/
theorem WriterInv.polW {g : FnId} {s₀ : St} {p : Ptr} {L : Nat} {s : St}
    (h : WriterInv g s₀ p L s) (j n : Nat) : PolPass (WriterInv g s₀ p L) s (p.add j) n true :=
  polPass_of_passesPtr h n (h.passW.passesPtr rfl rfl)

/-- An owned store keeps `WriterInv`: it keeps the global part. -/
theorem WriterInv.keep (g : FnId) (s₀ : St) (p : Ptr) (L : Nat) :
    ∀ s m, WriterInv g s₀ p L s → glob m = glob (stL.get s) →
      WriterInv g s₀ p L (stL.set m s) :=
  fun _ _ h hg =>
    have hb := congrArg Glob.blocks hg
    ⟨h.inG.of_glob hg, h.passR.congr rfl (kind_of_globBlocks hb _) rfl,
      h.passW.congr rfl (kind_of_globBlocks hb _) rfl, h.arr.of_globBlocks hb⟩

/-- **The load of the `i32` at byte offset `j` of an owned array** (`llvm_lvcgen`'s form): it
answers element `j / 4`; the array (any permission), the framed `F` and the fact `Φ` on the state,
which gives `ArrW`, are kept; no error. -/
theorem ltripleL_loadInt32 {a : Ptr} {π : Perm} (Φ : St → Prop) (L : Nat)
    (hA : ∀ s, Φ s → ArrW s.mem a L) (ys : List (BitVec 32)) (j : Nat) (F : LRes)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hj : j / 4 < ys.length) (hj4 : j % 4 = 0) (hL : ys.length = L) :
    LTriple stL (loadInt 32 (.val (a.add j)) 4) (fun _ s _ r => Φ s ∧ (ownInts 32 a π ys ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (ys.getD (j / 4) 0)) ∧ Φ s ∧
        (ownInts 32 a π ys ∗ F) r) QE D := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i * 4 := ⟨j / 4, by omega⟩
  have hi4 : i * 4 / 4 = i := by omega
  rw [hi4] at hj ⊢
  by_cases hnw : a.off.toNat + ys.length * (Ty.int 32).storeSize < 2 ^ 64
  · refine (ltripleL_loadInt_ownInts (w := 32) (π := π) (a := 4) (by decide) hj hnw Φ
      (fun s h => AccessOK.read_of_write ((hA s h).2 i (by omega))) F QE D).conseq (fun _ _ _ _ h => h)
      (fun v _ _ _ _ ⟨hv, h⟩ => ⟨?_, h⟩) (fun _ _ _ _ h => h)
    rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  · refine LTriple.of_false fun _ s _ _ h => hnw ?_
    obtain ⟨-, k, -, -, h63⟩ := (hA s h.1).1
    show a.off.toNat + ys.length * 4 < 2 ^ 64
    omega

/-- **The store of an `i32` at byte offset `j` of an owned array** (full permission,
`llvm_lvcgen`'s form): of any operand value `v` that is a defined `i32` (`hv`), the array then
holds `ys.set (j / 4) (i32D v)`; the framed `F` and the fact `Φ` on the state, which gives `ArrW`
and which a write keeping the global part keeps (`hkeep`), are kept; no error. -/
theorem ltripleL_storeInt32 {a : Ptr} (Φ : St → Prop) (L : Nat)
    (hA : ∀ s, Φ s → ArrW s.mem a L)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (ys : List (BitVec 32)) (j : Nat) (v : Val) (F : LRes)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hj : j / 4 < ys.length) (hj4 : j % 4 = 0) (hL : ys.length = L)
    (hv : v = .int 32 (.val (i32D v))) :
    LTriple stL (memWrite (·.store (.int 32) (.val (a.add j)) v 4) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownInts 32 a Perm.full ys ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownInts 32 a Perm.full (ys.set (j / 4) (i32D v)) ∗ F) r) QE D := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i * 4 := ⟨j / 4, by omega⟩
  have hi4 : i * 4 / 4 = i := by omega
  rw [hi4] at hj ⊢
  by_cases hnw : a.off.toNat + ys.length * (Ty.int 32).storeSize < 2 ^ 64
  · exact ltripleL_storeInt_ownInts (w := 32) (a := 4) (by decide) hj hnw hv Φ
      (fun s h => (hA s h).2 i (by omega)) hkeep F QE D
  · refine LTriple.of_false fun _ s _ _ h => hnw ?_
    obtain ⟨-, k, -, -, h63⟩ := (hA s h.1).1
    show a.off.toNat + ys.length * 4 < 2 ^ 64
    omega

end

end LLVM2Lean.IR.Own
