import LLVM2Lean.IR.Spec
import LLVM2Lean.IR.Spec.Modifies
import LLVM2Lean.IR.Spec.Float

/-!
# Array frames at any element width

The state inside a call that reads and writes one array argument, for elements of any width:
`ArrFr wd sz al i g s₀ a n ys s` says that, inside the call of `g` entered from `s₀`, the pointer `a`
(the body's parameter `i`) points to the writable `wd`-bit elements `ys` (one every `sz` bytes,
alignment `al`), that the call has written only the array's `n · sz` bytes (`arrWSet`), and that a
load and a store through `a` pass the effect check (`ArgPassR`). It is the whole-state array frame
for elements of any width, so that an array of `i32`, `i64`, `double` (64-bit elements whose loads
and stores are integer ones, `Mem.load_fp`, `Mem.store_fp`) or `i8` reuses one frame.

What a prover gets:
* `ArrFr.enter`: the frame at the rooted entry (the entered state `EnteredR`, `EnteredR.enter`);
* `ArrFr.load`, `ArrFr.load_eq`, `ArrFr.room`, `ArrFr.store_ok`: what a loop block's VCs ask of
  the array (a load's value, the room of a `getelementptr`, a store that succeeds);
* `ArrFr.storeElem` (and `ArrFr.storeElemFp` for a store of a floating-point format): a store of
  element `j` gives the frame with `ys.set j x`;
* `ArrFr.exit`: the frame pop gives the caller its stack back, its memory changed only in the
  array (`St.WritesOnlyR (arrWSet a n sz)`), and the array.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace LLVMKit.Arrays

section
variable [Who]

/-- **What a call writes in an array argument**: the `n` elements of `sz` bytes from `a`. -/
def arrWSet (a : Ptr) (n sz : Nat) : WSet := [(a.blk, a.off.toNat, n * sz)]

/-- **The state inside a call of `g` from `s₀` that reads and writes the array `a`**, the body's
parameter `i`, of `n` elements of `wd` bits, one every `sz` bytes at alignment `al`, holding `ys`:
the array (`IntArrW`), the frame without `alloca` (`TopFrameEmpty`), the caller's stack below and its
memory changed only in the array (`InCallWR`), and the loads and stores through `a` passing the
effect check (`ArgPassR`). -/
structure ArrFr (wd sz al i : Nat) (g : FnId) (s₀ : St) (a : Ptr) (n : Nat) (ys : List (BitVec wd))
    (s : St) : Prop where
  /-- The array, writable, holding `ys`. -/
  arr : IntArrW s.mem wd sz al a ys
  /-- Its length. -/
  len : ys.length = n
  /-- The innermost frame owns no block. -/
  frame : TopFrameEmpty s.mem
  /-- Inside the call, written only in the array. -/
  inCall : InCallWR g (arrWSet a n sz) s₀ s
  /-- A read through `a` passes the effect check. -/
  passR : ArgPassR i false a s
  /-- A write through `a` passes the effect check. -/
  passW : ArgPassR i true a s

end

section
variable {w : Who}

/-- A store of a floating-point format writes the bytes of the integer store of its width. -/
theorem Mem.store_fp (m : Mem) (f : FTy) (q : PPtr) (v : Val) (a : Nat) :
    m.store (.fp f) q v a = m.store (.int f.width) q v a := by
  have hs : (Ty.fp f).storeSize = (Ty.int f.width).storeSize := by cases f <;> rfl
  have hst : (Ty.fp f).storable = (Ty.int f.width).storable := by cases f <;> rfl
  have ha : (Ty.fp f).admits v = (Ty.int f.width).admits v := by cases v <;> rfl
  have he : encode (.fp f) v = encode (.int f.width) v := by cases v <;> simp [encode]
  simp only [Mem.store, hs, hst, ha, he]

namespace ArrFr

variable {wd sz al i : Nat} {g : FnId} {s₀ s : St} {a : Ptr} {n : Nat} {ys : List (BitVec wd)}

/-- Room for the first `j ≤ n` elements: the `Room` VC of a `getelementptr` to element `j`. -/
theorem room (h : ArrFr wd sz al i g s₀ a n ys s) {j : Nat} (hj : j ≤ n) : Room s.mem a (j * sz) :=
  h.arr.1.room (h.len ▸ hj)

/-- **A load of element `j < n`** reads `ys[j]`. -/
theorem load (h : ArrFr wd sz al i g s₀ a n ys s) {j : Nat} (hj : j < n) :
    s.mem.load (.int wd) (.val (a.add (j * sz))) al = .ok (.int wd (.val (ys[j]'(h.len ▸ hj)))) :=
  h.arr.1.load (h.len ▸ hj)

/-- The value a successful load of element `j < n` returned (a load VC's hypothesis). -/
theorem load_eq (h : ArrFr wd sz al i g s₀ a n ys s) {j : Nat} (hj : j < n) {x : PVal wd}
    (hl : s.mem.load (.int wd) (.val (a.add (j * sz))) al = .ok (.int wd x)) :
    x = .val (ys[j]'(h.len ▸ hj)) :=
  h.arr.1.load_eq (h.len ▸ hj) hl

/-- **A store into element `j < n` succeeds** (the error VC of a store). -/
theorem store_ok (h : ArrFr wd sz al i g s₀ a n ys s) (hw : 0 < wd) {j : Nat} (hj : j < n)
    (x : BitVec wd) :
    ∃ m', s.mem.store (.int wd) (.val (a.add (j * sz))) (.int wd (.val x)) al = .ok m' :=
  h.arr.store_ok hw (h.len ▸ hj) x

/-- **A store inside the array's bytes keeps the frame**, with the array the store leaves (the
effect checks read the activations and the blocks' kinds, which a store keeps). -/
theorem store (h : ArrFr wd sz al i g s₀ a n ys s) {m : Mem} {t : Ty} {q : Ptr} {v : Val}
    {al' : Nat} (hst : s.mem.store t (.val q) v al' = .ok m)
    (hW : WSet.Sub [(q.blk, q.off.toNat, t.storeSize)] (arrWSet a n sz)) {ys' : List (BitVec wd)}
    (harr : IntArrW m wd sz al a ys') (hlen : ys'.length = n) :
    ArrFr wd sz al i g s₀ a n ys' (s.setMem m) :=
  ⟨harr, hlen, h.frame.store hst, h.inCall.store hst hW,
    h.passR.congr rfl (by rw [St.mem_setMem, Mem.meta?_store hst]),
    h.passW.congr rfl (by rw [St.mem_setMem, Mem.meta?_store hst])⟩

/-- **A store of element `j < n`** gives the frame with `x` at `j`. -/
theorem storeElem (h : ArrFr wd sz al i g s₀ a n ys s) (hsz : (Ty.int wd).storeSize ≤ sz) {j : Nat}
    (hj : j < n) {x : BitVec wd} {m : Mem}
    (hst : s.mem.store (.int wd) (.val (a.add (j * sz))) (.int wd (.val x)) al = .ok m) :
    ArrFr wd sz al i g s₀ a n (ys.set j x) (s.setMem m) :=
  h.store hst (h.arr.1.sub_elem hsz (h.len ▸ hj) (Nat.le_of_eq h.len))
    (h.arr.store hsz (h.len ▸ hj) hst) (by rw [List.length_set, h.len])

/-- **A store of element `j < n` at a floating-point format** of `wd` bits (`store double`): the
store of the integer of its width (`Mem.store_fp`). -/
theorem storeElemFp {f : FTy} {ys : List (BitVec f.width)} (h : ArrFr f.width sz al i g s₀ a n ys s)
    (hsz : (Ty.int f.width).storeSize ≤ sz) {j : Nat} (hj : j < n) {x : BitVec f.width} {m : Mem}
    (hst : s.mem.store (.fp f) (.val (a.add (j * sz))) (.int f.width (.val x)) al = .ok m) :
    ArrFr f.width sz al i g s₀ a n (ys.set j x) (s.setMem m) :=
  h.storeElem hsz hj (by rw [← Mem.store_fp]; exact hst)

/-- **The exit**: the frame pop gives the caller its stack back, its memory changed only in the
array (`St.WritesOnlyR`), and the array as the body left it. -/
theorem exit (h : ArrFr wd sz al i g s₀ a n ys s) {m : Mem} (hp : s.mem.popFrame = .ok m) :
    St.WritesOnlyR (arrWSet a n sz) s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) ∧
    IntArrW m wd sz al a ys := by
  obtain ⟨hb, hc⟩ := popFrame_of_empty h.frame hp
  exact ⟨h.inCall.exit h.frame hp, h.arr.congr hb hc⟩

/-- **The frame at the rooted entry** (the entered state, `EnteredR`): the body of `fn`, function
`g`, entered from `s₀` with the argument `p` at parameter `i` (the caller's `q`, its roots pruned
over `acts` under the new root `arg s₀.nextAct i keep`, as `rootVals` gives it), with the array at
`p`, the caller's blocks and contents, from a caller that lets the reads and writes through `q`
pass and an entered activation that lets those through its parameter `i` pass. -/
theorem enter {fn : Func} {args : List Val} {p q : Ptr} {xs : List (BitVec wd)}
    (hA : IntArrW s.mem wd sz al p xs) (hbk : s.mem.blocks = s₀.mem.blocks)
    (hct : s.mem.contents = s₀.mem.contents) (he : EnteredR {} g fn {} args s₀ s)
    (hcr : s₀.CallerPasses q false) (hcw : s₀.CallerPasses q true) {acts : List Act}
    (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {keep : Keep}
    (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags) (hpb : p.blk = q.blk)
    (hpaR : (rootAct {} fn {} args s₀).passesArg i false = true)
    (hpaW : (rootAct {} fn {} args s₀).passesArg i true = true) :
    ArrFr wd sz al i g s₀ p xs.length xs s :=
  ⟨hA, rfl, he.frame, InCallWR.enter he.inCall hbk hct _,
    ArgPassR.ofEntered he hcr hacts hpt hpb hpaR, ArgPassR.ofEntered he hcw hacts hpt hpb hpaW⟩

end ArrFr

end

end LLVMKit.Arrays
