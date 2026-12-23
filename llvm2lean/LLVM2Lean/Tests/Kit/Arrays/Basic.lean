import LLVM2Lean.Kit.Arrays.Frame

/-! Tests of `LLVMKit.Arrays`: the frame at 64-bit (`double`) elements. -/

open LLVM2Lean FVM LLVM2Lean.IR LLVMKit.Arrays

section
variable {w : Who}

/-- A `store double` into element `j` of a frame of `double`s (8 bytes, alignment 8). -/
example {g : FnId} {s₀ s : St} {a : Ptr} {n : Nat} {ys : List (BitVec FTy.double.width)}
    (h : ArrFr FTy.double.width 8 8 0 g s₀ a n ys s) {j : Nat} (hj : j < n) {x : BitVec 64}
    {m : Mem} (hst : s.mem.store (.fp .double) (.val (a.add (j * 8))) (.int 64 (.val x)) 8 = .ok m) :
    ArrFr FTy.double.width 8 8 0 g s₀ a n (ys.set j x) (s.setMem m) :=
  h.storeElemFp (by decide) hj hst

end
