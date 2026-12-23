import LLVM2Lean.Tests.CaseStudies.F3.RingBufferIR
import LLVM2Lean.Tests.CaseStudies.Ported.F3.RingBuffer

/-!
# F3 `ring_buffer`: a fixed-capacity FIFO of `int`s in a `malloc` block (`-O1`)

```c
struct Ring { int *buf; unsigned head, count, cap; };
int ring_push(struct Ring *r, int x);   /* 1 and x at the back, or 0 when full */
int ring_pop(struct Ring *r, int *out); /* 1 and the front in *out, or 0 when empty */
```

Card `bench/cases/f3/ring_buffer.yaml`, IR `bench/cases/f3/ll/ring_buffer.O1.ll` (`run.py`, clang
23.1.5, `-O1`). The module `ringMod` and the definitions of the statements (`Rep`, `PostP`,
`RingInv`, …) are in `LLVM2Lean/Tests/CaseStudies/F3/RingBufferIR.lean`. The card's statements on `ring_push`
(`ring_fifo` and `ring_inv`, push side) are proved over owned memory in
`LLVM2Lean/Tests/CaseStudies/Ported/F3/RingBuffer.lean`, which also proves the pop side, and read back here.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F3.RingBuffer

section
variable {w : Who}

/-- **`ring_push`, total correctness at `-O1`** (card `ring_buffer`, `ring_fifo` and `ring_inv`):
in every module `mdl` whose function `g` is `ring_push`, from any caller state `s₀` where it is not
active, whose activations restrict no access based on none of their parameters and whose ids are
fresh (an unattributed caller; not the linked program's `main`, whose state has the `errno` object
that the start link adds, which `s.addrs.errno = none` below excludes), with `r` (no root) a ring
whose buffer `b` (no root) holds the queue `q` (`Rep`), in a well-formed memory: the call returns 1
and appends `x` when `|q| < cap`, returns 0 and changes nothing otherwise, writes only the buffer
and the `count` field (`St.WritesOnlyR`), and the ring stays a ring (`Rep`, so `count ≤ cap`,
`head < cap`); no run has UB or diverges. The bytes of `head`, `count`, `cap` and the slots hold no
fragment of a pointer based on a parameter (`NoArgFrag`: an integer load of one reads an address
`captures(none)` keeps). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_push_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f1)
    (r b : Ptr) (hr : r.tags = []) (hbt : b.tags = []) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      Rep s.mem r b head cap q ∧ s.mem.Wf ∧ Own.NoArgFrag (Own.storedBytes s.mem (r.add 8) 12) ∧
      Own.NoArgFrag (Own.storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃PostP s₀ r b head cap x q; ET⦄ :=
  CaseStudies.Ported.F3.RingBuffer.ring_push_spec mdl g hg r b hr hbt head cap x q tys s₀

/-- **`ring_inv`, push side** (card `ring_buffer`, UB-freedom at `-O1`): `ring_push` keeps the
invariant and has no UB, from any ring in a well-formed memory. The pop side, with both functions,
is `CaseStudies.Ported.F3.RingBuffer.ring_inv`.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_inv_push (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f1)
    (r b : Ptr) (hr : r.tags = []) (hbt : b.tags = []) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      Rep s.mem r b head cap q ∧ s.mem.Wf ∧ Own.NoArgFrag (Own.storedBytes s.mem (r.add 8) 12) ∧
      Own.NoArgFrag (Own.storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃fun _ _ s _ => RingInv s.mem r b cap; ET⦄ :=
  CaseStudies.Ported.F3.RingBuffer.ring_inv_push mdl g hg r b hr hbt head cap x q tys s₀

/-- **`ring_fifo`, push side** (card `ring_buffer`, functional at `-O1`): on the abstract queue `q`
of `Rep`, a push appends `x` at the back and returns 1 when `|q| < cap`, and returns 0 and changes
nothing when the ring is full. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_fifo_push (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f1)
    (r b : Ptr) (hr : r.tags = []) (hbt : b.tags = []) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      Rep s.mem r b head cap q ∧ s.mem.Wf ∧ Own.NoArgFrag (Own.storedBytes s.mem (r.add 8) 12) ∧
      Own.NoArgFrag (Own.storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃fun ret _ s _ => (q.length < cap.toNat → ret = .ret (.int 32 (.val 1#32)) ∧
        Rep s.mem r b head cap (q ++ [x])) ∧
      (¬q.length < cap.toNat → ret = .ret (.int 32 (.val 0#32)) ∧ Rep s.mem r b head cap q); ET⦄ :=
  CaseStudies.Ported.F3.RingBuffer.ring_fifo_push mdl g hg r b hr hbt head cap x q tys s₀

end

end CaseStudies.F3.RingBuffer
