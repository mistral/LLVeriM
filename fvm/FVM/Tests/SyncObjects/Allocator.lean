import FVM.Libraries.SyncObjects.Allocator
import FVM.Tests.Memory.Binding.Liveness

/-!
# Tests of `FVM.Libraries.SyncObjects.Allocator`: the allocator's synchronisation as a reuse rule

On the liveness tests' fixtures (`FVM/Tests/Memory/Binding/Liveness.lean`): blocks `3` and `4` are
the heap blocks (`managed`) over one range, a fence carrying a block marks its allocation on
hand-made graphs (`tv`), and a write at `1000 + b` marks block `b` in the toy binding's logs
(`tvT`). The rule manages the heap blocks (`allocatorRule tv managed`), so the order exempts the
pair `3`, `4` and the rule judges it.

* **On hand-made graphs**: a reuse between two heap blocks is accepted when the reusing allocation
  reads the freed block's end before its marker (`gHeap`), and rejected without the read
  (`gHeapNoRead`), which the order alone accepts. A double allocation (`gDouble`: both blocks
  marked, neither freed) is exempt from the order and rejected by the rule.
* **On every prefix of the toy binding's logs**, with the rule as the judgement's reuse rule
  (`allocatorRule`): the same reuse is accepted with its read of the end (`logH`) and rejected
  without it (`logH'`), which the order under `ReuseRule.accept` accepts; the double allocation
  is rejected (`logD`).
-/

open FVM.SyncObjects FVM.Memory.Binding

namespace FVM.Tests.SyncObjects.Allocator

open FVM FVM.Concurrency
open FVM.Tests.Memory.Binding.Toy FVM.Tests.Memory.Binding.ToyLang
open FVM.Tests.Memory.Binding.Liveness

/-- The rule on a hand-made graph, blocks `3` and `4` the heap blocks, decided. -/
def heapOk (G : Graph (Option Nat) Nat Nat Empty) : Bool :=
  @decide (AllocatorSync tv managed G) (decAllocatorSync tv managed G)

/-- The order on a hand-made graph under the rule, which exempts two heap blocks, decided. -/
def orderOk (G : Graph (Option Nat) Nat Nat Empty) (hco : ∀ a c, Decidable (G.co a c)) : Bool :=
  @decide (G.AddrOk tv (allocatorRule tv managed) G.sb)
    (G.decAddrOk tv (allocatorRule tv managed) hco (decSb G))

#guard heapOk gHeap
#guard !heapOk gHeapNoRead
-- The order exempts two heap blocks; the rule judges them.
#guard orderOk gHeapNoRead fun _ _ => instDecidableFalse
#guard orderOk gDouble (fun _ _ => instDecidableFalse) && !heapOk gDouble

/-- Address reuse on every prefix of the toy's log `L`, the rule as the reuse rule, decided. -/
def okA (L : List (Ev Empty (Access Nat Nat (AM Mode)))) : Bool :=
  @decide (TBs.addrOk tvT (allocatorRule tvT managed) (.fin L))
    (TBs.decAddrOk (fun x y => Nat.decLt x y)
      (fun G a c => show Decidable (G.sb a c) by unfold Graph.sb; infer_instance) tvT
      (allocatorRule tvT managed) (fun L' => decAllocatorSync tvT managed (TBs.graph L')) L)

#guard okA logH
#guard !okA logH'
-- Under `ReuseRule.accept` the order judges blocks `3` and `4` as plain blocks and accepts it.
#guard okT logH'
-- A double allocation: rejected on its log by the rule (the order exempts it, as `gDouble` shows).
#guard !okA logD

end FVM.Tests.SyncObjects.Allocator
