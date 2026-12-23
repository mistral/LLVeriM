import FVM.Libraries.Concurrency.Pool.Tid

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Tid`

Thread ids as places in the spawn tree: the main thread's children are `[k]`, a grandchild `[j, k]`;
their codes (`Tid.enc`) are small for a wide tree, and on the first 30 codes they decode back and
are distinct; the main thread's code is `0`, no other's is.
-/

namespace FVM.Tests.Concurrency.Pool.Tid

open FVM.Concurrency

-- the main thread's first children, and the first child of its first child
#guard Tid.root.child 0 = [0] ∧ Tid.root.child 1 = [1] ∧ (Tid.root.child 0).child 0 = [0, 0]
-- the codes: the root `0`, the main thread's `k`-th child `k(k+1)/2 + 1`
#guard [Tid.root, [0], [1], [0, 0], [2], [1, 0], [3]].map Tid.enc = [0, 1, 2, 3, 4, 5, 7]
-- every code less than 30 decodes to an id whose code it is
#guard (List.range 30).all fun n => (Tid.dec n).enc = n
-- the ids of the first 30 codes are distinct
#guard ((List.range 30).map Tid.dec).Nodup
-- only the main thread's code is `0`
#guard ((List.range 29).map fun n => Tid.dec (n + 1)).all (· != Tid.root)

end FVM.Tests.Concurrency.Pool.Tid
