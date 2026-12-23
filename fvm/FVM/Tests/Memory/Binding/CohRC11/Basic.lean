import FVM.Libraries.Memory.WeakModels.Extension.Fit
import FVM.Libraries.Memory.WeakModels.Extension.JointUpd
import FVM.Tests.Memory.WeakModels.Support
import FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-! Helpers of `FVM.Tests.Memory.Binding.CohRC11`. -/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-! ## Helpers -/

/-- Every pair `(a, b)` with `a` before `b` in the list: the list as a strict total order. -/
def chain : List Eid → List (Eid × Eid)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ chain l

/-- `[(r, w)]` when `w` is a source, else nothing. -/
def optRf (r : Eid) : Option Eid → List (Eid × Eid)
  | none => []
  | some w => [(r, w)]

/-- A label at C11's modes as an access of its own: group `g`, position `0`. -/
def liftL (g : Nat) : L → Lab PM Nat Nat Empty
  | .rd m x v => .rd (m, g, 0) x v
  | .wr m x v => .wr (m, g, 0) x v
  | .upd m x vr vw => .upd (m, g, 0) x vr vw
  | .fence m => .fence (m, g, 0)
  | .obs o => .obs o
  | .spawn t k => .spawn t k
  | .join t => .join t
  | .early t => .early t
  | .rejoin t => .rejoin t
  | .detach t => .detach t
  | .arrive b n k => .arrive b n k
  | .leave b n d => .leave b n d
  | .drop b n k => .drop b n k

/-- A thread's labels, each its own access, groups from `g`. -/
def liftT (g : Nat) : List L → List (Lab PM Nat Nat Empty)
  | [] => []
  | l :: ls => liftL g l :: liftT (g + 1) ls

/-- Threads at C11's modes, every access its own group (for the per-access reading). -/
def liftThr (g : Nat) : List (List L) → List (List (Lab PM Nat Nat Empty))
  | [] => []
  | t :: ts => liftT g t :: liftThr (g + t.length) ts

end FVM.Tests.Memory.Binding.CohRC11
