import FVM.Tests.Memory.Binding.CohRC11.Basic

/-! Part of `FVM.Tests.Memory.Binding.CohRC11`: CE-B1, the revaluation coherence-only accepts. -/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-! ## CE-B1: the rules over coherence-only and over RC11 differ where every atomic write releases
and every atomic read acquires

`main` (thread `0`) writes `x := 0`, `y := 0` plainly, then spawns `A` (thread `1`) and `B`
(thread `2`). `A`: `m_x: x := 5` release, `u_x: xchg x 1` acq_rel (racing), `b_y: xchg y 2`
acq_rel (the pin at `y`, reading `m_y`), `p_y: y := 4` plain. `B`: `m_y: y := 6` release,
`u_y: xchg y 1` acq_rel (racing), `b_x: xchg x 2` acq_rel (the pin at `x`, reading `m_x`),
`p_x: x := 3` plain. Every atomic write releases and every atomic read acquires (`Graph.RelAcq`).
The updates write `u_x := 1`, `b_y := 2`, `u_y := 1`, `b_x := 2`
(any values outside `{5, 6}` work; with `u_y := 6`, RC11 itself reaches the UB).

**Claim**: in every UB log the racing updates are `u_x`, `u_y`, and the pins read `m_x`, `m_y`. At
the keys `co_x = i_x, m_x, b_x, p_x, u_x` and `co_y = i_y, m_y, b_y, p_y, u_y`, coherence-only
accepts the revaluation `u_x ← p_x`, `u_y ← p_y` (both joint readings), which has the cycle
`u_x po b_y po p_y rf u_y po b_x po p_x rf u_x`; RC11 rejects every revaluation, every source of
each racing update (none, the initial store, the release store, the pin, the plain store, itself),
per event and per access. The other keys (`u_x` before `p_x` in coherence, and likewise at `y`) are
the only others atomicity leaves (`b_x` is joint, so immediately after `m_x`); per event, RC11
rejects every revaluation at them too (`FVM.Tests.Memory.Binding.CohRC11.B1Keys`). -/

/-- A source of a racing update of CE-B1: none, `main`'s plain store, the release store, the pin
(the other update), the plain store racing with it, itself. -/
inductive Src where
  | none | init | rel | pin | plain | self
  deriving DecidableEq, Repr

/-- `u_x`'s source and the value it reads. -/
def srcX : Src → Option Eid × Nat
  | .none => (none, 0) | .init => (some ⟨0, 0⟩, 0) | .rel => (some ⟨1, 0⟩, 5)
  | .pin => (some ⟨2, 2⟩, 2) | .plain => (some ⟨2, 3⟩, 3) | .self => (some ⟨1, 1⟩, 1)

/-- `u_y`'s source and the value it reads. -/
def srcY : Src → Option Eid × Nat
  | .none => (none, 0) | .init => (some ⟨0, 1⟩, 0) | .rel => (some ⟨2, 0⟩, 6)
  | .pin => (some ⟨1, 2⟩, 2) | .plain => (some ⟨1, 3⟩, 4) | .self => (some ⟨2, 1⟩, 1)

/-- CE-B1's threads, `u_x` and `u_y` reading from `sx`, `sy`. -/
def b1Thr (sx sy : Src) : Thr :=
  [[.wr .na 0 0, .wr .na 1 0, .spawn 1, .spawn 2],
   [.wr .rel 0 5, .upd .ar 0 (srcX sx).2 1, .upd .ar 1 6 2, .wr .na 1 4],
   [.wr .rel 1 6, .upd .ar 1 (srcY sy).2 1, .upd .ar 0 5 2, .wr .na 0 3]]

/-- CE-B1's reads-from: the pins read the release stores. -/
def b1Rf (sx sy : Src) : List (Eid × Eid) :=
  optRf ⟨1, 1⟩ (srcX sx).1 ++ optRf ⟨2, 1⟩ (srcY sy).1 ++ [(⟨1, 2⟩, ⟨2, 0⟩), (⟨2, 2⟩, ⟨1, 0⟩)]

/-- CE-B1's coherence; `kx` (`ky`): the plain store before the racing update at `x` (`y`), the
keys of the claim above at `kx = ky = true`. -/
def b1Co (kx ky : Bool) : List (Eid × Eid) :=
  chain (bif kx then [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨1, 1⟩]
    else [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 2⟩, ⟨1, 1⟩, ⟨2, 3⟩]) ++
  chain (bif ky then [⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨2, 1⟩]
    else [⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨1, 3⟩])

/-- Every source of a racing update. -/
def srcs : List Src := [.none, .init, .rel, .pin, .plain, .self]

/-- The revaluation `G*`: `u_x ← p_x`, `u_y ← p_y`, at the keys `kx = ky = true`. -/
abbrev GB1 : FVM.Tests.Concurrency.Model.Gr := mkG (b1Thr .plain .plain) (b1Rf .plain .plain) (b1Co true true)

/-- **Per event: coherence-only accepts `G*`, RC11 rejects it.** -/
example : cohJ.cons .anyValue GB1 := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .anyValue GB1 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Per access (every access one event): the same.** -/
example : cohA1.cons .anyValue
    (mkG (liftThr 0 (b1Thr .plain .plain)) (b1Rf .plain .plain) (b1Co true true)) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcA1.cons .anyValue
    (mkG (liftThr 0 (b1Thr .plain .plain)) (b1Rf .plain .plain) (b1Co true true)) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.CohRC11
