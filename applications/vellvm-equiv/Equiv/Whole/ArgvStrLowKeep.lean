import Equiv.Whole.ArgvStrLow
import Equiv.Whole.UBFreeOracleIndepAReach
import Equiv.Whole.KeptWalk

/-!
# A machine step keeps every block's address and size (`StrKeepStmt`)

`StrKeepStmt` (`ArgvStrLow`) says that a continuing
machine step from a `ReachL` configuration of the `"todo"` run keeps every block's address and
size (`AddrSizeKept`). It holds with no hypothesis at all: every step of LLVM2Lean's semantics
moves the global part of the memory within `MemInst.GRel` (LLVM2Lean's rely: blocks only grow,
and an existing block keeps its static fields `stat k = k.fixed`, which include `addr` and `size`).

The walk is `KeptWalk`'s (the walk of LLVM2Lean's `IR/CallKept/Owned.lean`, for any predicate of
the global part), at the state predicate `MemInst.GRel g (globOf s.mem)` for a fixed `g`:

* **The memory steps that move a frame** (`gk_popFrame`, `gk_alloca`, `gk_stacksave`,
  `gk_stackrestore`): each moves `glob` within `GRel` (LLVM2Lean's `grel_popped`, `grel_push`,
  `grel_restored`). With `grel_pushFrame`, `grel_charged`, `grel_uncharged` and `grel_hideAll`
  they are the leaves of `grelWalk : KeptWalk.Walk (GRel g)`. Every other step keeps `CallKept`,
  whose first field is `GRel`.
* **Every machine step**: `gk_mstep` is `KeptWalk.kw_mstep` at `grelWalk`, then `grel_machineT`
  (a continuing `machineT` step, at `g` the step's start).
* **`addrSizeKept_of_grel`**: `GRel` of the global parts gives `AddrSizeKept` (as LLVM2Lean's
  `SizesKept.of_grel`, with the address too), and so `strKeepStmt : StrKeepStmt`.

No `axiom`, no `sorry`.
-/

open Std.WP Lean.Order

namespace Equiv.Whole.ArgvStrEq.Keep

open LLVM2Lean FVM LLVM2Lean.IR MemInst CallKept

set_option autoImplicit false

variable {w : Who} {g : Glob}

/-! ## The memory steps that move a frame -/

theorem gk_popFrame {mm mm' : Mem} (h : MemInst.GRel g (globOf mm)) (hp : mm.popFrame = .ok mm') :
    MemInst.GRel g (globOf mm') := by
  obtain ⟨fr, frs, hf, rfl⟩ := popFrame_ok hp
  exact h.trans (grel_popped mm hf)

theorem gk_alloca {mm mm' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : MemInst.GRel g (globOf mm)) (ha : mm.alloca size align d c = .ok (p, mm')) :
    MemInst.GRel g (globOf mm') := by
  obtain ⟨fr, frs, x, hf, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok ha
  exact h.trans (grel_push rfl rfl fun b hb ho => not_owned_cons hf rfl hb ho)

theorem gk_stacksave {mm mm' : Mem} {c : Nat} {p : Ptr} (h : MemInst.GRel g (globOf mm))
    (hs : mm.stacksave c = .ok (p, mm')) : MemInst.GRel g (globOf mm') := by
  obtain ⟨x, fr, frs, hf, rfl⟩ := stacksave_ok hs
  exact h.trans (grel_push rfl rfl fun b hb ho => not_owned_cons hf rfl hb ho)

theorem gk_stackrestore {mm mm' : Mem} {tok : PPtr} (h : MemInst.GRel g (globOf mm))
    (hs : mm.stackrestore tok = .ok mm') : MemInst.GRel g (globOf mm') := by
  obtain ⟨t, F, u, -, rfl, hF⟩ := stackrestore_ok hs
  exact h.trans (grel_restored mm _ u hF)

/-! ## The walk

`KeptWalk` walks every machine step once, for any predicate of the global part with the leaves of
a `KeptWalk.Walk`; the rely `GRel g` has them. -/

/-- **The rely `GRel g` has the walk's leaves**: `CallKept`'s first field is `GRel`, and the
memory steps that move a frame move `glob` within `GRel` (the lemmas above, LLVM2Lean's
`grel_pushFrame`, `grel_charged`, `grel_uncharged`, `grel_hideAll`). -/
theorem grelWalk (g : Glob) : KeptWalk.Walk (MemInst.GRel g) where
  callKept h hk := h.trans hk.grel
  popFrame h hp := gk_popFrame h hp
  pushFrame {mm} h := h.trans (grel_pushFrame mm)
  charged {mm n} h := h.trans (grel_charged mm n)
  uncharged {mm n} h := h.trans (grel_uncharged mm n)
  alloca h ha := gk_alloca h ha
  stacksave h hs := gk_stacksave h hs
  stackrestore h hs := gk_stackrestore h hs
  hideAll {mm bs hd} h := h.trans (grel_hideAll bs hd mm)

/-! ## Every machine step -/

/-- **Every machine step keeps the rely** (`KeptWalk.kw_mstep` at `grelWalk`). -/
theorem gk_mstep (cfg : SemCfg) (m : Module) :
    ∀ ms : MState CallTarget CallFrame Ret, KT (fun s => MemInst.GRel g (globOf s.mem))
      (mstep (sem cfg m) ms) (fun _ s => MemInst.GRel g (globOf s.mem)) :=
  KeptWalk.kw_mstep (grelWalk g) cfg m

/-- **A continuing `machineT` step moves the global part within `GRel`.** -/
theorem grel_machineT {m : Module} {o : Orc} {x x' : MCfg} {l : List Event}
    (h : machineT {} m o x = .ret l (.inl x')) :
    MemInst.GRel (globOf x.2.mem) (globOf x'.2.mem) := by
  have hr := Equiv.Whole.UBFreeOracleIndepAReach.machineT_inl h
  have hk := (gk_mstep (w := Who.main) (g := globOf x.2.mem) {} m x.1).run (o := o) (s := x.2)
    (GRel.refl _)
  rw [hr] at hk
  exact hk

/-! ## Addresses and sizes -/

/-- **`GRel` of the global parts keeps every block's address and size** (`stat k = k.fixed`). -/
theorem addrSizeKept_of_grel {mm mm' : Mem} (hg : MemInst.GRel (globOf mm) (globOf mm')) :
    AddrSizeKept mm mm' := by
  intro b k hk
  have h1 : (globOf mm).blocks[b]? = some (normLive k) := by
    simp only [globOf, Array.getElem?_map]
    simp only [Mem.meta?] at hk
    rw [hk]; rfl
  obtain ⟨k', hk', hs, -⟩ := hg.static b _ h1
  simp only [globOf, Array.getElem?_map] at hk'
  obtain ⟨k'', hk'', rfl⟩ := Option.map_eq_some_iff.mp hk'
  exact ⟨k'', hk'', congrArg Fixed.addr hs, congrArg Fixed.size hs⟩

/-- **A continuing machine step keeps every block's address and size**, at any module and
oracle. -/
theorem addrSizeKept_machineT {m : Module} {o : Orc} {x x' : MCfg} {l : List Event}
    (h : machineT {} m o x = .ret l (.inl x')) : AddrSizeKept x.2.mem x'.2.mem :=
  addrSizeKept_of_grel (grel_machineT h)

/-- **(b) `StrKeepStmt`**, with no use of the setting or of reachability. -/
theorem strKeepStmt : StrKeepStmt :=
  fun _ _ _ _ _ _ _ _ _ _ _ hm => addrSizeKept_machineT hm

end Equiv.Whole.ArgvStrEq.Keep
