import Equiv.Whole.ArgvStrLock

/-!
# F5 of the argv string lock: `StrLowStmt`

`StrLowStmt` (`ArgvStrLock`) claims F5 (`StrLow sb`) at every `ReachL` configuration of the `"todo"`
run, given the Vellvm half `StrLockV` (F3, F4) on the same run: the string block `sb` is at
`argvLow`, and every block other than `sb`, `sb + 1` ends at or below `argvLow`. Here
`sb = s1.mem.blocks.size` (`initModule`'s state).

The proof is an induction on `ReachL` with `StrLow sb` itself as the invariant. It uses three
pieces:

| piece | statement | content | source |
|---|---|---|---|
| (a) start | `StrLowStartStmt` | `mainSetupG`'s state satisfies `StrLow sb`: `initModule`'s blocks end below `argvLow`, `argvSetupL` puts `sb` at `argvLow` and `sb + 1` above it | `¬ BadPlaceInit` (`lowOcc_initModule`, `regionsR_init_low`), `initAns6_argv`, `sL_size` |
| (b) keep | `StrKeepStmt` | one machine step keeps every block's address and size (`AddrSizeKept`) | `CallKept`/`MemInst.GRel` (`stat k = k.fixed`), `SizesKept.of_grel` |
| (c) new | `StrNewStmt` | every block one machine step adds ends at or below `argvLow` (`NewLow`), given `StrLockV` before it | F4 (`StrPlace`: `PlaceAt` at `alloca` and `malloc`), `place_eq_of_admissible` |

`strLow_step` is the step of the invariant from (b) and (c), and `strLowStmt_of` is the induction;
both are proved. (b) is proved in `ArgvStrLowKeep` (`Keep.strKeepStmt`); (a) and (c) are named
`Prop`s.
Nothing is assumed: no `axiom`, no `sorry`.

Rule 6 is in `ArgvStrLowExamples`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)

/-! ## The relations on memories -/

/-- **Every block of `mm` is in `mm'` at the same address, with the same size.** -/
def AddrSizeKept (mm mm' : Mem) : Prop :=
  ∀ b k, mm.meta? b = some k → ∃ k', mm'.meta? b = some k' ∧ k'.addr = k.addr ∧ k'.size = k.size

/-- **Every block of positive size that `mm'` adds to `mm` ends at or below `argvLow`.** The size
guard is `StrLow.below`'s: a run step may bump-place a
size-0 block (a zero-size `alloca`, `malloc(0)`) past `argvLow`. -/
def NewLow (mm mm' : Mem) : Prop :=
  ∀ b k', mm.blocks.size ≤ b → mm'.meta? b = some k' → 0 < k'.size →
    k'.addr.toNat + k'.size ≤ argvLow

/-! ## The pieces -/

/-- **(a) The start**: the call `mainSetupG` returns with `argcArgsL "todo"`, in the setting
`StrCtx`, is at a state satisfying `StrLow` at the string block. -/
def StrLowStartStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    ∀ l' c s, (mainSetupG m f (argcArgsL "todo")).run (oracleOf6 p m "todo") St.init =
        .ret l' (.ok c, s) →
      StrLow s1.mem.blocks.size s.mem

/-- **(b) A step keeps addresses and sizes**: a continuing machine step from a `ReachL`
configuration of the `"todo"` run keeps every block's address and size. -/
def StrKeepStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    ∀ x x' l', ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      machineT {} m (oracleOf6 p m "todo") x = .ret l' (.inl x') →
      AddrSizeKept x.2.mem x'.2.mem

/-- **(c) A step places new blocks low**: a continuing machine step from a `ReachL` configuration
of the `"todo"` run at which F3 and F4 hold (`StrLockV`) adds only blocks that end at or below
`argvLow`. -/
def StrNewStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    ∀ x x' l', ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLockV m (oracleOf6 p m "todo") s1.mem.blocks.size x →
      machineT {} m (oracleOf6 p m "todo") x = .ret l' (.inl x') →
      NewLow x.2.mem x'.2.mem

/-! ## The step of the invariant -/

theorem meta?_of_lt {mm : Mem} {b : BlockId} (h : b < mm.blocks.size) :
    ∃ k, mm.meta? b = some k :=
  ⟨mm.blocks[b], by simp [Mem.meta?, Array.getElem?_eq_getElem h]⟩

/-- `AddrSizeKept` only grows the block count. -/
theorem AddrSizeKept.size_le {mm mm' : Mem} (h : AddrSizeKept mm mm') :
    mm.blocks.size ≤ mm'.blocks.size := by
  rcases Nat.eq_zero_or_pos mm.blocks.size with h0 | hp
  · omega
  · have hb : mm.blocks.size - 1 < mm.blocks.size := Nat.sub_lt hp Nat.one_pos
    obtain ⟨k, hk⟩ := meta?_of_lt hb
    obtain ⟨k', hk', -⟩ := h (mm.blocks.size - 1) k hk
    have h2 : mm.blocks.size - 1 < mm'.blocks.size := Mem.meta?_lt hk'
    omega

/-- **The invariant crosses a step** that keeps addresses and sizes and adds only low blocks. -/
theorem strLow_step {sb : BlockId} {mm mm' : Mem} (hI : StrLow sb mm) (hK : AddrSizeKept mm mm')
    (hN : NewLow mm mm') : StrLow sb mm' := by
  obtain ⟨⟨ks, hks, ha⟩, hbelow⟩ := hI
  refine ⟨?_, fun b k' hb hk' hpos => ?_⟩
  · obtain ⟨ks', hks', hka, -⟩ := hK sb ks hks
    exact ⟨ks', hks', by rw [hka]; exact ha⟩
  · rcases Nat.lt_or_ge b mm.blocks.size with hlt | hge
    · obtain ⟨k, hk⟩ := meta?_of_lt hlt
      obtain ⟨k'', hk'', hka, hks⟩ := hK b k hk
      rw [hk'] at hk''
      cases hk''
      rw [hka, hks]
      exact hbelow b k hb hk (hks ▸ hpos)
    · exact hN b k' hge hk' hpos

/-! ## The induction -/

/-- **`StrLowStmt` from the three pieces**, by induction on `ReachL`. -/
theorem strLowStmt_of (hS : StrLowStartStmt) (hK : StrKeepStmt) (hN : StrNewStmt) :
    StrLowStmt := by
  intro p m f fn l s1 hc hV x hx
  induction hx with
  | start hrun => exact hS p m f fn l s1 hc _ _ _ hrun
  | step hx hm ih =>
    exact strLow_step ih (hK p m f fn l s1 hc _ _ _ hx hm)
      (hN p m f fn l s1 hc _ _ _ hx (hV _ hx) hm)

end Equiv.Whole.ArgvStrEq
