import FVM.Libraries.Memory.Binding.DRF.Stamped

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Stamped`: a memory grown while another thread checks it

**A growing memory** (`grow`, the running example of the manual's section): location `0` is the
memory's length, location `1` a byte of its data. Thread `0` initialises the length to `1` (event
`0`) and the byte to `0` (event `1`); thread `1` grows the memory by an update of the length that
synchronises (event `2`, from `1` to `2`); thread `2` checks the length without synchronising
(event `3`, reading the initial length) and then reads the byte (event `4`). Time stamps are the
event numbers; happens-before is thread `0` before everything, and program order in thread `2`.

* The execution is valid (`grow_valid`), and its data races are all at the length (`grow_races`):
  the check against the grow.
* **DRF-SC with the length exempt**: the byte is sequentially consistent (`grow_scAt_data`).
* The length is not (`grow_not_latest`): the check reads the initial length, not the grow's,
  which comes between them in `tot`; it is a racing read (`grow_racy`).
* **The length grows along happens-before**, so the check reads at least every length that
  happens before it (`grow_len_ge`).
-/

open FVM.Memory.Binding

namespace FVM.Tests.Memory.Binding.DRF.Stamped

def hbL : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (3, 4)]
def wrL : List (Nat × Nat) := [(0, 0), (1, 1), (2, 0)]
def rdL : List (Nat × Nat) := [(2, 0), (3, 0), (4, 1)]
def rfL : List (Nat × Nat × Nat) := [(2, 0, 0), (3, 0, 0), (4, 1, 1)]

/-- **A growing memory**: thread `1` grows it while thread `2` checks its length. -/
abbrev grow : StampedExec (Fin 5) (Fin 2) where
  t e := e.val
  t_inj _ _ h := Fin.ext h
  hb a b := (a.val, b.val) ∈ hbL
  hb_trans := by decide
  hb_tot := by decide
  wr e x := (e.val, x.val) ∈ wrL
  rd e x := (e.val, x.val) ∈ rdL
  sync a b := a.val = 2 ∧ b.val = 2
  sync_symm := by decide
  sync_trans := by decide
  rf r x w := (r.val, x.val, w.val) ∈ rfL

/-- the length's value at each write -/
def lenOf (e : Fin 5) : Nat := if e.val = 2 then 2 else 1

set_option synthInstance.maxSize 1024 in
theorem grow_valid : grow.Valid := by
  simp only [StampedExec.Valid, StampedExec.HbCons, StampedExec.ScLastVisible]
  decide

set_option synthInstance.maxSize 1024 in
theorem grow_races : ∀ x a b, grow.DataRace x a b → x = 0 := by
  simp only [StampedExec.DataRace, StampedExec.Acc]
  decide

/-- **DRF-SC with the length exempt**: the data byte is sequentially consistent. -/
theorem grow_scAt_data : grow.ScAt 1 :=
  grow.drf_sc_except (· = 0) grow_valid grow_races 1 (by decide)

/-- the check does not read the latest length -/
theorem grow_not_latest : ¬ grow.Latest 0 3 0 := by
  simp only [StampedExec.Latest]
  decide

set_option synthInstance.maxSize 1024 in
theorem grow_racy : grow.Racy 0 3 :=
  ⟨3, 2, .inl rfl, .inr (by simp only [StampedExec.MaySee]; decide), by
    simp only [StampedExec.DataRace, StampedExec.Acc]; decide⟩

/-- **The check reads at least every length that happens before it.** -/
theorem grow_len_ge {g : Fin 5} (hg : grow.wr g 0) (hgr : grow.hb g 3) : lenOf g ≤ lenOf 0 :=
  grow.rf_ge_of_chain (· ≤ ·) Nat.le_refl lenOf grow_valid (x := 0)
    (by decide) (by unfold lenOf; decide) (r := 3)
    (by decide) hg hgr

end FVM.Tests.Memory.Binding.DRF.Stamped
