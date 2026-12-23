import Equiv.Whole.StartLinkOrc
import Equiv.Whole.StartLinkRefusal

/-!
# The address-1 corner of the start link, in F4

**Witness that `InF4` + `CorrP` + `LibOk` do not exclude it.** `x1.ll`
(`docs/hypotheses/startlink-x1/`) is in F4 with `CorrP` and the start link accepts it. Its
`declare ptr @malloc(i64)` makes the link add `@__llvm2lean.errno` (`Start.needsErrno`). At the
`LibOk` oracle `x1o` (internal answer `8` at position 3, else `0`; environment `0`):

* **linked** (`placedRun`, `runLinked`'s run): errno at 16, the start code/label blocks, main's code,
  `%b` (i32, align 8) at `8` (answer 8, admissible), then `%c` (i8, align 1) at answer `0`: not
  `Static`; the bump candidate `alignUp 16 floor = alignUp 16 12 = 16` is errno's block, so
  `Layout.decode` takes its `align` candidate, **`1`** (`x1_linked`);
* **unlinked** (`runL`'s run of `main`): `%c` at **16** at `x1o` and at `o' = orcPrimeFuel … x1o`
  (which answers `0` there; `x1_unlinked`, `x1_unlinked_prime`). No `LibOk` answer gives `1` there:
  `1` itself is excluded, and the bump candidate 16 is admissible on the unlinked side, so every
  other inadmissible answer decodes to 16.

So the program's addresses cannot all be equal: this is the residual "errno is the bump
candidate's only obstacle" that `R` carries as an address map (with the map stated and the
no-oom side proved for F4). It is **not observable in F4**: no `ptrtoint`, no pointer `icmp`
(`opF6`, FragmentX.lean:408); both runs return 7.

The unlinked run alone can place a block at `1` too, at `LibOk` oracles: `addr1_witness_stmt`'s
memory (two blocks at answers 32 and 16, then an align-1 block at answer 0). `LibOk`'s `≠ 1` keeps
only the direct path (`Mem.place` returns the answer `c` itself) away from 1; the decoding reaches 1
through `Layout.candidates`' `align` candidate whenever `align ≤ 1` and the bump candidate is out.
(At `floor = 1`, the empty memory, the bump candidate is 16, not 1.)

Checked by evaluation (`#guard`); the fragment facts by `decide +kernel`.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkOrc
open Equiv.Whole.StartLink (startOf)

namespace Equiv.Whole.StartLinkX1

/-- The witness, Vellvm's parse. -/
def x1P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/startlink-x1/x1.v.ast"
/-- The witness, LLVM2Lean's module. -/
def x1M : Module := ll_file% "docs/hypotheses/startlink-x1/x1.ll"
/-- The oracle: `8` at internal position 3, else `0`; environment `0`. -/
def x1o : Orc := { int := fun i => if i = 3 then 8 else 0, env := fun _ => 0 }

theorem x1_inF4 : Equiv.Fragment.InF4 x1P := by decide +kernel
#guard (Equiv.Corr.corrP? x1P x1M).toBool
#guard (Start.link x1M).toBool

theorem x1o_libOk (file : String) : LibOk x1M file x1o :=
  ⟨fun n => by simp only [x1o]; split <;> omega, fun _ => rfl⟩

/-- The unlinked run's placements (machine position, address) at oracle `o`, within `fuel` steps
(`placedRun`'s matching, on `runL`'s run of `main`). -/
def unlinkedPlaced (fuel : Nat) (m : Module) (file : String) (o : Orc) : Array (Nat × Nat) :=
  haveI : Who := Who.main
  match Equiv.Whole.startL m file with
  | none => #[]
  | some (f, args) =>
  match (Equiv.Whole.mainSetupG (H := Mem) m f args).run o St.init with
  | .ret _ (.ok c, s) =>
    let a0 : PlacedRun := { pend := (0, St.init.mem.blocks.size) }
    let a1 := a0.close (snapSt s.mem.blocks.size s)
    let (_, a2) := FVM.Exec.loop (machineT {} m o) (fun x => snapSt window x.2)
      (fun a sn _ => a.close sn) fuel #[] a1 (.call c rootStack, s)
    a2.out
  | _ => #[]

/-- The linked run: errno at 16, `%b` at 8, `%c` at **1** (machine position 7, unlinked index 4). -/
def x1_linked : Bool :=
  match Start.link x1M with
  | .ok lm => (placedRun 1000 x1M lm "x1" x1o).out ==
      #[(0, 16), (1, 32), (2, 48), (3, 64), (4, 80), (5, 96), (6, 8), (7, 1)] &&
      (placedRun 1000 x1M lm "x1" x1o).unmatched == 0 &&
      placedFuel 1000 x1M lm "x1" x1o == #[(0, 32), (1, 64), (2, 80), (3, 8), (4, 1)]
  | .error _ => false
#guard x1_linked

/- The unlinked run at `x1o`: `%b` at 8, `%c` at 16. -/
#guard unlinkedPlaced 1000 x1M "x1" x1o == #[(0, 16), (1, 32), (2, 48), (3, 8), (4, 16)]

/- The unlinked run at `o'` (`orcPrimeFuel`, answering 0 at index 4): `%c` at 16 again; every
other placement is the linked one. -/
#guard match Start.link x1M with
  | .ok lm => unlinkedPlaced 1000 x1M "x1" (orcPrimeFuel 1000 x1M lm "x1" x1o) ==
      #[(0, 32), (1, 64), (2, 80), (3, 8), (4, 16)]
  | .error _ => false

end Equiv.Whole.StartLinkX1
