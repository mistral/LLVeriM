import FVM.Validations.Memory.WeakModels.MixedSize.Shapes
import FVM.Validations.Memory.WeakModels.MixedSize.Catalogue

/-!
# RVWMO over whole accesses against herd7's mixed-size model

The library's model of mixed-size accesses, RVWMO with its main axiom lifted over whole accesses
(`Rvwmo.catAcc`), against herd7's model of Arm with mixed sizes, on small programs over the halves
or the bytes of a word, and against the RISC-V specification on its own mixed-size variants, over
the words of a doubleword.
herd7 has no mixed-size model of RISC-V, so the comparison crosses instruction sets: the shapes
`MS1`–`MS5` and `MS7` are chosen where the two do not differ, coherence, single-copy atomicity and
one write-write fence.

**The experiment.** `scripts/mixed/` holds the litmus tests (`tests/`: for each shape, one or more,
each asking about one outcome, herd7 listing every state of each; and four tests of herdtools7's
own mixed-size catalogue, copied unchanged), the runner
`run-herd.sh` with the pins (herdtools7 `1ae595498c7a`, `herd7 -version` 7.58+1, run as
`herd7 -model aarch64.cat -variant mixed -endian little`), and its recorded output `herd7.txt`. A
build checks the recorded verdicts in the parts below and runs no tool. The shapes, the modes and
the enumeration of a shape's states are the tests' (`FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize`):
cells are halves of a word, `0` low and `1` high, and a state is the word read and the final word,
as herd7 prints them.

**Results.**
* `Shapes`: **every state of seven shapes agrees** (`MS1`–`MS5`, `MS7`, and `MS4` without its
  fence): RVWMO over accesses allows exactly the states herd7 lists. They include the outcomes that
  RVWMO per location wrongly allows (a torn word read, message passing between the halves of a word
  across a write-write fence) and those that no tearing would wrongly forbid (a word read from two
  half writes). The model that lifts only RVWMO's communication edges (`accObs`) allows the same
  states.
* `Catalogue`, herdtools7's tests: `2+2W+posb0b0+posb1b1` (allowed), `CoRW2+posb1b0+h0` and
  `MP-Koeln` (forbidden) agree; RVWMO per location allows `MP-Koeln`.
  `MP+dmb.syb0b1+datab1b1-rfib1h0` differs, a difference of the instruction sets: herd7's Arm allows
  it, RVWMO over accesses forbids it. One thread writes a byte of `x`, a fence, then a flag; another
  reads the flag, writes the other byte of `x` with a data dependency on that read, then reads `x`
  as a half word, taking its own byte and the older value of the first. RVWMO's rule 12 (`[M] ;
  (addr ∪ data) ; [W] ; rfi ; [R]`) orders the flag read before the half-word read, one memory
  operation, which then cannot read the older value; herd7's Arm orders it only before the byte that
  reads the write, and lifts over accesses only its observed order and some orders inside a thread
  (`obs ; sca-class?`, `lmws ; sca-class`). `accObs` gives herd7's verdict on all four.
* `Catalogue`, RISC-V's mixed-size `RSW` variants (`riscv-isa-manual` `3142f66fd71c`,
  `src/unpriv/mm-explanatory.adoc`, each "permitted by axiomatic models, forbidden by operational
  model"): RVWMO over accesses allows all three, as the specification says of its axiomatic models.

Everything is in the namespace `FVM.Validations.Memory.WeakModels.MixedSize`.
-/
