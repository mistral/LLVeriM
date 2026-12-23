import Equiv.Whole.F0
import Equiv.Whole.F2
import Equiv.Whole.F3
import Equiv.Whole.F4
import Equiv.Whole.GlueF5E3
import Equiv.Whole.RelF2fr
import Equiv.Whole.RelF3fr
import Equiv.Whole.RelF4fr
import Equiv.Whole.HeadlineF6Proof
import Equiv.Whole.GlueF6FullParts
import Equiv.Whole.GlueF6AALeaves
import Equiv.Whole.ArgvStrSimTopLeaves
import Equiv.Whole.LibOkExactF4Closed
import Equiv.Whole.PrefixLockClose
import Equiv.Whole.UBFreePrefixLockF4EIo
import Equiv.Whole.UBFreeOracleIndepAClose
import Equiv.Whole.UBFreeVCProofs
import Equiv.Whole.F3AggParamsProof
import Equiv.Whole.F4AggParams
import Equiv.Whole.FnF4
import Equiv.Whole.FnF4Agg
import Equiv.Whole.FnF4Ptr
import Equiv.Whole.FnF4AggParams
import Equiv.Whole.FnF4AggParamsProof
import Equiv.Whole.FnF4PtrLocalProof
import Equiv.Whole.FnF4RunHypNoMem
import Equiv.Whole.FnLower
import Equiv.Whole.StartLinkPieces
import Equiv.Whole.StartLinkE1Ok

/-!
# The headline theorems of the Vellvm ⇔ LLVM2Lean equivalence: the challenge

Each theorem below is a headline theorem of `Equiv`, stated in full: every `*_stmt` definition is
unfolded into the theorem's binders, with the binder names and order of the original. The proofs
are `sorry`. `Solution.lean` has the same text with each `sorry` replaced by the proved theorem
of `Equiv` that its docstring names, so the two files differ only in their imports and proofs.

The statements read the two semantics through the definitions of `Equiv`:

* `p : Equiv.Fragment.Prog` is the program Vellvm parses, `m : LLVM2Lean.IR.Module` the module
  LLVM2Lean's front end makes of the same file, and `file` the file name `llvm2lean-run` gets.
* `Equiv.Corr.CorrP p m` says that `p` and `m` correspond: LLVM2Lean's module is the lowering of
  Vellvm's program, with related prototypes.
* `Equiv.Fragment.InF0 p`, …, `InF4fr p` say that `p` is in a fragment: a decidable check on the
  syntax of `p`. The `fr` fragments also allow `freeze`.
* The conclusions compare observations (output so far, and how the run ends or diverges) of
  Vellvm's run `Equiv.Whole.runV p` of `main` with LLVM2Lean's run of `main` in `m`, at an oracle
  `o` that resolves LLVM2Lean's choices. Returned values are related by `Equiv.Bridge.ValRel ι`,
  where `ι` maps Vellvm's pointers to LLVM2Lean's.
  * `Equiv.Whole.E1`: they agree at every oracle.
  * `Equiv.Whole.E1ok`: they agree at every oracle under which LLVM2Lean's library calls
    succeed (`Equiv.Whole.LibOk`).
  * `Equiv.Whole.E2`: they agree at the deterministic oracle `FVM.Orc.zero`.
  * `Equiv.Whole.E3`: they agree at some oracle.
* The run hypotheses (`RunHyp…`) are assumed, not proved: each says that no position Vellvm's run of
  `p` reaches is bad in a named way. Most clauses exclude an event on which the two semantics are
  known to differ (an entry `D-NNNN` of `DIFFERENCES.md`). The others
  restrict the run to what the proofs cover, for example `AddrAdmissible` in F6: each new block's
  Vellvm address is one that LLVM2Lean can place.
-/

namespace Equiv.Main

/- Vellvm's memory model at infinite pointers, as `Equiv` reads Vellvm's semantics: the instances
that `Equiv`'s definitions of a call and of F6 fix. -/
open Vellvm.Semantics.Implementations.IPtrInfinite in
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## F0 to F5, and the fragments with `freeze` -/

section Fragments

/-- **F0: one function.** A program `p` that is in F0 (only `@main`, no memory, no calls, no
`freeze`), whose module `m` corresponds to it, run with a file name of fewer than `2^32` bytes:
Vellvm's and LLVM2Lean's runs of `main` agree at every oracle (`E1`).
Proved as `Equiv.Whole.equiv_F0`. -/
theorem equiv_F0
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF0 p)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file) :
    Equiv.Whole.E1 ι p m file :=
  Equiv.Whole.equiv_F0 ι p m file hp hc hf

/-- **F1: several functions, direct calls and recursion.** As `equiv_F0`, for a program in F1:
Vellvm's and LLVM2Lean's runs of `main` agree at every oracle (`E1`).
Proved as `Equiv.Whole.equiv_F1`. -/
theorem equiv_F1
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF1 p)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file) :
    Equiv.Whole.E1 ι p m file :=
  Equiv.Whole.equiv_F1 ι p m file hp hc hf

/-- **F2: aggregates and vectors in registers.** As `equiv_F1`, for a program in F2: Vellvm's and
LLVM2Lean's runs of `main` agree at every oracle (`E1`).
Proved as `Equiv.Whole.equiv_F2`. -/
theorem equiv_F2
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF2 p)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file) :
    Equiv.Whole.E1 ι p m file :=
  Equiv.Whole.equiv_F2 ι p m file hp hc hf

/-- **F3: stack memory.** A program in F3 (F2 with `alloca`, `load`, `store` and
`getelementptr`), whose module corresponds to it. If `main` takes `(argc, argv)`, the file name
is `"todo"`, the one Vellvm passes (`ArgcFileOk`); every function other than `main` has integer or
pointer parameters only (`scalarParamsD`); and Vellvm's run has no out-of-range, out-of-object or
misaligned access and no oversized `alloca` (`RunHypF3`). Then Vellvm's and LLVM2Lean's runs of
`main` agree at every oracle (`E1`).
Proved as `Equiv.Whole.equiv_F3`. -/
theorem equiv_F3
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF3 p)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file)
    (hav : Equiv.Whole.GlueF3.ArgcFileOk m file)
    (hs : Equiv.Corr.scalarParamsD p = Bool.true)
    (hrun : Equiv.Whole.GlueF3.RunHypF3 p) :
    Equiv.Whole.E1 ι p m file :=
  Equiv.Whole.equiv_F3 ι p m file hp hc hf hav hs hrun

/-- **F4: globals, the heap and output.** A program in F4 (F3 with globals, `malloc`/`free`,
memory intrinsics and `puts`/`putchar`), with `equiv_F3`'s premises, and with F4's run hypotheses
(`RunHypF4`: F3's along F4's runs, no store to a `constant` global, no oversized `malloc`, no
`puts` of an undefined byte, in-range memory intrinsics and no bad `free`). Then Vellvm's and
LLVM2Lean's runs of `main` agree at every oracle under which LLVM2Lean's library calls succeed
(`E1ok`).
Proved as `Equiv.Whole.equiv_F4`. -/
theorem equiv_F4
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file)
    (hav : Equiv.Whole.GlueF3.ArgcFileOk m file)
    (hrun : Equiv.Whole.GlueF4.RunHypF4 p) :
    Equiv.Whole.E1ok ι p m file :=
  Equiv.Whole.equiv_F4 ι p m file hp hi hc hf hav hrun

/-- **F4 at the deterministic oracle.** `equiv_F4`'s premises give agreement at `Orc.zero`
(`E2`), which is an oracle under which library calls succeed.
Proved as `Equiv.Whole.equiv_F4_E2`. -/
theorem equiv_F4_E2
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file)
    (hav : Equiv.Whole.GlueF3.ArgcFileOk m file)
    (hrun : Equiv.Whole.GlueF4.RunHypF4 p) :
    Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.equiv_F4_E2 ι p m file hp hi hc hf hav hrun

/-- **F4 at some oracle.** `equiv_F4`'s premises give agreement at some oracle (`E3`).
Proved as `Equiv.Whole.equiv_F4_E3`. -/
theorem equiv_F4_E3
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file)
    (hav : Equiv.Whole.GlueF3.ArgcFileOk m file)
    (hrun : Equiv.Whole.GlueF4.RunHypF4 p) :
    Equiv.Whole.E3 ι p m file :=
  Equiv.Whole.equiv_F4_E3 ι p m file hp hi hc hf hav hrun

/-- **F5: `float` and `double`.** A program in F5 (F4 with floating point), whose functions other
than `main` have integer, pointer, `float` or `double` parameters only (`scalarParamsD5`), with
F4's other premises and run hypotheses. Then Vellvm's run of `main` agrees with LLVM2Lean's at
some oracle (`E3`): the sign and payload of a NaN result are LLVM2Lean's choice, and Vellvm makes
one of them.
Proved as `Equiv.Whole.equiv_F5`. -/
theorem equiv_F5
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF5 p →
      Equiv.Corr.scalarParamsD5 p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.GlueF4.RunHypF4 p → Equiv.Whole.E3 ι p m file :=
  Equiv.Whole.equiv_F5 ι p m file

/-- **F0 with `freeze`.** As `equiv_F0`, for a program in F0fr (F0 with `freeze`): Vellvm's and
LLVM2Lean's runs of `main` agree at the deterministic oracle `Orc.zero` (`E2`). At other oracles
LLVM2Lean's `freeze` of `poison` may differ from Vellvm's, which answers `0`.
Proved as `Equiv.Whole.equiv_F0fr`. -/
theorem equiv_F0fr
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF0fr p)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file) :
    Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.equiv_F0fr ι p m file hp hc hf

/-- **F1 with `freeze`.** As `equiv_F1`, for a program in F1fr: Vellvm's and LLVM2Lean's runs of
`main` agree at the deterministic oracle `Orc.zero` (`E2`).
Proved as `Equiv.Whole.equiv_F1fr`. -/
theorem equiv_F1fr
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF1fr p)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file) :
    Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.equiv_F1fr ι p m file hp hc hf

/-- **F2 with `freeze`.** As `equiv_F2`, for a program in F2fr: Vellvm's and LLVM2Lean's runs of
`main` agree at the deterministic oracle `Orc.zero` (`E2`).
Proved as `Equiv.Whole.RelF2fr.equiv_F2fr`. -/
theorem equiv_F2fr
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF2fr p)
    (hc : Equiv.Corr.CorrP p m)
    (hfile : Equiv.Whole.FileOk file) :
    Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.RelF2fr.equiv_F2fr ι p m file hp hc hfile

/-- **F3 with `freeze`.** `equiv_F3`'s premises for a program in F3fr, with F3's run hypotheses
read along F3fr's runs (`RunHypF3fr`): Vellvm's and LLVM2Lean's runs of `main` agree at the
deterministic oracle `Orc.zero` (`E2`).
Proved as `Equiv.Whole.RelF3fr.equiv_F3fr`. -/
theorem equiv_F3fr
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF3fr p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file)
    (hav : Equiv.Whole.GlueF3.ArgcFileOk m file)
    (hrun : Equiv.Whole.RunHypF3fr.RunHypF3fr p) :
    Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.RelF3fr.equiv_F3fr ι p m file hp hi hc hf hav hrun

/-- **F4 with `freeze`.** `equiv_F4`'s premises for a program in F4fr, with F4's run hypotheses
read along F4fr's runs (`RunHypF4fr`): Vellvm's and LLVM2Lean's runs of `main` agree at the
deterministic oracle `Orc.zero` (`E2`), which is an oracle under which library calls succeed.
Proved as `Equiv.Whole.RelF4fr.equiv_F4fr`. -/
theorem equiv_F4fr
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (hp : Equiv.Fragment.InF4fr p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (hf : Equiv.Whole.FileOk file)
    (hav : Equiv.Whole.GlueF3.ArgcFileOk m file)
    (hrun : Equiv.Whole.GlueF4fr.RunHypF4fr p) :
    Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.RelF4fr.equiv_F4fr ι p m file hp hi hc hf hav hrun

end Fragments

/-! ## F6: addresses

F6 is F5 with `ptrtoint`, `inttoptr`, pointer comparisons and pointers in memory, so a program
can observe addresses.
LLVM2Lean's addresses are its oracle's choice, and Vellvm's are those of its own allocator. The F6
theorems name the oracle at which the runs agree: `oracleOf6 p m file` answers each placement with
Vellvm's address for the same block. -/

section F6

/-- **F6a: addresses, without `inttoptr`.** A program in F6a (F6 without `inttoptr`) whose module
corresponds to it, run with a file name of fewer than `2^32` bytes that `main` accepts
(`ArgcFileOk`), and with F6's run hypotheses (`RunHypF6`: F4's, plus admissible addresses, in-range
stores, no access through a wild pointer, no observed address of an `unnamed_addr` global, no
observed dangling pointer, no mix of pointer provenances and no `inbounds` offset of a wild pointer).
Then LLVM2Lean starts `main` (`startL`), and Vellvm's run agrees with LLVM2Lean's at the oracle
`oracleOf6 p m file`.
Proved as `Equiv.Whole.HeadlineF6.equiv_F6a`. -/
theorem equiv_F6a
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Whole.F6.InF6a p →
      Equiv.Corr.CorrP p m →
        Equiv.Whole.FileOk file →
          Equiv.Whole.GlueF3.ArgcFileOk m file →
            Equiv.Whole.F6.RunHypF6 p →
              ∃ f args,
                Equiv.Whole.startL m file = Option.some (f, args) ∧
                  ∃ oV,
                    Equiv.ObsV (Equiv.Whole.runV p) oV ∧
                      Equiv.Agree (Equiv.Whole.RetRel ι) oV
                        (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.HeadlineF6.equiv_F6a ι p m file

/-- **F6a without pointer globals.** `equiv_F6a` with the additional scope premise
`NoPtrGlob6 p`: no global of `p` has a pointer leaf. LLVM2Lean starts `main`, and the runs agree at
`oracleOf6 p m file`.
Proved as `Equiv.Whole.HeadlineF6.equiv_F6a_noPtrGlob`. -/
theorem equiv_F6a_noPtrGlob
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Whole.EntryF6.NoPtrGlob6 p = Bool.true →
      Equiv.Whole.F6.InF6a p →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.F6.RunHypF6 p →
                ∃ f args,
                  Equiv.Whole.startL m file = Option.some (f, args) ∧
                    ∃ oV,
                      Equiv.ObsV (Equiv.Whole.runV p) oV ∧
                        Equiv.Agree (Equiv.Whole.RetRel ι) oV
                          (Equiv.ObsL
                            (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.HeadlineF6.equiv_F6a_noPtrGlob ι p m file

/-- **F6, with `inttoptr`.** `equiv_F6a` for every program in F6: LLVM2Lean starts `main`, and
Vellvm's run agrees with LLVM2Lean's at the oracle `oracleOf6 p m file`.
Proved as `Equiv.Whole.GlueF6FullParts.equiv_F6F`. -/
theorem equiv_F6F
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF6 p →
      Equiv.Corr.CorrP p m →
        Equiv.Whole.FileOk file →
          Equiv.Whole.GlueF3.ArgcFileOk m file →
            Equiv.Whole.F6.RunHypF6 p →
              ∃ f args,
                Equiv.Whole.startL m file = Option.some (f, args) ∧
                  ∃ oV,
                    Equiv.ObsV (Equiv.Whole.runV p) oV ∧
                      Equiv.Agree (Equiv.Whole.RetRel ι) oV
                        (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.GlueF6FullParts.equiv_F6F ι p m file

/-- **F6 with relocated heap blocks.** `equiv_F6F` with the heap clause of the run hypotheses
weakened (`RunHypF6AA`): a `malloc` whose Vellvm address is 8 modulo 16 is placed by LLVM2Lean at
another address, and no reached instruction may observe the address of such a block
(`NoRelocObs`). The runs agree at the relocating oracle `oracleOf6AA p m file`.
Proved as `Equiv.Whole.GlueF6AALeaves.equiv_F6F_aa`. -/
theorem equiv_F6F_aa
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF6 p →
      Equiv.Corr.CorrP p m →
        Equiv.Whole.FileOk file →
          Equiv.Whole.GlueF3.ArgcFileOk m file →
            Equiv.Whole.F6FullAA.RunHypF6AA p →
              ∃ f args,
                Equiv.Whole.startL m file = Option.some (f, args) ∧
                  ∃ oV,
                    Equiv.ObsV (Equiv.Whole.runV p) oV ∧
                      Equiv.Agree (Equiv.Whole.RetRel ι) oV
                        (Equiv.ObsL
                          (Equiv.Whole.runL m f args (Equiv.Whole.F6OracleAA.oracleOf6AA p m file))) :=
  Equiv.Whole.GlueF6AALeaves.equiv_F6F_aa ι p m file

/-- **F6 at any file name.** `equiv_F6F` without the premise `ArgcFileOk`: the file name need not
be `"todo"`, the one Vellvm passes, even when `main` takes `(argc, argv)`.
Proved as `Equiv.Whole.ArgvStrEq.equiv_F6F_noArgc`. -/
theorem equiv_F6F_noArgc
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF6 p →
      Equiv.Corr.CorrP p m →
        Equiv.Whole.FileOk file →
          Equiv.Whole.F6.RunHypF6 p →
            ∃ f args,
              Equiv.Whole.startL m file = Option.some (f, args) ∧
                ∃ oV,
                  Equiv.ObsV (Equiv.Whole.runV p) oV ∧
                    Equiv.Agree (Equiv.Whole.RetRel ι) oV
                      (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.ArgvStrEq.equiv_F6F_noArgc ι p m file

end F6

/-! ## F4 under fewer run hypotheses

These theorems weaken `equiv_F4`'s run hypotheses. `UBFreeL m file` says that LLVM2Lean's run of
`main` never ends in undefined behaviour at an oracle under which library calls succeed. It replaces
those clauses of `RunHypF4` where Vellvm's run fails and LLVM2Lean's is undefined; the clauses where
LLVM2Lean's run is not undefined stay, as `Kept p`. `VC m file` is a verification condition on
LLVM2Lean's side alone, equivalent to `UBFreeL m file`. -/

section ObjectiveB

/-- **F4 at more oracles.** `equiv_F4`'s premises give agreement at every oracle under which
LLVM2Lean's library calls succeed where the run makes them (`E1ok'`, with `LibOk'`), which is a
larger set of oracles than `E1ok`'s.
Proved as `Equiv.Whole.LibOkExactF4Closed.equiv_F4'`. -/
theorem equiv_F4'
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.scalarParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.GlueF4.RunHypF4 p → Equiv.Whole.E1ok' ι p m file :=
  Equiv.Whole.LibOkExactF4Closed.equiv_F4' ι p m file

/-- **The F4 prefix lock.** In `equiv_F4`'s setting (`Setting`) and with the kept premises
(`Kept`), LLVM2Lean starts `main`; every reachable `BadUB4` position makes its run end in undefined
behaviour at every `LibOk` oracle.
Proved as `Equiv.Whole.PrefixLockClose.prefixLock`. -/
theorem prefixLock
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Whole.UBFreeF4.Setting p m file →
      Equiv.Whole.UBFreeF4.Kept p →
        ∃ f args,
          Equiv.Whole.startL m file = Option.some (f, args) ∧
            ∀ (o : FVM.Orc),
              Equiv.Whole.LibOk m file o →
                ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos),
                  Equiv.Whole.GlueF4.Reach4 p F x →
                    Equiv.Whole.UBFreePrefixLockF4.BadUB4 (Equiv.Corr.lower p) F x →
                      ∃ evs why s,
                        Equiv.Whole.runL m f args o = .ret evs (.error (.ub why), s) :=
  Equiv.Whole.PrefixLockClose.prefixLock p m file

/-- **F4 from UB-freedom.** `equiv_F4` with the clauses of `RunHypF4` that make LLVM2Lean's run
undefined replaced by `UBFreeL m file` (LLVM2Lean's run of `main` has no undefined behaviour), and
the other clauses kept (`Kept p`: in-object `inbounds` offsets, bounded `alloca` and `malloc`, in-range
accesses and memory intrinsics at 64 bits, vector `alloca` ends and alignment).
Proved as `Equiv.Whole.PrefixLockClose.equiv_F4_of_ubfree`. -/
theorem equiv_F4_of_ubfree
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.scalarParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.UBFreeF4.UBFreeL m file →
                Equiv.Whole.UBFreeF4.Kept p → Equiv.Whole.E1ok ι p m file :=
  Equiv.Whole.PrefixLockClose.equiv_F4_of_ubfree ι p m file

/-- **F4 from UB-freedom, weaker kept premises.** `equiv_F4_of_ubfree` with `Kept p` replaced by
`KeptE p`. `KeptE` keeps `Kept`'s clauses, except that a padded vector `alloca` is allowed when it
is used only as the pointer of `load`s and `store`s no wider than its store size
(`AllocEndVecElem`).
Proved as `Equiv.Whole.UBFreePrefixLockF4EIo.equiv_F4E_of_ubfree`. -/
theorem equiv_F4E_of_ubfree
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.scalarParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.UBFreeF4.UBFreeL m file →
                Equiv.Whole.UBFreeF4.KeptE p → Equiv.Whole.E1ok ι p m file :=
  Equiv.Whole.UBFreePrefixLockF4EIo.equiv_F4E_of_ubfree ι p m file

/-- **F4 from UB-freedom at one oracle.** `equiv_F4_of_ubfree` with `UBFreeL m file` replaced by
facts about one run: LLVM2Lean's run at the zero oracle has no undefined behaviour (`UBFreeZ`) and
does not run out of memory (`NoOomZ`), and `p` has no `getelementptr` with `nusw` or `nuw` but
without `inbounds` (`NoWrapGep`).
Proved as `Equiv.Whole.UBFreeOracleIndepAClose.equiv_F4_of_ubfreeZ`. -/
theorem equiv_F4_of_ubfreeZ
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.scalarParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.UBFreeOracleIndep.NoWrapGep p →
                Equiv.Whole.UBFreeOracleIndep.UBFreeZ m file →
                  Equiv.Whole.UBFreeOracleIndep.NoOomZ m file →
                    Equiv.Whole.UBFreeF4.Kept p → Equiv.Whole.E1ok ι p m file :=
  Equiv.Whole.UBFreeOracleIndepAClose.equiv_F4_of_ubfreeZ ι p m file

/-- **F4 from the verification condition.** `equiv_F4_of_ubfree` with `UBFreeL m file` replaced by
the verification condition `VC m file`, a statement about LLVM2Lean's module alone.
Proved as `Equiv.Whole.UBFreeVC.equiv_F4_of_vc_of_ubfree` applied to `Equiv.Whole.UBFreeVC.vcgen_sound`
and `Equiv.Whole.PrefixLockClose.equiv_F4_of_ubfree`. -/
theorem equiv_F4_of_vc
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.scalarParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.UBFreeVC.VC m file →
                Equiv.Whole.UBFreeF4.Kept p → Equiv.Whole.E1ok ι p m file :=
  Equiv.Whole.UBFreeVC.equiv_F4_of_vc_of_ubfree Equiv.Whole.UBFreeVC.vcgen_sound
    Equiv.Whole.PrefixLockClose.equiv_F4_of_ubfree ι p m file

/-- **The verification condition is sound.** `VC m file` gives `UBFreeL m file`.
Proved as `Equiv.Whole.UBFreeVC.vcgen_sound`. -/
theorem vcgen_sound
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Whole.UBFreeVC.VC m file → Equiv.Whole.UBFreeF4.UBFreeL m file :=
  Equiv.Whole.UBFreeVC.vcgen_sound m file

/-- **The verification condition is complete.** `UBFreeL m file` gives `VC m file`, so the
restatement loses nothing.
Proved as `Equiv.Whole.UBFreeVC.vcgen_complete`. -/
theorem vcgen_complete
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Whole.UBFreeF4.UBFreeL m file → Equiv.Whole.UBFreeVC.VC m file :=
  Equiv.Whole.UBFreeVC.vcgen_complete m file

end ObjectiveB

/-! ## Aggregate and vector parameters

`equiv_F3`, `equiv_F3fr`, `equiv_F4` and `equiv_F4fr` with `scalarParamsD p` (every function
other than `main` has integer or pointer parameters) replaced by `aggParamsD p`, which also admits
parameters of aggregate and integer vector types with no pointer inside. -/

section AggParams

/-- **F3 with aggregate and vector parameters.** `equiv_F3` with `aggParamsD p` in place of
`scalarParamsD p`: the runs of `main` agree at every oracle (`E1`).
Proved as `Equiv.Whole.F3AggParams.equiv_F3_aggp`. -/
theorem equiv_F3_aggp
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF3 p →
      Equiv.Corr.CorrP p m →
        Equiv.Whole.FileOk file →
          Equiv.Whole.GlueF3.ArgcFileOk m file →
            Equiv.Corr.aggParamsD p = Bool.true →
              Equiv.Whole.GlueF3.RunHypF3 p → Equiv.Whole.E1 ι p m file :=
  Equiv.Whole.F3AggParams.equiv_F3_aggp ι p m file

/-- **F3fr with aggregate and vector parameters.** `equiv_F3fr` with `aggParamsD p` in place of
`scalarParamsD p`: the runs of `main` agree at the oracle `Orc.zero` (`E2`).
Proved as `Equiv.Whole.F3AggParams.equiv_F3fr_aggp`. -/
theorem equiv_F3fr_aggp
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF3fr p →
      Equiv.Corr.aggParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.RunHypF3fr.RunHypF3fr p → Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.F3AggParams.equiv_F3fr_aggp ι p m file

/-- **F4 with aggregate and vector parameters.** `equiv_F4` with `aggParamsD p` in place of
`scalarParamsD p`: the runs of `main` agree at every oracle under which library calls succeed
(`E1ok`).
Proved as `Equiv.Whole.F3AggParams.equiv_F4_aggp`. -/
theorem equiv_F4_aggp
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.aggParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.GlueF4.RunHypF4 p → Equiv.Whole.E1ok ι p m file :=
  Equiv.Whole.F3AggParams.equiv_F4_aggp ι p m file

/-- **F4fr with aggregate and vector parameters.** `equiv_F4fr` with `aggParamsD p` in place of
`scalarParamsD p`: the runs of `main` agree at the oracle `Orc.zero` (`E2`).
Proved as `Equiv.Whole.F3AggParams.equiv_F4fr_aggp`. -/
theorem equiv_F4fr_aggp
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4fr p →
      Equiv.Corr.aggParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.FileOk file →
            Equiv.Whole.GlueF3.ArgcFileOk m file →
              Equiv.Whole.GlueF4fr.RunHypF4fr p → Equiv.Whole.E2 ι p m file :=
  Equiv.Whole.F3AggParams.equiv_F4fr_aggp ι p m file

end AggParams

/-! ## One call of a function

These theorems compare one call of a function `f` of `p`, at index `g` in `m`, with arguments `a`
(Vellvm's) and `vs` (LLVM2Lean's), instead of the run of `main`. Vellvm's call is `interpreter_gen`
on `f` (`runVCall`), and LLVM2Lean's is `runAt {} m g vs o`. The arguments are related at every map
of the two initial memories (`ArgsRelEntry`). `E1okCall` says that the calls agree at every oracle
under which library calls succeed, with the returned values related by `CallRet`. The `_mem`
theorems add the final memories: if both calls return, an extension `μ` of the entry map `μ0`
relates the final memories (`MemRel`) and the returned values (`ValRel`). `RunHypF4Call` is
`RunHypF4` over the positions of the call's run. -/

section PerCall

/-- **Scalar parameters imply aggregate-parameter premises.** For a program `p` and function
`fn`, `scalarParamsD p` and `ScalarParamsCall fn` imply `aggParamsD p` and `ArgsCall fn`, so the
scalar per-call theorem is an instance of the aggregate-parameter form.
Proved as `Equiv.Whole.FnF4.aggp_premises_of_agg`. -/
theorem aggp_premises_of_agg
    {p : Equiv.Fragment.Prog}
    {fn : LLVM2Lean.IR.Func}
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hsc : Equiv.Whole.FnF4.ScalarParamsCall fn) :
    Equiv.Corr.aggParamsD p = Bool.true ∧ Equiv.Whole.FnF4.ArgsCall fn :=
  Equiv.Whole.FnF4.aggp_premises_of_agg hi hsc

/-- **F4 run hypotheses at a position predicate.** `RunHypF4 p` is definitionally `RunHypF4At`
over `lower p` and `main`'s reachable positions `Reach4 p`.
Proved as `Equiv.Whole.FnF4.runHypF4_eq_at`. -/
theorem runHypF4_eq_at (p : Equiv.Fragment.Prog) :
    Equiv.Whole.GlueF4.RunHypF4 p =
      Equiv.Whole.FnF4.RunHypF4At (Equiv.Corr.lower p) (Equiv.Whole.GlueF4.Reach4 p) :=
  Equiv.Whole.FnF4.runHypF4_eq_at p

/-- **Run hypotheses of a quiet call.** If every instruction of `lower p` is quiet (`quietD`) and
no reachable call position has `BadPutsByte`, then `RunHypF4Call p dt f a` holds; the other five
clauses follow from quietness.
Proved as `Equiv.Whole.FnF4RunHypNoMem.runHypF4Call_quiet`. -/
theorem runHypF4Call_quiet
    {p : Equiv.Fragment.Prog}
    (hq : Equiv.Whole.FnF4RunHypNoMem.quietD (Equiv.Corr.lower p) = Bool.true)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (f : String)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (hP : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos),
      Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.GlueF4.BadPutsByte F x) :
    Equiv.Whole.FnF4.RunHypF4Call p dt f a :=
  Equiv.Whole.FnF4RunHypNoMem.runHypF4Call_quiet hq dt f a hP

/-- **F4, one call, integer parameters.** `p` is in F4 and corresponds to `m`. `f` is defined in
`m` at index `g` and has integer parameters, an integer return type and no varargs
(`ScalarCall`), its return type is related to `dt`, and the arguments are related. Under the call's
run hypotheses, Vellvm's call and LLVM2Lean's call agree at every oracle under which library
calls succeed (`E1okCall`).
Proved as `Equiv.Whole.FnF4.equiv_F4_call`. -/
theorem equiv_F4_call
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a) :
    Equiv.Whole.FnF4.E1okCall p m dt f a vs :=
  Equiv.Whole.FnF4.equiv_F4_call p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun

/-- **F4, one call, integer parameters, final memory.** Under `equiv_F4_call`'s premises, at an
oracle `o` under which library calls succeed: if Vellvm's call ends in state `sV` with value `v` and
LLVM2Lean's call returns `w` in state `st`, then there is an entry map `μ0` at `o` and an extension
`μ` of it that relates the final memories and the returned values.
Proved as `Equiv.Whole.FnF4.equiv_F4_call_mem`. -/
theorem equiv_F4_call_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a)
    (o : FVM.Orc)
    (ho : Equiv.Whole.LibOk m "" o)
    {sV : Vellvm.Semantics.InterpretationStack.FusedS}
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hV : Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4.runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event}
    {w : LLVM2Lean.IR.Val}
    {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt { } m g vs o = FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), st)) :
    ∃ μ0,
      Equiv.Whole.FnF4.EntryMap p m o μ0 ∧
        ∃ μ, μ0.Le μ ∧ Equiv.Bridge.MemRel μ sV.fst st.mem ∧ Equiv.Bridge.ValRel μ.ι dt v w :=
  Equiv.Whole.FnF4.equiv_F4_call_mem p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun o ho hV hL

/-- **F4, one call, any return type.** `equiv_F4_call` with `ScalarParamsCall fn` in place of
`ScalarCall fn`: the parameters are integers, and the return type is any that F4 admits (an
aggregate, an integer vector, an integer or `void`).
Proved as `Equiv.Whole.FnF4.equiv_F4_call_agg`. -/
theorem equiv_F4_call_agg
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarParamsCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a) :
    Equiv.Whole.FnF4.E1okCall p m dt f a vs :=
  Equiv.Whole.FnF4.equiv_F4_call_agg p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun

/-- **F4, one call, any return type, final memory.** `equiv_F4_call_mem` with `ScalarParamsCall fn`
in place of `ScalarCall fn`.
Proved as `Equiv.Whole.FnF4.equiv_F4_call_agg_mem`. -/
theorem equiv_F4_call_agg_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarParamsCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a)
    (o : FVM.Orc)
    (ho : Equiv.Whole.LibOk m "" o)
    {sV : Vellvm.Semantics.InterpretationStack.FusedS}
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hV : Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4.runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event}
    {w : LLVM2Lean.IR.Val}
    {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt { } m g vs o = FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), st)) :
    ∃ μ0,
      Equiv.Whole.FnF4.EntryMap p m o μ0 ∧
        ∃ μ, μ0.Le μ ∧ Equiv.Bridge.MemRel μ sV.fst st.mem ∧ Equiv.Bridge.ValRel μ.ι dt v w :=
  Equiv.Whole.FnF4.equiv_F4_call_agg_mem p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun o ho hV hL

/-- **F4, one call, pointer parameters.** `equiv_F4_call` with `PtrCall fn` in place of
`ScalarCall fn` (each parameter is an integer or a pointer), and with pointer arguments that name a
block on both sides (`PtrArgsPinned`). The returned values are related at an extension of the entry
map.
Proved as `Equiv.Whole.FnF4.equiv_F4_call_ptr`. -/
theorem equiv_F4_call_ptr
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.PtrCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hpin : Equiv.Whole.FnF4.PtrArgsPinned a vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a) :
    Equiv.Whole.FnF4.E1okCall p m dt f a vs :=
  Equiv.Whole.FnF4.equiv_F4_call_ptr p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hpin hrun

/-- **F4, one call, pointer parameters, final memory.** `equiv_F4_call_mem` with `PtrCall fn` in
place of `ScalarCall fn` and pinned pointer arguments (`PtrArgsPinned`).
Proved as `Equiv.Whole.FnF4.equiv_F4_call_ptr_mem`. -/
theorem equiv_F4_call_ptr_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.PtrCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hpin : Equiv.Whole.FnF4.PtrArgsPinned a vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a)
    (o : FVM.Orc)
    (ho : Equiv.Whole.LibOk m "" o)
    {sV : Vellvm.Semantics.InterpretationStack.FusedS}
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hV : Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4.runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event}
    {w : LLVM2Lean.IR.Val}
    {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt { } m g vs o = FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), st)) :
    ∃ μ0,
      Equiv.Whole.FnF4.EntryMap p m o μ0 ∧
        ∃ μ, μ0.Le μ ∧ Equiv.Bridge.MemRel μ sV.fst st.mem ∧ Equiv.Bridge.ValRel μ.ι dt v w :=
  Equiv.Whole.FnF4.equiv_F4_call_ptr_mem p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hpin hrun o ho hV hL

/-- **F4, one call, aggregate and vector parameters.** `equiv_F4_call_agg` with `aggParamsD p` in
place of `scalarParamsD p` and `ArgsCall fn` in place of `ScalarParamsCall fn`: the parameters may
be aggregates and integer vectors, with the arguments related leaf by leaf (`ArgsRelEntry`).
Proved as `Equiv.Whole.FnF4AggParamsProof.equiv_F4_call_aggp`. -/
theorem equiv_F4_call_aggp
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.aggParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ArgsCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a) :
    Equiv.Whole.FnF4.E1okCall p m dt f a vs :=
  Equiv.Whole.FnF4AggParamsProof.equiv_F4_call_aggp p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun

/-- **F4, one call, aggregate and vector parameters, final memory.** `equiv_F4_call_agg_mem` with
`aggParamsD p` in place of `scalarParamsD p` and `ArgsCall fn` in place of `ScalarParamsCall fn`.
Proved as `Equiv.Whole.FnF4AggParamsProof.equiv_F4_call_aggp_mem`. -/
theorem equiv_F4_call_aggp_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.aggParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ArgsCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hrun : Equiv.Whole.FnF4.RunHypF4Call p dt f a)
    (o : FVM.Orc)
    (ho : Equiv.Whole.LibOk m "" o)
    {sV : Vellvm.Semantics.InterpretationStack.FusedS}
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hV : Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4.runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event}
    {w : LLVM2Lean.IR.Val}
    {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt { } m g vs o = FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), st)) :
    ∃ μ0,
      Equiv.Whole.FnF4.EntryMap p m o μ0 ∧
        ∃ μ, μ0.Le μ ∧ Equiv.Bridge.MemRel μ sV.fst st.mem ∧ Equiv.Bridge.ValRel μ.ι dt v w :=
  Equiv.Whole.FnF4AggParamsProof.equiv_F4_call_aggp_mem p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun o ho hV hL

/-- **F4, a call reached in `main`'s run, pointers into the caller's blocks.** In the setting of
`equiv_F4_of_ubfree` (`LegCtx`: its premises, an oracle `o` under which library calls succeed, and
LLVM2Lean's start of `main`) and with `UBFreeL m file`: at every reachable call site of a function
with integer or pointer parameters (`PtrCallSite`; the pointer arguments may point into the caller's
stack or heap blocks), Vellvm's call from its state `st1` has an observation `oV`, and LLVM2Lean's
call from its state `s1` agrees with it, with the returned values related at an extension of the
call-time map `μ`.
Proved as `Equiv.Whole.FnF4PtrLocalProof.equiv_F4_call_ptr_local`. -/
theorem equiv_F4_call_ptr_local
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (ws : List Equiv.Corr.FnWit)
    (o : FVM.Orc)
    (f : LLVM2Lean.IR.FnId)
    (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) :
    Equiv.Whole.PrefixLockL4.LegCtx p m file ws o f args →
      Equiv.Whole.UBFreeF4.UBFreeL m file →
        ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos) (μ : Equiv.Bridge.MemMap)
          (dt : Vellvm.Syntax.DynamicTypes.dtyp) (fv : Vellvm.Semantics.DynamicValues.dvalue)
          (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
          (st1 : Vellvm.Semantics.InterpretationStack.FusedS) (g : LLVM2Lean.IR.FnId)
          (fn : LLVM2Lean.IR.Func) (vs : List LLVM2Lean.IR.Val) (tys : List LLVM2Lean.IR.Ty)
          (s1 : LLVM2Lean.IR.St),
          Equiv.Whole.FnF4PtrLocal.PtrCallSite p m ws o F x μ dt fv a st1 g fn vs tys s1 →
            ∃ oV,
              Equiv.ObsV (Equiv.Whole.FnF4PtrLocal.runVCallAt F dt fv a st1) oV ∧
                Equiv.Agree (Equiv.Whole.FnF4.CallRet μ dt) oV
                  (Equiv.ObsL (Equiv.Whole.GlueF1.callL m o g vs tys s1)) :=
  Equiv.Whole.FnF4PtrLocalProof.equiv_F4_call_ptr_local p m file ws o f args

/-- **F4, a call reached in `main`'s run, pointers into the caller's blocks, final memory.** In
`equiv_F4_call_ptr_local`'s setting, if both calls return, an extension `μ'` of the call-time map
`μ` relates the memories after the call and the returned values: a write through a pointer into a
block of the caller is seen by the caller.
Proved as `Equiv.Whole.FnF4PtrLocalProof.equiv_F4_call_ptr_local_mem`. -/
theorem equiv_F4_call_ptr_local_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String)
    (ws : List Equiv.Corr.FnWit)
    (o : FVM.Orc)
    (f : LLVM2Lean.IR.FnId)
    (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) :
    Equiv.Whole.PrefixLockL4.LegCtx p m file ws o f args →
      Equiv.Whole.UBFreeF4.UBFreeL m file →
        ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos) (μ : Equiv.Bridge.MemMap)
          (dt : Vellvm.Syntax.DynamicTypes.dtyp) (fv : Vellvm.Semantics.DynamicValues.dvalue)
          (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
          (st1 : Vellvm.Semantics.InterpretationStack.FusedS) (g : LLVM2Lean.IR.FnId)
          (fn : LLVM2Lean.IR.Func) (vs : List LLVM2Lean.IR.Val) (tys : List LLVM2Lean.IR.Ty)
          (s1 : LLVM2Lean.IR.St),
          Equiv.Whole.FnF4PtrLocal.PtrCallSite p m ws o F x μ dt fv a st1 g fn vs tys s1 →
            ∀ (sV : Vellvm.Semantics.InterpretationStack.FusedS)
              (v : Vellvm.Semantics.DynamicValues.dvalue) (l : List LLVM2Lean.IR.Event)
              (w : LLVM2Lean.IR.Val) (s2 : LLVM2Lean.IR.St),
              Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4PtrLocal.runVCallAt F dt fv a st1) sV v →
                Equiv.Whole.GlueF1.callL m o g vs tys s1 =
                    FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), s2) →
                  ∃ μ',
                    μ.Le μ' ∧ Equiv.Bridge.MemRel μ' sV.fst s2.mem ∧ Equiv.Bridge.ValRel μ'.ι dt v w :=
  Equiv.Whole.FnF4PtrLocalProof.equiv_F4_call_ptr_local_mem p m file ws o f args

/-- **F1, one call.** `equiv_F4_call` for a program in F1 with `x3OkP p` (no use of `argv` and only
admitted pointer constants), where the only run hypothesis is that no reachable `puts` reads a
byte that is not an `i8` (`BadPutsByte`).
Proved as `Equiv.Whole.FnLower.equiv_F1_call`. -/
theorem equiv_F1_call
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF1 p)
    (hx : Equiv.FragX.x3OkP p = Bool.true)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.GlueF4.BadPutsByte F x) :
    Equiv.Whole.FnF4.E1okCall p m dt f a vs :=
  Equiv.Whole.FnLower.equiv_F1_call p m hp hx hi hc f g fn hg hfn hsc dt hdt a vs hA hP

/-- **F1, one call, final memory.** `equiv_F4_call_mem` with `equiv_F1_call`'s premises.
Proved as `Equiv.Whole.FnLower.equiv_F1_call_mem`. -/
theorem equiv_F1_call_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF1 p)
    (hx : Equiv.FragX.x3OkP p = Bool.true)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.GlueF4.BadPutsByte F x)
    (o : FVM.Orc)
    (ho : Equiv.Whole.LibOk m "" o)
    {sV : Vellvm.Semantics.InterpretationStack.FusedS}
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hV : Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4.runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event}
    {w : LLVM2Lean.IR.Val}
    {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt { } m g vs o = FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), st)) :
    ∃ μ0,
      Equiv.Whole.FnF4.EntryMap p m o μ0 ∧
        ∃ μ, μ0.Le μ ∧ Equiv.Bridge.MemRel μ sV.fst st.mem ∧ Equiv.Bridge.ValRel μ.ι dt v w :=
  Equiv.Whole.FnLower.equiv_F1_call_mem p m hp hx hi hc f g fn hg hfn hsc dt hdt a vs hA hP o ho hV hL

/-- **F2, one call.** `equiv_F1_call` for a program in F2.
Proved as `Equiv.Whole.FnLower.equiv_F2_call`. -/
theorem equiv_F2_call
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF2 p)
    (hx : Equiv.FragX.x3OkP p = Bool.true)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.GlueF4.BadPutsByte F x) :
    Equiv.Whole.FnF4.E1okCall p m dt f a vs :=
  Equiv.Whole.FnLower.equiv_F2_call p m hp hx hi hc f g fn hg hfn hsc dt hdt a vs hA hP

/-- **F2, one call, final memory.** `equiv_F4_call_mem` with `equiv_F2_call`'s premises.
Proved as `Equiv.Whole.FnLower.equiv_F2_call_mem`. -/
theorem equiv_F2_call_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF2 p)
    (hx : Equiv.FragX.x3OkP p = Bool.true)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.GlueF4.BadPutsByte F x)
    (o : FVM.Orc)
    (ho : Equiv.Whole.LibOk m "" o)
    {sV : Vellvm.Semantics.InterpretationStack.FusedS}
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hV : Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4.runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event}
    {w : LLVM2Lean.IR.Val}
    {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt { } m g vs o = FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), st)) :
    ∃ μ0,
      Equiv.Whole.FnF4.EntryMap p m o μ0 ∧
        ∃ μ, μ0.Le μ ∧ Equiv.Bridge.MemRel μ sV.fst st.mem ∧ Equiv.Bridge.ValRel μ.ι dt v w :=
  Equiv.Whole.FnLower.equiv_F2_call_mem p m hp hx hi hc f g fn hg hfn hsc dt hdt a vs hA hP o ho hV hL

/-- **F3, one call.** `equiv_F4_call` for a program in F3, with the call's run hypotheses reduced to
F3's (`RunHypF3.Bad`: no out-of-range, out-of-object or misaligned access and no oversized `alloca`)
and `BadPutsByte`.
Proved as `Equiv.Whole.FnLower.equiv_F3_call`. -/
theorem equiv_F3_call
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF3 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hB : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.RunHypF3.Bad F (Equiv.Whole.GlueF4.withLogG (Equiv.Corr.lower p) x))
    (hP : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.GlueF4.BadPutsByte F x) :
    Equiv.Whole.FnF4.E1okCall p m dt f a vs :=
  Equiv.Whole.FnLower.equiv_F3_call p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hB hP

/-- **F3, one call, final memory.** `equiv_F4_call_mem` with `equiv_F3_call`'s premises.
Proved as `Equiv.Whole.FnLower.equiv_F3_call_mem`. -/
theorem equiv_F3_call_mem
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF3 p)
    (hi : Equiv.Corr.scalarParamsD p = Bool.true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String)
    (g : LLVM2Lean.IR.FnId)
    (fn : LLVM2Lean.IR.Func)
    (hg : Equiv.Whole.FnF4.fnIdx m f = Option.some g)
    (hfn : m.funcs[g]? = Option.some fn)
    (hsc : Equiv.Whole.FnF4.ScalarCall fn)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (vs : List LLVM2Lean.IR.Val)
    (hA : Equiv.Whole.FnF4.ArgsRelEntry p m a fn.ty.params vs)
    (hB : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.RunHypF3.Bad F (Equiv.Whole.GlueF4.withLogG (Equiv.Corr.lower p) x))
    (hP : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos), Equiv.Whole.FnF4.Reach4Call p dt f a F x → ¬Equiv.Whole.GlueF4.BadPutsByte F x)
    (o : FVM.Orc)
    (ho : Equiv.Whole.LibOk m "" o)
    {sV : Vellvm.Semantics.InterpretationStack.FusedS}
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hV : Equiv.Whole.FnF4.VEndsAt (Equiv.Whole.FnF4.runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event}
    {w : LLVM2Lean.IR.Val}
    {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt { } m g vs o = FVM.T.ret l (Except.ok (LLVM2Lean.IR.Ret.ret w), st)) :
    ∃ μ0,
      Equiv.Whole.FnF4.EntryMap p m o μ0 ∧
        ∃ μ, μ0.Le μ ∧ Equiv.Bridge.MemRel μ sV.fst st.mem ∧ Equiv.Bridge.ValRel μ.ι dt v w :=
  Equiv.Whole.FnLower.equiv_F3_call_mem p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hB hP o ho hV hL

end PerCall

/-! ## The start link

`llvm2lean-run` does not run `main` directly: it links the module with a start function
(`Start.link m = .ok lm`) and runs the linked module `lm` (`runLinked`). The theorems above compare
Vellvm with LLVM2Lean's run of `main` (`runL`). These two connect that run with the linked one. -/

section StartLink

/-- **The start link.** For a program in F4 with `equiv_F4`'s premises, except that `FileOk` is
replaced by a file name the start function can pass as `argv[0]` (`StartFileOk`: no NUL byte, at
most `2^21 - 17` bytes), no
`getelementptr` with `nusw` or `nuw` but without `inbounds` (`NoWrapGep`), no global or declaration
and no definition named `__llvm2lean.…`, and no global `__libc_single_threaded` that is not
`private` or `internal`: the link succeeds, LLVM2Lean starts `main`, and at every oracle `o` under
which library calls succeed, the linked run has the same observation (`ObsSame`) as the run of
`main` at some such oracle `o'`.
Proved as `Equiv.Whole.StartLinkPieces.startLink`. -/
theorem startLink
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.scalarParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.GlueF4.RunHypF4 p →
            Equiv.Whole.StartLink.StartFileOk file →
              Equiv.Whole.UBFreeOracleIndep.NoWrapGep p →
                Equiv.Whole.GlueF3.ArgcFileOk m file →
                  Equiv.Whole.StartLinkRefusal.reservedGD p = Bool.true →
                    Equiv.Whole.StartLinkRefusal.noReservedDefs p = Bool.true →
                      Equiv.Whole.StartLinkRefusal.noLibcSingleDef p = Bool.true →
                        ∃ lm f args,
                          LLVM2Lean.IR.Start.link m = Except.ok lm ∧
                            Equiv.Whole.startL m file = Option.some (f, args) ∧
                              ∀ (o : FVM.Orc),
                                Equiv.Whole.LibOk m file o →
                                  ∃ o',
                                    Equiv.Whole.LibOk m file o' ∧
                                      Equiv.Whole.StartLink.ObsSame
                                        (Equiv.ObsL (Equiv.Whole.StartLink.runLinked m lm file o))
                                        (Equiv.ObsL (Equiv.Whole.runL m f args o')) :=
  Equiv.Whole.StartLinkPieces.startLink p m file

/-- **`E1ok` for the linked run.** Under `startLink`'s premises, `E1ok` for the run of `main` (the
conclusion of `equiv_F4`) gives `E1ok` for the linked run (`E1okLinked`): the link succeeds, and
Vellvm's observation agrees with the linked run at every oracle under which library calls succeed.
Proved as `Equiv.Whole.StartLinkE1Ok.e1okLinked`. -/
theorem e1okLinked
    (ι : Equiv.Bridge.PtrMap)
    (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module)
    (file : String) :
    Equiv.Fragment.InF4 p →
      Equiv.Corr.scalarParamsD p = Bool.true →
        Equiv.Corr.CorrP p m →
          Equiv.Whole.GlueF4.RunHypF4 p →
            Equiv.Whole.StartLink.StartFileOk file →
              Equiv.Whole.UBFreeOracleIndep.NoWrapGep p →
                Equiv.Whole.GlueF3.ArgcFileOk m file →
                  Equiv.Whole.StartLinkRefusal.reservedGD p = Bool.true →
                    Equiv.Whole.StartLinkRefusal.noReservedDefs p = Bool.true →
                      Equiv.Whole.StartLinkRefusal.noLibcSingleDef p = Bool.true →
                        Equiv.Whole.E1ok ι p m file → Equiv.Whole.StartLink.E1okLinked ι p m file :=
  Equiv.Whole.StartLinkE1Ok.e1okLinked ι p m file

end StartLink

end Equiv.Main
