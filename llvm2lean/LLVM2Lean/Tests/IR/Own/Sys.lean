import LLVM2Lean.IR.Own.Sys

/-!
# Tests of the POSIX entry's contracts: kernel objects as owned resources

* **A free descriptor's lookup**: from a state whose descriptor table has no slot `3` (the slots
  read past their end as free), the lookup section of `write(3, …)` fails with `EBADF` (9) and
  leaves the state as it was (`run_runSection_lookup_free`).
* **An owned kernel object's cell is the state's** (`osPt_contents`): owning the table's cell at
  any fraction, beside any frame, reads the state's table.
-/

namespace LLVM2Lean.IR.Own.Tests.Sys

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open scoped FVM.Memory.Product

section
variable [Who]

/-- `write(3, buf, 5)` on a table with no slot 3: the lookup fails with `EBADF`, in one section,
and the state is unchanged. -/
example (cfg : SemCfg) (buf : Val) (o : Orc) (s : St) (h : s.os.slots = []) :
    (Sys.runSection cfg (.descriptor (.lookup 3 (.write buf 5))) : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨9⟩)), s) :=
  run_runSection_lookup_free cfg 3 _ o s (by simp [OS.State.slotAt, h])

/-- The same failure for `read`, `lseek` and `fstat`: the lookup does not depend on the call. -/
example (cfg : SemCfg) (buf : Val) (o : Orc) (s : St) (h : s.os.slotAt 7 = .free) :
    (Sys.runSection cfg (.descriptor (.lookup 7 (.read buf 1))) : M Sys.Ret).run o s =
        .ret [] (.ok (.done (.error ⟨9⟩)), s) ∧
      (Sys.runSection cfg (.descriptor (.lookup 7 (.lseek 0 0))) : M Sys.Ret).run o s =
        .ret [] (.ok (.done (.error ⟨9⟩)), s) ∧
      (Sys.runSection cfg (.descriptor (.lookup 7 (.fstat buf))) : M Sys.Ret).run o s =
        .ret [] (.ok (.done (.error ⟨9⟩)), s) :=
  ⟨run_runSection_lookup_free cfg 7 _ o s h, run_runSection_lookup_free cfg 7 _ o s h,
    run_runSection_lookup_free cfg 7 _ o s h⟩

end

/-- Owning the table's cell at half, beside a frame, reads the state's table. -/
example (s : St) (R F : OProp) (c : OS.Contents PosixExt)
    (h : own (R ∗ (osPt .table Perm.half c ∗ F)) (stOsL.get s)) :
    s.os.contents? .table = some c :=
  osPt_contents h

end LLVM2Lean.IR.Own.Tests.Sys
