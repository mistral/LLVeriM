import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs: deliberate over-approximations

Where the semantics is UB and LLVM (and llubi) is defined, by design (named deviations from the
exactness rule; docs: readings of LangRef, "Deviations that add undefined behaviour"): the allowlist
rules of `corpus/allowlist.txt` and the known incompleteness (docs: limits, "Valid programs the
semantics rejects"). The call-metadata pairs (`retDefMdRange`, `retDeclMdRange`) are UB by
composition of LangRef's texts, an llubi difference rather than an over-approximation; they stay here, where the mutant that removes the check is
killed. A mutant that removes one agrees with llubi at least as well as the semantics does, so only
these pairs can kill it (docs: fidelity, "llubi as the reference oracle"). On every UB side here
llubi returns a value; each control is defined for both. The allocator-family pairs (`freeNew`,
`deleteArray`) are `unsupported`, not UB: C++ leaves the rule open (`Libc.cxxUnsettled`).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.OverApprox

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## Allowlist rule 1: uninitialised memory is poison

(docs: readings of LangRef, "Uninitialised memory reads as poison") -/

/-- A branch on a load of an uninitialised `alloca` (llubi `--deterministic` reads 0); the control
initialises it. The message names the branch, not "uninit" (rule 1's generic regex): the corpus
needs per-file rules for such files. -/
def uninit : Pair := ⟨include_str "uninit.ub.ll", include_str "uninit.ok.ll"⟩
#guard ubWith "br on poison" uninit.ub
#guard verdict uninit.ok == .ret 1

/-- The same on `malloc`'d memory; the control uses `calloc`. -/
def uninitHeap : Pair := ⟨include_str "uninit_heap.ub.ll", include_str "uninit_heap.ok.ll"⟩
#guard ubWith "br on poison" uninitHeap.ub
#guard verdict uninitHeap.ok == .ret 1

/-- `undef` is poison (docs: readings of LangRef, "undef read as poison"): `or i32 undef, -1` is -1
in LLVM whatever the undef is. -/
def undef : Pair := ⟨include_str "undef.ub.ll", include_str "undef.ok.ll"⟩
#guard ubWith "br on poison" undef.ub
#guard verdict undef.ok == .ret 1


/-! ## Alignment over every layout

(docs: readings of LangRef, "Alignment checked over every layout") -/

/-- An `align 8` load from an `alloca` that is only `align 4`; the control's `alloca` is `align 8`.
llubi's stack slot happens to be 8-aligned. -/
def alignLayout : Pair := ⟨include_str "align_layout.ub.ll", include_str "align_layout.ok.ll"⟩
#guard ubWith "misaligned access" alignLayout.ub
#guard verdict alignLayout.ok == .ret 7

/-- The same from a global declared `align 4`. -/
def alignGlobal : Pair := ⟨include_str "align_global.ub.ll", include_str "align_global.ok.ll"⟩
#guard ubWith "misaligned access" alignGlobal.ub
#guard verdict alignGlobal.ok == .ret 7

/-- An `align 4` argument 4 bytes into a global declared `align 2` in a section (elsewhere LLVM
raises the `align` to the ABI alignment, 4, `IR.Global.blockAlign`): its `align 4` is decided on the
address this run gives it (`Mem.alignedRun`, docs: readings of LangRef, "Alignment decided on the
run's address"), 4-aligned here, so no poison; the callee's `align 4` load through it is misaligned
under some layout (`Mem.check`). It was poison under `noundef` before, UB at the call. -/
def alignAttrLayout : Pair :=
  ⟨include_str "align_attr_layout.ub.ll", include_str "align_attr_layout.ok.ll"⟩
#guard ubWith "misaligned access" alignAttrLayout.ub
#guard verdict alignAttrLayout.ok == .ret 6

/-- `byval(i32) align 8` from a 4-aligned `alloca`. The `align 8` value check is
decided on the run's address (`Mem.alignedRun`), 8-aligned here, so the copy reads the source at
alignment 8, misaligned under some layout: "misaligned access". It was the `align` that poisoned
the source (`ptrPoisonCause`) when the check was over every layout. -/
def alignByval : Pair := ⟨include_str "align_byval.ub.ll", include_str "align_byval.ok.ll"⟩
#guard ubWith "misaligned access" alignByval.ub
#guard verdict alignByval.ok == .ret 7

/-! ## Call metadata with the return attributes (`checkAttrsAll`) -/

/-- `!range` on a call to a definition that returns `noundef`: 7 is outside `[0, 1)`.
`!range` makes the call return poison ("a poison value is returned instead", `LangRef
c46feed:7852-7854`), and `noundef` on the return value makes a poison return UB (`:1728-1730`):
UB by composition (docs: attributes and operand bundles, "A call's result: one combined check"),
where llubi checks `noundef` on 7 and then applies the metadata (exit 5), an llubi difference. The
message says the metadata made the value poison. The control returns 0, inside the range. -/
def retDefMdRange : Pair :=
  ⟨include_str "ret_def_md_range.ub.ll", include_str "ret_def_md_range.ok.ll"⟩
#guard ubWith "call result violates noundef (poison from the call's metadata)" retDefMdRange.ub
#guard verdict retDefMdRange.ok == .ret 5
#guard verdict (without retDefMdRange.ub ", !range !0") == .ret 5
#guard verdict (without retDefMdRange.ub "noundef ") == .ret 5

/-- The same with a declaration's `noundef` (`puts`): UB here, `ret 5` in llubi. -/
def retDeclMdRange : Pair :=
  ⟨include_str "ret_decl_md_range.ub.ll", include_str "ret_decl_md_range.ok.ll"⟩
#guard ubWith "call result violates noundef (poison from the call's metadata)" retDeclMdRange.ub
#guard verdict retDeclMdRange.ok == .ret 5
#guard verdict (without retDeclMdRange.ub ", !range !0") == .ret 5

/-! ## Allocator families (docs: library functions, "Allocator family mismatches") -/

/-- `free` of `operator new` memory: C++ leaves open whether the default `operator new` calls
`malloc` and returns its pointer ([new.delete.single]), and C17 7.22.3.3p2 asks for a pointer
`malloc` returned: `unsupported` (`Libc.cxxUnsettled`); the control uses `operator delete`. -/
def freeNew : Pair := ⟨include_str "free_new.ub.ll", include_str "free_new.ok.ll"⟩
#guard match verdict freeNew.ub with
  | .unsupported what => (what.splitOn "another allocation family").length > 1
  | _ => false
#guard verdict freeNew.ok == .ret 3

/-- `operator delete` of `operator new[]` memory: the default `operator new[](n)` returns
`operator new(n)` ([new.delete.array]), which meets `operator delete`'s precondition on one reading
of "allocated by an earlier call" and not on the other: `unsupported` (`Libc.cxxUnsettled`); the
control uses `operator delete[]`. -/
def deleteArray : Pair := ⟨include_str "delete_array.ub.ll", include_str "delete_array.ok.ll"⟩
#guard match verdict deleteArray.ub with
  | .unsupported what => (what.splitOn "another allocation family").length > 1
  | _ => false
#guard verdict deleteArray.ok == .ret 3

end LLVM2Lean.Tests.IR.Sem.Pairs.OverApprox
