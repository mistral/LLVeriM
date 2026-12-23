import Equiv.Corr.FragmentF4
import Equiv.Corr.ExamplesMemIntr
import Equiv.Corr.ExamplesF4
import Equiv.Corr.ExamplesHeap

/-!
# Instances of `bodyF4L_of_corr`

`bodyF4L_of_corr` applied to `Corr` pairs of F4, with `InF4D` decided by the kernel:
* `lib_double_free.ll` (an F4 pair; `Corr` proved in
  `ExamplesHeap`): declarations of `malloc` and `free`, a `malloc` call and two `free`s of its result
  (`declL4`, `freeOkD`);
* `bulk_cap_oob.ll` (`ExamplesMemIntr`): a call of `llvm.memset.p0.i64`, related by
  `CalleeRel.intrinsic`, so `callL4`'s intrinsic clause is exercised;
* `putscall.ll` (`ExamplesF4`): a `private constant` global and a call of the declared
  `@puts` with the global's address (`constL4`'s `.global`, `globalL4`, `declL4`).

Each instance is also proved through `body_of_corr4` with the module's `DeclsNoVarargs` decided by
the kernel (`*_nosorry`), independently of `declsBuiltin_of_corr`.

Mutation: Vellvm's `memmove.ll` (also a `Corr` pair) fails `f4frD?` (it declares the variadic
`@printf` and `@atoi`, which are not `libDecls`), so `bodyF4L_of_corr` says nothing of it.
-/

namespace Equiv.Corr.FragmentF4Examples

open Equiv.Corr Equiv.Corr.ExamplesMemIntr Equiv.Corr.ExamplesF4 Equiv.Corr.ExamplesHeap

theorem inF4D_dfree : InF4D dfreeV := by decide +kernel

theorem bodyF4L_dfree : bodyF4L dfreeM := bodyF4L_of_corr corr_dfree inF4D_dfree

theorem declsNoVarargs_dfree : DeclsNoVarargs dfreeM := by
  intro d dc h
  have hs : dfreeM.decls.size = 2 := by decide +kernel
  have hv : dfreeM.decls.toList.map (·.ty.varargs) = [false, false] := by decide +kernel
  have hd : d < 2 := by
    rcases Nat.lt_or_ge d 2 with hd | hd
    · exact hd
    · rw [Array.getElem?_eq_none (by omega)] at h; cases h
  rw [← Array.getElem?_toList] at h
  have := congrArg (·[d]?) hv
  simp only [List.getElem?_map, h, Option.map_some] at this
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simpa using this

theorem bodyF4L_dfree_nosorry : bodyF4L dfreeM := by
  have hq : f4frD? false dfreeV = true := inF4D_dfree
  exact body_of_corr4 corr_dfree declsNoVarargs_dfree (f4frD?_globalOk hq) (f4frD?_declOk hq)
    (List.all_eq_true.1 (f4frD?_defOk hq)) (f4frD?_notIntr hq) (List.all_eq_true.1 (f4frD?_argvUnused hq))

theorem inF4D_bulk : InF4D bulkV := by decide +kernel

theorem bodyF4L_bulk : bodyF4L bulkM := bodyF4L_of_corr corr_bulk inF4D_bulk

/-- The memset call of `bulk_cap_oob.ll` is LLVM2Lean's intrinsic: the instance is not vacuous. -/
example : (bulkM.funcs[0]!.blocks[0]!.insts.filterMap fun
    | .call c => some (c.callee matches .intrinsic .memset)
    | _ => none) = [true] := by
  decide +kernel

theorem bodyF4L_bulk_nosorry : bodyF4L bulkM := by
  have hq : f4frD? false bulkV = true := inF4D_bulk
  exact body_of_corr4 corr_bulk (fun d dc h => by
    have : bulkM.decls.size = 0 := by decide +kernel
    simp [Array.getElem?_eq_none (by omega : bulkM.decls.size ≤ d)] at h)
    (f4frD?_globalOk hq) (f4frD?_declOk hq)
    (List.all_eq_true.1 (f4frD?_defOk hq)) (f4frD?_notIntr hq) (List.all_eq_true.1 (f4frD?_argvUnused hq))

theorem inF4D_puts : InF4D putsV := by decide +kernel

theorem bodyF4L_puts : bodyF4L putsM := bodyF4L_of_corr corr_puts inF4D_puts

theorem declsNoVarargs_puts : DeclsNoVarargs putsM := by
  intro d dc h
  have hs : putsM.decls.size = 1 := by decide +kernel
  have hd : d = 0 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact hd
    · rw [Array.getElem?_eq_none (by omega)] at h; cases h
  subst hd
  have : putsM.decls[0]?.map (·.ty.varargs) = some false := by decide +kernel
  rw [h] at this; simpa using this

theorem bodyF4L_puts_nosorry : bodyF4L putsM := by
  have hq : f4frD? false putsV = true := inF4D_puts
  exact body_of_corr4 corr_puts declsNoVarargs_puts (f4frD?_globalOk hq) (f4frD?_declOk hq)
    (List.all_eq_true.1 (f4frD?_defOk hq)) (f4frD?_notIntr hq) (List.all_eq_true.1 (f4frD?_argvUnused hq))

/-! ### `DeclsBuiltin` instances

An `llvm.mem*` declaration is not in LLVM2Lean's `m.decls`: Corr's `keptDecls` drops intrinsic
declarations on Vellvm's side and LLVM2Lean resolves the call to `.intrinsic` (`CalleeRel.intrinsic`),
so `DeclsBuiltin` needs no intrinsic exemption. `bulk_cap_oob.ll` (a `memset` call) has no
declarations at all, and `putscall.ll`'s one declaration is the `puts` built-in. -/

theorem bulk_decls_empty : bulkM.decls.size = 0 := by decide +kernel

theorem declsBuiltin_bulk : DeclsBuiltin bulkM := by
  intro d dc h
  simp [Array.getElem?_eq_none (by rw [bulk_decls_empty]; omega : bulkM.decls.size ≤ d)] at h

theorem declsBuiltin_puts : DeclsBuiltin putsM := by
  intro d dc h
  have hs : putsM.decls.size = 1 := by decide +kernel
  have hd : d = 0 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact hd
    · rw [Array.getElem?_eq_none (by omega)] at h; cases h
  subst hd
  have : putsM.decls[0]?.map (·.builtin?) = some (some .puts) := by decide +kernel
  rw [h] at this
  exact ⟨.puts, by simpa using this, by simp⟩

/-- Mutation: a `Corr` pair outside F4. -/
theorem not_inF4D_memmove : ¬ InF4D memmoveV := by decide +kernel

/-! ### `declL4`'s `memory` clause

Instance: `lib_double_free.ll`'s `malloc` declaration (one of the 12 F4 pairs) has the default
`memory`, so `declL4` holds of it and `bodyF4L_dfree` goes through the widened clause.
Mutation: the same module with `memory(none)` on `malloc` is outside `InF4L`; `memory(none)`
met with a call site's `{}` pushes a non-`readwrite` activation. -/

theorem dfree_malloc_mem :
    dfreeM.decls[0]?.map (fun dc =>
      (dc.name, decide (dc.attrs.mem = ({} : LLVM2Lean.IR.MemEffects)),
      declL4 dc)) = some ("malloc", true, true) := by
  decide +kernel

theorem dfree_decl_mem {d : Nat} {dc : LLVM2Lean.IR.Decl} (h : dfreeM.decls[d]? = some dc) :
    dc.attrs.mem = {} :=
  decl_mem_of_inF4L ⟨bodyF4L_dfree_nosorry, by decide +kernel⟩ h

/-- `lib_double_free.ll` with `memory(none)` on the `malloc` declaration. -/
def dfreeMemNone : LLVM2Lean.IR.Module := ll_text% "declare ptr @malloc(i64) memory(none)
declare void @free(ptr)

define i32 @main() {
entry:
  %ptr = call ptr @malloc(i64 4)
  call void @free(ptr %ptr)
  call void @free(ptr %ptr)
  ret i32 0
}"

theorem dfreeMemNone_mem :
    dfreeMemNone.decls[0]?.map (fun dc =>
      (dc.name, decide (dc.attrs.mem = ({} : LLVM2Lean.IR.MemEffects)),
      declL4 dc)) = some ("malloc", false, false) := by
  decide +kernel

theorem not_inF4L_dfreeMemNone : ¬ InF4L dfreeMemNone := by decide +kernel

/-- Control: the same text without `memory(none)` is in `InF4L`. -/
def dfreeMemCtl : LLVM2Lean.IR.Module := ll_text% "declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
entry:
  %ptr = call ptr @malloc(i64 4)
  call void @free(ptr %ptr)
  call void @free(ptr %ptr)
  ret i32 0
}"

theorem inF4L_dfreeMemCtl : InF4L dfreeMemCtl := by decide +kernel

/-! ## `funcL4`'s attributes: `nofree` is admitted

`funcL4` takes F3's `inertAttrsL` (`nounwind`, `nofree`, `nosync`, `noInfer`), not `fn.attrs = {}`
because `FragmentX` is not narrowed. A `nofree` function that calls `free`
is LLVM2Lean UB and Vellvm's ordinary `free`; that case is the `free` step's, under
`RelF4`'s frame invariant. Instance: a `nofree` definition whose body has no `free`, called from
`@main`, is in `InF4L`. Mutations: `readonly` (a memory effect) or `noreturn` in place of `nofree`
is not. -/

def nofreeL : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %x) nofree {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @main() {
  %r = call i32 @f(i32 41)
  ret i32 %r
}"

def readonlyL : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %x) readonly {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @main() {
  %r = call i32 @f(i32 41)
  ret i32 %r
}"

def noreturnL : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %x) noreturn {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @main() {
  %r = call i32 @f(i32 41)
  ret i32 %r
}"

/-- The instance carries `nofree`, so the check below is not vacuous. -/
theorem nofreeL_attr : (nofreeL.funcs.any fun fn => fn.attrs.nofree) = true := by decide +kernel

theorem inF4L_nofree : InF4L nofreeL := by decide +kernel
theorem not_inF4L_readonly : ¬ InF4L readonlyL := by decide +kernel
theorem not_inF4L_noreturn : ¬ InF4L noreturnL := by decide +kernel

/-! ## `callL4`'s memory intrinsics

A lowered call of `llvm.memcpy` is `Callee.intrinsic .memcpy`, admitted by `callL4`'s intrinsic arm,
so a memcpy module is in `InF4L`. The declaration carries `immarg` on `isvolatile`, as LLVM's
intrinsic table does. LLVM2Lean's elaborator drops `immarg` (`paramAttrsDropped`), so the arguments'
`attrs = {}` clause still holds. Mutations: the same call marked `tail` (`callL4` excludes tail calls
of intrinsics), and a `nonnull` argument attribute (`callL4` requires `a.attrs = {}`). -/

def memcpyL : LLVM2Lean.IR.Module := ll_text% "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1 immarg)

define i32 @main() {
entry:
  %a = alloca [4 x i8]
  %b = alloca [4 x i8]
  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %b, i64 4, i1 false)
  ret i32 0
}"

def memcpyTailL : LLVM2Lean.IR.Module := ll_text% "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1 immarg)

define i32 @main() {
entry:
  %a = alloca [4 x i8]
  %b = alloca [4 x i8]
  tail call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %b, i64 4, i1 false)
  ret i32 0
}"

def memcpyNonnullL : LLVM2Lean.IR.Module := ll_text% "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1 immarg)

define i32 @main() {
entry:
  %a = alloca [4 x i8]
  %b = alloca [4 x i8]
  call void @llvm.memcpy.p0.p0.i64(ptr nonnull %a, ptr %b, i64 4, i1 false)
  ret i32 0
}"

theorem inF4L_memcpy : InF4L memcpyL := by decide +kernel
theorem not_inF4L_memcpyTail : ¬ InF4L memcpyTailL := by decide +kernel
theorem not_inF4L_memcpyNonnull : ¬ InF4L memcpyNonnullL := by decide +kernel

end Equiv.Corr.FragmentF4Examples
