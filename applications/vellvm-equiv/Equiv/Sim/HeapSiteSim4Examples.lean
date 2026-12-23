import Equiv.Sim.MallocSim4
import Equiv.Sim.CodeSim4Examples
import Equiv.Ops.HeapCallSiteExamples
import Equiv.Corr.FragmentF4DecExamples

/-!
# The call-site premises of `mallocCall_sim4` and `freeCall_sim4` (rule 6)

* `mallocCallOk` holds on `mallocsmall.ll`'s `%p = call ptr @malloc(i64 4)`, lowered to `dtyp`
  (`mallocCallOk_small`). Mutations: `malloc(i64 0)` (`mallocCallOk_zero`), the same call with a
  `noundef` argument attribute (`mallocCallOk_noundef`) and as a `tail` call
  (`mallocCallOk_tail`; tail heap calls are outside F4).
* `freeCallOk` holds on `call void @free(ptr %p)` (`freeCallOk_p`). Mutation: with a constant
  argument (`freeCallOk_null`).
* `hdecl`'s first conjunct, `EnvPlain`, holds for the record a `nounwind nosync` declaration
  elaborates to (`declAttrs_inert`, through `FreeSim4.fnAttrRel_env_plain`).
  Mutations: `noreturn` is related to a record that is not `EnvPlain` (`declAttrs_noreturn`), and
  `nofree` to one that is `EnvPlain` but breaks `freeCall_sim4`'s `nofree = false`
  (`declAttrs_nofree`).
-/

namespace Equiv.Sim.HeapSiteSim4Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Sim.CodeSim4.Examples (i64)

set_option autoImplicit false

/-- `4`, as in `mallocsmall.ll`. -/
abbrev n4 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil))
/-- `0`. -/
abbrev n0 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))

/-- `%p = call ptr @malloc(i64 n)` with argument attributes `pa` and annotations `anns`. -/
def mallocI (n : int_syntax) (pa : List param_attr) (anns : List (annotation dtyp)) :
    instr_id × instr dtyp :=
  (.IId (.Name (string.ofString "p")),
    .INSTR_Call (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
      [((i64, .EXP_Integer n), pa)] anns [])

/-- **Instance**: `mallocsmall.ll`'s call. -/
theorem mallocCallOk_small : MallocSim4.mallocCallOk (mallocI n4 [] []) = true := by decide +kernel

/-- **Mutation**: `malloc(i64 0)` (outside F4: `FragX.libArgsOk`). -/
theorem mallocCallOk_zero : MallocSim4.mallocCallOk (mallocI n0 [] []) = false := by decide +kernel

/-- **Instance**: `malloc(i64 2^64+16)`, whose `i64` value is `16`: the site takes the wrapped
literal, as `libArgsOkD` does. -/
theorem mallocCallOk_two64p16 :
    MallocSim4.mallocCallOk (mallocI Equiv.Corr.FragmentF4DecExamples.two64p16 [] []) = true := by
  decide +kernel

/-- **Mutation**: `malloc(i64 2^64)`, which wraps to `0`. -/
theorem mallocCallOk_two64 :
    MallocSim4.mallocCallOk (mallocI Equiv.Corr.FragmentF4DecExamples.two64 [] []) = false := by
  decide +kernel

/-- **Instance**: an `immarg` argument from `declare ptr @malloc(i64 immarg)`. -/
theorem mallocCallOk_immarg :
    MallocSim4.mallocCallOk (mallocI n4 [.PARAMATTR_Immarg] []) = true := by decide +kernel

/-- **Mutation**: an argument attribute other than `immarg`. -/
theorem mallocCallOk_noundef :
    MallocSim4.mallocCallOk (mallocI n4 [.PARAMATTR_Noundef] []) = false := by decide +kernel

/-- **Mutation**: a `tail` call (`stage2/ub_use_after_free.O1.ll`'s shape): `memIntrAnnOk` admits
only `notail`. -/
theorem mallocCallOk_tail : MallocSim4.mallocCallOk (mallocI n4 [] [.ANN_tail .Tail]) = false := by
  decide +kernel

/-- `call void @free(ptr a)`. -/
def freeI (a : exp dtyp) : instr_id × instr dtyp :=
  (.IVoid 0, .INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name (string.ofString "free"))))
    [((.DTYPE_Base .DTYPE_Pointer, a), [])] [] [])

/-- **Instance**: `free(%p)`. -/
theorem freeCallOk_p :
    FreeSim4.freeCallOk (freeI (.EXP_Ident (.ID_Local (.Name (string.ofString "p"))))) = true := by
  decide +kernel

/-- **Mutation**: `free(null)` is not a free of a local (it is `freeSite_null_close`'s case). -/
theorem freeCallOk_null : FreeSim4.freeCallOk (freeI .EXP_Null) = false := by decide +kernel

/-- **Instance**: `declare … @malloc(i64) nounwind nosync`'s record is `EnvPlain`. -/
theorem declAttrs_inert :
    Equiv.Corr.FnAttrRel .env true [.FNATTR_Nounwind, .FNATTR_Nosync] { nounwind := true, nosync := true } ∧
    Equiv.Ops.HeapSite.EnvPlain { nounwind := true, nosync := true } :=
  have h : Equiv.Corr.FnAttrRel .env true [.FNATTR_Nounwind, .FNATTR_Nosync]
      { nounwind := true, nosync := true } := by decide +kernel
  ⟨h, FreeSim4.fnAttrRel_env_plain h (by decide)⟩

/-- **Mutation**: `noreturn` (not inert) is related to a record that is not `EnvPlain`. -/
theorem declAttrs_noreturn :
    Equiv.Corr.FnAttrRel .env true [.FNATTR_Noreturn] { noreturn := true } ∧
    ¬ Equiv.Ops.HeapSite.EnvPlain { noreturn := true } :=
  ⟨by decide +kernel, fun h => absurd h.noreturn (by decide)⟩

/-- **Mutation** for `free`: `nofree` is inert and `EnvPlain`, but breaks `freeCall_sim4`'s
`dc.attrs.nofree = false` (D-0023; `HeapCallCloseExamples.free_hff_nofree_mut`). -/
theorem declAttrs_nofree :
    Equiv.Corr.FnAttrRel .env true [.FNATTR_Nofree] { nofree := true } ∧
    Equiv.Ops.HeapSite.EnvPlain { nofree := true } ∧
    ({ nofree := true } : LLVM2Lean.IR.FnAttrs).nofree ≠ false :=
  have h : Equiv.Corr.FnAttrRel .env true [.FNATTR_Nofree] { nofree := true } := by decide +kernel
  ⟨h, FreeSim4.fnAttrRel_env_plain h (by decide), by decide⟩

end Equiv.Sim.HeapSiteSim4Examples

/-! ## `freeSite_core4`'s `hr` (rule 6)

`hr : s.mem.free .malloc (.val (blockPtr b addr base)) = .ok m'` on the memory after `malloc(16)`
(`HeapExamples.malloc16L`, block 1 at address 8): the instance frees the root `blockPtr 1 8 8`
(`free16_ok`); the mutations free the interior pointer `blockPtr 1 9 8` and free the root twice.
Both make `Mem.free` fail, so `hr` cannot be dropped. -/

namespace Equiv.Sim.HeapSiteSim4Examples.FreeHr
open LLVM2Lean.IR
open Equiv.Ops (blockPtr)
open Equiv.Ops.HeapCallExecExamples (s1 q1)

/-- **Instance**: the free of `malloc`'s root succeeds (`hr` holds). -/
theorem free_root_ok : ∃ m', s1.mem.free .malloc (.val q1) = .ok m' :=
  Equiv.Ops.HeapCallSiteExamples.free16_ok

/-- **Mutation**: a free of `root + 1` fails (`hr` false for every `m'`). -/
theorem free_interior_fails :
    (s1.mem.free .malloc (.val (blockPtr 1 (Z.ofInt 9) (Z.ofInt 8)))).toOption.isSome = false := by
  decide +kernel

/-- **Mutation**: a double free fails: the second `free` of the root after the first. -/
theorem free_double_fails :
    ((s1.mem.free .malloc (.val q1)).toOption.bind
      (fun m' => (m'.free .malloc (.val q1)).toOption)).isSome = false := by
  decide +kernel

end Equiv.Sim.HeapSiteSim4Examples.FreeHr
