import Equiv.Corr.FragmentF4
import Equiv.FragmentXMono
import Equiv.Corr.Literal
import Equiv.Corr.ExamplesHeap

/-!
# Rule 6 for `heapNoTail`

`FragmentX.heapNoTail`, which is the last conjunct of `callX` and of `callOkD4`, refuses a `tail`
call of the declared `malloc` or `free`:
* `tailheap.ll` makes `tail` calls of `malloc` and `free` in an `alloca`-free `@main`. It is not in
  F4: neither `InF4` (on `Prog`) nor `InF4D` (on the lowered `mcfg dtyp`) holds.
* `plainheap.ll` is the same program without the two `tail` markers (control). It is in F4 on both
  sides.

The two programs differ only in the markers, so the clause alone excludes `tailheap.ll`. Without
it, `tailheap.ll` would be in F4: `callX`'s D-0021 clause admits `tail` because `@main` has no
`alloca`. Both semantics return 42 on both programs, so the clause keeps out no
difference. It is there for proof cost.

The same pair is also checked on the witness: `dfreeTailV`, which is `lib_double_free.ll`
(`ExamplesHeap.dfreeV`) with `tail` added to each call. `dfreeTailV` is not in F4, while `dfreeV`,
its `notail` twin, is in F4 (`FragmentF4Examples.inF4D_dfree`).

Every fact here is decided by the kernel.
-/

namespace Equiv.Corr.HeapNoTailExamples

open Equiv.Corr Vellvm.Syntax.LLVMAst
open Vellvm.Syntax.DynamicTypes (dtyp)

def tailP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/heap-tail/tailheap.v.ast"
def tailV : VProg := vellvm_prog% "fixtures/heap-tail/tailheap.v.ast"
def plainP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/heap-tail/plainheap.v.ast"
def plainV : VProg := vellvm_prog% "fixtures/heap-tail/plainheap.v.ast"

/-- Control: without the `tail` markers, the program is in F4 (`Prog` and lowered). -/
theorem inF4_plain : Equiv.Fragment.InF4 plainP := by decide +kernel
theorem inF4D_plain : InF4D plainV := by decide +kernel

/-- Mutation: with the `tail` markers, it is in neither. -/
theorem not_inF4_tail : ¬ Equiv.Fragment.InF4 tailP := by decide +kernel
theorem not_inF4D_tail : ¬ InF4D tailV := by decide +kernel

/-- `@main` has no `alloca`, so D-0021's clause admits its `tail` calls; `heapNoTail` is what
refuses them. -/
example : (tailV.m_definitions.map fun d => hasAllocaD d) = [false] := by decide +kernel

/-- `tail` added to a call (`HeapCallDecF4.tailCall`). -/
def tailCall : instr dtyp → instr dtyp
  | INSTR_Call f args anns obs => INSTR_Call f args (ANN_tail Tail :: anns) obs
  | i => i

/-- `lib_double_free.ll` with `tail` on each call (`dfreeTailV`). -/
def dfreeTailV : VProg :=
  let q := ExamplesHeap.dfreeV
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun ((id, i), md) => ((id, tailCall i), md) } } } }

theorem inF4D_dfree : InF4D ExamplesHeap.dfreeV := by decide +kernel
theorem not_inF4D_dfreeTail : ¬ InF4D dfreeTailV := by decide +kernel

/-! ## Rule 6 for `heapShapeD`

`callOkD4`'s `heapShapeD` (nested beside `memIntrShapeD`) reads `libDecls`' `malloc`/`free` shape on
the lowered call: `malloc` into an `IId`, `free` as `void` of one `ptr` into an `IVoid`. On `Prog`
it follows from `callX`'s `sigX` against the `declOk` prototype (`LowerF4.callX4_ft` with
`HeapSigs`), so `InF4` is unchanged. Control: `plainV` is in `InF4D` (above) and its calls pass
`heapShapeD`. Mutation: `free`'s argument retyped `i64` in the lowered program. It differs from
`plainV` in that one type only, which no other clause of `f4frD?` reads (`callOkD4` read no
prototype before this clause: `tatomD4` takes any `i64` local, and `free`'s `void`/`IVoid` passes the
result clause), so `InF4D` admitted it before and now refuses it (`#eval` of `heapShapeD` per call
gives `[true, true, true, false, true]`: only the `free` call fails). -/

/-- `free`'s argument retyped `i64` (on the `mcfg dtyp` only; no `Prog` of F4 lowers to it). -/
def freeArgI64 : instr dtyp → instr dtyp
  | INSTR_Call (.DTYPE_Base .DTYPE_Void, f) [((_, e), pa)] anns obs =>
      INSTR_Call (.DTYPE_Base .DTYPE_Void, f) [((.DTYPE_Base (.DTYPE_I 64), e), pa)] anns obs
  | i => i

def freeI64V : VProg :=
  { plainV with m_definitions := plainV.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun ((id, i), md) => ((id, freeArgI64 i), md) } } } }

theorem not_inF4D_freeI64 : ¬ InF4D freeI64V := by decide +kernel

end Equiv.Corr.HeapNoTailExamples
