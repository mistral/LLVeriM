import LLVM2Lean.IR.Progress.AliasMd
import LLVM2Lean.IR.Concurrency.Label
import LLVM2Lean.Frontend.Elab

/-!
# Tests for `IR/AliasMd/Rec.lean`: what a step records

* **Footprints**: `AALoc.of q t` has the bytes of the byte binding's `AccLoc.of q t`.
* **Statements** (`stmtAccs`, operands read by a fixed evaluator): a tagged `load` reads its type's
  bytes, a tagged `store` writes them; a constant-flagged access also fires `constTag`; a tagged
  `atomicrmw` or `cmpxchg` is an access of a call and fires `callTag`; `llvm.memcpy` reads and
  writes its length's bytes, `llvm.memset` writes them; a tagged call of a definition fires
  `callTag` and records no access; an unjudged kind fires at every execution, a
  `!tbaa.struct` copy with gaps as a terminal trigger; a pointer operand that is not a pointer with
  provenance gives `unresolved` instead of an access; a statement without a tag records no access.
* **Runs** (the executable machine from `@main` at the zero oracle, its records folded as the
  interpreter folds them): a store to a global through a constant operand, then a tagged
  `llvm.memcpy` from the global to an `alloca`, then a load of the `alloca`. With the store's and
  the copy's tags `noalias`, the copy's source bytes make four violations at the copy's position;
  with them aliasing, none; the copy's destination is a fresh block, so the load's tag never meets
  the store's. A constant flag on the load fires one trigger; a `!tbaa.struct` with gaps on the
  copy, one terminal trigger.
-/

namespace LLVM2Lean.Tests.IR.AliasMd.Rec

open LLVM2Lean FVM LLVM2Lean.IR

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## Footprints -/

example (q : Ptr) (t : Ty) :
    (AccLoc.of q t).blk = (AALoc.of q t).blk ∧ (AccLoc.of q t).off = (AALoc.of q t).off ∧
      (AccLoc.of q t).size = (AALoc.of q t).size := ⟨rfl, rfl, rfl⟩

example : (AALoc.of ⟨5, 8, []⟩ (.int 32)).offs = [8, 9, 10, 11] := by decide

/-! ## Statements -/

/-- Local 0 is a pointer to block 5 at offset 8, local 1 to block 6 at 0, local 2 is the length
16, local 3 is poison. -/
def ev : Opd → Option Val
  | .loc 0 => some (.ptr (.val ⟨5, 8, []⟩))
  | .loc 1 => some (.ptr (.val ⟨6, 0, []⟩))
  | .loc 2 => some (.int 64 (.val 16))
  | .loc 3 => some (.ptr .poison)
  | _ => none

def i32 : Ty := .int 32
def tg : AAMd := { tbaa := some (.tag 4) }

example : stmtAccs ev tg (.inl (.load i32 (.loc 0) 4 false)) =
    ([⟨⟨5, 8, 4⟩, .tag 4, false, false⟩], []) := by decide

example : stmtAccs ev tg (.inl (.store i32 (.const (.int 32 1)) (.loc 0) 4 false)) =
    ([⟨⟨5, 8, 4⟩, .tag 4, true, false⟩], []) := by decide

example : stmtAccs ev { tg with const := true } (.inl (.load i32 (.loc 0) 4 false)) =
    ([⟨⟨5, 8, 4⟩, .tag 4, false, false⟩], [.kind .constTag]) := by decide

example : stmtAccs ev tg (.inl (.atomicrmw .add i32 (.loc 0) (.const (.int 32 1)) 4 false
      ⟨.seqCst, .system⟩)) =
    ([⟨⟨5, 8, 4⟩, .tag 4, true, true⟩], [.kind .callTag]) := by decide

example : stmtAccs ev tg (.inl (.cmpxchg i32 (.loc 0) (.const (.int 32 1)) (.const (.int 32 2)) 4
      false false .seqCst .seqCst .system)) =
    ([⟨⟨5, 8, 4⟩, .tag 4, true, true⟩], [.kind .callTag]) := by decide

/-- `call void @llvm.memcpy(ptr %0, ptr %1, i64 %2, i1 false)`, or another intrinsic. -/
def bulk (i : Intrinsic) : Call :=
  { callee := .intrinsic i, fty := ⟨[.ptr, .ptr, .int 64, .int 1], .void, false⟩,
    args := [⟨.ptr, .loc 0, {}⟩, ⟨.ptr, .loc 1, {}⟩, ⟨.int 64, .loc 2, {}⟩,
      ⟨.int 1, .const (.int 1 0), {}⟩] }

example : stmtAccs ev tg (.inl (.call (bulk .memcpy))) =
    ([⟨⟨5, 8, 16⟩, .tag 4, true, true⟩, ⟨⟨6, 0, 16⟩, .tag 4, false, true⟩], []) := by decide

example : stmtAccs ev tg (.inl (.call (bulk .memmove))) =
    ([⟨⟨5, 8, 16⟩, .tag 4, true, true⟩, ⟨⟨6, 0, 16⟩, .tag 4, false, true⟩], []) := by decide

example : stmtAccs ev tg (.inl (.call { (bulk .memset) with
      args := [⟨.ptr, .loc 0, {}⟩, ⟨.int 8, .const (.int 8 0), {}⟩, ⟨.int 64, .loc 2, {}⟩,
        ⟨.int 1, .const (.int 1 0), {}⟩] })) =
    ([⟨⟨5, 8, 16⟩, .tag 4, true, true⟩], []) := by decide

/-- `call void @f()`, `@f` the definition 0. -/
def callF : Call := { callee := .defined 0, fty := ⟨[], .void, false⟩, args := [] }

/-- A tagged call of a definition: a trigger, no access. -/
example : stmtAccs ev tg (.inl (.call callF)) = ([], [.kind .callTag]) := by decide

/-- A tagged `invoke`: a trigger. -/
example : stmtAccs ev tg (.inr (.invoke callF ⟨0, []⟩ ⟨1, []⟩)) = ([], [.kind .callTag]) := by
  decide

/-- Unjudged kinds fire whatever the statement; a copy with `!tbaa.struct` gaps is terminal. -/
example : stmtAccs ev { unjudged := [.scoped, .tbaaStruct true] } (.inl (.call (bulk .memcpy))) =
    ([], [.kind .scoped, .kind (.tbaaStruct true)]) := by decide

example : (AATrig.kind (.tbaaStruct true)).terminal = true ∧
    (AATrig.kind (.tbaaStruct false)).terminal = false ∧
    (AATrig.kind .scoped).terminal = false := by decide

/-- A poison pointer operand: `unresolved`, not a silent skip. -/
example : stmtAccs ev tg (.inl (.load i32 (.loc 3) 4 false)) = ([], [.unresolved]) := by decide

/-- A tag on a statement that accesses nothing: `unresolved`. -/
example : stmtAccs ev tg (.inl (.freeze i32 (.loc 0))) = ([], [.unresolved]) := by decide

/-- No tag: no access. -/
example : stmtAccs ev { unjudged := [.accessGroup] } (.inl (.load i32 (.loc 0) 4 false)) =
    ([], [.kind .accessGroup]) := by decide

/-! ## Runs -/

/-- `@g` gets a store through a constant operand (position `(0, 0, 1)`), then a copy of its 8
bytes into an `alloca` (`(0, 0, 2)`), then a load of the `alloca` (`(0, 0, 3)`). -/
def src : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global [2 x i32] zeroinitializer, align 4
define i32 @main() {
entry:
  %a = alloca [2 x i32], align 4
  store i32 1, ptr @g, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr @g, i64 8, i1 false)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
"

/-- The violations of the run of `@main` at the zero oracle under table `T`, folded as the
interpreter folds them (the tap sees each configuration before its step); `none` if the run does
not return. -/
def viols (T : AATable) (fuel : Nat := 1000) : Option (List AAViol) := do
  let m ← (Frontend.elaborateText src).toOption
  let some f := m.funcs.findIdx? (·.name == "main") | none
  match Exec.run SemCfg.exact m (Exec.callSetup m f []) Orc.zero
      (fun (h : AAState) x _ => h.step T (AARec.of T m Orc.zero x)) fuel {} with
  | (.done _ (.ok _, _), h) => some h.viol
  | _ => none

/-- The store tagged `!1`, the copy `!2`, the load `!3`; `na` the `noalias` pairs. -/
def tbl (na : List (Nat × Nat)) (load : AAMd := { tbaa := some (.tag 3) })
    (copy : AAMd := { tbaa := some (.tag 2) }) : AATable :=
  { tags := [1, 2, 3], noaliasPairs := na,
    stmts := [((0, 0, 1), { tbaa := some (.tag 1) }), ((0, 0, 2), copy), ((0, 0, 3), load)] }

-- The copy's source bytes `0..3` were written with `!1`: four violations at the copy.
#guard match viols (tbl [(1, 2)]) with
  | some vs => vs.length == 4 && vs.all fun v => v.pos == (0, 0, 2) && match v.what with
    | .pair _ _ (.tag 1) (.tag 2) .noalias => true
    | _ => false
  | none => false

-- Aliasing tags: none.
#guard viols (tbl []) == some []

-- The load meets only the copy's tag on the `alloca`: `noalias` with the store's changes
-- nothing.
#guard viols (tbl [(1, 3)]) == some []

-- The load and the copy `noalias`: four violations at the load, on the copy's destination.
#guard match viols (tbl [(2, 3)]) with
  | some vs => vs.length == 4 && vs.all (·.pos == (0, 0, 3))
  | none => false

-- A constant flag on the load: one trigger.
#guard viols (tbl [] (load := { tbaa := some (.tag 3), const := true })) ==
  some [⟨(0, 0, 3), .trig (.kind .constTag)⟩]

-- `!tbaa.struct` with gaps on the copy (and no `!tbaa`): one terminal trigger.
#guard match viols (tbl [] (copy := { unjudged := [.tbaaStruct true] })) with
  | some [⟨(0, 0, 2), .trig t⟩] => t.terminal
  | _ => false

end LLVM2Lean.Tests.IR.AliasMd.Rec
