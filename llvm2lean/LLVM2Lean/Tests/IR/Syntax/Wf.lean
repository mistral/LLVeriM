import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.Tests.IR.Syntax.Ast

/-!
# Tests for `LLVM2Lean.IR.Syntax.Wf`

The three modules of `LLVM2Lean.Tests.IR.Syntax.Ast` and a function using every instruction kind are
accepted; each mutant is rejected with the expected diagnostic.
-/

namespace LLVM2Lean.Tests.IR.Syntax.Wf
open FVM
open LLVM2Lean.IR LLVM2Lean.Tests.IR.Syntax.Ast

/-- The checker rejects `m` with a message containing `needle`. -/
def rejects (m : Module) (needle : String) : Bool :=
  match m.wf with
  | .error e => (e.splitOn needle).length > 1
  | .ok _ => false

/-- Replace block `l` of the only function of `m`. -/
def mutBlock (m : Module) (l : Label) (f : Block → Block) : Module :=
  { m with funcs := m.funcs.modify 0 fun fn => { fn with blocks := fn.blocks.modify l f } }

/-! ## Accepted -/

#guard sumM.check
#guard diamondM.check
#guard guardedM.check
#guard sumF.endCtx 2 = #[.int 32, .int 32, .int 32, .int 1, .int 32, .int 32]
#guard sumF.inCtx 3 = #[.int 32, .int 32, .int 32, .int 1]
#guard diamondF.inCtx 3 = #[.int 1, .int 32, .int 32]

/-- Every instruction kind, an intrinsic call with an immediate argument, value metadata and a
`switch`:
```
bb0(n : i32):
  %1  = alloca [4 x i32], i64 1, align 4
  %2  = getelementptr inbounds [4 x i32], ptr %1, i64 0, i64 2
  %3  = store i32 %n, ptr %2, align 4                                  ; void slot
  %4  = load i32, ptr %2, align 4, !range [0, 100)
  %5  = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %4, i32 1)
  %6  = extractvalue { i32, i1 } %5, 0
  %7  = extractvalue { i32, i1 } %5, 1
  %8  = freeze i32 %6
  %9  = zext nneg i32 %8 to i64
  %10 = trunc nuw i64 %9 to i32
  %11 = insertelement <4 x i32> poison, i32 %10, i32 0
  %12 = shufflevector <4 x i32> %11, <4 x i32> poison, <2 x i32> <0, poison>
  %13 = extractelement <2 x i32> %12, i64 1
  %14 = select i1 %7, i32 0, i32 %13
  %15 = call void @llvm.memset.p0.i64(ptr %1, i8 0, i64 16, i1 false)
  %16 = icmp samesign ult i32 %14, %n
  %17 = insertvalue { i32, i1 } %5, i1 %16, 1
  %18 = or disjoint i32 %14, 1
  %19 = ptrtoint ptr %2 to i64
  switch i32 %18, bb1 [3: bb2]
bb1: ret %14
bb2: ret 0
``` -/
def memF : Func :=
  let i32 : Ty := .int 32
  let pair : Ty := .struct false [i32, .int 1]
  { name := "mem", ty := { params := [i32], ret := i32 }
    blocks := #[
      { idom := none, inherit := 0, params := [i32]
        insts := [
          .alloca (.arr 4 i32) 64 (lit 64 1) 4,
          .gep { inbounds := true } (.arr 4 i32) (.loc 1) [(64, lit 64 0), (64, lit 64 2)],
          .store i32 (.loc 0) (.loc 2) 4 false,
          .load i32 (.loc 2) 4 false { range := some [(0, 100)] },
          .call { callee := .intrinsic .saddWithOverflow, fty := { params := [i32, i32], ret := pair }
                  args := [{ ty := i32, val := .loc 4 }, { ty := i32, val := lit 32 1 }] },
          .extractValue pair (.loc 5) [0],
          .extractValue pair (.loc 5) [1],
          .freeze i32 (.loc 6),
          .cast .zext { nneg := true } i32 (.int 64) (.loc 8),
          .cast .trunc { nuw := true } (.int 64) i32 (.loc 9),
          .insertElement (.vec 4 i32) (.const (.poison (.vec 4 i32))) (.loc 10) 32 (lit 32 0),
          .shuffleVector (.vec 4 i32) (.loc 11) (.const (.poison (.vec 4 i32))) [some 0, none],
          .extractElement (.vec 2 i32) (.loc 12) 64 (lit 64 1),
          .select (.int 1) i32 (.loc 7) (lit 32 0) (.loc 13),
          .call { callee := .intrinsic .memset
                  fty := { params := [.ptr, .int 8, .int 64, .int 1], ret := .void }
                  args := [{ ty := .ptr, val := .loc 1 }, { ty := .int 8, val := lit 8 0 },
                           { ty := .int 64, val := lit 64 16 }, { ty := .int 1, val := lit 1 0 }] },
          .icmp .ult true i32 (.loc 14) (.loc 0),
          .insertValue pair (.loc 5) (.int 1) (.loc 16) [1],
          .bin .or { disjoint := true } 32 (.loc 14) (lit 32 1),
          .cast .ptrtoint {} .ptr (.int 64) (.loc 2)]
        term := .switch 32 (.loc 18) ⟨1, []⟩ [(3, ⟨2, []⟩)] },
      { idom := some 0, inherit := 20, params := [], insts := [], term := .ret (some (.loc 14)) },
      { idom := some 0, inherit := 20, params := [], insts := [], term := .ret (some (lit 32 0)) }] }

def memM : Module := { funcs := #[memF] }

#guard memM.check
#guard (memF.endCtx 0).size = 20
#guard (memF.endCtx 0)[3]? = some .void

/-- `musttail` self-call followed by a `ret` of its result, and an `indirectbr` through a
`blockaddress`. -/
def tailF : Func :=
  { name := "tail", ty := { params := [.int 32], ret := .int 32 }
    blocks := #[
      { idom := none, inherit := 0, params := [.int 32], insts := []
        term := .indirectbr (.const (.blockaddr 0 1)) [⟨1, [.loc 0]⟩, ⟨2, []⟩] },
      { idom := some 0, inherit := 1, params := [.int 32]
        insts := [.call { callee := .defined 0, fty := { params := [.int 32], ret := .int 32 }
                          args := [{ ty := .int 32, val := .loc 1 }], tail := .musttail }]
        term := .ret (some (.loc 2)) },
      { idom := some 0, inherit := 1, params := [], insts := [], term := .ret (some (.loc 0)) }] }

def tailM : Module := { funcs := #[tailF] }

#guard tailM.check

/-! ## Rejected: scope -/

-- `ret` of a level beyond the scope of `bb3` (which has 4 values).
#guard rejects (mutBlock sumM 3 fun b => { b with term := .ret (some (.loc 7)) }) "out of scope"
-- `bb2` of the diamond reads `bb1`'s result: `bb1` does not dominate `bb2`.
#guard rejects (mutBlock diamondM 2 fun b => { b with term := .br ⟨3, [.loc 4]⟩ }) "out of scope"
-- An instruction reads its own result.
#guard rejects (mutBlock sumM 2 fun b => { b with insts := [.bin .add {} 32 (.loc 4) (lit 32 1)] ++ b.insts.drop 1 })
  "out of scope"

/-! ## Rejected: arity -/

#guard rejects (mutBlock sumM 0 fun b => { b with term := .br ⟨1, [lit 32 0]⟩ }) "passes 1 values"
#guard rejects (mutBlock guardedM 0 fun b => { b with term := (.invoke
    { callee := .external 0, fty := mayThrow.ty, args := [] } ⟨1, [.loc 1]⟩ ⟨2, []⟩) })
  "call has 0 arguments"
#guard rejects (mutBlock guardedM 0 fun b => { b with term := (.invoke
    { callee := .external 0, fty := { params := [.int 64], ret := .int 32 }
      args := [{ ty := .int 64, val := lit 64 0 }] } ⟨1, [.loc 1]⟩ ⟨2, []⟩) })
  "call type differs"

/-! ## Rejected: types -/

-- `add i32` on the `i1` comparison result.
#guard rejects (mutBlock sumM 2 fun b => { b with insts := [.bin .add {} 32 (.loc 3) (lit 32 1)] ++ b.insts.drop 1 })
  "has type"
-- A phi value of the wrong width.
#guard rejects (mutBlock sumM 0 fun b => { b with term := .br ⟨1, [lit 64 0, lit 32 0]⟩ }) "not of type"
-- `ret` of a value of the wrong type, and `ret void` in an `i32` function.
#guard rejects (mutBlock sumM 3 fun b => { b with term := .ret (some (.loc 3)) }) "has type"
#guard rejects (mutBlock sumM 3 fun b => { b with term := .ret none }) "ret does not match"
-- Switch on `i8` with an `i32` condition.
#guard rejects (mutBlock memM 0 fun b => { b with term := .switch 8 (.loc 18) ⟨1, []⟩ [] }) "has type"
-- Branch on an `i32`.
#guard rejects (mutBlock sumM 1 fun b => { b with term := .condBr (.loc 0) ⟨2, []⟩ ⟨3, []⟩ }) "has type"
-- Reading the `void` slot of a `store`.
#guard rejects (mutBlock memM 1 fun b => { b with term := .ret (some (.loc 3)) }) "has type"
-- An `extractvalue` path that does not exist.
#guard rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 5 (.extractValue (.struct false [.int 32, .int 1]) (.loc 5) [2]) })
  "extractvalue path"
-- A `zext` that narrows.
#guard rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 8 (.cast .zext {} (.int 32) (.int 16) (.loc 8)) })
  "illegal"
-- An intrinsic at the wrong type, and a non-literal immediate argument.
#guard rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 4 (.call
    { callee := .intrinsic .saddWithOverflow, fty := { params := [.int 32, .int 32], ret := .int 32 }
      args := [{ ty := .int 32, val := .loc 4 }, { ty := .int 32, val := lit 32 1 }] }) })
  "intrinsic"
#guard rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 14 (.call
    { callee := .intrinsic .memset, fty := { params := [.ptr, .int 8, .int 64, .int 1], ret := .void }
      args := [{ ty := .ptr, val := .loc 1 }, { ty := .int 8, val := lit 8 0 },
               { ty := .int 64, val := lit 64 16 }, { ty := .int 1, val := .loc 7 }] }) })
  "immediate argument"
-- `!nonnull` on an integer load.
#guard rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 3 (.load (.int 32) (.loc 2) 4 false { nonnull := true }) })
  "metadata"

/-! ## Rejected: flags -/

#guard rejects (mutBlock sumM 2 fun b => { b with insts := [.bin .add { exact := true } 32 (.loc 1) (lit 32 1)] ++ b.insts.drop 1 })
  "not allowed on"
#guard rejects (mutBlock sumM 2 fun b => { b with insts := [.bin .add { disjoint := true } 32 (.loc 1) (lit 32 1)] ++ b.insts.drop 1 })
  "not allowed on"
#guard rejects (mutBlock sumM 2 fun b => { b with insts := [.bin .udiv { nsw := true } 32 (.loc 1) (lit 32 1)] ++ b.insts.drop 1 })
  "not allowed on"
#guard rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 8 (.cast .sext { nneg := true } (.int 32) (.int 64) (.loc 8)) })
  "illegal"
#guard rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 8 (.cast .zext { nsw := true } (.int 32) (.int 64) (.loc 8)) })
  "illegal"
-- `icmp samesign` on two pointers is valid IR (LangRef: no type restriction on `samesign`); on
-- pointer vectors it stays out of scope.
#guard (mutBlock memM 0 fun b => { b with insts := b.insts.set 15 (.icmp .ult true .ptr (.loc 1) (.loc 2)) }).wf matches .ok _
#guard let pv : Opd := .const (.poison (.vec 2 .ptr))
  rejects (mutBlock memM 0 fun b => { b with insts := b.insts.set 15 (.icmp .ult true (.vec 2 .ptr) pv pv) })
    "samesign on a pointer-vector comparison"
-- Flags are legal where LangRef allows them.
#guard (IFlags.legalFor { nsw := true, nuw := true } .shl) && (IFlags.legalFor { exact := true } .ashr)
#guard CastOp.ok .trunc { nuw := true, nsw := true } (.int 64) (.int 32)
-- Address spaces (docs: modules and global values, "addrspacecast and accesses through a space"):
-- `addrspacecast` between two different spaces, scalar or lane-wise; `bitcast` within one;
-- `ptrtoint` and `icmp` on space 0 only; `inttoptr` to any space.
#guard CastOp.ok .addrspacecast {} (.ptr 3) (.ptr 0) && CastOp.ok .addrspacecast {} (.ptr 0) (.ptr 1)
#guard CastOp.ok .addrspacecast {} (.vec 2 (.ptr 3)) (.vec 2 (.ptr 0))
#guard !CastOp.ok .addrspacecast {} (.ptr 3) (.ptr 3) && !CastOp.ok .addrspacecast {} (.int 64) (.ptr 3)
#guard !CastOp.ok .bitcast {} (.ptr 3) (.ptr 0) && CastOp.ok .bitcast {} (.ptr 3) (.ptr 3)
#guard !CastOp.ok .ptrtoint {} (.ptr 3) (.int 64) && CastOp.ok .ptrtoint {} (.ptr 0) (.int 64)
#guard CastOp.ok .inttoptr {} (.int 64) (.ptr 3)
#guard !Ty.isIntOrPtrLike (.ptr 3) && Ty.isIntOrPtrLike (.ptr 0) && (Ty.ptr 5).sized
-- A global reference carries the global's space.
def spacedG : Global := { name := "g", ty := .int 32, isConst := false, init := none, space := 3 }
def spacedM : Module := { globals := #[spacedG], target := .nvptx }
#guard (Const.global 0 3).wf spacedM && !(Const.global 0 0).wf spacedM && (Const.global 0 3).ty == .ptr 3
#guard (Const.gep {} (.int 32) (.global 0 3) [.int 64 1]).ty == .ptr 3
#guard (Inst.load (.int 32) (.loc 0) 4 false {} none { via := 3 }).opdTys.map (·.2) == [.ptr 3]
#guard (Inst.gep {} (.int 32) (.loc 0) [(64, .loc 1)] 3).resultTy == .ptr 3

/-! ## Address spaces: the module's target

(docs: modules and global values, "Address spaces of a target") -/

/-- An `nvptx64` module: a shared global `@s` (space 3, `undef`), a constant one `@c` (space 4)
and a global-memory one `@g` (space 1, `7`); `@f` casts `@s` to the generic space, loads through
it and through space 3, steps through space 3 with `getelementptr`, stores into `@g` through space
1 with `!noalias.addrspace !{i32 3, i32 4}`, and returns a constant `addrspacecast`'s value. -/
def gpuGlobals : Array Global :=
  #[{ name := "s", ty := .int 32, isConst := false, init := some (.undef (.int 32)), space := 3 },
    { name := "c", ty := .int 32, isConst := true, init := some (.int 32 5), space := 4 },
    { name := "g", ty := .int 32, isConst := false, init := some (.int 32 7), space := 1 }]

def gpuF : Func :=
  { name := "f", ty := { params := [], ret := .ptr }
    blocks := #[
      { idom := none, inherit := 0, params := []
        insts := [
          .cast .addrspacecast {} (.ptr 3) .ptr (.const (.global 0 3)),
          .load (.int 32) (.loc 0) 4 false,
          .load (.int 32) (.const (.global 0 3)) 4 false {} none { via := 3 },
          .gep { inbounds := true } (.int 32) (.const (.global 0 3)) [(64, lit 64 0)] 3,
          .store (.int 32) (.loc 1) (.const (.global 2 1)) 4 false none
            { via := 1, noalias := [(3, 4)] }]
        term := .ret (some (.const (.cast .addrspacecast {} (.ptr 4) .ptr (.global 1 4)))) }] }

def gpuM : Module := { globals := gpuGlobals, funcs := #[gpuF], target := .nvptx }

#guard gpuM.check
#guard gpuM.spaces.eraseDups == [3, 4, 1, 0]
#guard gpuM.casts == [(3, 0), (4, 0)]
#guard gpuM.accesses.map (·.via) == [0, 3, 1]

/-- `m` with target x86-64 and the instructions of `gpuF`'s block replaced by `is`. -/
def gpuWith (m : Module) (is : List Inst) : Module :=
  mutBlock m 0 fun b => { b with insts := is }

-- The same module for x86-64, which has space 0 only: the global of space 3 is the first error.
#guard rejects { gpuM with target := .x86 } "address space 3 is not one of the target's (x86-64)"
-- A module for x86-64 with globals in spaces 3 and 4, an `addrspacecast` from 3 to 1, an
-- access through space 4.
#guard rejects { globals := #[spacedG] } "address space 3"
#guard rejects
    { globals := #[{ spacedG with space := 0 }],
      funcs := #[{ name := "f", ty := { params := [], ret := .int 32 }
                   blocks := #[{ idom := none, inherit := 0, params := []
                                 insts := [.cast .addrspacecast {} (.ptr 3) (.ptr 1) (.const (.null 3))]
                                 term := .ret (some (lit 32 0)) }] }] }
  "address space 3"
-- A space nvptx64 does not have (2), in a type only.
#guard rejects (gpuWith gpuM [.alloca (.ptr 2) 64 (lit 64 1) 8]) "address space 2"
-- An `addrspacecast` within one space: rejected by the cast rule and by the space rule.
#guard rejects (gpuWith gpuM [.cast .addrspacecast {} (.ptr 3) (.ptr 3) (.const (.null 3))])
  "illegal"
#guard !CastOp.ok .addrspacecast {} .ptr .ptr
-- A store into the read-only space 4: its global must be constant.
#guard rejects { gpuM with globals := gpuGlobals.modify 1 ({ · with isConst := false }) }
  "read-only address space 4"
-- Shared memory is not initialised by the target: only `undef` or `poison` there.
#guard rejects { gpuM with globals := gpuGlobals.modify 0 ({ · with init := some (.int 32 0) }) }
  "does not initialise address space 3"
#guard { gpuM with globals := gpuGlobals.modify 0 ({ · with init := some (.poison (.int 32)) }) }.check
-- `!noalias.addrspace` ranges: `lo = hi` (the empty or the full set) is ill-formed.
#guard rejects (gpuWith gpuM [.load (.int 32) (.const (.global 2 1)) 4 false {} none
    { via := 1, noalias := [(5, 5)] }]) "!noalias.addrspace"

/-! ## Rejected: the dominator certificate -/

-- `bb3`'s claimed idom `bb1` (with the right `inherit`) does not dominate its predecessor `bb2`.
#guard rejects (mutBlock diamondM 3 fun b => { b with idom := some 1, inherit := 4 }) "does not dominate"
-- `inherit` disagrees with the idom's scope.
#guard rejects (mutBlock sumM 2 fun b => { b with inherit := 3 }) "inherit is 3"
-- A claimed idom that does not precede the block (a cycle in the claimed tree).
#guard rejects (mutBlock sumM 1 fun b => { b with idom := some 2 }) "idom 2"
-- A non-entry block without idom, an entry block with one.
#guard rejects (mutBlock sumM 3 fun b => { b with idom := none }) "no idom"
#guard rejects (mutBlock sumM 0 fun b => { b with idom := some 0 }) "entry block has an idom"
-- The entry block has no predecessors.
#guard rejects (mutBlock sumM 3 fun b => { b with term := .br ⟨0, [lit 32 0]⟩ }) "entry block"
-- Entry parameters are the function's.
#guard rejects (mutBlock sumM 0 fun b => { b with params := [.int 64] }) "parameters are not"

/-! ## Rejected: exceptions -/

-- The unwind target is not a landing pad.
#guard rejects (mutBlock guardedM 2 fun b => { b with landing := none }) "reached exactly by unwinding"
-- A landing pad reached by a normal edge.
#guard rejects (mutBlock guardedM 1 fun b => { b with landing := some { cleanup := true, catches := [] } })
  "reached exactly by unwinding"
-- The landing pad's first parameter is not the payload.
#guard rejects (mutBlock guardedM 2 fun b => { b with params := [.int 32] }) "payload"
-- A landing pad without personality.
#guard rejects { guardedM with funcs := guardedM.funcs.modify 0 ({ · with personality := none }) }
  "personality"
-- The normal edge of an `invoke` passes the call result with the wrong type.
#guard rejects (mutBlock guardedM 1 fun b => { b with params := [.int 64] }) "has type"

/-! ## Rejected: `musttail` -/

#guard rejects (mutBlock tailM 1 fun b => { b with term := .ret (some (.loc 1)) }) "ret of its result"
#guard rejects (mutBlock tailM 1 fun b => { b with insts := b.insts ++ [.freeze (.int 32) (.loc 2)], term := .ret (some (.loc 3)) })
  "not followed by ret"

/-! ## Rejected: constants and module structure -/

#guard rejects (mutBlock tailM 0 fun b => { b with term := .indirectbr (.const (.blockaddr 0 0)) [⟨2, []⟩] })
  "constant"
#guard rejects (mutBlock sumM 3 fun b => { b with term := .ret (some (.const (.global 0))) }) "constant"
#guard rejects { sumM with globals := #[{ name := "g", ty := .int 32, isConst := true, init := some (.int 8 0) }] }
  "initializer"
#guard rejects { funcs := #[{ sumF with blocks := #[] }] } "without blocks"

/-! ## New syntax: calling conventions, `assumeAlign`, `inrange`, attribute invariants -/

/-- A caller `@c` calling a `fastcc` (8) function `@k` of type `() → void`. -/
def ccM (calleeCC callCC : Option CallConv) : Module :=
  let callee : Func := { name := "k", ty := { params := [], ret := .void }, cc := calleeCC
                         blocks := #[{ idom := none, inherit := 0, params := [], insts := [],
                                       term := .ret none }] }
  let caller : Func := { name := "c", ty := { params := [], ret := .void }
                         blocks := #[{ idom := none, inherit := 0, params := []
                                       insts := [.call { callee := .defined 0
                                                         fty := { params := [], ret := .void }
                                                         args := [], cc := callCC }]
                                       term := .ret none }] }
  { funcs := #[callee, caller] }

#guard (ccM (some 8) (some 8)).check
#guard (ccM none none).check
#guard rejects (ccM (some 8) none) "calling convention of the call differs"
#guard rejects (ccM none (some 8)) "calling convention of the call differs"

/-- One-block function `(ptr) → void` running `insts`. -/
def ptrFn (insts : List Inst) : Module :=
  { funcs := #[{ name := "f", ty := { params := [.ptr], ret := .void }
                 blocks := #[{ idom := none, inherit := 0, params := [.ptr], insts
                               term := .ret none }] }] }

def assumeAlignCall (a o : Nat) : Inst :=
  .call { callee := .intrinsic .assumeAlign, fty := { params := [.ptr, .int a, .int o], ret := .void }
          args := [⟨.ptr, .loc 0, {}⟩, ⟨.int a, lit a 16, {}⟩, ⟨.int o, lit o 0, {}⟩] }

#guard (ptrFn [assumeAlignCall 32 64]).check
#guard rejects (ptrFn [.call { callee := .intrinsic .assumeAlign
                               fty := { params := [.ptr, .int 32], ret := .void }
                               args := [⟨.ptr, .loc 0, {}⟩, ⟨.int 32, lit 32 16, {}⟩] }])
  "intrinsic"

-- `inrange` with the end before the start.
def inrangeGep (lo hi : Int) : Inst :=
  .freeze .ptr (.const (.gep { inbounds := true, inrange := some (lo, hi) } (.int 8) .null
    [.int 64 8]))
#guard (ptrFn [inrangeGep (-16) 32]).check
#guard rejects (ptrFn [inrangeGep 32 (-16)]) "constant"

-- Attribute invariants: the empty range is `rangeEmpty`, never equal bounds in `range`;
-- `initializes` is on a pointer, its ranges ascending and disjoint.
def extM (attrs : ParamAttrs) (t : Ty) : Module :=
  { decls := #[{ name := "e", ty := { params := [t], ret := .void }, paramAttrs := [attrs] }] }

#guard (extM { rangeEmpty := true } (.int 32)).check
#guard (extM { range := some (0, 10) } (.int 32)).check
#guard rejects (extM { range := some (5, 5) } (.int 32)) "parameter attributes"
#guard rejects (extM { range := some (0, 10), rangeEmpty := true } (.int 32)) "parameter attributes"
#guard rejects (extM { rangeEmpty := true } .ptr) "parameter attributes"
#guard (extM { initializes := [(0, 8), (16, 24)] } .ptr).check
#guard rejects (extM { initializes := [(0, 8), (8, 16)] } .ptr) "parameter attributes"
#guard rejects (extM { initializes := [(0, 8)] } (.int 64)) "parameter attributes"
-- The ABI attributes are on a pointer; `sret`/`byval` at a sized type, not both.
#guard (extM { sret := some (.int 64), writable := true, deadOnUnwind := true } .ptr).check
#guard (extM { byval := some (.struct false [.int 32, .int 64]) } .ptr).check
#guard (extM { deadOnReturn := true } .ptr).check
#guard rejects (extM { byval := some (.int 32) } (.int 64)) "parameter attributes"
#guard rejects (extM { sret := some .void } .ptr) "parameter attributes"
#guard rejects (extM { sret := some (.int 8), byval := some (.int 8) } .ptr) "parameter attributes"
#guard rejects (extM { writable := true } (.int 32)) "parameter attributes"
#guard rejects (extM { deadOnReturn := true } (.int 32)) "parameter attributes"
-- `nofpclass` on a format whose classes the value layer decides: not `x86_fp80`, whose placeholder
-- format reads +∞ as a NaN.
#guard (extM { nofpclass := some (.double, 3) } (.fp .double)).check
#guard (extM { nofpclass := some (.float, 3) } (.vec 2 (.fp .float))).check
#guard rejects (extM { nofpclass := some (.x86_fp80, 3) } (.fp .x86_fp80)) "parameter attributes"
#guard ({ nofpclass := some (.double, 3) } : ValMd).okFor (.fp .double)
#guard !({ nofpclass := some (.x86_fp80, 3) } : ValMd).okFor (.fp .x86_fp80)

/-- A function `(double) → void` calling `llvm.fabs` with metadata `md` on the result. -/
def fabsM (md : ValMd) : Module :=
  { funcs := #[{ name := "f", ty := { params := [.fp .double], ret := .void }
                 blocks := #[{ idom := none, inherit := 0, params := [.fp .double]
                               insts := [.call { callee := .intrinsic .fabs
                                                 fty := { params := [.fp .double]
                                                          ret := .fp .double }
                                                 args := [⟨.fp .double, .loc 0, {}⟩], md }]
                               term := .ret none }] }] }

-- `!nofpclass` is only for loads (LLVM's verifier), and a call's metadata does not read it.
#guard (fabsM {}).check
#guard rejects (fabsM { nofpclass := some (.double, 3) }) "nofpclass is only for loads"

/-! ## GPU constructs (`Module.gpuOk`) -/

/-- The globals of a kernel module: an `externally_initialized` global, CUDA's `threadIdx` and
dynamic shared memory. -/
def kernelGlobals : Array Global :=
  #[{ name := "coef", ty := .int 32, isConst := false, init := some (.int 32 0), space := 1,
      kind := .externInit },
    { name := "threadIdx", ty := .struct false [.int 8], isConst := false, init := none, space := 1,
      kind := .builtinVar },
    { name := "dyn", ty := .arr 0 (.fp .float), isConst := false, init := none, space := 3,
      kind := .dynShared }]

/-- A call of the GPU intrinsic `g` at signature `params → ret` with `args`. -/
def gpuCall (g : GpuIntrinsic) (params : List Ty) (ret : Ty) (args : List Arg)
    (convergent : Bool := false) : Inst :=
  .call { callee := .intrinsic (.gpu g), fty := { params, ret }, args, attrs := { convergent } }

/-- A convergent device function `dev() → void` (function 0) and a kernel `k(ptr)` (function 1,
`ptx_kernel`, `reqntid(16, 16)`) that reads `threadIdx.x`, waits at the barrier, calls `dev` and
tests whether its argument points to shared memory. -/
def devF : Func :=
  { name := "dev", ty := { params := [], ret := .void }, attrs := { convergent := true }
    blocks := #[{ idom := none, inherit := 0, params := [], insts := [], term := .ret none }] }

def kernelF : Func :=
  { name := "k", ty := { params := [.ptr], ret := .void }, cc := some ptxKernelCC
    blocks := #[{ idom := none, inherit := 0, params := [.ptr]
                  insts := [gpuCall (.sreg .tid .x) [] (.int 32) [],
                            gpuCall .barrierSync [.int 32] .void [⟨.int 32, lit 32 0, {}⟩] true,
                            .call { callee := .defined 0, fty := { params := [], ret := .void }
                                    args := [], attrs := { convergent := true } },
                            gpuCall (.isspacep 3) [.ptr] (.int 1) [⟨.ptr, .loc 0, {}⟩]]
                  term := .ret none }] }

def kernelM : Module :=
  { globals := kernelGlobals, funcs := #[devF, kernelF], target := .nvptx
    kernels := [{ fn := 1, launch := { reqntid := some [16, 16] } }] }

#guard kernelM.check
#guard kernelM.calls.length == 4

/-- `kernelM` with the kernel's block's instructions `is`. -/
def kernelWith (is : List Inst) : Module :=
  { kernelM with funcs := kernelM.funcs.modify 1 fun fn =>
      { fn with blocks := fn.blocks.modify 0 ({ · with insts := is }) } }

/-- `kernelM` on x86-64, without its globals and its kernel: its calls of GPU intrinsics and its
convergent device function remain. -/
def kernelX86 : Module :=
  { kernelM with
    target := .x86
    kernels := []
    globals := #[]
    funcs := #[devF, { kernelF with cc := none }] }

/-- `kernelM` with a second definition of convention `ptx_kernel`, unlisted. -/
def twoKernels : Module :=
  { kernelM with
    funcs := #[devF, kernelF, { devF with name := "k2", cc := some ptxKernelCC, attrs := {} }] }

/-- A call of the external function `ext`, convergent, in `kernelM`'s kernel. -/
def extConvergent : Module :=
  let c : Call :=
    { callee := .external 0, fty := { params := [], ret := .void }, args := []
      attrs := { convergent := true } }
  let m := kernelWith [.call c]
  { m with decls := #[{ name := "ext", ty := { params := [], ret := .void } }] }

/-- A call of the kernel itself in `kernelM`'s kernel. -/
def kernelCall : Module :=
  let c : Call :=
    { callee := .defined 1, fty := { params := [.ptr], ret := .void }
      args := [⟨.ptr, .loc 0, {}⟩], cc := some ptxKernelCC }
  kernelWith [.call c]

/-- `kernelM` whose kernel returns `i32`. -/
def kernelI32 : Module :=
  { kernelM with
    funcs := #[devF, { kernelF with
      ty := { params := [.ptr], ret := .int 32 }
      blocks := kernelF.blocks.modify 0 ({ · with term := .ret (some (lit 32 0)) }) }] }

-- The same module on x86-64: its spaces are rejected first; without them, its GPU constructs.
#guard rejects { kernelM with target := .x86 } "address space 1"
#guard rejects kernelX86 "GPU construct on the target x86-64"
-- The kernel list is the definitions of convention `ptx_kernel`.
#guard rejects { kernelM with kernels := [] } "the kernels are not"
#guard rejects { kernelM with kernels := [{ fn := 0 }] } "the kernels are not"
#guard rejects twoKernels "the kernels are not"
-- A kernel returns `void`; its annotations are one to three positive extents.
#guard rejects { kernelM with kernels := [{ fn := 1, launch := { maxntid := some [0] } }] }
  "ill-formed kernel"
#guard rejects kernelI32 "ill-formed kernel"
-- The kinds of globals fit them.
#guard rejects { kernelM with globals := kernelGlobals.modify 1 ({ · with init := some (.zero (.struct false [.int 8])) }) }
  "ill-formed a CUDA built-in variable"
#guard rejects { kernelM with globals := kernelGlobals.modify 2 ({ · with ty := .arr 4 (.fp .float) }) }
  "ill-formed dynamic shared memory"
-- A call of the barrier is convergent; a convergent call is to a definition or a GPU intrinsic.
#guard rejects (kernelWith [gpuCall .barrierSync [.int 32] .void [⟨.int 32, lit 32 0, {}⟩]])
  "convergent call"
#guard (kernelWith [gpuCall (.sreg .ntid .y) [] (.int 32) [] true]).check
#guard rejects extConvergent "convergent call of an external function"
#guard rejects { kernelM with
    decls := #[{ name := "ext", ty := { params := [], ret := .void }, attrs := { convergent := true } }] }
  "convergent declaration"
-- No call is to a kernel.
#guard rejects kernelCall "call of a kernel"
-- The GPU intrinsics' signatures.
#guard rejects (kernelWith [gpuCall (.sreg .tid .x) [] (.int 64) []]) "intrinsic"
#guard rejects (kernelWith [gpuCall .barrierSync [] .void [] true]) "intrinsic"
#guard rejects (kernelWith [gpuCall (.isspacep 2) [.ptr] (.int 1) [⟨.ptr, .loc 0, {}⟩]]) "intrinsic"

/-! ## Boolean form agrees -/

#guard !(mutBlock sumM 3 fun b => { b with term := .ret (some (.loc 7)) }).check

end LLVM2Lean.Tests.IR.Syntax.Wf
