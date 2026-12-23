import LLVM2Lean.IR.Spec.MemModel.ToOp

/-!
# Module initialisation: its memory steps are operations

`initModule` (`IR/Sem/Run.lean`; docs: modules and global values, "Globals, functions and labels as
blocks"; calls, "Function pointers and code blocks") allocates every global and code block with its
`unnamed`/`label` flags given at allocation, records the address table, then evaluates and writes
the initialisers. Its allocations and writes are generic operations of the instance through the lens
`stL` (`MemModel.Lens`): `allocGlobal` and `allocFunc` are `Op.alloc` at a kind with its flags,
`initGlobal` is `Op.initGlobal` (the requests `allocGlobal`, `allocFunc`, `initGlobal` by the one
map from requests to operations, `access_toOp`: `access_allocGlobal_op`, `access_allocFunc_op`,
`access_initGlobal_op`), so **`initModule` is the program `initModuleL`**, the same steps with
`memOp` for them (`initModule_eq`). Its other steps are oracle draws (`chooseInt`), the address
table (`StG.setAddrs`, outside the memory) and **constant evaluation** (`Const.eval`,
`IR/Sem/Operand.lean`), which `initModuleL` keeps as it is and which also touches the memory (and
the guard of a module only a GPU launch initialises, `Module.launchOnly`, kept as it is):

* it reads block records through the record request `fixedOf`: the `unnamed_addr` and label
  flags of a pointer's block and its address for `ptrtoint` (`castVal`, `PPtr.addrR`,
  `PPtr.toIntR`), its home space for `addrspacecast` (`PPtr.castR`) and block sizes for
  `getelementptr` (`blockSize?`, `Gep.lean`), all static fields of `glob`; the one map makes each
  read `Op.fixedOf` (`access_toOp`);
* a `ptrtoint` constant escapes its block (`exposeR`, `castVal`): that is the environment's held
  pointers (outside the memory) then the request `expose`, the instance's `Op.escape`
  (`exposeR_eq`, `MemModel.ToOp`), a lawful operation, not a `memOp` of `initModuleL`.

So `initModule`'s memory steps are operations (`initModule_eq`), with `ptrtoint`'s exposure by
`exposeR_eq`; the rest are record reads, `Op.fixedOf` by the one map (`access_toOp`).
`initModule_eq` rewrites only the `alloc` and `initGlobal` steps: `initModuleL` keeps `Const.eval`
as it is, its `exposeR` included.
The equations are between programs of `M` (`SemM.ext`: equal runs at every oracle and state), so
they rewrite under the loops of `initModule` (docs: what LLVM2Lean takes from FVM, "The semantics'
memory steps through the lens").
-/

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel
variable {w : Who}

/-! ## The initialisation requests are `memOp`

Instances of the one map from requests to operations (`access_toOp`), stated for `simp` under the
loops of `initModule`. -/

theorem access_allocGlobal_op (size align : Nat) (ro : Bool) (c : Nat) (u : Bool) (sp : AddrSpace)
    (r : Region) (kept : Bool) :
    (LHeap.access (H := Mem) w (.allocGlobal size align ro c u sp r kept) : M Ptr) =
      memOp stL id (Op.alloc size align (if ro then .const else .global) .alive c u false sp r) :=
  access_toOp rfl

theorem access_allocFunc_op (c : Nat) (u l : Bool) :
    (LHeap.access (H := Mem) w (.allocFunc c u l) : M Ptr) =
      memOp stL id (Op.alloc 0 1 .func .alive c u l) :=
  access_toOp rfl

theorem access_initGlobal_op (b : BlockId) (t : Ty) (v : Val) :
    (LHeap.access (H := Mem) w (.initGlobal b t v) : M Unit) = memOp stL id (Op.initGlobal b t v) :=
  access_toOp rfl

/-! ## `initModule`'s memory steps are operations -/

/-- `allocCode` with its steps through the lens. -/
def allocCodeL (n : Nat) (unnamed : Nat → Bool := fun _ => false) : M (Array Ptr) := do
  let mut ps := #[]
  for i in [0:n] do
    let c ← chooseInt
    ps := ps.push (← memOp stL id (Op.alloc 0 1 .func .alive c (unnamed i) false))
  return ps

/-- **`initModule` with its allocations and initialiser writes generic operations** (`memOp` of
`Op.alloc` and `Op.initGlobal`), the rest unchanged, constant evaluation included (its `escape`s
are `exposeR_eq`'s). -/
def initModuleL [Who] (m : Module) : M Unit :=
  if m.launchOnly then
    unsupported "a module with a GPU kernel or a global the launch gives: initialised by a launch"
  else do
    let mut globals := #[]
    for g in m.globals do
      let c ← chooseInt
      globals := globals.push (← memOp stL id (Op.alloc g.ty.allocSize g.blockAlign
        (if g.isConst then .const else .global) .alive c (g.isConst && g.unnamedAddr) false
          g.space))
    let funcs ← allocCodeL m.funcs.size m.unnamedFns.contains
    let decls ← allocCodeL m.decls.size
    let mut blocks := []
    for (fn, f) in m.funcs.toList.zipIdx do
      for l in List.range fn.addrCount do
        let c ← chooseInt
        blocks := ((f, l), (← memOp stL id (Op.alloc 0 1 .func .alive c false true))) :: blocks
    modify fun s => s.setAddrs
      { globals, funcs, decls, blocks, named := m.namedBlocks globals funcs decls,
        allOptnone := m.allOptnone, errno := Start.errnoAddr m globals }
    for (g, p) in m.globals.toList.zip globals.toList do
      match g.init with
      | some c =>
        let v ← c.eval
        memOp stL id (Op.initGlobal p.blk g.ty v)
      | none =>
        let ks ← chooseEnvs g.ty.allocSize
        memOp stL id
          (Op.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) (Val.ofEnv g.ty.allocSize ks))

theorem allocCode_eq (n : Nat) (unnamed : Nat → Bool) :
    allocCode n unnamed = allocCodeL n unnamed := by
  unfold allocCode allocCodeL
  simp only [access_allocFunc_op]

/-- **Module initialisation, its allocations and writes as lawful operations**: `initModule` is
`initModuleL`, whose allocations and initialiser writes are `memOp` of the instance's `alloc`
(with the flags) and `initGlobal`; constant evaluation, unchanged, reads the global part and may
`escape` (`exposeR_eq`). -/
theorem initModule_eq (m : Module) : initModule m = initModuleL m := by
  unfold initModule initModuleL
  simp only [access_allocGlobal_op, access_allocFunc_op, access_initGlobal_op, allocCode_eq]
  rfl

end LLVM2Lean.IR.MemInst
