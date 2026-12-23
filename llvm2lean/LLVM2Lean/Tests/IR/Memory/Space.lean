import LLVM2Lean.IR.Memory.Space

/-!
# Tests for address spaces: the target table and `LLVM2Lean.IR.Memory.Space`

The tables of the two targets, then a memory with blocks of four home spaces (a shared-memory
global, space 3; a global-memory global, space 1; a constant, space 4; a stack block, space 0) on
which the casts, the accesses through a space and the fragments are run (`#guard`), and the main
theorems applied to the accesses and blocks of those runs (`castAS_reach`, `castAS_unreach`,
`loadVia_home`, `loadVia_unreach`, `loadVia_null`, `storeVia_readOnly`, `space_storeVia`, the
x86-64 collapse),
stated for any memory where the block has that home, so that each holds for the runs' memory and
for every other.
-/

namespace LLVM2Lean.Tests.IR.Memory.Space
open FVM
open LLVM2Lean.IR

/-! ## The tables -/

#guard Target.x86.supports 0 && !Target.x86.supports 1 && !Target.x86.supports 3
#guard [0, 1, 3, 4, 5].all Target.nvptx.supports
#guard ![2, 6, 7, 270].any Target.nvptx.supports
#guard Target.nvptx.readOnly 4 && !Target.nvptx.readOnly 3 && !Target.x86.readOnly 0
-- Through the generic space every supported space; through a specific space only itself.
#guard [0, 1, 3, 4, 5].all (Target.nvptx.reaches 0)
#guard Target.nvptx.reaches 3 3 && !Target.nvptx.reaches 3 1 && !Target.nvptx.reaches 1 4
#guard !Target.nvptx.reaches 3 0
#guard Target.x86.reaches 0 0 && !Target.x86.reaches 3 3
#guard Target.x86.uniform && Target.nvptx.uniform
-- Shared (3) and local (5) memory are not statically initialised on NVPTX.
#guard !Target.nvptx.staticInit 3 && !Target.nvptx.staticInit 5
#guard [0, 1, 4].all Target.nvptx.staticInit && Target.x86.staticInit 0
-- The memory's rule.
#guard AddrSpace.reaches 0 3 && AddrSpace.reaches 3 3 && !AddrSpace.reaches 3 1
-- `!noalias.addrspace` ranges, a wrapping one included.
#guard ({ noalias := [(5, 6)] } : AccSpace).excludes 5 && !({ noalias := [(5, 6)] } : AccSpace).excludes 3
#guard ({ noalias := [(4, 1)] } : AccSpace).excludes 0 && !({ noalias := [(4, 1)] } : AccSpace).excludes 3
-- Well-formed ranges: no `lo = hi` (the empty or full set), `i32` bounds.
#guard ({ noalias := [(5, 6), (4, 1)] } : AccSpace).rangesOk
#guard !({ noalias := [(5, 5)] } : AccSpace).rangesOk && !({ noalias := [(0, 2 ^ 32)] } : AccSpace).rangesOk

/-- **The memory's rule is the table's** on both targets, for supported spaces. -/
example (via home : AddrSpace) (hv : Target.nvptx.supports via = true)
    (hh : Target.nvptx.supports home = true) :
    Target.nvptx.reaches via home = AddrSpace.reaches via home :=
  Target.reaches_eq (Target.uniform_all _) hv hh

/-! ## A memory with blocks in four spaces -/

/-- Did the run raise immediate UB? -/
def isUB {α : Type} : Except Outcome α → Bool
  | .error (.ub _) => true
  | _ => false

/-- Did the run answer `unsupported`? -/
def isUnsupported {α : Type} : Except Outcome α → Bool
  | .error (.unsupported _) => true
  | _ => false

instance : BEq Val := ⟨fun a b => decide (a = b)⟩
instance : BEq PPtr := ⟨fun a b => decide (a = b)⟩

/-- Did the run end normally with `v`? -/
def isOk (r : Except Outcome Val) (v : Val) : Bool :=
  match r with
  | .ok x => x == v
  | .error _ => false

/-- Block 1: a 16-byte shared-memory global (space 3); block 2: a global-memory global (space 1);
block 3: a constant global (space 4, read-only); then a frame and a stack block (block 4,
space 0). -/
def mem : Mem :=
  match (do
    let (_, m) ← Mem.empty.allocGlobal 16 4 false 0 false 3
    let (_, m) ← m.allocGlobal 16 4 false 0 false 1
    let (_, m) ← m.allocGlobal 16 4 true 0 false 4
    let (_, m) ← m.pushFrame.alloca 16 8 false 0
    return m : Except Outcome Mem) with
  | .ok m => m
  | .error _ => Mem.empty

def shared : Ptr := ⟨1, 4, []⟩
def glob : Ptr := ⟨2, 0, []⟩
def cnst : Ptr := ⟨3, 0, []⟩
def stk : Ptr := ⟨4, 0, []⟩

#guard (mem.meta? 1).map (·.space) == some 3
#guard (mem.meta? 2).map (·.space) == some 1
#guard (mem.meta? 3).map (·.space) == some 4 && (mem.meta? 3).map (·.readOnly) == some true
#guard (mem.meta? 4).map (·.space) == some 0

/-! ## `addrspacecast` -/

-- To the generic space: kept; to the block's own space: kept; to another space: poison.
#guard mem.castAS 0 (.val shared) == .val shared
#guard mem.castAS 3 (.val shared) == .val shared
#guard mem.castAS 1 (.val shared) == .poison
#guard mem.castAS 3 (.val glob) == .poison
#guard mem.castAS 5 (.val stk) == .poison
-- Poison, an address without provenance and the null pointer: `castAS` gives poison. The cast
-- step refuses the last two first, and a block the destination does not reach
-- (`castASRefused`: `unsupported` in `PPtr.castR`), so only poison reaches `castAS`'s poison.
#guard mem.castAS 0 .poison == .poison
#guard mem.castAS 3 (.noprov 16) == .poison
#guard mem.castAS 0 (.val Ptr.null) == .poison
#guard mem.castASRefused 3 (.noprov 16)
#guard mem.castASRefused 0 (.val Ptr.null)
#guard mem.castASRefused 1 (.val shared)
#guard !mem.castASRefused 0 (.val shared)
#guard !mem.castASRefused 0 .poison

/-- `cast_reach`, applied: the generic cast of the shared pointer keeps it. -/
example (m : Mem) (k : BlockMeta) (hk : m.meta? shared.blk = some k) (hs : k.space = 3) :
    m.castAS 0 (.val shared) = .val shared ∧ m.castAS 3 (.val shared) = .val shared ∧
      m.castAS 1 (.val shared) = .poison :=
  ⟨Mem.castAS_reach (by decide) hk (AddrSpace.reaches_zero _),
   Mem.castAS_reach (by decide) hk (by rw [hs]; rfl), Mem.castAS_unreach hk (by rw [hs]; rfl)⟩

/-! ## Accesses through a space -/

def i32 (n : Nat) : Val := .int 32 (.val (BitVec.ofNat 32 n))

/-- The memory after `store i32 7, ptr addrspace(3) shared`. -/
def mem7 : Mem := match mem.storeVia { via := 3 } (.int 32) (.val shared) (i32 7) 4 with
  | .ok m => m
  | .error _ => Mem.empty

-- Through the block's own space and through the generic space the access is the core one.
#guard isOk (mem7.loadVia { via := 3 } (.int 32) (.val shared) 4) (i32 7)
#guard isOk (mem7.loadVia {} (.int 32) (.val shared) 4) (i32 7)
-- Through another space: UB.
#guard isUB (mem7.loadVia { via := 1 } (.int 32) (.val shared) 4)
#guard isUB (mem7.storeVia { via := 5 } (.int 32) (.val shared) (i32 1) 4)
-- `!noalias.addrspace !{i32 3, i32 4}`: the block is shared, so UB, even through space 0.
#guard isUB (mem7.loadVia { noalias := [(3, 4)] } (.int 32) (.val shared) 4)
#guard !isUB (mem7.loadVia { noalias := [(5, 6)] } (.int 32) (.val shared) 4)
-- A store into the constant space: UB, through it and through the generic space.
#guard isUB (mem.storeVia { via := 4 } (.int 32) (.val cnst) (i32 1) 4)
#guard isUB (mem.storeVia {} (.int 32) (.val cnst) (i32 1) 4)
-- The null pointer: UB through space 0 (`LangRef` assumes it non-dereferenceable there); through
-- another space `unsupported`, at any offset (an object may sit at address 0 there).
#guard isUB (mem.loadVia {} (.int 32) (.val Ptr.null) 4)
#guard isUB (mem.loadVia { noalias := [(3, 4)] } (.int 32) (.val Ptr.null) 4)
#guard isUnsupported (mem.loadVia { via := 3 } (.int 32) (.val Ptr.null) 4)
#guard isUnsupported (mem.storeVia { via := 3 } (.int 32) (.val Ptr.null) (i32 1) 4)
#guard isUnsupported (mem.loadVia { via := 1 } (.int 32) (.val { Ptr.null with off := 4 }) 4)

/-- `loadVia_home`, applied: the access through space 3 is the generic one (the licence of
`InferAddressSpaces`). -/
example (m : Mem) (k : BlockMeta) (hk : m.meta? shared.blk = some k) (hs : k.space = 3) :
    m.loadVia { via := 3 } (.int 32) (.val shared) 4 = m.load (.int 32) (.val shared) 4 := by
  have := Mem.loadVia_home (t := .int 32) (a := 4) (by decide) hk
  rwa [hs] at this

/-- `loadVia_null`, applied: through space 3 the null pointer is `unsupported`, on any memory. -/
example (m : Mem) : ∃ msg, m.loadVia { via := 3 } (.int 32) (.val Ptr.null) 4 = .error (.unsupported msg) :=
  Mem.loadVia_null rfl (by decide)

/-- `loadVia_unreach`, applied: through space 1 the shared block is UB. -/
example (m : Mem) (k : BlockMeta) (hk : m.meta? shared.blk = some k) (hs : k.space = 3) :
    ∃ msg, m.loadVia { via := 1 } (.int 32) (.val shared) 4 = .error (.ub msg) :=
  Mem.loadVia_unreach (by decide) hk (by rw [hs]; rfl)

/-- `storeVia_readOnly`, applied: the constant block takes no store, through any space. -/
example (m : Mem) (k : BlockMeta) (hk : m.meta? cnst.blk = some k) (hro : k.readOnly = true)
    (sp : AccSpace) : ∃ msg, m.storeVia sp (.int 32) (.val cnst) (i32 1) 4 = .error (.ub msg) :=
  Mem.storeVia_readOnly (by decide) hk hro rfl rfl

/-- `space_storeVia`, applied: the store left every home space alone. -/
example (m m' : Mem) (h : m.storeVia { via := 3 } (.int 32) (.val shared) (i32 7) 4 = .ok m')
    (b : BlockId) : (m'.meta? b).map (·.space) = (m.meta? b).map (·.space) :=
  Mem.space_storeVia h b

/-- **The x86-64 collapse**, applied: an x86-64 access is the core one (the module-level half,
`Module.x86_access`, is applied in `LLVM2Lean/Tests/IR/Syntax/Wf.lean`). -/
example (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadVia { via := 0 } t p a = m.load t p a :=
  Mem.x86_loadVia (by decide) rfl m t p a

/-- On x86-64 the address-space part of an access is the default one, so the space fields of
`load` and `store` (`Inst.load … sp`) add nothing there: every x86-64 instruction is today's. -/
example (sp : AccSpace) (h : Target.x86.supports sp.via = true) (hn : sp.noalias = []) :
    sp = {} := by
  obtain ⟨via, ns⟩ := sp
  simp only [Target.x86_supports, beq_iff_eq] at h
  simp only at hn
  subst h hn; rfl

/-! ## Pointers stored at a space -/

/-- `store ptr addrspace(3) shared, ptr stk`. -/
def memP : Mem := match mem.store (.ptr 3) (.val stk) (.ptr (.val shared)) 8 with
  | .ok m => m
  | .error _ => Mem.empty

-- Reloaded at its own space it is the pointer; at another space, poison (its bits are a shared
-- address there); as an integer, poison (the layout has no shared numbering).
#guard isOk (memP.load (.ptr 3) (.val stk) 8) (.ptr (.val shared))
#guard isOk (memP.load (.ptr 0) (.val stk) 8) (.ptr .poison)
#guard isOk (memP.load (.int 64) (.val stk) 8) (.int 64 .poison)
-- A generic pointer stored and reloaded as an integer reads its address, as before.
/-- The bytes of a defined integer were read. -/
def isDefinedInt : Except Outcome Val → Bool
  | .ok (.int _ (.val _)) => true
  | _ => false

#guard match mem.store .ptr (.val stk) (.ptr (.val glob)) 8 with
  | .ok m => isDefinedInt (m.load (.int 64) (.val stk) 8)
  | .error _ => false

end LLVM2Lean.Tests.IR.Memory.Space
