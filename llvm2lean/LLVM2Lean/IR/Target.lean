import LLVM2Lean.IR.Basic

/-!
# Targets and their address spaces (docs: modules and global values, "Address spaces of a target")

A target says what each address space is. Most of it is the data layout's pointer specification
(`p[<flags>][<as>]:<size>:<abi>[:<pref>[:<idx>]]`, `LangRef c46feed:3590-3616`): the pointer size,
the index width (the width of `getelementptr` and of addresses in the space), and the bit pattern of
the null pointer (all zeros unless the `o` flag says all ones). The rest is the target's
documentation: whether the space is read-only, whether its globals are initialised, and which
spaces reach which. `Target.table` holds one `ASInfo` per supported space; a space that is not in
it is out of scope: the checker rejects a module that uses it (`Module.spacesOk`), and the front
end refuses it.

**One block namespace.** A block has a *home* space, the space the IR allocated it in
(`Fixed.space`), and pointers stay a block and an offset. A generic pointer may designate a block of
any space, and `addrspacecast` "refers to the same memory location" when the result is
dereferenceable (`LangRef c46feed:13748-13751`), so a cast keeps the block and the offset. A pointer
does not record its space; its static type does, and the instructions that need it carry it
(`AccSpace`, `Inst.gep`, the constants).

**What the memory semantics reads of the table.** It uses three fixed rules:
- an access or a cast through space 0 reaches every block; through a space `s ≠ 0`, only the
  blocks whose home is `s` (`AddrSpace.reaches`);
- a pointer is 8 bytes and indexes at 64 bits in every space (`Ty.layout`), and the null pointer
  of every space is the null block, at address 0. LangRef assumes the null pointer
  non-dereferenceable in space 0 only (`LangRef c46feed:4874-4878`), and an object may sit at
  address 0 of another space (NVPTX's spaces 1, 3, 4 and 5): an access through space 0 to the
  null block is UB, one through another space `unsupported` (`Mem.spaceCheck`), as is
  `getelementptr inbounds` off it (`IR.gep`), so the rule needs no field of the table;
- addresses are observed through space 0 only: the checker admits `ptrtoint`, `ptrtoaddr` and
  `icmp` on pointers of space 0 (`CastOp.scalarOk`, `Ty.isIntOrPtrLike`; the front end refuses
  the others), and an integer load of the bytes of a pointer stored at another
  space gives poison (`Mem.resolveByte`).

They are the table's for every target with `Target.uniform` (`Target.reaches_eq`), which `decide`
proves of every target here. The third rule is what keeps today's layout (`Memory/Layout.lean`: one
address range per block, nonzero, disjoint from every live block) sound on a target with several
address domains: an address is only ever read in the generic numbering, where blocks of different
spaces do not overlap. A target outside `uniform` (AMDGPU: 32-bit spaces 3 and 5, and spaces 1 and 4
that alias) needs the rules generalised, not just a new table.

**x86-64 collapses.** Its table has the one space 0 (`Target.x86_space?`), so a well-formed module
for it (`Module.wf` checks every space against the module's target) has only `ptr` types of space
0, every access goes through space 0 and no `addrspacecast` (`Module.x86_spaces`,
`Module.x86_access`, `Module.x86_cast` in `IR/Syntax/Sound.lean`), and the address-space
operations are today's (`Mem.x86_loadVia`, `Mem.x86_storeVia`).
-/

namespace LLVM2Lean.IR

/-- What a target says about one address space. -/
structure ASInfo where
  /-- The pointer size in bytes (the data layout's `<size>`, in bits there). -/
  ptrBytes : Nat := 8
  /-- The index width in bits (`<idx>`): `getelementptr` wraps at it. -/
  idxBits : Nat := 64
  /-- The bit pattern of `ptr addrspace(n) null`: all zeros, unless the layout's `o` flag makes it
  all ones (`LangRef c46feed:3609-3612`). -/
  nullAddr : Nat := 0
  /-- A store into the space is UB. -/
  readOnly : Bool := false
  /-- The target gives the space's globals their initial value. NVPTX does not for shared (3) and
  local (5) memory: `llc` drops an initialiser that is all zeros and rejects any other ("initial
  value of … is not allowed in addrspace(3)", `NVPTXAsmPrinter`), so the object starts
  uninitialised. Such a global may only have an `undef` or `poison` initialiser
  (`Module.spacesOk`); the front end reads a zero initialiser as `undef`, as `llc` does. -/
  staticInit : Bool := true
  /-- The generic space 0 reaches the space's objects. -/
  viaGeneric : Bool := true
  deriving DecidableEq, Repr

/-- The targets the semantics supports. `x86` is x86-64 Linux, the CPU target
(`x86_64-unknown-linux-gnu`; docs: modules and global values, "The two targets"); `nvptx` is
NVIDIA's PTX, 64-bit (`nvptx64-nvidia-cuda`), the first GPU target. -/
inductive Target where
  | x86
  | nvptx
  deriving DecidableEq, Repr, Inhabited

namespace Target

/-- The supported address spaces of a target and what each is.

* x86-64: space 0. Its layout string (`Memory/DataLayout.lean`) also has spaces 270–272 (32- and
  64-bit `__ptr32`/`__ptr64` pointers) and the segment spaces 256–258; they are out of scope.
* nvptx64 (`NVPTXUsage.rst:119-131` at `llvmorg-23.1.3`): 0 generic, 1 global, 3 shared, 4 constant
  (read-only), 5 local. Clang's layout `e-p6:32:32-…` gives 64-bit pointers to all five; space 6
  (tensor memory, 32-bit) and space 7 (the shared memory of a cluster's other blocks) are out of
  scope. The generic space reaches the four others. Shared and local memory are not statically
  initialised (`ASInfo.staticInit`). -/
def table : Target → List (AddrSpace × ASInfo)
  | .x86 => [(0, {})]
  | .nvptx => [(0, {}), (1, {}), (3, { staticInit := false }), (4, { readOnly := true }),
      (5, { staticInit := false })]

/-- What the target says about space `s`, `none` if the space is not supported. -/
def space? (T : Target) (s : AddrSpace) : Option ASInfo := T.table.lookup s

/-- Space `s` is supported. -/
def supports (T : Target) (s : AddrSpace) : Bool := (T.space? s).isSome

/-- Space `s` is read-only. -/
def readOnly (T : Target) (s : AddrSpace) : Bool := (T.space? s).any (·.readOnly)

/-- The globals of space `s` are initialised (`ASInfo.staticInit`); `true` for a space the target
does not support, which the checker rejects on its own. -/
def staticInit (T : Target) (s : AddrSpace) : Bool := (T.space? s).all (·.staticInit)

/-- An access or a cast through space `via` reaches an object whose home is `home`: both spaces are
supported, and `via` is `home` or the generic space reaching `home`. -/
def reaches (T : Target) (via home : AddrSpace) : Bool :=
  T.supports via && match T.space? home with
    | some i => via == home || (via == 0 && i.viaGeneric)
    | none => false

/-- The name of a target, as in messages and triples. -/
def name : Target → String
  | .x86 => "x86-64"
  | .nvptx => "nvptx64"

/-- The table agrees with the fixed rules of the memory semantics (module docstring): space 0 is
supported and writable (allocas and the heap live there), and every supported space has 8-byte
pointers indexed at 64 bits, all-zero null and is reached from space 0. -/
def uniform (T : Target) : Bool :=
  T.supports 0 && (T.space? 0).all (fun i => !i.readOnly) &&
    T.table.all fun (_, i) => i.ptrBytes == 8 && i.idxBits == 64 && i.nullAddr == 0 && i.viaGeneric

theorem uniform_all (T : Target) : T.uniform = true := by cases T <;> decide

/-- An entry a lookup finds is in the list. -/
theorem mem_of_lookup : ∀ {l : List (AddrSpace × ASInfo)} {s : AddrSpace} {i : ASInfo},
    l.lookup s = some i → (s, i) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: l, s, i, h => by
    by_cases hs : s = a
    · subst hs
      have : b = i := by simpa [List.lookup] using h
      simp [this]
    · have : (s == a) = false := by simp [hs]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- An entry the table looks up is in the table. -/
theorem mem_table {T : Target} {s : AddrSpace} {i : ASInfo} (h : T.space? s = some i) :
    (s, i) ∈ T.table := mem_of_lookup h

end Target

/-- **The reachability rule of the memory semantics**: through the generic space 0 every block;
through a space `via ≠ 0`, the blocks whose home is `via`. It is `Target.reaches` on every
`uniform` target (`Target.reaches_eq`); `addrspacecast` and the access check use it, so neither
reads the target. -/
def AddrSpace.reaches (via home : AddrSpace) : Bool := via == 0 || via == home

@[simp] theorem AddrSpace.reaches_zero (home : AddrSpace) : AddrSpace.reaches 0 home = true := rfl

@[simp] theorem AddrSpace.reaches_self (s : AddrSpace) : AddrSpace.reaches s s = true := by
  simp [AddrSpace.reaches]

/-- The memory's rule is the table's on a uniform target, for a supported static space and a
supported home (the front end admits only supported spaces; a block's home is the space the IR
allocated it in). -/
theorem Target.reaches_eq {T : Target} (hT : T.uniform = true) {via home : AddrSpace}
    (hv : T.supports via = true) (hh : T.supports home = true) :
    T.reaches via home = AddrSpace.reaches via home := by
  simp only [uniform, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨_, hall⟩ := hT
  simp only [supports, Option.isSome_iff_exists] at hh
  obtain ⟨i, hi⟩ := hh
  have hg : i.viaGeneric = true := by
    have := hall (home, i) (mem_table hi)
    simp only at this
    exact this.2
  simp only [reaches, hv, hi, hg, Bool.true_and, Bool.and_true, AddrSpace.reaches]
  cases h : via == home <;> cases h' : via == 0 <;> simp_all [Bool.or_comm]

/-- The address space of a pointer type or of a vector of pointers; `0` for any other type. -/
def Ty.ptrSpace : Ty → AddrSpace
  | .ptr as | .vec _ (.ptr as) => as
  | _ => 0

@[simp] theorem Ty.ptrSpace_ptr (as : AddrSpace) : (Ty.ptr as).ptrSpace = as := rfl

/-! ## x86-64 -/

/-- **x86-64 has one address space**, the default one. -/
theorem Target.x86_space? (s : AddrSpace) :
    Target.x86.space? s = if s = 0 then some {} else none := by
  by_cases h : s = 0
  · subst h; rfl
  · have : (s == 0) = false := by simp [h]
    simp [space?, table, List.lookup, this, h]

theorem Target.x86_supports (s : AddrSpace) : Target.x86.supports s = (s == 0) := by
  by_cases h : s = 0 <;> simp [supports, x86_space?, h]

/-- On x86-64 a space reaches only itself, which is space 0. -/
theorem Target.x86_reaches (via home : AddrSpace) :
    Target.x86.reaches via home = (via == 0 && home == 0) := by
  by_cases hv : via = 0 <;> by_cases hh : home = 0 <;>
    simp [reaches, x86_supports, x86_space?, hv, hh]

/-! ## Accesses -/

/-- The address-space part of a load or a store: the space of its pointer operand's type, and the
`!noalias.addrspace` ranges, half-open `[lo, hi)` like `!range` (`LangRef c46feed:9261-9289`): the
access is UB if the block it touches was allocated in one of them. `{}` is an access through
space 0 without the metadata, the only one x86-64 has. -/
structure AccSpace where
  via : AddrSpace := 0
  noalias : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- A home space lies in one of the `!noalias.addrspace` ranges. A range `[lo, hi)` with
`hi < lo` wraps around, as `!range`'s do (`LangRef c46feed:9269-9270`: "the same form as range
metadata"). A range with `lo = hi`, which `!range` forbids (it would be the empty or the full set),
the checker rejects (`AccSpace.rangesOk`); read here, it is the full set. -/
def AccSpace.excludes (sp : AccSpace) (home : AddrSpace) : Bool :=
  sp.noalias.any fun (lo, hi) => if lo < hi then lo ≤ home && home < hi else lo ≤ home || home < hi

/-- The `!noalias.addrspace` ranges are well formed, as `!range`'s must be (`LangRef
c46feed:9269-9270`; `!range`: "The range should not represent the full or empty set. That is,
`a!=b`", `:7862-7863`): no range has `lo = hi`. The bounds are `i32` constants (`:9270`), read
unsigned, so below `2³²`. -/
def AccSpace.rangesOk (sp : AccSpace) : Bool :=
  sp.noalias.all fun (lo, hi) => lo != hi && lo < 2 ^ 32 && hi < 2 ^ 32

end LLVM2Lean.IR
