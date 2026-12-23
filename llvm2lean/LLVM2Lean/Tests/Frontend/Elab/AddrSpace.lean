import LLVM2Lean.Tests.Frontend.Elab.Basic
import LLVM2Lean.IR.Sem.Run

/-!
# Tests of address spaces in the front end, end to end

(docs: modules and global values, "Address spaces of a target")

x86-64 has the one space 0. Under `Options.gpu`, `nvptx64` modules elaborate with their spaces
(`IR.Target.nvptx`): `ptr addrspace(N)` types, globals in a space (a constant-space one read-only),
accesses through a space, `addrspacecast` as an instruction and as a constant expression,
`!noalias.addrspace`; shared and local globals start uninitialised (`ASInfo.staticInit`). Then the
elaborated modules run: a store through the shared space and a load through the generic one see the
same object; a cast to a space that does not reach it is poison, and the access through it UB;
`!noalias.addrspace` excluding the object's space is UB; the null pointer of a space other than 0
is `unsupported` to access, to cast and to step from with `getelementptr inbounds`. Last, what
stays `unsupported`, each named: atomics, address reads and comparisons in a space other than 0,
external globals of a space other than dynamic shared memory, unsupported spaces, initialisers of
shared and local memory other than zero, `undef` and `poison`. The GPU constructs (kernels, GPU
intrinsics, `convergent`, the globals the launch gives) are `LLVM2Lean/Tests/Frontend/Elab/Gpu.lean`'s.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.AddrSpace

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR LLVM2Lean.Tests.Frontend.Elab

/-- Elaborate in the GPU mode. -/
def elabGpu (s : String) : Except String IR.Module := do
  elaborateWith { gpu := true } (← parseModule s)

def gpuOk (s : String) : Bool :=
  match elabGpu s with
  | .ok m => m.check
  | .error _ => false

def gpuErr (s : String) : String :=
  match elabGpu s with
  | .ok _ => ""
  | .error e => e

def gpuRejects (s frag : String) : Bool := ((gpuErr s).splitOn frag).length > 1

def nvHeader : String :=
  "target datalayout = \"e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64\"\n\
   target triple = \"nvptx64-nvidia-cuda\"\n"

def nv (body : String) : String := nvHeader ++ body

/-! ## x86-64: space 0 only -/

#guard wfOk "define i32 @f(ptr addrspace(0) %p) {\n  %x = load i32, ptr addrspace(0) %p\n  ret i32 %x\n}"
#guard rejects "define i32 @f(ptr addrspace(1) %p) {\n  ret i32 0\n}" "address spaces of the target (x86-64)"
#guard rejects "@g = addrspace(3) global i32 0" "address space 3"

/-! ## nvptx64: the target and its layout -/

def tiny : String := nv "define i32 @f() {\n  ret i32 7\n}"
#guard gpuOk tiny
#guard (elabGpu tiny).toOption.map (·.target) == some .nvptx
-- Without the GPU mode, the triple is rejected; with another layout too.
#guard rejects tiny "GPU mode"
#guard gpuRejects ("target triple = \"nvptx64-nvidia-cuda\"\ndefine void @f() {\n  ret void\n}")
  "without a target datalayout"
#guard gpuRejects ("target datalayout = \"e-i64:64\"\ntarget triple = \"nvptx64-nvidia-cuda\"\n")
  "for nvptx64"
-- The 32-bit `nvptx` is not the GPU target.
#guard gpuRejects ("target triple = \"nvptx-nvidia-cuda\"\n") "unsupported target triple"
-- Layout: `i256` is 32-aligned there; `x86_fp80` is x86's.
#guard gpuRejects (nv "@g = global i256 0") "i256 on nvptx64"
#guard gpuRejects (nv "@g = global x86_fp80 0xK00000000000000000000") "x86_fp80 on nvptx64"

/-! ## Spaces: types, globals, accesses, casts -/

def spaces : String := nv "
@tile = internal addrspace(3) global [4 x i32] undef, align 4
@cst = internal addrspace(4) global i32 5, align 4
@gbl = internal addrspace(1) global i32 0, align 4

define i32 @f(i32 %i) {
  %s = getelementptr inbounds [4 x i32], ptr addrspace(3) @tile, i32 0, i32 %i
  store i32 %i, ptr addrspace(3) %s, align 4
  %g = addrspacecast ptr addrspace(3) %s to ptr
  %v = load i32, ptr %g, align 4
  %c = load i32, ptr addrspace(4) @cst, align 4
  %w = load i32, ptr addrspacecast (ptr addrspace(1) @gbl to ptr), align 4, !noalias.addrspace !0
  %r = add i32 %v, %c
  ret i32 %r
}
!0 = !{i32 3, i32 4}
"

#guard gpuOk spaces
#guard match elabGpu spaces with
  | .ok m => m.globals.toList.map (fun g => (g.space, g.isConst)) == [(3, false), (4, true), (1, false)]
  | .error _ => false
#guard match elabGpu spaces with
  | .ok m => match (block m 0 0).insts with
    | [.gep _ _ (.const (.global 0 3)) _ 3, .store _ _ _ _ _ none { via := 3, noalias := [] },
       .cast .addrspacecast _ (.ptr 3) (.ptr 0) _, .load _ _ _ _ _ none { via := 0, noalias := [] },
       .load _ (.const (.global 1 4)) _ _ _ none { via := 4, noalias := [] },
       .load _ (.const (.cast .addrspacecast _ (.ptr 1) (.ptr 0) (.global 2 1))) _ _ _ none
         { via := 0, noalias := [(3, 4)] }, .bin ..] => true
    | _ => false
  | .error _ => false

/-! ## Running them -/

/-- Parse, elaborate in the GPU mode, check and run `@f` with `args`. -/
def run (src : String) (args : List Val := []) : Except String (Except Outcome Ret) := do
  let m ← elabGpu src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "f") | throw "no function f"
  match runAt {} m f args with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

def i32 (n : Nat) : Val := .int 32 (.val (BitVec.ofNat 32 n))

def isUB (r : Except String (Except Outcome Ret)) : Bool := r matches .ok (.error (.ub _))

def isUnsupported (r : Except String (Except Outcome Ret)) : Bool :=
  r matches .ok (.error (.unsupported _))

/-- The run returned the `i32` `n`. -/
def returns (r : Except String (Except Outcome Ret)) (n : Nat) : Bool :=
  match r with
  | .ok (.ok (.ret (.int 32 (.val x)))) => x.toNat == n
  | _ => false

-- The store through the shared space and the load through the generic one see the same object:
-- `2 + 5`.
#guard returns (run spaces [i32 2]) 7
-- `!noalias.addrspace !{i32 1, i32 2}` on an access to a global of space 1: UB.
#guard isUB (run (nv "
@gbl = internal addrspace(1) global i32 0, align 4
define i32 @f() {
  %w = load i32, ptr addrspacecast (ptr addrspace(1) @gbl to ptr), align 4, !noalias.addrspace !0
  ret i32 %w
}
!0 = !{i32 1, i32 2}"))
-- A shared object cast to the global space, which does not reach it: the result's address is the
-- target's, `unsupported` (`Mem.castASRefusedF`).
#guard isUnsupported (run (nv "
@tile = internal addrspace(3) global i32 0, align 4
define i32 @f() {
  %g = addrspacecast ptr addrspace(3) @tile to ptr
  %b = addrspacecast ptr %g to ptr addrspace(1)
  %v = load i32, ptr addrspace(1) %b, align 4
  ret i32 %v
}"))
-- Casting back to the object's own space is the identity.
#guard returns (run (nv "
@tile = internal addrspace(3) global i32 undef, align 4
define i32 @f() {
  store i32 9, ptr addrspace(3) @tile, align 4
  %g = addrspacecast ptr addrspace(3) @tile to ptr
  %s = addrspacecast ptr %g to ptr addrspace(3)
  %v = load i32, ptr addrspace(3) %s, align 4
  ret i32 %v
}")) 9
-- A store into the constant space is UB.
#guard isUB (run (nv "
@cst = internal addrspace(4) global i32 5, align 4
define i32 @f() {
  store i32 1, ptr addrspace(4) @cst, align 4
  ret i32 0
}"))
-- A store of no byte there is `unsupported` (`Mem.zeroSizeAccess`): llubi makes only a `constant`
-- global constant, so it runs this one as defined, and no pass acts; a `constant` global outside
-- space 0 answers the same, since the block does not say which it is (`Mem.Fixed.constant`).
def zeroStoreAt (g : String) : Except String (Except Outcome Ret) := run (nv s!"
@cst = internal addrspace({g}, align 4
define i32 @f() \{
  store \{} zeroinitializer, ptr addrspace({g.takeWhile Char.isDigit}) @cst, align 4
  ret i32 0
}")
def zeroStoreRefused (g : String) : Bool :=
  match zeroStoreAt g with
  | .ok (.error (.unsupported why)) =>
    (why.splitOn "read-only global outside address space 0").length == 2
  | _ => false
#guard zeroStoreRefused "4) global i32 5"
#guard zeroStoreRefused "4) constant i32 5"
#guard zeroStoreRefused "1) constant i32 5"
#guard returns (zeroStoreAt "1) global i32 5") 0
-- A pointer stored at space 3 and reloaded as a generic one: its bits are an address in space
-- 3's numbering, which the semantics does not give, so the reload is `unsupported` (`Mem.loadU`).
#guard (match run (nv "
@tile = internal addrspace(3) global i32 undef, align 4
define i32 @f() {
  %slot = alloca ptr addrspace(3), align 8
  store ptr addrspace(3) @tile, ptr %slot, align 8
  %q = load ptr, ptr %slot, align 8
  %v = load i32, ptr %q, align 4
  ret i32 %v
}") with
  | .ok (.error e) => decide (e = Mem.addrRead)
  | _ => false)
-- `null` is the null block in every space. LangRef assumes it non-dereferenceable in space 0 only
-- (`LangRef c46feed:4876-4878`): an access through it is UB in space 0, `unsupported` in another,
-- where an object may sit at address 0 (`opt` keeps that access).
#guard isUB (run (nv "
define i32 @f() {
  %v = load i32, ptr null, align 4
  ret i32 %v
}"))
#guard isUnsupported (run (nv "
define i32 @f() {
  %v = load i32, ptr addrspace(3) null, align 4
  ret i32 %v
}"))
#guard isUnsupported (run (nv "
define i32 @f() {
  store i32 1, ptr addrspace(1) getelementptr (i8, ptr addrspace(1) null, i64 4), align 4
  ret i32 0
}"))
-- `getelementptr inbounds` off it with a nonzero offset: poison in space 0, `unsupported` in
-- another (the result may be in bounds of the object at 0); `nusw` alone reads the address only.
#guard match run (nv "
define ptr @f() {
  %p = getelementptr inbounds i8, ptr null, i64 4
  ret ptr %p
}") with
  | .ok (.ok (.ret (.ptr .poison))) => true
  | _ => false
#guard isUnsupported (run (nv "
define ptr addrspace(3) @f() {
  %p = getelementptr inbounds i8, ptr addrspace(3) null, i64 4
  ret ptr addrspace(3) %p
}"))
#guard (run (nv "
define ptr addrspace(3) @f() {
  %p = getelementptr nusw i8, ptr addrspace(3) null, i64 4
  ret ptr addrspace(3) %p
}")) matches .ok (.ok (.ret (.ptr (.val _))))
-- Its cast to another space would refer to that object: `unsupported`. So is the cast of space 0's
-- null, which designates no object: the result is the target's (`Mem.castASRefusedF`).
#guard isUnsupported (run (nv "
define ptr @f() {
  %p = addrspacecast ptr addrspace(3) null to ptr
  ret ptr %p
}"))
#guard isUnsupported (run (nv "
define ptr addrspace(3) @f() {
  %p = addrspacecast ptr null to ptr addrspace(3)
  ret ptr addrspace(3) %p
}"))
-- `nusw` off a block of another space: whether the address computation wraps is a question of
-- that space's addresses, the target's: `unsupported`; within the block (one past its end), the
-- pointer.
#guard isUnsupported (run (nv "
@tile = internal addrspace(3) global i32 0, align 4
define ptr addrspace(3) @f() {
  %p = getelementptr nusw i8, ptr addrspace(3) @tile, i64 8
  ret ptr addrspace(3) %p
}"))
#guard (run (nv "
@tile = internal addrspace(3) global i32 0, align 4
define ptr addrspace(3) @f() {
  %p = getelementptr nusw i8, ptr addrspace(3) @tile, i64 4
  ret ptr addrspace(3) %p
}")) matches .ok (.ok (.ret (.ptr (.val _))))
-- An address without provenance cast to another space: its address there is the target's,
-- `unsupported` too (`Mem.castASRefusedF`).
#guard isUnsupported (run (nv "
define ptr addrspace(3) @f() {
  %i = inttoptr i64 16 to ptr
  %p = addrspacecast ptr %i to ptr addrspace(3)
  ret ptr addrspace(3) %p
}"))

/-! ## `addrspacecast nonnull`

The flag asserts the source is not its space's null pointer; a null source gives poison
(`castNonnull`), where the plain cast of space 3's null is `unsupported` (above). A non-null
source casts as without the flag (its printing: `LLVM2Lean/Tests/Frontend/Printer.lean`). -/

#guard (run (nv "
define ptr @f() {
  %p = addrspacecast nonnull ptr addrspace(3) null to ptr
  ret ptr %p
}")) matches .ok (.ok (.ret (.ptr .poison)))
#guard (run (nv "
define ptr addrspace(3) @f() {
  %p = addrspacecast nonnull ptr null to ptr addrspace(3)
  ret ptr addrspace(3) %p
}")) matches .ok (.ok (.ret (.ptr .poison)))
-- Lane by lane: the null lane is poison, the other keeps its pointer.
#guard (run (nv "
@tile = internal addrspace(3) global [4 x i32] undef, align 4
define <2 x ptr> @f() {
  %v = insertelement <2 x ptr addrspace(3)> zeroinitializer, ptr addrspace(3) @tile, i32 1
  %p = addrspacecast nonnull <2 x ptr addrspace(3)> %v to <2 x ptr>
  ret <2 x ptr> %p
}")) matches .ok (.ok (.ret (.vec [.ptr .poison, .ptr (.val _)])))
#guard returns (run (nv "
@tile = internal addrspace(3) global [4 x i32] undef, align 4
define i32 @f() {
  store i32 7, ptr addrspace(3) @tile, align 4
  %g = addrspacecast nonnull ptr addrspace(3) @tile to ptr
  %v = load i32, ptr %g, align 4
  ret i32 %v
}")) 7
#guard match elabGpu (nv "
define ptr @f(ptr addrspace(3) %s) {
  %g = addrspacecast nonnull ptr addrspace(3) %s to ptr
  ret ptr %g
}") with
  | .ok m => match (block m 0 0).insts with
    | [.cast .addrspacecast fl (.ptr 3) (.ptr 0) _] => fl == { nonnull := true }
    | _ => false
  | .error _ => false

/-! ## Shared and local memory start uninitialised -/

-- `llc` drops a zero initialiser in spaces 3 and 5: read as `undef`, aggregates of zeros included.
-- Spaces 1 and 4 keep theirs.
#guard match elabGpu (nv "
@z = addrspace(3) global i32 0, align 4
@a = addrspace(3) global [2 x i32] zeroinitializer, align 4
@b = addrspace(3) global { i32, [2 x float] } { i32 0, [2 x float] [float 0.0, float 0.0] }
@l = addrspace(5) global i32 0, align 4
@u = addrspace(3) global i32 poison, align 4
@g = addrspace(1) global i32 0, align 4
@c = addrspace(4) global i32 0, align 4") with
  | .ok m => m.check && m.globals.toList.map (·.init) ==
      [some (.undef (.int 32)), some (.undef (.arr 2 (.int 32))),
       some (.undef (.struct false [.int 32, .arr 2 (.fp .float)])), some (.undef (.int 32)),
       some (.poison (.int 32)), some (.int 32 0), some (.int 32 0)]
  | .error _ => false
-- So a load of a zero-initialised shared global is poison, not 0.
#guard match run (nv "
@z = addrspace(3) global i32 0, align 4
define i32 @f() {
  %a = load i32, ptr addrspace(3) @z, align 4
  ret i32 %a
}") with
  | .ok (.ok (.ret (.int 32 .poison))) => true
  | _ => false
-- `llc` rejects any other initialiser there: `unsupported`; `-0.0` is not zero.
#guard gpuRejects (nv "@t = addrspace(3) global i32 5, align 4")
  "unsupported initialiser of a global in address space 3"
#guard gpuRejects (nv "@t = addrspace(5) global float -0.0, align 4")
  "unsupported initialiser of a global in address space 5"

-- Cast-free programs, checked against llubi 23.1.5 (`llubi F.ll`): a global of space 1
-- read under `!noalias.addrspace !{i32 3, i32 4}` and a constant of space 4, `7 * 5` (llubi: 35);
-- with the global's own space excluded, UB (llubi does not check `!noalias.addrspace`, LangRef
-- makes it UB, `LangRef c46feed:9285-9289`).
#guard returns (run (nv "
@g = internal addrspace(1) global i32 7, align 4
@c = internal addrspace(4) constant i32 5, align 4
define i32 @f() {
  %a = load i32, ptr addrspace(1) @g, align 4, !noalias.addrspace !0
  %b = load i32, ptr addrspace(4) @c, align 4
  %r = mul i32 %a, %b
  ret i32 %r
}
!0 = !{i32 3, i32 4}")) 35

/-! ## What stays `unsupported`, named -/

-- Atomics outside space 0, and atomics of a pointer of another space.
#guard gpuRejects (nv "define i32 @f(ptr addrspace(3) %p) {
  %x = atomicrmw add ptr addrspace(3) %p, i32 1 monotonic
  ret i32 %x
}") "atomics in address spaces other than 0"
-- A pointer of another space is a pointer: the operand-type messages do not blame LLVM.
#guard gpuRejects (nv "@slot = internal global ptr addrspace(3) null, align 8
@s = internal addrspace(3) global i32 undef, align 4
define i32 @f() {
  %r = cmpxchg ptr @slot, ptr addrspace(3) null, ptr addrspace(3) @s seq_cst seq_cst
  ret i32 0
}") "unsupported cmpxchg of ptr addrspace(3)"
#guard gpuRejects (nv "define ptr addrspace(3) @f(ptr %p, ptr addrspace(3) %q) {
  %r = atomicrmw xchg ptr %p, ptr addrspace(3) %q monotonic
  ret ptr addrspace(3) %r
}") "unsupported atomicrmw of ptr addrspace(3)"
-- `nest` is an ABI attribute of any pointer (`AttributeFuncs::typeIncompatible`).
#guard gpuOk (nv "define void @f(ptr addrspace(3) nest %p) {
  ret void
}")
#guard gpuRejects (nv "declare void @llvm.assume(i1)
define void @f(ptr addrspace(3) %p) {
  call void @llvm.assume(i1 true) [\"align\"(ptr addrspace(3) %p, i64 8)]
  ret void
}") "unsupported \"align\" bundle"
#guard gpuRejects (nv "define i32 @f(ptr addrspace(3) %p) {
  %x = load atomic i32, ptr addrspace(3) %p monotonic, align 4
  ret i32 %x
}") "atomics in address spaces other than 0"
-- Address reads and comparisons outside space 0 (`Target`: the layout numbers space 0 only).
#guard gpuRejects (nv "define i64 @f(ptr addrspace(3) %p) {
  %x = ptrtoint ptr addrspace(3) %p to i64
  ret i64 %x
}") "address space"
#guard gpuRejects (nv "define i1 @f(ptr addrspace(3) %p, ptr addrspace(3) %q) {
  %x = icmp eq ptr addrspace(3) %p, %q
  ret i1 %x
}") "address space"
-- An external global of a space other than dynamic shared memory, tensor memory (space 6), and a
-- pointer attribute outside space 0.
#guard gpuRejects (nv "@ext = external addrspace(1) global i32, align 4") "another module's"
#guard gpuRejects (nv "@ext = external addrspace(3) global [4 x i32], align 4") "another module's"
#guard gpuRejects (nv "define void @f(ptr addrspace(6) %p) {
  ret void
}") "address space"
#guard gpuRejects (nv "define void @f(ptr addrspace(3) nonnull %p) {
  ret void
}")
  "only the pointers of address space 0"
-- Intrinsics overloaded on a pointer of another space.
#guard gpuRejects (nv "declare void @llvm.memset.p3.i64(ptr addrspace(3), i8, i64, i1)
define void @f(ptr addrspace(3) %p) {
  call void @llvm.memset.p3.i64(ptr addrspace(3) %p, i8 0, i64 4, i1 false)
  ret void
}") "address space other than 0"

end LLVM2Lean.Tests.Frontend.Elab.AddrSpace
