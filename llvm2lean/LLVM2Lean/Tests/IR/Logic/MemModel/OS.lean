import LLVM2Lean.IR.Spec.MemModel.OS
import LLVM2Lean.IR.Own.WithOs
import LLVM2Lean.IR.Concurrency.HeapKit
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.Frontend.Elab

/-!
# The memory and the OS state as one memory

The lens `osL` and the pairs of `IR/Spec/MemModel/OS.lean` on concrete states; the lifts of
`IR/Concurrency/HeapKit.lean`'s triples into the product of the heap and the OS state (the store,
the load and the read-modify-write of an `i32` cell lift unchanged, each a heap request, which keeps
the OS state by disjointness); a call contract lifted after a call rule
(`IR/Own/WithOs.lean`); and runs of programs that call the C library and the C++ runtime, which
end with the OS state they started with (`Module.call_keepsOs`, `IR/Spec/KeepsOs.lean`).
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.OS

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.Memory MemModel MProp
open scoped FVM.Memory.Product

/-- A state whose OS state has taken one fresh id. -/
def s₁ : St := { mem := Mem.empty, os := { OS.State.init {} with next := 1 } }

-- Writing the OS state keeps the memory; writing the memory keeps the OS state.
#guard (osL.set (OS.State.init {}) s₁).mem.blocks.size == s₁.mem.blocks.size
#guard (stL.set Mem.empty s₁).os.next == 1
#guard (heapL.set Mem.empty.heap s₁).os.next == 1
-- The pair reads both parts and writes both.
#guard (stOsL.get s₁).2.next == 1
#guard (stOsL.set (Mem.empty, OS.State.init {}) s₁).os.next == 0

example : LensDisjoint heapOsL stackL := heapOsL_stackL_disjoint

/-! ## `HeapKit`'s triples, lifted -/

section HeapKit

variable {Φ : Glob → Prop} {p : Ptr} {QE : HEAssn} {D : DivPost Event}

/-- **The store**, through the heap and the OS state. -/
example (hΦ : ∀ g, Φ g → AccessOK g p 4 4 .write) (x : BitVec 32) (F : LProp) :
    LTriple heapOsL (store32 p x)
      (SAssn.inl fun _ s _ r => onGlob Φ (heapL.get s) ∧ (any32 p ∗ F) r)
      (fun _ => SAssn.inl (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 Perm.full p x ∗ F) r))
      (SEAssn.inl QE) D :=
  LTriple.withOsH (by rw [store32_eq]; exact fixesOs_memOpH _) (triple_store32 hΦ x F)

/-- **The load**, through the heap and the OS state. -/
example (hΦ : ∀ g, Φ g → AccessOK g p 4 4 .read) (q : Perm) (x : BitVec 32) (F : LProp) :
    LTriple heapOsL (load32 p)
      (SAssn.inl fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 q p x ∗ F) r)
      (fun v => SAssn.inl fun _ s _ r =>
        v = syncI32 x ∧ (onGlob Φ (heapL.get s) ∧ (pt32 q p x ∗ F) r))
      (SEAssn.inl QE) D :=
  LTriple.withOsH (by rw [load32_eq]; exact fixesOs_memOpH _) (triple_load32 hΦ q x F)

/-- **The read-modify-write**, through the heap and the OS state. -/
example (hΦ : ∀ g, Φ g → AccessOK g p 4 4 .write) (u : Mem.RmwUpd) (res : Val)
    (w : Option Val) (hw : ∀ v, w = some v → (Ty.int 32).admits v = true) (q : Perm)
    (hq : w.isSome = true → q = Perm.full) (x y : BitVec 32)
    (hy : rmwCells (.int 32) p (bytes32 p x) w = bytes32 p y)
    (hu : ∀ g : Glob, u (globRecs g) (syncI32 x) = .ok (res, w)) (F : LProp) :
    LTriple heapOsL (memOp heapL id (HOp.rmw (.int 32) (.val p) 4 u) : M Val)
      (SAssn.inl fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 q p x ∗ F) r)
      (fun v => SAssn.inl fun _ s _ r =>
        v = res ∧ (onGlob Φ (heapL.get s) ∧ (pt32 q p y ∗ F) r))
      (SEAssn.inl QE) D :=
  LTriple.withOsH (fixesOs_memOpH _) (triple_rmw32 hΦ u res w hw q hq x y hy hu F)

end HeapKit

/-! ## Call contracts, lifted -/

section Call

variable [Who] {cfg : SemCfg} {m : Module} {c : CallTarget}
  {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
  {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
  {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}

/-- A call rule, then the lift: a fact on the global part kept across the call, through the
memory and the OS state. -/
example (hm : m.noOsCalls = true) {Φ : Glob → Prop} (hΦ : CallKept.CallStable Φ)
    (h : LTriple stL (Module.call cfg m c) P Q QE D) :
    LTriple stOsL (Module.call cfg m c)
      (SAssn.inl fun o s hi r => P o s hi r ∧ Φ (globOf s.mem))
      (fun v => SAssn.inl fun o s hi r => Q v o s hi r ∧ Φ (globOf s.mem)) (SEAssn.inl QE) D :=
  Module.call_withOs hm (Module.call_rule hΦ h)

/-- Every call of a module without system calls keeps the OS state, its declarations included. -/
example (hm : m.noOsCalls = true) : Fixes StG.os (Module.call cfg m c) :=
  Module.call_keepsOs cfg m hm c

end Call

/-! ## Runs that keep the OS state

A program that writes through `puts` and `printf`, allocates and frees, and registers an exit
handler, run from a state whose OS state has given out seven ids: the run ends with the same. -/

/-- The OS state with seven ids given out. -/
def os₇ : OS.State PosixExt := { OS.State.init {} with next := 7 }

/-- The next fresh id of the OS state a run of `main` returns with, at the zero oracle, from a
state holding `os₇`; none if the run raises an outcome or does not end. -/
def nextAfter (src : String) : Option Nat := do
  let m ← (Frontend.elaborateText src).toOption
  let f ← m.funcs.findIdx? (·.name == "main")
  let setup : M CallTarget := do
    modify (·.setOs os₇)
    Exec.callSetup m f []
  match (Exec.run {} m setup Orc.zero (fun () _ _ => ()) 100000 ()).1 with
  | .done _ (.ok (.ret _), s) => some s.os.next
  | _ => none

/-- `puts`, `printf`, `malloc`, `free` and `__cxa_atexit`. -/
def libcSrc : String := "
@s = constant [3 x i8] c\"hi\\00\"
@f = constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @puts(ptr)
declare i32 @printf(ptr, ...)
declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @__cxa_atexit(ptr, ptr, ptr)
define void @h(ptr %x) {
  ret void
}
define i32 @main() {
  %a = call i32 @puts(ptr @s)
  %b = call i32 (ptr, ...) @printf(ptr @f, i32 42)
  %p = call ptr @malloc(i64 8)
  call void @free(ptr %p)
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  ret i32 0
}
"

#guard nextAfter libcSrc == some 7

/-- Whether the module of `src` makes no system call (`Module.noOsCalls`); none if it does not
elaborate. -/
def noOsCallsOf (src : String) : Option Bool :=
  (Frontend.elaborateText src).toOption.map Module.noOsCalls

-- The program above declares no POSIX entry, so `Module.call_keepsOs` covers it; a module that
-- declares `write` or `_exit` at their prototypes does not, one that declares `write` at another
-- prototype (no built-in) does.
#guard noOsCallsOf libcSrc == some true
#guard noOsCallsOf "declare i64 @write(i32, ptr, i64)" == some false
#guard noOsCallsOf "declare void @_exit(i32)" == some false
#guard noOsCallsOf "declare i32 @write(i32)" == some true

/-- `m` with every `call` of its functions made a call of the raw entry (`Intrinsic.syscall`). -/
def toRaw (m : Module) : Module :=
  { m with funcs := m.funcs.map fun fn => { fn with blocks := fn.blocks.map fun b =>
      { b with insts := b.insts.map fun
        | .call c => .call { c with callee := .intrinsic (.syscall 0 true) }
        | i => i } } }

-- A call of the raw entry is a system call too.
#guard ((Frontend.elaborateText libcSrc).toOption.map (Module.noOsCalls ∘ toRaw)) == some false

end LLVM2Lean.Tests.IR.Logic.MemModel.OS
