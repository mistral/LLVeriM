import Equiv.Ops.AccessFreeF4

/-!
# `accessFree` instances and mutations

Concrete runs, evaluated by the kernel, of LLVM2Lean's F4 builtins under their own limits
(`withLimits`, as `envStep` runs them) and of the `llvm.memset` intrinsic, from the fast path
(`St.init`, `accessFree = true`), ending on it (`AccessFreeF4`'s lemmas, checked on real traces).

Mutations:
* a builtin's attributes with `memory(read)` (uniform `read`), activation kept open (`stays`):
  the run ends off the fast path, so `keepsFree_withLimits`'s `memory(...)` hypothesis is needed;
* a state with `tagged = true` is off the fast path whatever its activations.
-/

namespace Equiv.Ops.AccessFreeF4Examples
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Ops

/-- Whether a run ended (value or outcome) on the fast path. -/
def afAfter? {α : Type} : T Event (Except Outcome α × St) → Bool
  | .ret _ (_, s) => s.accessFree
  | _ => false

/-- Whether a run ended with a value. -/
def okAfter? {α : Type} : T Event (Except Outcome α × St) → Bool
  | .ret _ (.ok _, _) => true
  | _ => false

local instance : Who := Who.main

theorem init_free : St.init.accessFree = true := by decide

/-- An environment frame with F4's attributes (none). -/
def e0 : EnvFrame := { decl := 0, args := [] }

def dc0 (n : String) : Decl := { name := n, ty := { ret := .void, params := [] } }

def mallocRun : T Event (Except Outcome Libc.Res × St) :=
  (withLimits e0 (Libc.exec {} {} .malloc e0 (dc0 "malloc") [.int 64 (.val 16)]) Libc.Res.endsRun
    : M Libc.Res).run Orc.zero St.init

theorem mallocRun_ok : okAfter? mallocRun = true := by decide +kernel
theorem mallocRun_free : afAfter? mallocRun = true := by decide +kernel

/-- `malloc(16)` then `free` of its result, each under its own limits. -/
def mallocFree : M Libc.Res := do
  match ← withLimits e0 (Libc.exec {} {} .malloc e0 (dc0 "malloc") [.int 64 (.val 16)])
      Libc.Res.endsRun with
  | .ret p => withLimits e0 (Libc.exec {} {} .free e0 (dc0 "free") [p]) Libc.Res.endsRun
  | r => pure r

def mallocFreeRun : T Event (Except Outcome Libc.Res × St) := mallocFree.run Orc.zero St.init

theorem mallocFreeRun_ok : okAfter? mallocFreeRun = true := by decide +kernel
theorem mallocFreeRun_free : afAfter? mallocFreeRun = true := by decide +kernel

/-- `putchar(65)`: one output event. -/
def putcharRun : T Event (Except Outcome Libc.Res × St) :=
  (withLimits e0 (Libc.exec {} {} .putchar e0 (dc0 "putchar") [.int 32 (.val 65)])
    Libc.Res.endsRun : M Libc.Res).run Orc.zero St.init

theorem putcharRun_ok : okAfter? putcharRun = true := by decide +kernel
theorem putcharRun_free : afAfter? putcharRun = true := by decide +kernel

/-- `llvm.memset` of 4 bytes of a `malloc`'d block to 7. -/
def memsetTy : FnTy := { ret := .void, params := [.ptr 0, .int 8, .int 64, .int 1] }

def mallocMemset : M Val := do
  match ← withLimits e0 (Libc.exec {} {} .malloc e0 (dc0 "malloc") [.int 64 (.val 16)])
      Libc.Res.endsRun with
  | .ret (.ptr p) =>
    Intrinsic.exec .memset [.ptr p, .int 8 (.val 7), .int 64 (.val 4), .int 1 (.val 0)]
      memsetTy { bulkLimit := none, fp := {} }
  | _ => pure .unit

def mallocMemsetRun : T Event (Except Outcome Val × St) := mallocMemset.run Orc.zero St.init

theorem mallocMemsetRun_ok : okAfter? mallocMemsetRun = true := by decide +kernel
theorem mallocMemsetRun_free : afAfter? mallocMemsetRun = true := by decide +kernel

/-! ## Mutations -/

/-- **Mutation: `memory(read)` attributes** with the activation kept open (`stays`, as for
`exit`): the run ends off the fast path. `keepsFree_withLimits` needs the `memory(...)`
hypothesis for the activation's own run (and `accessFree_builtin_F4` for `endsRun`'s). -/
def memRead : MemEffects :=
  { argmem := .read, inaccessiblemem := .read, errnomem := .read, other := .read }

def eRead : EnvFrame := { decl := 0, args := [], attrs := { mem := memRead } }

def readStaysRun : T Event (Except Outcome Libc.Res × St) :=
  (withLimits eRead (Libc.exec {} {} .putchar eRead (dc0 "putchar") [.int 32 (.val 65)])
    (fun _ => true) : M Libc.Res).run Orc.zero St.init

theorem readStaysRun_not_free : afAfter? readStaysRun = false := by decide +kernel

theorem eRead_not_readwrite : eRead.attrs.mem.uniform?.getD .readwrite ≠ .readwrite := by decide

/-- Inside a `memory(read)` builtin the state is off the fast path, so its `checkEffect`s are
the slow path's (the intrinsics' `run_*_free` lemmas do not apply). -/
def readInside : M Bool :=
  withLimits eRead (do return (← get).accessFree) (fun _ => false)

theorem readInside_off : (match readInside.run Orc.zero St.init with
    | .ret _ (.ok b, _) => b | _ => true) = false := by decide +kernel

/-- **Mutation: a tagged state** (a pointer with a root was made) is off the fast path. -/
theorem tagged_not_free : ({ St.init with tagged := true } : St).accessFree = false :=
  St.accessFree_of_tagged rfl

end Equiv.Ops.AccessFreeF4Examples
