import LLVM2Lean.Tests.IR.CallKept.Main

/-!
# Tests for `LLVM2Lean.IR.CallKept.Libc`

* **The lemmas.** A built-in's prelude and run under its limits keep `CallKept`, which gives the
  environment frame's assertion (`FrameA g (.env e)` is `CallKept g`) and a call's postcondition.
* **On runs.** `CallKept`'s clauses (`keptB`) hold across direct calls of built-ins
  (`Code.decl`): `printf` with a `%n` that stores into a global (the memory `Libc.format` returned
  is installed), `malloc` then `free`, `calloc`, `realloc`, `memcpy`. A `free` of a global is UB
  (`Mem.free`), so it ends no run that `CallKept` must cover.
-/

namespace LLVM2Lean.Tests.IR.CallKept.Libc

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.CallKept (keptB)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The lemmas -/

/-- The built-in branch of `envStep`: the prelude, then the run under the built-in's limits. -/
example (cfg : SemCfg) (m : Module) (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Keeps (do let args ← Libc.prelude f e dc; withLimits e (Libc.exec cfg m f e dc args)) :=
  (libc_prelude_keeps f e dc).bind fun args => withLimits_keeps (libc_exec_keeps cfg m f e dc args)

/-- An environment frame's assertion is kept by a built-in's run. -/
example (cfg : SemCfg) (m : Module) (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val)
    (g : Glob) :
    KT (FrameA g (.env e)) (withLimits e (Libc.exec cfg m f e dc args))
      (fun _ s => FrameA g (.env e) s) :=
  (withLimits_keeps (libc_exec_keeps cfg m f e dc args)).post g

/-! ## On runs -/

/-- `@fmt` is `"ab%n"`, `@cnt` an `i32` that `%n` and `memcpy` write, `@four` the constant 4. -/
def src : String := "
@fmt = private constant [5 x i8] c\"ab%n\\00\"
@cnt = global i32 0
@four = constant i32 4

declare i32 @printf(ptr, ...)
declare ptr @malloc(i64)
declare ptr @calloc(i64, i64)
declare ptr @realloc(ptr, i64)
declare void @free(ptr)
declare ptr @memcpy(ptr, ptr, i64)
"

/-- Call the declaration `name` directly (an environment frame running a built-in). -/
def callD (m : Module) (name : String) (args : List Val) (argTys : List Ty := []) : M Ret :=
  match m.decls.findIdx? (·.name == name) with
  | some d => Module.call {} m { code := .decl d, args, argTys }
  | none => throwIllFormed s!"no declaration @{name}"

/-- `x`'s result, and whether `CallKept` (as `keptB`) holds from its start to its end. -/
def kept {α : Type} (x : M α) : M (α × Bool) := do
  let s₀ ← get
  let r ← x
  return (r, keptB (globOf s₀.mem) (globOf (← get).mem))

/-- Initialise the module, push a caller's frame, then run `prog`. -/
def runLibc (prog : Module → Addrs → M Bool) : Option (Except Outcome Bool) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    let x : M Bool := do
      initModule m
      memWrite fun mm => .ok mm.pushFrame
      prog m (← getAddrs)
    match (x.run Orc.zero { mem := Mem.empty } : T Event (Except Outcome Bool × St)) with
    | .ret _ (.ok b, _) => some (.ok b)
    | .ret _ (.error e, _) => some (.error e)
    | .div _ => none

def isTrue : Option (Except Outcome Bool) → Bool
  | some (.ok b) => b
  | _ => false

def isUb : Option (Except Outcome Bool) → Bool
  | some (.error (.ub _)) => true
  | _ => false

/-- The `i32` at `p`, as a number. -/
def loadI32 (p : Ptr) : M Nat := do
  match ← memRead fun mm => mm.load (.int 32) (.val p) 4 with
  | .int 32 (.val x) => return x.toNat
  | _ => return 1000

-- `printf("ab%n", &cnt)` returns 2, stores 2 into `@cnt` (the memory `format` returned is
-- installed), and keeps `CallKept`.
#guard isTrue <| runLibc fun m L => do
  let fmt := L.globals[0]!
  let cnt := L.globals[1]!
  let (r, ok) ← kept (callD m "printf" [.ptr (.val fmt), .ptr (.val cnt)] [.ptr, .ptr])
  let c ← loadI32 cnt
  return ok && c == 2 && match r with
    | .ret (.int 32 (.val n)) => n.toNat == 2
    | _ => false

-- `malloc(16)` then `free` of its result: each keeps `CallKept`, and so does the pair.
#guard isTrue <| runLibc fun m _ => do
  let s₀ ← get
  let (r, ok₁) ← kept (callD m "malloc" [.int 64 (.val 16)])
  let (_, ok₂) ← kept (callD m "free" [match r with | .ret v => v | .unwind v => v])
  return ok₁ && ok₂ && keptB (globOf s₀.mem) (globOf (← get).mem)

-- `calloc(2, 4)`, then `realloc` of it to 32 bytes.
#guard isTrue <| runLibc fun m _ => do
  let (r, ok₁) ← kept (callD m "calloc" [.int 64 (.val 2), .int 64 (.val 4)])
  let (_, ok₂) ← kept (callD m "realloc"
    [match r with | .ret v => v | .unwind v => v, .int 64 (.val 32)])
  return ok₁ && ok₂

-- `memcpy(&cnt, &four, 4)` writes 4 into `@cnt`.
#guard isTrue <| runLibc fun m L => do
  let cnt := L.globals[1]!
  let (_, ok) ← kept (callD m "memcpy" [.ptr (.val cnt), .ptr (.val L.globals[2]!),
    .int 64 (.val 4)])
  return ok && (← loadI32 cnt) == 4

-- `free` of a global is UB (`Mem.free`: not a heap block).
#guard isUb <| runLibc fun m L => do
  let _ ← callD m "free" [.ptr (.val L.globals[1]!)]
  return true

end LLVM2Lean.Tests.IR.CallKept.Libc
