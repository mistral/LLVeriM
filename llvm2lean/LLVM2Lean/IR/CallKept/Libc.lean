import LLVM2Lean.IR.CallKept.Attrs
import LLVM2Lean.IR.CallKept.Float
import LLVM2Lean.IR.CallKept.Intrinsic

/-!
# The built-in C library keeps `CallKept`

A built-in library function (`IR/Sem/Libc.lean`, docs: library functions, "Built-in C library
functions") runs in an environment frame, which pushes no memory frame (`init`), so its frame
assertion is `CallKept g` itself (`FrameA`). Its steps keep `CallKept` from the state they start in
(`Keeps`): `Libc.prelude` only reads; the heap functions create a block owned by no frame
(`Mem.malloc`, `Mem.calloc`, `Mem.realloc`) or set a block's liveness (`Mem.free`, `realloc`'s
free); `memcpy`, `memmove`, `memset` and `printf`'s `%n` write bytes; the output functions emit
events; the `<math.h>` ones draw a NaN result's choice (`keeps_pick`). None touches the frames,
`used` or a `hidden` flag: only the frame and stack operations (`pushFrameB`, `popFrame`, `alloca`,
`stacksave`, `stackrestore`, `IR/Memory/Mem.lean`) and a `tail` call's hide (`hideFrame`,
`IR/Sem/Step.lean`) do. `withLimits` pushes and pops an activation, outside the memory.

`printf` is the one step that is not a composition of such steps: it installs the memory its
second `Libc.format` call returns (`setMem`), a call made after the effect checks of the accesses
the first one found. The installed memory is `CallKept` from the memory that second call read
(`callKept_format`: `%n` stores write bytes), and the steps between that read and the install
change no memory, so `keeps_format_bind` carries the dependency (`KeepsFrom`,
`IR/CallKept/Keeps.lean`).

The memory lemmas of the heap and the bulk operations (`callKept_free`, `callKept_calloc`,
`callKept_realloc`, `callKept_memcpy`, …) are `IR/CallKept/Mem.lean`'s.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound
variable {w : Who}

variable {α β : Type}

/-! ## The steps of the built-ins -/

/-- The leaves of the built-ins' steps, besides `ck_keeps_leaf`'s. -/
syntax "libc_leaf" : tactic
macro_rules
  | `(tactic| libc_leaf) => `(tactic| first
    | ((with_reducible refine Keeps.liftMem ?_) <;> (intro mm a mm' h; first
        | exact callKept_malloc h | exact callKept_calloc h | exact callKept_realloc h))
    | ((with_reducible refine Keeps.memWrite ?_) <;> (intro mm mm' h; first
        | exact callKept_free h | exact callKept_memcpy h | exact callKept_memmove h
        | exact callKept_memset h | (cases h; exact callKept_maskCopied _ _ _ _)))
    | with_reducible exact Keeps.chooseInt
    | with_reducible exact Keeps.chooseEnv
    | with_reducible exact Keeps.emit _
    | with_reducible exact keeps_checkEffect
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_poisonInits
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_asPtr)

/-- After a free request, its function-`nofree` verdict (`fnNofreeAfter`): nothing written. -/
theorem keeps_fnNofreeAfter {α : Type} {why : Option String} {v : α} :
    Keeps (fnNofreeAfter why v : M α) := by
  unfold fnNofreeAfter
  repeat' (first | keeps_struct | ck_keeps_leaf)

macro_rules | `(tactic| libc_leaf) => `(tactic| with_reducible exact keeps_fnNofreeAfter)

theorem keeps_natArg {w : Nat} {v : Val} : Keeps (Libc.natArg w v) := by
  unfold Libc.natArg; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_allocOk {cfg : SemCfg} {size freed : Nat} : Keeps (Libc.allocOk cfg size freed) := by
  unfold Libc.allocOk Libc.allocSucceeds Libc.heapFits
  repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_bulkGuard {cfg : SemCfg} {what : String} {n : Nat} :
    Keeps (Libc.bulkGuard cfg what n) := by
  unfold Libc.bulkGuard; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_cArea {p : Val} {n : Nat} {acc : Mem.Access} : Keeps (Libc.cArea p n acc) := by
  unfold Libc.cArea; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_cStr {p : PPtr} {max : Option Nat} {defer : Bool} : Keeps (Libc.cStr p max defer) := by
  unfold Libc.cStr; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

/-! S36: the POSIX entry, output through descriptors 1 and 2 -/
theorem keeps_outTarget {fd : Nat} : Keeps (Libc.outTarget fd) := by
  unfold Libc.outTarget; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_emitTo {to : Libc.OutTo} {out : List UInt8} : Keeps (Libc.emitTo to out) := by
  unfold Libc.emitTo; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

macro_rules | `(tactic| libc_leaf) => `(tactic| with_reducible exact keeps_outTarget)
macro_rules | `(tactic| libc_leaf) => `(tactic| with_reducible exact keeps_emitTo)
/-! End of S36's output block -/

theorem keeps_writeOrFail {out : Array Char} {fd : Nat} : Keeps (Libc.writeOrFail out fd) := by
  unfold Libc.writeOrFail Libc.write; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_outEnd? {e : EnvFrame} : Keeps (Libc.outEnd? e) := by
  unfold Libc.outEnd?; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_barCheck {p : PPtr} {n : Nat} : Keeps (Libc.barCheck p n) := by
  unfold Libc.barCheck; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_scan {stop : UInt8 → UInt8 → Bool} {q : Ptr} {q₂ : Option Ptr} :
    ∀ (fuel i : Nat), Keeps (Libc.scan stop q q₂ fuel i)
  | 0, _ => by unfold Libc.scan; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)
  | fuel + 1, _ => by
    have ih := keeps_scan (stop := stop) (q := q) (q₂ := q₂) fuel
    unfold Libc.scan
    repeat' (first | keeps_struct | with_reducible exact ih _ | libc_leaf | ck_keeps_leaf)

theorem keeps_areaBytes {q : Ptr} {n : Nat} {ur : List Nat} {pz : Option InitPz} :
    Keeps (Libc.areaBytes q n ur pz) := by
  unfold Libc.areaBytes; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_derefFirst {a b : Val} {na nb : Nat} : Keeps (Libc.derefFirst a b na nb) := by
  unfold Libc.derefFirst
  repeat' (first | keeps_struct | with_reducible exact keeps_cArea | libc_leaf | ck_keeps_leaf)

/-- The string readers' reads: their steps are reads and the helpers above. -/
macro "strread_leaf" : tactic => `(tactic| first
  | with_reducible exact keeps_cArea
  | with_reducible exact keeps_cStr
  | with_reducible exact keeps_bulkGuard
  | with_reducible exact keeps_barCheck
  | with_reducible exact keeps_areaBytes
  | with_reducible exact keeps_derefFirst)

theorem keeps_readArea {cfg : SemCfg} {what : String} {p : Val} {n : Nat} :
    Keeps (Libc.readArea cfg what p n) := by
  unfold Libc.readArea; repeat' (first | keeps_struct | strread_leaf | libc_leaf | ck_keeps_leaf)

theorem keeps_readPair {cfg : SemCfg} {what : String} {a b : Val} {n : Nat} :
    Keeps (Libc.readPair cfg what a b n) := by
  unfold Libc.readPair; repeat' (first | keeps_struct | strread_leaf | libc_leaf | ck_keeps_leaf)

theorem keeps_readStr {p : Val} : Keeps (Libc.readStr p) := by
  unfold Libc.readStr; repeat' (first | keeps_struct | strread_leaf | libc_leaf | ck_keeps_leaf)

theorem keeps_readStrPair {a b : Val} : Keeps (Libc.readStrPair a b) := by
  unfold Libc.readStrPair
  repeat' (first | keeps_struct | strread_leaf | (with_reducible exact keeps_readStr) | libc_leaf | ck_keeps_leaf)

theorem keeps_checkFree {b : BlockId} {via : Option Ptr} {fam : Option Fam} :
    Keeps (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]
  repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_freeGuard {dc : Decl} {pa : ParamAttrs} {p : PPtr} {fam : Option Fam}
    {size : Option Nat} {frees noreturn : Bool} :
    Keeps (Libc.freeGuard dc pa p fam size frees noreturn) := by
  unfold Libc.freeGuard
  split
  · split
    · -- The rest after the `nofree` check, a join point: walked once, not once per branch.
      lift_lets; extract_lets jp
      have hjp : ∀ x, Keeps (jp x) := by
        intro x; simp only [jp]
        repeat' (first
          | keeps_struct
          | with_reducible exact keeps_checkFree
          | libc_leaf
          | ck_keeps_leaf)
      clear_value jp
      repeat' (first | with_reducible exact hjp _ | keeps_struct | libc_leaf | ck_keeps_leaf)
    · repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)
  · repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)

theorem keeps_freeChecked {dc : Decl} {fam : Fam} {p : PPtr} {noreturn : Bool} :
    Keeps (Libc.freeChecked dc fam p noreturn) := by
  unfold Libc.freeChecked
  repeat' (first | keeps_struct | with_reducible exact keeps_freeGuard | libc_leaf | ck_keeps_leaf)

theorem keeps_deleteChecked {dc : Decl} {fam : Fam} {p : PPtr} {size : Option Nat} {noreturn : Bool} :
    Keeps (Libc.deleteChecked dc fam p size noreturn) := by
  unfold Libc.deleteChecked
  repeat' (first | keeps_struct | with_reducible exact keeps_freeGuard | libc_leaf | ck_keeps_leaf)

/-- The store into the `errno` object (`Libc.errnoStore`), a global no frame owns. -/
theorem keeps_errnoStore {code : Option Nat} : Keeps (Libc.errnoStore code) := by
  unfold Libc.errnoStore
  simp only [checkForeign_mem, pure_bind]
  repeat' (first
    | keeps_struct
    | (with_reducible refine Keeps.memWrite fun _ _ h => ?_
       exact callKept_initGlobal h)
    | libc_leaf
    | ck_keeps_leaf)

/-- `errno` set on a failure path (`Libc.errnoSet`) reads the activations, then stores into the
`errno` object. -/
theorem keeps_errnoSet {e : EnvFrame} {dc : Decl} {failed : Bool} {code : Option Nat} :
    Keeps (Libc.errnoSet e dc failed code) := by
  unfold Libc.errnoSet
  repeat' (first | keeps_struct | with_reducible exact keeps_errnoStore | ck_keeps_leaf)

/-- `__errno_location` (`Libc.execErrno`) reads the state only. -/
theorem libc_execErrno_keeps (args : List Val) : Keeps (Libc.execErrno args) := by
  unfold Libc.execErrno
  repeat' (first | keeps_struct | ck_keeps_leaf)

/-! ## `printf`'s memory

`printf` installs the memory `Libc.format` returned (`setMem`, `Libc.exec`): the memory it started
from, after the `%n` stores (`Libc.storeCount`, a `Mem.store`), which write bytes only. -/

theorem except_bind_ok {ε γ δ : Type} {x : Except ε γ} {f : γ → Except ε δ} {b : δ}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem callKept_storeCount {mm mm' : Mem} {s : Libc.Spec} {a : Libc.Arg} {n : Nat}
    (h : Libc.storeCount mm s a n = .ok mm') : CallKept (globOf mm) (globOf mm') := by
  unfold Libc.storeCount at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      exact callKept_store h

theorem callKept_formatGo (bulk : Option Nat) : ∀ (n : Nat) (fmt : List Char)
    (args : List Libc.Arg) (out : Array Char) (mem : Mem) (acc : List Libc.Acc) (dfr blind : Bool)
    {r : Array Char × Mem × List Libc.Acc},
    Libc.format.go bulk n fmt args out mem acc dfr blind = .ok r →
      CallKept (globOf mem) (globOf r.2.1)
  | 0, _, _, _, _, _, _, _, _, h => by unfold Libc.format.go at h; cases h
  | n + 1, fmt, args, out, mem, acc, dfr, blind, r, h => by
    unfold Libc.format.go at h
    split at h
    · cases h
    · cases h; exact CallKept.refl _
    · exact callKept_formatGo bulk _ _ _ _ _ _ _ _ h
    · dsimp only at h
      obtain ⟨⟨sp, cs⟩, -, h⟩ := except_bind_ok h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · obtain ⟨mem', hs, h⟩ := except_bind_ok h
          obtain ⟨_, -, h⟩ := except_bind_ok h
          exact (callKept_storeCount hs).trans (callKept_formatGo bulk _ _ _ _ _ _ _ _ h)
        · obtain ⟨_, -, h⟩ := except_bind_ok h
          split at h
          · obtain ⟨_, -, h⟩ := except_bind_ok h
            obtain ⟨_, -, h⟩ := except_bind_ok h
            obtain ⟨_, -, h⟩ := except_bind_ok h
            exact callKept_formatGo bulk _ _ _ _ _ _ _ _ h
          · obtain ⟨_, -, h⟩ := except_bind_ok h
            exact callKept_formatGo bulk _ _ _ _ _ _ _ _ h
    · exact callKept_formatGo bulk _ _ _ _ _ _ _ _ h

theorem callKept_format {mm : Mem} {fmt : List Char} {args : List Libc.Arg} {bulk : Option Nat}
    {r : Array Char × Mem × List Libc.Acc} (h : Libc.format mm fmt args bulk = .ok r) :
    CallKept (globOf mm) (globOf r.2.1) :=
  callKept_formatGo bulk _ _ _ _ _ _ _ _ h

/-- **`printf`'s formatting, then its continuation**: the memory `Libc.format` returns is
`CallKept` from the one it read, so the continuation may install it (`KeepsFrom`). -/
theorem keeps_format_bind {fmt : List Char} {tys : List Libc.Arg} {b : Option Nat}
    {k : Array Char × Mem × List Libc.Acc → M β}
    (hk : ∀ out mem accs, KeepsFrom mem (k (out, mem, accs))) :
    Keeps (getMem >>= fun mm => IR.liftExcept (Libc.format mm fmt tys b) >>= k) := by
  intro s₀
  refine (KT.getMem (P := (· = s₀))).bind fun mm => ?_
  refine KT.bind (R := fun r s => s = s₀ ∧ Libc.format s₀.mem fmt tys b = .ok r)
    (KT.liftExcept fun s ⟨hm, hs⟩ a ha => ⟨hs, by subst hs; rw [← hm]; exact ha⟩) fun r => ?_
  obtain ⟨out, mem, accs⟩ := r
  refine KT.intro fun s ⟨hs, hf⟩ => ?_
  subst hs
  exact (hk out mem accs s (callKept_format hf)).conseq (fun _ h => h) fun _ _ h => h

/-! ## The built-ins -/

theorem keeps_heapAlloc {cfg : SemCfg} {fam : Fam} {size : Nat} :
    Keeps (Libc.heapAlloc cfg fam size) := by
  unfold Libc.heapAlloc
  repeat' (first | keeps_struct | with_reducible exact keeps_allocOk | libc_leaf | ck_keeps_leaf)

theorem keeps_newAlloc {cfg : SemCfg} {fam : Fam} {size : Nat} :
    Keeps (Libc.newAlloc cfg fam size) := by
  unfold Libc.newAlloc
  repeat' (first | keeps_struct | with_reducible exact keeps_allocOk | libc_leaf | ck_keeps_leaf)

/-- The steps of a built-in's run, `printf`'s installed memory included (`keeps_format_bind`,
`KeepsFrom`). -/
syntax "libc_step" : tactic
macro_rules
  | `(tactic| libc_step) => `(tactic| first
    | (with_reducible refine keeps_format_bind fun _ _ _ => ?_) <;> dsimp only
    | with_reducible refine KeepsFrom.setMem_bind fun _ => ?_
    | with_reducible exact KeepsFrom.ub_bind _
    | with_reducible exact KeepsFrom.unsupported_bind _
    | with_reducible refine KeepsFrom.ite_split (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine KeepsFrom.of_keeps ?_
    | keeps_struct
    | with_reducible exact keeps_natArg
    | with_reducible exact keeps_allocOk
    | with_reducible exact keeps_bulkGuard
    | with_reducible exact keeps_cArea
    | with_reducible exact keeps_cStr
    | with_reducible exact keeps_barCheck
    | with_reducible exact keeps_scan _ _
    | with_reducible exact keeps_readArea
    | with_reducible exact keeps_readPair
    | with_reducible exact keeps_readStr
    | with_reducible exact keeps_readStrPair
    | with_reducible exact keeps_derefFirst
    | with_reducible exact keeps_writeOrFail
    | with_reducible exact keeps_outEnd?
    | with_reducible exact keeps_freeChecked
    | with_reducible exact keeps_deleteChecked
    | with_reducible exact keeps_errnoSet
    | with_reducible exact keeps_freeGuard
    | with_reducible exact keeps_heapAlloc
    | with_reducible exact keeps_newAlloc
    | with_reducible exact keeps_checkFree
    | with_reducible exact keeps_pick _ _
    | libc_leaf
    | ck_keeps_leaf)

/-! The string writers' steps (`IR/Sem/Libc/StrWrite.lean`). -/

theorem keeps_overlapUB {what : String} {d : Ptr} {nd : Nat} {s : Ptr} {ns : Nat} :
    Keeps (Libc.overlapUB what d nd s ns : M Unit) := by
  unfold Libc.overlapUB; repeat' libc_step

theorem keeps_readStrN {p : Val} {n : Nat} : Keeps (Libc.readStrN p n) := by
  unfold Libc.readStrN; repeat' libc_step

theorem keeps_copyArea {cfg : SemCfg} {what : String} {dst src : Val} {n : Nat} :
    Keeps (Libc.copyArea cfg what dst src n) := by
  unfold Libc.copyArea; repeat' libc_step

theorem keeps_copyNew {cfg : SemCfg} {what : String} {dst src : Val} {n : Nat} :
    Keeps (Libc.copyNew cfg what dst src n) := by
  unfold Libc.copyNew; repeat' libc_step

theorem keeps_storeBytes {d : PPtr} {bs : List UInt8} : Keeps (Libc.storeBytes d bs) := by
  unfold Libc.storeBytes; repeat' libc_step
  all_goals (refine Keeps.memWrite ?_; intro _ _ h; exact callKept_storeVia h)

macro_rules
  | `(tactic| libc_step) => `(tactic| first
    | with_reducible exact keeps_overlapUB
    | with_reducible exact keeps_readStrN
    | with_reducible exact keeps_copyArea
    | with_reducible exact keeps_copyNew
    | with_reducible exact keeps_storeBytes
    | with_reducible exact keeps_areaBytes)

/-! The OS library's copies and calls (`IR/Sem/Sys/Ops.lean`): the walk of `Keeps.lean` takes
the copies and the answers as premises (`Keeps.sysExec_of`); here they are theorems. -/

/-- The caller's bytes read (`Sys.copyIn`) keep `CallKept`. -/
theorem keeps_sysCopyIn {cfg : SemCfg} {p : Val} {n : Nat} :
    Keeps (Sys.copyIn cfg p n : M (List UInt8)) := by
  unfold Sys.copyIn; ck_keeps
  all_goals exact keeps_readArea
/-- The bytes stored for the caller (`Sys.copyOut`) keep `CallKept`. -/
theorem keeps_sysCopyOut {cfg : SemCfg} {p : Val} {bs : List UInt8} :
    Keeps (Sys.copyOut cfg p bs : M Unit) := by
  unfold Sys.copyOut; ck_keeps
  all_goals first | exact keeps_cArea | exact keeps_bulkGuard | exact keeps_storeBytes
/-- **A system call through the kernel's table keeps `CallKept`** (`Sys.exec`). -/
theorem keeps_sysExec {cfg : SemCfg} {pointer : Nat → Val} {n : Nat} {args : List Nat} :
    Keeps (Sys.exec cfg pointer n args : M Sys.Ret) :=
  Keeps.sysExec_of keeps_chooseEnvs (fun _ _ => keeps_sysCopyIn) (fun _ _ => keeps_sysCopyOut)
    _ _ _
/-- **A call that goes on in a later step keeps `CallKept`** (`Sys.resume`). -/
theorem keeps_sysResume {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Keeps (Sys.resume cfg c : M Sys.Ret) :=
  Keeps.sysResume_of keeps_chooseEnvs (fun _ _ => keeps_sysCopyIn) (fun _ _ => keeps_sysCopyOut) _

theorem keeps_putStr {cfg : SemCfg} {what : String} {dst src : Val} {bs : List UInt8}
    {m rd : Nat} : Keeps (Libc.putStr cfg what dst src bs m rd) := by
  unfold Libc.putStr; repeat' libc_step

theorem keeps_dupOut {cfg : SemCfg} {e : EnvFrame} {dc : Decl} {what : String} {src : Val}
    {sq : Ptr} {bs : List UInt8} {m rd : Nat} :
    Keeps (Libc.dupOut cfg e dc what src sq bs m rd) := by
  unfold Libc.dupOut; repeat' libc_step

macro_rules
  | `(tactic| libc_step) => `(tactic| first
    | with_reducible exact keeps_putStr
    | with_reducible exact keeps_dupOut)

/-- **`withLimits`** pushes the built-in's activation and pops it, outside the memory
(`IR/Sem/Env.lean`), so it keeps `CallKept` whenever what it wraps does. -/
theorem exitLimits_keeps (b : Bool) : Keeps (exitLimits b : M Unit) := by
  unfold exitLimits
  repeat' (first
    | keeps_struct
    | ck_keeps_leaf)

theorem withLimits_keeps {e : EnvFrame} {x : M α} {stays : α → Bool} (hx : Keeps x) :
    Keeps (withLimits e x stays) := by
  unfold withLimits
  repeat' (first
    | keeps_struct
    | with_reducible exact hx
    | with_reducible exact exitLimits_keeps _
    | ck_keeps_leaf)

/-- **The checks before a built-in runs** (`Libc.prelude`) read the state only. -/
theorem libc_prelude_keeps (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Keeps (Libc.prelude f e dc) := by
  unfold Libc.prelude
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkArgs
    | ck_keeps_leaf)

/-- **The heap built-ins keep `CallKept`** (`Libc.execAlloc`): they allocate blocks owned by no
frame and free heap blocks. -/
theorem libc_execAlloc_keeps (cfg : SemCfg) (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : Keeps (Libc.execAlloc cfg f e dc args) := by
  unfold Libc.execAlloc
  repeat' libc_step

/-- **The built-ins that end the program keep `CallKept`** (`Libc.execEnd`). -/
theorem libc_execEnd_keeps (f : Libc.Fn) (args : List Val) : Keeps (Libc.execEnd f args) := by
  unfold Libc.execEnd
  repeat' libc_step

/-- **The output built-ins keep `CallKept`** (`Libc.execStdio`): they emit events; `printf`
installs the memory its `%n` stores made (`keeps_format_bind`). -/
theorem libc_execStdio_keeps (cfg : SemCfg) (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : Keeps (Libc.execStdio cfg f e dc args) := by
  unfold Libc.execStdio; simp only [wholeMem_mem]
  repeat' libc_step

/-- **The `<string.h>` built-ins keep `CallKept`** (`Libc.execString`): they write bytes. -/
theorem libc_execString_keeps (cfg : SemCfg) (f : Libc.Fn) (args : List Val) :
    Keeps (Libc.execString cfg f args) := by
  unfold Libc.execString
  repeat' libc_step

/-- **The string readers keep `CallKept`** (`Libc.execStrRead`): they read bytes and draw a
comparison's value. -/
theorem libc_execStrRead_keeps (cfg : SemCfg) (op : Libc.StrReadFn) (args : List Val) :
    Keeps (Libc.execStrRead cfg op args) := by
  unfold Libc.execStrRead
  repeat' libc_step

/-- **The string writers keep `CallKept`** (`Libc.execStrWrite`): they read, check and write bytes,
and `strdup` and `strndup` allocate a heap block owned by no frame. -/
theorem libc_execStrWrite_keeps (cfg : SemCfg) (op : Libc.StrWriteFn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : Keeps (Libc.execStrWrite cfg op e dc args) := by
  unfold Libc.execStrWrite
  repeat' libc_step

theorem keeps_loadPtr {q : Ptr} : Keeps (Libc.loadPtr q) := by
  unfold Libc.loadPtr
  repeat' (first | keeps_struct | with_reducible exact keeps_cArea | libc_leaf | ck_keeps_leaf)

theorem keeps_envFind {name : List UInt8} {a : Ptr} :
    ∀ (fuel i : Nat), Keeps (Libc.envFind name a fuel i)
  | 0, _ => by unfold Libc.envFind; repeat' (first | keeps_struct | libc_leaf | ck_keeps_leaf)
  | fuel + 1, _ => by
    have ih := keeps_envFind (name := name) (a := a) fuel
    unfold Libc.envFind
    repeat' (first
      | keeps_struct
      | with_reducible exact ih _
      | with_reducible exact keeps_loadPtr
      | with_reducible exact keeps_readStr
      | with_reducible exact keeps_barCheck
      | libc_leaf
      | ck_keeps_leaf)

/-- **The environment's searches keep `CallKept`** (`Libc.execEnv`): they read pointers and
strings. -/
theorem libc_execEnv_keeps (m : Module) (op : Libc.EnvFn) (args : List Val) :
    Keeps (Libc.execEnv m op args) := by
  unfold Libc.execEnv
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_envFind _ _
    | with_reducible exact keeps_loadPtr
    | with_reducible exact keeps_readStr
    | with_reducible exact keeps_barCheck
    | libc_step)

/-- **The `<math.h>` built-ins keep `CallKept`** (`Libc.execMath`): they draw a NaN result's
choice (`keeps_pick`). -/
theorem libc_execMath_keeps (cfg : SemCfg) (op : LibmFn) (t : FTy) (args : List Val) :
    Keeps (Libc.execMath cfg op t args) := by
  unfold Libc.execMath
  repeat' libc_step

/-- **The ctype built-ins keep `CallKept`** (`Libc.execCtype`): they read the address table and
draw a class test's value. -/
theorem libc_execCtype_keeps (cfg : SemCfg) (m : Module) (op : Libc.CtypeFn) (args : List Val) :
    Keeps (Libc.execCtype cfg m op args) := by
  unfold Libc.execCtype
  repeat' (first | with_reducible exact Keeps.getAddrs | libc_step)

/-- The end of a `strto*` call (`Libc.convEnd`): the checks of `endptr`'s area, the store into
`*endptr` (`callKept_store`), then `errno` (`keeps_errnoSet`). -/
theorem keeps_convEnd {e : EnvFrame} {dc : Decl} {q : Ptr} {len k : Nat} {ep : Val}
    {code : Option Nat} : Keeps (Libc.convEnd e dc q len k ep code) := by
  unfold Libc.convEnd
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_cArea
    | with_reducible exact keeps_errnoSet
    | (refine Keeps.memWrite fun _ _ h => ?_
       exact callKept_store h)
    | libc_leaf
    | ck_keeps_leaf)

/-- **The conversions keep `CallKept`** (`Libc.execConv`): they read their string, draw the
environment's choices, then store `*endptr` and `errno` (`keeps_convEnd`). -/
theorem libc_execConv_keeps (e : EnvFrame) (dc : Decl) (op : Libc.ConvFn) (args : List Val) :
    Keeps (Libc.execConv e dc op args) := by
  unfold Libc.execConv
  repeat' (first | with_reducible exact keeps_convEnd | libc_step)

/-- The load of `strtok_r`'s `*saveptr` (`Libc.loadSaved`): a checked read. -/
theorem keeps_loadSaved {sp : Val} : Keeps (Libc.loadSaved sp) := by
  unfold Libc.loadSaved
  repeat' (first | keeps_struct | with_reducible exact keeps_cArea | libc_leaf | ck_keeps_leaf)

/-- A search of `strtok` (`Libc.tokStep`): the reads and checks, then the NUL and the saved
pointer (`callKept_store`). -/
theorem keeps_tokStep {s d : Val} {cell : Option Ptr} {sp : Val} :
    Keeps (Libc.tokStep s d cell sp) := by
  unfold Libc.tokStep; simp only [wholeMem_mem]
  repeat' (first
    | (with_reducible refine Keeps.memWrite fun _ _ h => ?_
       exact callKept_initGlobal h)
    | keeps_struct
    | with_reducible exact keeps_readStrPair
    | with_reducible exact keeps_overlapUB
    | with_reducible exact keeps_cArea
    | (refine Keeps.memWrite fun _ _ h => ?_
       exact callKept_store h)
    | libc_leaf
    | ck_keeps_leaf)

/-- **The library-state functions keep `CallKept`** (`Libc.execLibState`): they read the address
table and the saved pointer, then search (`keeps_tokStep`); `strerror` allocates its message's
block, frees the last one, then writes both whole (`callKept_initGlobal`). -/
theorem libc_execLibState_keeps (cfg : SemCfg) (m : Module) (op : Libc.LibStateFn)
    (args : List Val) : Keeps (Libc.execLibState cfg m op args) := by
  unfold Libc.execLibState
  repeat' (first
    | (with_reducible refine Keeps.memWrite fun _ _ h => ?_
       exact callKept_initGlobal h)
    | with_reducible exact keeps_tokStep
    | with_reducible exact keeps_loadSaved
    | with_reducible exact Keeps.getAddrs
    | keeps_struct
    | with_reducible exact keeps_cArea
    | libc_leaf
    | libc_step)

/-- **The start built-ins keep `CallKept`** (`Libc.execStart`): they allocate blocks owned by no
frame and write their initial contents. -/
theorem libc_execStart_keeps (op : Libc.StartFn) (args : List Val) :
    Keeps (Libc.execStart op args) := by
  unfold Libc.execStart Libc.startVec
  repeat' (first
    | with_reducible exact keeps_chooseEnvs _
    | (with_reducible refine Keeps.liftMem fun _ _ _ h => ?_
       exact callKept_alloc h)
    | (with_reducible refine Keeps.memWrite fun _ _ h => ?_
       exact callKept_initGlobal h)
    | libc_step)

/-- **The fortified names keep `CallKept`** (`Libc.execChk`): the reach's reads, then the base
built-in (`libc_execString_keeps`, `libc_execStrWrite_keeps`) or an abort. -/
theorem libc_execChk_keeps (cfg : SemCfg) (op : Libc.ChkFn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : Keeps (Libc.execChk cfg op e dc args) := by
  have hb : ∀ args, Keeps (Libc.execChkBase cfg op e dc args) := fun args => by
    cases op <;> first
      | exact libc_execString_keeps _ _ _
      | exact libc_execStrWrite_keeps _ _ _ _ _
  unfold Libc.execChk Libc.chkReach Libc.chkBound
  repeat' (first | with_reducible exact hb _ | libc_step)

/-! S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/

/-- **A POSIX entry keeps `CallKept`** (`Sys.execPosix`): R2's checks, a section of the kernel's
table (`keeps_sysExec`, `keeps_sysResume`), then `errno` on a failure. -/
theorem libc_execPosix_keeps (cfg : SemCfg) (op : Libc.PosixFn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : Keeps (Sys.execPosix cfg op e dc args : M Libc.Res) := by
  unfold Sys.execPosix Sys.posixFinish Sys.checkBuffer Sys.posixWords Sys.posixNat
  repeat' (first
    | with_reducible exact keeps_sysExec
    | with_reducible exact keeps_sysResume
    | libc_step)

/-! End of S36's POSIX block -/

/-! `syscall()` (`IR/Sem/Sys/Posix.lean`) -/

/-- **`syscall()` keeps `CallKept`** (`Sys.execSyscall`): a section of the raw entry
(`keeps_rawSection`, `keeps_rawResume`), then `errno` on an error word. -/
theorem libc_execSyscall_keeps (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Keeps (Sys.execSyscall cfg e dc args : M Libc.Res) := by
  have hS := Keeps.ensureStarted_of keeps_chooseEnvs cfg
  have hP := Keeps.src_of keeps_chooseEnvs cfg
  unfold Sys.execSyscall Sys.syscallStart Sys.syscallFinish
  repeat' (first
    | with_reducible exact hS
    | with_reducible exact hP _
    | with_reducible exact keeps_rawSection
    | with_reducible exact keeps_rawResume
    | libc_step)

/-- **A built-in's run keeps `CallKept`** (`Libc.exec`), family by family: it allocates blocks
owned by no frame, frees heap blocks, writes bytes, and emits events; `printf` installs the memory
its `%n` stores made (`keeps_format_bind`). -/
theorem libc_exec_keeps (cfg : SemCfg) (m : Module) (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : Keeps (Libc.exec cfg m f e dc args) := by
  unfold Libc.exec
  split <;> first
    | exact libc_execAlloc_keeps _ _ _ _ _
    | exact libc_execEnd_keeps _ _
    | exact libc_execStdio_keeps _ _ _ _ _
    | exact libc_execString_keeps _ _ _
    | exact libc_execMath_keeps _ _ _ _
    | exact libc_execStrRead_keeps _ _ _
    | exact libc_execStrWrite_keeps _ _ _ _ _
    | exact libc_execStart_keeps _ _
    | exact libc_execEnv_keeps _ _ _
    | exact libc_execCtype_keeps _ _ _ _
    | exact libc_execConv_keeps _ _ _ _
    | exact libc_execErrno_keeps _
    | exact libc_execChk_keeps _ _ _ _ _
    | exact libc_execLibState_keeps _ _ _ _
    | with_reducible exact libc_execSyscall_keeps _ _ _ _
    | exact libc_execPosix_keeps _ _ _ _ _

end LLVM2Lean.IR.CallKept
