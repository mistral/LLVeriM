import LLVM2Lean.IR.Spec.KeepsSig.Base

/-!
# The OS entries keep the thread's signal state

The part of the walk `Fixes StG.sig` (`IR/Spec/KeepsSig.lean`) that `IR/Spec/KeepsOs.lean` leaves
out: the OS entries (`IR/Sem/Sys/Ops.lean`, `Raw.lean`, `Posix.lean`, `Replay.lean`, `Start.lean`).
They write the process's OS state (`StG.os`), through the heap's OS requests, and the signal state
only as a call's result reaches it: no entry here touches `StG.sig`. One lemma per definition,
at the whole memory (`H = Mem`), in the order of the relocation walk (`IR/Refine/Reloc/Step.lean`,
`Env.lean`) and the ticks walk (`IR/Concurrency/Bind/TicksSem.lean`): the answers and the
start (`Sys.draw`, `Sys.ensureStarted`, `Sys.src`, `Sys.answer`), the raw entry (`Sys.raw` and its
sections, copies and decoding), a section's run through the instance (`OSOps.run`), the kernel's
table (`Sys.exec`, `Sys.resume`), the POSIX entry (`Sys.execPosix`) and `syscall()`
(`Sys.execSyscall`). Each is `unfold` of the definition, then the walk (`keepsSig`), with no
hypothesis: the copies, the answers and the OS requests are leaves (`IR/Spec/KeepsSig/Base.lean`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {w : Who}

/-! ### Leaves of `IR/Sem/Libc.lean` the entries use -/

/-- The check of an access through the environment's roots (`checkForeign`) is `pure ()` at the
whole memory (`checkForeign_mem`). -/
@[semwalk] theorem keepsSig_checkForeign (s : St) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w now : Bool) :
    Fixes StG.sig (checkForeign s b x cands n w now : M Unit) := by
  rw [checkForeign_mem]; exact Fixes.pure' _

/-- The store into the `errno` object (`Libc.errnoStore`). -/
@[semwalk] theorem keepsSig_errnoStore (code : Option Nat) :
    Fixes StG.sig (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore; keepsSig

/-- `errno` set on a built-in's failure path (`Libc.errnoSet`). -/
@[semwalk] theorem keepsSig_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool)
    (code : Option Nat) : Fixes StG.sig (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet; keepsSig

@[semwalk] theorem keepsSig_libcNatArg (w' v) :
    Fixes StG.sig (Libc.natArg (H := Mem) w' v) := by
  unfold Libc.natArg; keepsSig

/-! ### The gate, the answers and the start -/

/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`. -/
@[semwalk] theorem keepsSig_onMain {α : Type} {x : M α} (hx : Fixes StG.sig x) :
    Fixes StG.sig (Sys.onMain x) := by
  unfold Sys.onMain; keepsSig

/-- The environment's answer to a question (`Sys.draw`). -/
@[semwalk] theorem keepsSig_sysDraw (q : OS.Ask) : Fixes StG.sig (Sys.draw (H := Mem) q) := by
  unfold Sys.draw; keepsSig
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
@[semwalk] theorem keepsSig_sysEnsureStarted (cfg : SemCfg) :
    Fixes StG.sig (Sys.ensureStarted (H := Mem) cfg) := by
  unfold Sys.ensureStarted Sys.startAnswers; keepsSig
/-- The source's word at a point of a call (`Sys.src`). -/
@[semwalk] theorem keepsSig_sysSrc (cfg : SemCfg) (p : Sys.Point) :
    Fixes StG.sig (Sys.src (H := Mem) cfg p) := by
  unfold Sys.src; keepsSig
/-- The answer to a question (`Sys.answer`): the source's numbers, or the reference draw. -/
@[semwalk] theorem keepsSig_sysAnswer (cfg : SemCfg) (q : OS.Ask) :
    Fixes StG.sig (Sys.answer (H := Mem) cfg q) := by
  unfold Sys.answer; keepsSig

/-! ### The raw entry (`IR/Sem/Sys/Raw.lean`) -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
@[semwalk] theorem keepsSig_rawWords (vs : List Val) :
    Fixes StG.sig (Sys.rawWords (H := Mem) vs) := by
  induction vs with
  | nil => (unfold Sys.rawWords; keepsSig)
  | cons v vs ih => (unfold Sys.rawWords; keepsSig)
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
@[semwalk] theorem keepsSig_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    Fixes StG.sig (Sys.rawDecode (H := Mem) mem num args) := by
  unfold Sys.rawDecode; keepsSig
/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`). -/
@[semwalk] theorem keepsSig_rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) :
    Fixes StG.sig (Sys.rawCopyIn (H := Mem) bulk p n) := by
  unfold Sys.rawCopyIn; keepsSig
/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`). -/
@[semwalk] theorem keepsSig_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes StG.sig (Sys.rawCopyOut (H := Mem) bulk p bs) := by
  unfold Sys.rawCopyOut; keepsSig
/-- A section run through the raw entry's instances (`OSOps.run` over `Sys.rawOps`,
`Sys.quietOps`, `Sys.inOps`). -/
@[semwalk] theorem keepsSig_rawRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : Fixes StG.sig ((Sys.rawOps (H := Mem) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  keepsSig
@[semwalk] theorem keepsSig_quietRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : Fixes StG.sig ((Sys.quietOps (H := Mem) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  keepsSig
@[semwalk] theorem keepsSig_inRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : Fixes StG.sig ((Sys.inOps (H := Mem) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  keepsSig
/-- What a section's run gives (`Sys.retOf`), then the sections. -/
@[semwalk] theorem keepsSig_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Fixes StG.sig (Sys.retOf (H := Mem) r) := by
  unfold Sys.retOf; keepsSig
@[semwalk] theorem keepsSig_rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.rawSection (H := Mem) cfg c) := by
  unfold Sys.rawSection; keepsSig
@[semwalk] theorem keepsSig_quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.quietSection (H := Mem) cfg c) := by
  unfold Sys.quietSection; keepsSig
@[semwalk] theorem keepsSig_inSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.inSection (H := Mem) cfg c) := by
  unfold Sys.inSection; keepsSig
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
@[semwalk] theorem keepsSig_rawQuiet (cfg : SemCfg) (k : Nat) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.rawQuiet (H := Mem) cfg k c) := by
  induction k generalizing c with
  | zero => (unfold Sys.rawQuiet; keepsSig)
  | succ k ih => (unfold Sys.rawQuiet; keepsSig; all_goals exact ih _)
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
@[semwalk] theorem keepsSig_rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.rawCopying (H := Mem) cfg c) := by
  unfold Sys.rawCopying; keepsSig
@[semwalk] theorem keepsSig_rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.rawWhole (H := Mem) cfg c) := by
  unfold Sys.rawWhole; keepsSig
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) keeps the signal
state. -/
@[semwalk] theorem keepsSig_raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Fixes StG.sig (Sys.raw (H := Mem) cfg mem num args) := by
  unfold Sys.raw; keepsSig
@[semwalk] theorem keepsSig_rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.rawResume (H := Mem) cfg c) := by
  unfold Sys.rawResume; keepsSig

/-! ### The kernel's table (`IR/Sem/Sys/Ops.lean`) -/

/-- The caller's bytes read (`Sys.copyIn`). -/
@[semwalk] theorem keepsSig_sysCopyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    Fixes StG.sig (Sys.copyIn (H := Mem) cfg p n) := by
  unfold Sys.copyIn; keepsSig
/-- The bytes stored for the caller (`Sys.copyOut`). -/
@[semwalk] theorem keepsSig_sysCopyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes StG.sig (Sys.copyOut (H := Mem) cfg p bs) := by
  unfold Sys.copyOut; keepsSig
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
@[semwalk] theorem keepsSig_osRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : Fixes StG.sig ((Sys.osOps (H := Mem) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  keepsSig
/-- One section of a call (`Sys.runSection`). -/
@[semwalk] theorem keepsSig_runSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.runSection (H := Mem) cfg c) := by
  unfold Sys.runSection; keepsSig
/-- **A system call through the kernel's table** (`Sys.exec`) keeps the signal state. -/
@[semwalk] theorem keepsSig_sysExec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat)
    (args : List Nat) : Fixes StG.sig (Sys.exec (H := Mem) cfg pointer n args) := by
  unfold Sys.exec; keepsSig
/-- **A call that goes on in a later step** (`Sys.resume`) keeps the signal state. -/
@[semwalk] theorem keepsSig_sysResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.sig (Sys.resume (H := Mem) cfg c) := by
  unfold Sys.resume; keepsSig

/-! ### The POSIX entry and `syscall()` (`IR/Sem/Sys/Posix.lean`) -/

/-- An argument as a number (`Sys.posixNat`). -/
@[semwalk] theorem keepsSig_posixNat (args : List Val) (w' i : Nat) :
    Fixes StG.sig (Sys.posixNat (H := Mem) args w' i) := by
  unfold Sys.posixNat; keepsSig
/-- The argument words of a POSIX entry (`Sys.posixWords`). -/
@[semwalk] theorem keepsSig_posixWords (op args) :
    Fixes StG.sig (Sys.posixWords (H := Mem) op args) := by
  unfold Sys.posixWords; keepsSig
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`). -/
@[semwalk] theorem keepsSig_checkBuffer (op dc args) :
    Fixes StG.sig (Sys.checkBuffer (H := Mem) op dc args) := by
  unfold Sys.checkBuffer; keepsSig
/-- What a POSIX entry does after a section (`Sys.posixFinish`). -/
@[semwalk] theorem keepsSig_posixFinish (op e dc r) :
    Fixes StG.sig (Sys.posixFinish (H := Mem) op e dc r) := by
  unfold Sys.posixFinish; keepsSig
/-- **A POSIX entry** (`Sys.execPosix`) keeps the signal state. -/
@[semwalk] theorem keepsSig_execPosix (cfg op e dc args) :
    Fixes StG.sig (Sys.execPosix (H := Mem) cfg op e dc args) := by
  unfold Sys.execPosix; keepsSig
/-- `syscall()`'s first step (`Sys.syscallStart`). -/
@[semwalk] theorem keepsSig_syscallStart (cfg tys args) :
    Fixes StG.sig (Sys.syscallStart (H := Mem) cfg tys args) := by
  unfold Sys.syscallStart; keepsSig
/-- What `syscall()` does after a section (`Sys.syscallFinish`). -/
@[semwalk] theorem keepsSig_syscallFinish (e dc r) :
    Fixes StG.sig (Sys.syscallFinish (H := Mem) e dc r) := by
  unfold Sys.syscallFinish; keepsSig
/-- **`syscall()`** (`Sys.execSyscall`) keeps the signal state. -/
@[semwalk] theorem keepsSig_execSyscall (cfg e dc args) :
    Fixes StG.sig (Sys.execSyscall (H := Mem) cfg e dc args) := by
  unfold Sys.execSyscall; keepsSig

end LLVM2Lean.IR
