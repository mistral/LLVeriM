import LLVM2Lean.IR.Refine.Reloc.Step

/-!
# The environment's step is relocatable (docs: refinement, "Calls refine")

`fstep (.env _)` of `sem` (`envStep`, `IR/Sem/Env.lean`): the C library's built-ins (`Libc.exec`
after `Libc.prelude`), the havoc of an external call (`envEffects`, over environment choices only),
the environment frame's step (`EnvFrame.step`) with its check (`checkEnvStep`), and the exit. With
`Reloc/Call.lean` and `Reloc/Step.lean`, every hypothesis of `Module.reloc_call` is a theorem:
`Module.reloc_call'` states it without them. At the whole memory (`H = Mem`), one lemma per
definition in `IR/Concurrency/Bind/TicksSem.lean`'s order.
-/

namespace LLVM2Lean.IR

open FVM FVM.SemM

variable {w : Who}

/-! ### The access check of an environment step -/

@[semwalk] theorem reloc_checkEnvAccess (b runs c w f) :
    Reloc (checkEnvAccess (H := Mem) b runs c w f) := by
  unfold checkEnvAccess; rwalk

/-! ### `IR/Sem/Libc.lean` -/

@[semwalk] theorem reloc_libcNatArg (w' v) :
    Reloc (Libc.natArg (H := Mem) w' v) := by
  unfold Libc.natArg; rwalk
@[semwalk] theorem reloc_libcAllocSucceeds :
    Reloc (Libc.allocSucceeds (H := Mem) ) := by
  unfold Libc.allocSucceeds; rwalk
@[semwalk] theorem reloc_libcHeapFits (cfg size freed) :
    Reloc (Libc.heapFits (H := Mem) cfg size freed) := by
  unfold Libc.heapFits; rwalk
@[semwalk] theorem reloc_libcBulkGuard (cfg what n) :
    Reloc (Libc.bulkGuard (H := Mem) cfg what n) := by
  unfold Libc.bulkGuard; rwalk
@[semwalk] theorem reloc_libcAllocOk (cfg size freed) :
    Reloc (Libc.allocOk (H := Mem) cfg size freed) := by
  unfold Libc.allocOk; rwalk
@[semwalk] theorem reloc_libcHeapAlloc (cfg fam size) :
    Reloc (Libc.heapAlloc (H := Mem) cfg fam size) := by
  unfold Libc.heapAlloc; rwalk
@[semwalk] theorem reloc_libcNewAlloc (cfg fam size) :
    Reloc (Libc.newAlloc (H := Mem) cfg fam size) := by
  unfold Libc.newAlloc; rwalk
@[semwalk] theorem reloc_libcCArea (p n acc) :
    Reloc (Libc.cArea (H := Mem) p n acc) := by
  unfold Libc.cArea; rwalk
@[semwalk] theorem reloc_libcCStr (p max defer) :
    Reloc (Libc.cStr (H := Mem) p max defer) := by
  unfold Libc.cStr; rwalk
/-! S36: the POSIX entry, output through descriptors 1 and 2 -/
/-- Where output on a descriptor goes (`Libc.outTarget`). -/
@[semwalk] theorem reloc_libcOutTarget (fd) : Reloc (Libc.outTarget (H := Mem) fd) := by
  unfold Libc.outTarget; rwalk
/-- Output to its target (`Libc.emitTo`). -/
@[semwalk] theorem reloc_libcEmitTo (to out) : Reloc (Libc.emitTo (H := Mem) to out) := by
  unfold Libc.emitTo; rwalk
/-! End of S36's output block -/
@[semwalk] theorem reloc_libcWrite (out to) :
    Reloc (Libc.write (H := Mem) out to) := by
  unfold Libc.write; rwalk
@[semwalk] theorem reloc_libcWriteOrFail (out fd) :
    Reloc (Libc.writeOrFail (H := Mem) out fd) := by
  unfold Libc.writeOrFail; rwalk
@[semwalk] theorem reloc_libcOutEnd? (e) :
    Reloc (Libc.outEnd? (H := Mem) e) := by
  unfold Libc.outEnd?; rwalk
@[semwalk] theorem reloc_checkArgs (what f params args) :
    Reloc (checkArgs (H := Mem) what f params args) := by
  unfold checkArgs; rwalk
@[semwalk] theorem reloc_libcPrelude (f e dc) :
    Reloc (Libc.prelude (H := Mem) f e dc) := by
  unfold Libc.prelude; rwalk
@[semwalk] theorem reloc_libcFreeChecked (dc fam p noreturn) :
    Reloc (Libc.freeChecked (H := Mem) dc fam p noreturn) := by
  unfold Libc.freeChecked; rwalk
@[semwalk] theorem reloc_libcDeleteChecked (dc fam p size noreturn) :
    Reloc (Libc.deleteChecked (H := Mem) dc fam p size noreturn) := by
  unfold Libc.deleteChecked; rwalk
@[semwalk] theorem reloc_libcExecAlloc (cfg f e dc args) :
    Reloc (Libc.execAlloc (H := Mem) cfg f e dc args) := by
  unfold Libc.execAlloc; rwalk
@[semwalk] theorem reloc_libcExecEnd (f args) :
    Reloc (Libc.execEnd (H := Mem) f args) := by
  unfold Libc.execEnd; rwalk
@[semwalk] theorem reloc_libcExecStdio (cfg f e dc args) :
    Reloc (Libc.execStdio (H := Mem) cfg f e dc args) := by
  unfold Libc.execStdio; simp only [wholeMem_mem]; rwalk
@[semwalk] theorem reloc_libcBarCheck (p n) :
    Reloc (Libc.barCheck (H := Mem) p n) := by
  unfold Libc.barCheck; rwalk
@[semwalk] theorem reloc_libcExecString (cfg f args) :
    Reloc (Libc.execString (H := Mem) cfg f args) := by
  unfold Libc.execString; rwalk
@[semwalk] theorem reloc_libcScan (stop q q₂ fuel i) :
    Reloc (Libc.scan (H := Mem) stop q q₂ fuel i) := by
  induction fuel generalizing i with
  | zero => unfold Libc.scan; rwalk
  | succ n ih =>
    unfold Libc.scan; rwalk
    all_goals exact ih _
@[semwalk] theorem reloc_libcAreaBytes (q n ur pz) :
    Reloc (Libc.areaBytes (H := Mem) q n ur pz) := by
  unfold Libc.areaBytes; rwalk
@[semwalk] theorem reloc_libcDerefFirst (a b na nb) :
    Reloc (Libc.derefFirst (H := Mem) a b na nb) := by
  unfold Libc.derefFirst; rwalk
@[semwalk] theorem reloc_libcReadArea (cfg what p n) :
    Reloc (Libc.readArea (H := Mem) cfg what p n) := by
  unfold Libc.readArea; rwalk
@[semwalk] theorem reloc_libcReadPair (cfg what a b n) :
    Reloc (Libc.readPair (H := Mem) cfg what a b n) := by
  unfold Libc.readPair; rwalk
@[semwalk] theorem reloc_libcReadStr (p) :
    Reloc (Libc.readStr (H := Mem) p) := by
  unfold Libc.readStr; rwalk
@[semwalk] theorem reloc_libcReadStrPair (a b) :
    Reloc (Libc.readStrPair (H := Mem) a b) := by
  unfold Libc.readStrPair; rwalk
@[semwalk] theorem reloc_libcExecStrRead (cfg op args) :
    Reloc (Libc.execStrRead (H := Mem) cfg op args) := by
  unfold Libc.execStrRead; rwalk
@[semwalk] theorem reloc_libcLoadPtr (q) :
    Reloc (Libc.loadPtr (H := Mem) q) := by
  unfold Libc.loadPtr; rwalk
@[semwalk] theorem reloc_libcEnvFind (name a fuel i) :
    Reloc (Libc.envFind (H := Mem) name a fuel i) := by
  induction fuel generalizing i with
  | zero => unfold Libc.envFind; rwalk
  | succ n ih =>
    unfold Libc.envFind; rwalk
    all_goals exact ih _
@[semwalk] theorem reloc_libcExecEnv (m op args) :
    Reloc (Libc.execEnv (H := Mem) m op args) := by
  unfold Libc.execEnv; rwalk
@[semwalk] theorem reloc_libcOverlapUB (what d nd s ns) :
    Reloc (Libc.overlapUB (H := Mem) what d nd s ns) := by
  unfold Libc.overlapUB; rwalk
@[semwalk] theorem reloc_libcReadStrN (p n) :
    Reloc (Libc.readStrN (H := Mem) p n) := by
  unfold Libc.readStrN; rwalk
@[semwalk] theorem reloc_libcCopyArea (cfg what dst src n) :
    Reloc (Libc.copyArea (H := Mem) cfg what dst src n) := by
  unfold Libc.copyArea; rwalk
@[semwalk] theorem reloc_libcCopyNew (cfg what dst src n) :
    Reloc (Libc.copyNew (H := Mem) cfg what dst src n) := by
  unfold Libc.copyNew; rwalk
@[semwalk] theorem reloc_libcStoreBytes (d bs) :
    Reloc (Libc.storeBytes (H := Mem) d bs) := by
  unfold Libc.storeBytes; rwalk
@[semwalk] theorem reloc_libcPutStr (cfg what dst src bs m rd) :
    Reloc (Libc.putStr (H := Mem) cfg what dst src bs m rd) := by
  unfold Libc.putStr; rwalk
@[semwalk] theorem reloc_libcDupOut (cfg e dc what src sq bs m rd) :
    Reloc (Libc.dupOut (H := Mem) cfg e dc what src sq bs m rd) := by
  unfold Libc.dupOut; rwalk
@[semwalk] theorem reloc_libcExecStrWrite (cfg op e dc args) :
    Reloc (Libc.execStrWrite (H := Mem) cfg op e dc args) := by
  unfold Libc.execStrWrite; rwalk
@[semwalk] theorem reloc_libcExecMath (cfg op t args) :
    Reloc (Libc.execMath (H := Mem) cfg op t args) := by
  unfold Libc.execMath; rwalk

/-! ### `IR/Sem/Sys/Ops.lean` (`chooseEnvs`, which an answer reads, in `Reloc/Step.lean`)

The walk of `Refine/Inst.lean` takes the copies and the answers as premises
(`reloc_sysExec_of`); here they are theorems. -/

/-- The caller's bytes read (`Sys.copyIn`). -/
@[semwalk] theorem reloc_sysCopyIn (cfg p n) : Reloc (Sys.copyIn (H := Mem) cfg p n) := by
  unfold Sys.copyIn; rwalk
/-- The bytes stored for the caller (`Sys.copyOut`). -/
@[semwalk] theorem reloc_sysCopyOut (cfg p bs) : Reloc (Sys.copyOut (H := Mem) cfg p bs) := by
  unfold Sys.copyOut; rwalk
/-- **A system call through the kernel's table** (`Sys.exec`) ignores the internal counter. -/
@[semwalk] theorem reloc_sysExec (cfg pointer n args) :
    Reloc (Sys.exec (H := Mem) cfg pointer n args) :=
  reloc_sysExec_of reloc_chooseEnvs (reloc_sysCopyIn cfg) (reloc_sysCopyOut cfg) pointer n args
/-- **A call that goes on in a later step** (`Sys.resume`) ignores the internal counter. -/
@[semwalk] theorem reloc_sysResume (cfg c) : Reloc (Sys.resume (H := Mem) cfg c) :=
  reloc_sysResume_of reloc_chooseEnvs (reloc_sysCopyIn cfg) (reloc_sysCopyOut cfg) c

/-! S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/
/-- An argument as a number (`Sys.posixNat`). -/
@[semwalk] theorem reloc_posixNat (args w i) : Reloc (Sys.posixNat (H := Mem) args w i) := by
  unfold Sys.posixNat; rwalk
/-- The argument words of a POSIX entry (`Sys.posixWords`). -/
@[semwalk] theorem reloc_posixWords (op args) : Reloc (Sys.posixWords (H := Mem) op args) := by
  unfold Sys.posixWords; rwalk
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`). -/
@[semwalk] theorem reloc_checkBuffer (op dc args) :
    Reloc (Sys.checkBuffer (H := Mem) op dc args) := by
  unfold Sys.checkBuffer; rwalk
/-- What a POSIX entry does after a section (`Sys.posixFinish`). -/
@[semwalk] theorem reloc_posixFinish (op e dc r) :
    Reloc (Sys.posixFinish (H := Mem) op e dc r) := by
  unfold Sys.posixFinish; rwalk
/-- **A POSIX entry** (`Sys.execPosix`) ignores the internal counter. -/
@[semwalk] theorem reloc_execPosix (cfg op e dc args) :
    Reloc (Sys.execPosix (H := Mem) cfg op e dc args) := by
  unfold Sys.execPosix; rwalk
/-! End of S36's POSIX block -/

/-! `syscall()` (`IR/Sem/Sys/Posix.lean`) -/
/-- `syscall()`'s first step (`Sys.syscallStart`). -/
@[semwalk] theorem reloc_syscallStart (cfg tys args) :
    Reloc (Sys.syscallStart (H := Mem) cfg tys args) := by
  unfold Sys.syscallStart; rwalk
/-- What `syscall()` does after a section (`Sys.syscallFinish`). -/
@[semwalk] theorem reloc_syscallFinish (e dc r) :
    Reloc (Sys.syscallFinish (H := Mem) e dc r) := by
  unfold Sys.syscallFinish; rwalk
/-- **`syscall()`** (`Sys.execSyscall`) ignores the internal counter. -/
@[semwalk] theorem reloc_execSyscall (cfg e dc args) :
    Reloc (Sys.execSyscall (H := Mem) cfg e dc args) := by
  unfold Sys.execSyscall; rwalk

/-! ### `IR/Sem/Libc/Start.lean`, then the dispatch (after `chooseEnvs`, which a start vector
reads) -/

/-- A start vector's bytes, `n` environment answers (`Libc.startVec`). -/
@[semwalk] theorem reloc_libcStartVec (n ro) : Reloc (Libc.startVec (H := Mem) n ro) := by
  unfold Libc.startVec; rwalk
/-- The start link's operations (`Libc.execStart`). -/
@[semwalk] theorem reloc_libcExecStart (op args) : Reloc (Libc.execStart (H := Mem) op args) := by
  unfold Libc.execStart; rwalk
/-- The ctype built-ins (`Libc.execCtype`). -/
@[semwalk] theorem reloc_libcExecCtype (cfg m op args) :
    Reloc (Libc.execCtype (H := Mem) cfg m op args) := by
  unfold Libc.execCtype; rwalk
/-- The conversions (`Libc.execConv`): the end of a `strto*` call, then the dispatch. -/
@[semwalk] theorem reloc_libcConvEnd (e dc q len k ep code) :
    Reloc (Libc.convEnd (H := Mem) e dc q len k ep code) := by
  unfold Libc.convEnd; rwalk
@[semwalk] theorem reloc_libcExecConv (e dc op args) :
    Reloc (Libc.execConv (H := Mem) e dc op args) := by
  unfold Libc.execConv; rwalk
/-- The fortified names (`Libc.execChk`): the reach's reads, the base built-in, then the
dispatch. -/
@[semwalk] theorem reloc_libcChkReach (op args) :
    Reloc (Libc.chkReach (H := Mem) op args) := by
  unfold Libc.chkReach; rwalk
@[semwalk] theorem reloc_libcChkBound (op args) :
    Reloc (Libc.chkBound (H := Mem) op args) := by
  unfold Libc.chkBound; rwalk
@[semwalk] theorem reloc_libcExecChkBase (cfg op e dc args) :
    Reloc (Libc.execChkBase (H := Mem) cfg op e dc args) := by
  unfold Libc.execChkBase; rwalk
@[semwalk] theorem reloc_libcExecChk (cfg op e dc args) :
    Reloc (Libc.execChk (H := Mem) cfg op e dc args) := by
  unfold Libc.execChk; rwalk
/-- The C library's state (`Libc.execLibState`): a search of `strtok`, then the dispatch. -/
@[semwalk] theorem reloc_libcLoadSaved (sp) :
    Reloc (Libc.loadSaved (H := Mem) sp) := by
  unfold Libc.loadSaved; rwalk
@[semwalk] theorem reloc_libcTokStep (s d cell sp) :
    Reloc (Libc.tokStep (H := Mem) s d cell sp) := by
  unfold Libc.tokStep; simp only [wholeMem_mem]; rwalk
@[semwalk] theorem reloc_libcExecLibState (cfg m op args) :
    Reloc (Libc.execLibState (H := Mem) cfg m op args) := by
  unfold Libc.execLibState; rwalk
@[semwalk] theorem reloc_libcExec (cfg m f e dc args) :
    Reloc (Libc.exec (H := Mem) cfg m f e dc args) := by
  unfold Libc.exec; rwalk

/-! ### `IR/Sem/Havoc.lean` (`chooseEnvs` in `Reloc/Step.lean`) -/

@[semwalk] theorem reloc_envGuard (lim n) :
    Reloc (envGuard (H := Mem) lim n) := by
  unfold envGuard; rwalk
@[semwalk] theorem reloc_envEffects (a args held frags roots scan frames lim) :
    Reloc (envEffects (H := Mem) a args held frags roots scan frames lim) := by
  unfold envEffects; rwalk

/-! ### `IR/Sem/Callback.lean` -/

@[semwalk] theorem reloc_freshEnvBlock (kind size c align esc z fill) :
    Reloc (freshEnvBlock (H := Mem) kind size c align esc z fill) := by
  unfold freshEnvBlock; rwalk
@[semwalk] theorem reloc_envPtr :
    Reloc (envPtr (H := Mem) ) := by
  unfold envPtr; rwalk
@[semwalk] theorem reloc_envHold (first inits ps args) :
    Reloc (envHold (H := Mem) first inits ps args) := by
  unfold envHold; rwalk
@[semwalk] theorem reloc_envRelease (ps args mem) :
    Reloc (envRelease (H := Mem) ps args mem) := by
  unfold envRelease; rwalk
@[semwalk] theorem reloc_envTargets :
    Reloc (envTargets (H := Mem)) := by
  unfold envTargets; rwalk
@[semwalk] theorem reloc_envVal (ptrOk a x) :
    Reloc (envVal (H := Mem) ptrOk a x) := by
  unfold envVal; rwalk
@[semwalk] theorem reloc_envResult (fa args ra x) :
    Reloc (envResult (H := Mem) fa args ra x) := by
  unfold envResult; rwalk
@[semwalk] theorem reloc_checkEnvRead (s₁ b size cands full) :
    Reloc (checkEnvRead (H := Mem) s₁ b size cands full) := by
  unfold checkEnvRead; rwalk
@[semwalk] theorem reloc_checkEnvReads (s eff params args loads after) :
    Reloc (checkEnvReads (H := Mem) s eff params args loads after) := by
  unfold checkEnvReads; rwalk
/-- **The environment step's check** (`checkEnvStep`): its `get` continuation keeps the read
state, whose `StG.noteEnvStep` `rwalk` rewrites with `noteEnvStep_atInt` (`reloc_comm`); its block
of `if`s and `match`es, each followed by a join point, is walked once (`walk_have`). -/
@[semwalk] theorem reloc_checkEnvStep (a ps args before after) :
    Reloc (checkEnvStep (H := Mem) a ps args before after) := by
  unfold checkEnvStep; rwalk
@[semwalk] theorem reloc_envExcEffects (a args frags lim) :
    Reloc (envExcEffects (H := Mem) a args frags lim) := by
  unfold envExcEffects; rwalk
@[semwalk] theorem reloc_envErrnoEffect (a) :
    Reloc (envErrnoEffect (H := Mem) a) := by
  unfold envErrnoEffect; rwalk
@[semwalk] theorem reloc_beginExit (e how) :
    Reloc (beginExit (H := Mem) e how) := by
  unfold beginExit; rwalk
@[semwalk] theorem reloc_exitStep (m e how) :
    Reloc (exitStep (H := Mem) m e how) := by
  unfold exitStep; rwalk
@[semwalk] theorem reloc_firstChecks (dc e) :
    Reloc (EnvFrame.firstChecks (H := Mem) dc e) := by
  unfold EnvFrame.firstChecks; rwalk
@[semwalk] theorem reloc_envFrameStep (cfg m dc e) :
    Reloc (EnvFrame.step (H := Mem) cfg m dc e) := by
  unfold EnvFrame.step; simp only [wholeMem_mem]; rwalk

/-! ### The C++ runtime -/

/-- **The C++ runtime's built-ins** (`Eh.exec`), over the operations on exception objects of
`Reloc/Step.lean`. -/
@[semwalk] theorem reloc_ehExec (f args) :
    Reloc (Eh.exec (H := Mem) f args) := by
  unfold Eh.exec; rwalk

/-! ### `IR/Sem/Env.lean` -/

@[semwalk] theorem reloc_builtinResult (e dc args v) :
    Reloc (builtinResult (H := Mem) e dc args v) := by
  unfold builtinResult; rwalk
@[semwalk] theorem reloc_exitLimits (b : Bool) :
    Reloc (exitLimits (H := Mem) b) := by
  unfold exitLimits; rwalk
/-- The limits of an environment step around a relocatable computation `x`. -/
@[semwalk] theorem reloc_withLimits {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (hx : Reloc x) : Reloc (withLimits e x stays) := by
  unfold withLimits; rwalk
@[semwalk] theorem reloc_envStep (cfg m e) :
    Reloc (envStep (H := Mem) cfg m e) := by
  unfold envStep; rwalk

/-! ### `sem` -/

/-- **The environment's step is relocatable**: the `.env` half of `Module.reloc_call`'s second
hypothesis. -/
theorem reloc_fstepEnv (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    Reloc ((sem (H := Mem) cfg m).fstep (.env e)) :=
  reloc_envStep cfg m e

/-- **Every step of the frame semantics is relocatable**: `Module.reloc_call`'s second hypothesis,
both kinds of frame. -/
theorem reloc_fstep (cfg : SemCfg) (m : Module) (f : CallFrame) :
    Reloc ((sem (H := Mem) cfg m).fstep f) := by
  cases f with
  | fn fr => exact reloc_fstepFn cfg m fr
  | env e => exact reloc_fstepEnv cfg m e

/-- **A call of any module is relocatable**, at the whole memory: `Module.reloc_call` with its
three hypotheses discharged (`reloc_init`, `reloc_fstep`, `reloc_resume`). These are also the
`reloc_*` fields `FrameRefinedBy` asks of a source (`Module.call_refines`). -/
theorem Module.reloc_call' (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Reloc (Module.call (H := Mem) cfg m c) :=
  Module.reloc_call (reloc_init cfg m) (reloc_fstep cfg m) (reloc_resume cfg m) c

end LLVM2Lean.IR
