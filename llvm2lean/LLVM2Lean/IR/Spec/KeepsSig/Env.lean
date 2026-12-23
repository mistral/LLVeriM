import LLVM2Lean.IR.Spec.KeepsSig.Fn

/-!
# The environment's step keeps the signal state

The third part of the walk `Fixes StG.sig` (`IR/Spec/KeepsSig.lean`): `fstep (.env _)` and
`resume (.env _)` of `sem` (`envStep`, `EnvFrame.resume`, `IR/Sem/Env.lean`), with the C
library's built-ins (`Libc.exec` after `Libc.prelude`), the havoc of an external call
(`envEffects`, over environment choices only), the environment frame's step (`EnvFrame.step`) with
its check (`checkEnvStep`), the C++ runtime (`Eh.exec`) and the exit. One lemma per definition, at
the whole memory (`H = Mem`), in the order of `IR/Spec/KeepsOs/Env.lean`. The POSIX entries
(`Libc.Fn.callsOs`), which that file leaves out, are walked through the OS entries of
`IR/Spec/KeepsSig/Sys.lean`, so the dispatch's lemma and the step's take no hypothesis.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {w : Who}

/-- **Noting an environment step keeps the signal state**: both branches of `StG.noteEnvStep` (on
`StG.tagged`) change the pointers the environment holds only. -/
@[simp] theorem StG.sig_noteEnvStep (s : St) (ps : List ParamAttrs) (args : List Val)
    (before after : Mem) : (s.noteEnvStep ps args before after).sig = s.sig := by
  unfold StG.noteEnvStep; split <;> rfl

/-! ### Leaves the environment reaches -/

/-- A memory write keeps the signal state at any instance of the whole memory: the one a heap
offers (`LHeap.wholeMem`) as well as the default. -/
@[semwalk] theorem keepsSig_memWriteAt [HeapMem Mem] (f : Mem → Except Outcome Mem) :
    Fixes StG.sig (memWrite (H := Mem) f) := by
  unfold memWrite getMem setMem; keepsSig

/-- At `Mem` the other threads' calls note nothing (`instHeapRegMem`). -/
@[semwalk] theorem keepsSig_freeNote (fs) :
    Fixes StG.sig (HeapReg.freeNote (H := Mem) fs : M Unit) :=
  Fixes.pure' _

/-- At `Mem` an environment step notes nothing for the other threads (`instHeapRegMem`). -/
@[semwalk] theorem keepsSig_envNote (sy b a) :
    Fixes StG.sig (HeapReg.envNote (H := Mem) sy b a : M Unit) :=
  Fixes.pure' _

@[semwalk] theorem keepsSig_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (size : Option Nat) (frees noreturn : Bool) :
    Fixes StG.sig (Libc.freeGuard (H := Mem) dc pa p fam size frees noreturn) := by
  unfold Libc.freeGuard; keepsSig

/-- `__errno_location` (`Libc.execErrno`) reads the state only. -/
@[semwalk] theorem keepsSig_execErrno (args : List Val) :
    Fixes StG.sig (Libc.execErrno args : M Libc.Res) := by
  unfold Libc.execErrno; keepsSig

/-- **Registering an exit handler keeps the signal state** (`Eh.atexit`, `__cxa_atexit`). -/
@[semwalk] theorem keepsSig_ehAtexit (dtor obj : Val) :
    Fixes StG.sig (Eh.atexit (H := Mem) dtor obj) := by
  unfold Eh.atexit; keepsSig

/-! ### The access check of an environment step -/

@[semwalk] theorem keepsSig_checkEnvAccess (b runs c w f) :
    Fixes StG.sig (checkEnvAccess (H := Mem) b runs c w f) := by
  unfold checkEnvAccess; keepsSig

/-! ### `IR/Sem/Libc.lean` -/

@[semwalk] theorem keepsSig_libcAllocSucceeds :
    Fixes StG.sig (Libc.allocSucceeds (H := Mem) ) := by
  unfold Libc.allocSucceeds; keepsSig
@[semwalk] theorem keepsSig_libcHeapFits (cfg size freed) :
    Fixes StG.sig (Libc.heapFits (H := Mem) cfg size freed) := by
  unfold Libc.heapFits; keepsSig
@[semwalk] theorem keepsSig_libcAllocOk (cfg size freed) :
    Fixes StG.sig (Libc.allocOk (H := Mem) cfg size freed) := by
  unfold Libc.allocOk; keepsSig
@[semwalk] theorem keepsSig_libcHeapAlloc (cfg fam size) :
    Fixes StG.sig (Libc.heapAlloc (H := Mem) cfg fam size) := by
  unfold Libc.heapAlloc; keepsSig
@[semwalk] theorem keepsSig_libcNewAlloc (cfg fam size) :
    Fixes StG.sig (Libc.newAlloc (H := Mem) cfg fam size) := by
  unfold Libc.newAlloc; keepsSig
@[semwalk] theorem keepsSig_libcCStr (p max defer) :
    Fixes StG.sig (Libc.cStr (H := Mem) p max defer) := by
  unfold Libc.cStr; keepsSig
@[semwalk] theorem keepsSig_libcOutTarget (fd) :
    Fixes StG.sig (Libc.outTarget (H := Mem) fd) := by
  unfold Libc.outTarget; keepsSig
@[semwalk] theorem keepsSig_libcEmitTo (to out) :
    Fixes StG.sig (Libc.emitTo (H := Mem) to out) := by
  unfold Libc.emitTo; keepsSig
@[semwalk] theorem keepsSig_libcWrite (out to) :
    Fixes StG.sig (Libc.write (H := Mem) out to) := by
  unfold Libc.write; keepsSig
@[semwalk] theorem keepsSig_libcWriteOrFail (out fd) :
    Fixes StG.sig (Libc.writeOrFail (H := Mem) out fd) := by
  unfold Libc.writeOrFail; keepsSig
@[semwalk] theorem keepsSig_libcOutEnd? (e) :
    Fixes StG.sig (Libc.outEnd? (H := Mem) e) := by
  unfold Libc.outEnd?; keepsSig
@[semwalk] theorem keepsSig_checkArgs (what f params args) :
    Fixes StG.sig (checkArgs (H := Mem) what f params args) := by
  unfold checkArgs; keepsSig
@[semwalk] theorem keepsSig_libcPrelude (f e dc) :
    Fixes StG.sig (Libc.prelude (H := Mem) f e dc) := by
  unfold Libc.prelude; keepsSig
@[semwalk] theorem keepsSig_libcFreeChecked (dc fam p noreturn) :
    Fixes StG.sig (Libc.freeChecked (H := Mem) dc fam p noreturn) := by
  unfold Libc.freeChecked; keepsSig
@[semwalk] theorem keepsSig_libcDeleteChecked (dc fam p size noreturn) :
    Fixes StG.sig (Libc.deleteChecked (H := Mem) dc fam p size noreturn) := by
  unfold Libc.deleteChecked; keepsSig
@[semwalk] theorem keepsSig_libcExecAlloc (cfg f e dc args) :
    Fixes StG.sig (Libc.execAlloc (H := Mem) cfg f e dc args) := by
  unfold Libc.execAlloc; keepsSig
@[semwalk] theorem keepsSig_libcExecEnd (f args) :
    Fixes StG.sig (Libc.execEnd (H := Mem) f args) := by
  unfold Libc.execEnd; keepsSig
@[semwalk] theorem keepsSig_libcExecStdio (cfg f e dc args) :
    Fixes StG.sig (Libc.execStdio (H := Mem) cfg f e dc args) := by
  unfold Libc.execStdio; simp only [wholeMem_mem]; keepsSig
@[semwalk] theorem keepsSig_libcExecString (cfg f args) :
    Fixes StG.sig (Libc.execString (H := Mem) cfg f args) := by
  unfold Libc.execString; keepsSig
@[semwalk] theorem keepsSig_libcScan (stop q q₂ fuel i) :
    Fixes StG.sig (Libc.scan (H := Mem) stop q q₂ fuel i) := by
  induction fuel generalizing i with
  | zero => unfold Libc.scan; keepsSig
  | succ n ih =>
    unfold Libc.scan; keepsSig
    all_goals exact ih _
@[semwalk] theorem keepsSig_libcDerefFirst (a b na nb) :
    Fixes StG.sig (Libc.derefFirst (H := Mem) a b na nb) := by
  unfold Libc.derefFirst; keepsSig
@[semwalk] theorem keepsSig_libcReadPair (cfg what a b n) :
    Fixes StG.sig (Libc.readPair (H := Mem) cfg what a b n) := by
  unfold Libc.readPair; keepsSig
@[semwalk] theorem keepsSig_libcReadStr (p) :
    Fixes StG.sig (Libc.readStr (H := Mem) p) := by
  unfold Libc.readStr; keepsSig
@[semwalk] theorem keepsSig_libcReadStrPair (a b) :
    Fixes StG.sig (Libc.readStrPair (H := Mem) a b) := by
  unfold Libc.readStrPair; keepsSig
@[semwalk] theorem keepsSig_libcExecStrRead (cfg op args) :
    Fixes StG.sig (Libc.execStrRead (H := Mem) cfg op args) := by
  unfold Libc.execStrRead; keepsSig
@[semwalk] theorem keepsSig_libcLoadPtr (q) :
    Fixes StG.sig (Libc.loadPtr (H := Mem) q) := by
  unfold Libc.loadPtr; keepsSig
@[semwalk] theorem keepsSig_libcEnvFind (name a fuel i) :
    Fixes StG.sig (Libc.envFind (H := Mem) name a fuel i) := by
  induction fuel generalizing i with
  | zero => unfold Libc.envFind; keepsSig
  | succ n ih =>
    unfold Libc.envFind; keepsSig
    all_goals exact ih _
@[semwalk] theorem keepsSig_libcExecEnv (m op args) :
    Fixes StG.sig (Libc.execEnv (H := Mem) m op args) := by
  unfold Libc.execEnv; keepsSig
@[semwalk] theorem keepsSig_libcOverlapUB (what d nd s ns) :
    Fixes StG.sig (Libc.overlapUB (H := Mem) what d nd s ns) := by
  unfold Libc.overlapUB; keepsSig
@[semwalk] theorem keepsSig_libcReadStrN (p n) :
    Fixes StG.sig (Libc.readStrN (H := Mem) p n) := by
  unfold Libc.readStrN; keepsSig
@[semwalk] theorem keepsSig_libcCopyArea (cfg what dst src n) :
    Fixes StG.sig (Libc.copyArea (H := Mem) cfg what dst src n) := by
  unfold Libc.copyArea; keepsSig
@[semwalk] theorem keepsSig_libcCopyNew (cfg what dst src n) :
    Fixes StG.sig (Libc.copyNew (H := Mem) cfg what dst src n) := by
  unfold Libc.copyNew; keepsSig
@[semwalk] theorem keepsSig_libcPutStr (cfg what dst src bs m rd) :
    Fixes StG.sig (Libc.putStr (H := Mem) cfg what dst src bs m rd) := by
  unfold Libc.putStr; keepsSig
@[semwalk] theorem keepsSig_libcDupOut (cfg e dc what src sq bs m rd) :
    Fixes StG.sig (Libc.dupOut (H := Mem) cfg e dc what src sq bs m rd) := by
  unfold Libc.dupOut; keepsSig
@[semwalk] theorem keepsSig_libcExecStrWrite (cfg op e dc args) :
    Fixes StG.sig (Libc.execStrWrite (H := Mem) cfg op e dc args) := by
  unfold Libc.execStrWrite; keepsSig
@[semwalk] theorem keepsSig_libcExecMath (cfg op t args) :
    Fixes StG.sig (Libc.execMath (H := Mem) cfg op t args) := by
  unfold Libc.execMath; keepsSig

/-! ### `IR/Sem/Havoc.lean` -/


/-! ### `IR/Sem/Libc/Start.lean`, then the dispatch (after `chooseEnvs`, which a start vector
reads) -/

/-- A start vector's bytes, `n` environment answers (`Libc.startVec`). -/
@[semwalk] theorem keepsSig_libcStartVec (n ro) :
    Fixes StG.sig (Libc.startVec (H := Mem) n ro) := by
  unfold Libc.startVec; keepsSig
/-- The start link's operations (`Libc.execStart`). -/
@[semwalk] theorem keepsSig_libcExecStart (op args) :
    Fixes StG.sig (Libc.execStart (H := Mem) op args) := by
  unfold Libc.execStart; keepsSig
/-- The ctype built-ins (`Libc.execCtype`). -/
@[semwalk] theorem keepsSig_libcExecCtype (cfg m op args) :
    Fixes StG.sig (Libc.execCtype (H := Mem) cfg m op args) := by
  unfold Libc.execCtype; keepsSig
/-- The conversions (`Libc.execConv`): the end of a `strto*` call, then the dispatch. -/
@[semwalk] theorem keepsSig_libcConvEnd (e dc q len k ep code) :
    Fixes StG.sig (Libc.convEnd (H := Mem) e dc q len k ep code) := by
  unfold Libc.convEnd; keepsSig
@[semwalk] theorem keepsSig_libcExecConv (e dc op args) :
    Fixes StG.sig (Libc.execConv (H := Mem) e dc op args) := by
  unfold Libc.execConv; keepsSig
/-- The fortified names (`Libc.execChk`): the reach's reads, the base built-in, then the
dispatch. -/
@[semwalk] theorem keepsSig_libcChkReach (op args) :
    Fixes StG.sig (Libc.chkReach (H := Mem) op args) := by
  unfold Libc.chkReach; keepsSig
@[semwalk] theorem keepsSig_libcChkBound (op args) :
    Fixes StG.sig (Libc.chkBound (H := Mem) op args) := by
  unfold Libc.chkBound; keepsSig
@[semwalk] theorem keepsSig_libcExecChkBase (cfg op e dc args) :
    Fixes StG.sig (Libc.execChkBase (H := Mem) cfg op e dc args) := by
  unfold Libc.execChkBase; keepsSig
@[semwalk] theorem keepsSig_libcExecChk (cfg op e dc args) :
    Fixes StG.sig (Libc.execChk (H := Mem) cfg op e dc args) := by
  unfold Libc.execChk; keepsSig
/-- The C library's state (`Libc.execLibState`): a search of `strtok`, then the dispatch. -/
@[semwalk] theorem keepsSig_libcLoadSaved (sp) :
    Fixes StG.sig (Libc.loadSaved (H := Mem) sp) := by
  unfold Libc.loadSaved; keepsSig
@[semwalk] theorem keepsSig_libcTokStep (s d cell sp) :
    Fixes StG.sig (Libc.tokStep (H := Mem) s d cell sp) := by
  unfold Libc.tokStep; simp only [wholeMem_mem]; keepsSig
@[semwalk] theorem keepsSig_libcExecLibState (cfg m op args) :
    Fixes StG.sig (Libc.execLibState (H := Mem) cfg m op args) := by
  unfold Libc.execLibState; keepsSig
/-- **The C library's dispatch keeps the signal state**, the POSIX entries included
(`Sys.execPosix`). -/
@[semwalk] theorem keepsSig_libcExec (cfg m f e dc args) :
    Fixes StG.sig (Libc.exec (H := Mem) cfg m f e dc args) := by
  unfold Libc.exec; keepsSig

/-! ### `IR/Sem/Havoc.lean`, continued -/

@[semwalk] theorem keepsSig_envGuard (lim n) :
    Fixes StG.sig (envGuard (H := Mem) lim n) := by
  unfold envGuard; keepsSig
@[semwalk] theorem keepsSig_envEffects (a args held frags roots scan frames lim) :
    Fixes StG.sig (envEffects (H := Mem) a args held frags roots scan frames lim) := by
  unfold envEffects; keepsSig

/-! ### `IR/Sem/Callback.lean` -/

@[semwalk] theorem keepsSig_freshEnvBlock (kind size c align esc z fill) :
    Fixes StG.sig (freshEnvBlock (H := Mem) kind size c align esc z fill) := by
  unfold freshEnvBlock; keepsSig
@[semwalk] theorem keepsSig_envPtr :
    Fixes StG.sig (envPtr (H := Mem) ) := by
  unfold envPtr; keepsSig
@[semwalk] theorem keepsSig_envHold (first inits ps args) :
    Fixes StG.sig (envHold (H := Mem) first inits ps args) := by
  unfold envHold; keepsSig
@[semwalk] theorem keepsSig_envRelease (ps args mem) :
    Fixes StG.sig (envRelease (H := Mem) ps args mem) := by
  unfold envRelease; keepsSig
@[semwalk] theorem keepsSig_envTargets :
    Fixes StG.sig (envTargets (H := Mem)) := by
  unfold envTargets; keepsSig
@[semwalk] theorem keepsSig_envVal (ptrOk a x) :
    Fixes StG.sig (envVal (H := Mem) ptrOk a x) := by
  unfold envVal; keepsSig
@[semwalk] theorem keepsSig_envResult (fa args ra x) :
    Fixes StG.sig (envResult (H := Mem) fa args ra x) := by
  unfold envResult; keepsSig
@[semwalk] theorem keepsSig_checkEnvRead (s₁ b size cands full) :
    Fixes StG.sig (checkEnvRead (H := Mem) s₁ b size cands full) := by
  unfold checkEnvRead; keepsSig
@[semwalk] theorem keepsSig_checkEnvReads (s eff params args loads after) :
    Fixes StG.sig (checkEnvReads (H := Mem) s eff params args loads after) := by
  unfold checkEnvReads; keepsSig
set_option maxHeartbeats 1000000 in
/-- **The environment step's check** (`checkEnvStep`): its `get` continuation notes the step on
the read state (`StG.noteEnvStep`), which keeps the signal state. Its block of `if`s and `match`es,
each followed by a join point, is walked once per path, which takes more than the default
heartbeats (as `keepsSig_intrinsicExec`). -/
@[semwalk] theorem keepsSig_checkEnvStep (a ps args before after) :
    Fixes StG.sig (checkEnvStep (H := Mem) a ps args before after) := by
  unfold checkEnvStep; keepsSig
@[semwalk] theorem keepsSig_envExcEffects (a args frags lim) :
    Fixes StG.sig (envExcEffects (H := Mem) a args frags lim) := by
  unfold envExcEffects; keepsSig
@[semwalk] theorem keepsSig_envErrnoEffect (a) :
    Fixes StG.sig (envErrnoEffect (H := Mem) a) := by
  unfold envErrnoEffect; keepsSig
@[semwalk] theorem keepsSig_beginExit (e how) :
    Fixes StG.sig (beginExit (H := Mem) e how) := by
  unfold beginExit; keepsSig
@[semwalk] theorem keepsSig_exitStep (m e how) :
    Fixes StG.sig (exitStep (H := Mem) m e how) := by
  unfold exitStep; keepsSig
@[semwalk] theorem keepsSig_firstChecks (dc e) :
    Fixes StG.sig (EnvFrame.firstChecks (H := Mem) dc e) := by
  unfold EnvFrame.firstChecks; keepsSig
@[semwalk] theorem keepsSig_envFrameStep (cfg m dc e) :
    Fixes StG.sig (EnvFrame.step (H := Mem) cfg m dc e) := by
  unfold EnvFrame.step; simp only [wholeMem_mem]; keepsSig

/-! ### The C++ runtime -/

/-- **The C++ runtime's built-ins** (`Eh.exec`), over the operations on exception objects of
`IR/Spec/KeepsOs/Fn.lean` and the registration of an exit handler (`Eh.atexit`). -/
@[semwalk] theorem keepsSig_ehExec (f args) :
    Fixes StG.sig (Eh.exec (H := Mem) f args) := by
  unfold Eh.exec; keepsSig

/-! ### `IR/Sem/Env.lean` -/

@[semwalk] theorem keepsSig_builtinResult (e dc args v) :
    Fixes StG.sig (builtinResult (H := Mem) e dc args v) := by
  unfold builtinResult; keepsSig
@[semwalk] theorem keepsSig_exitLimits (b : Bool) :
    Fixes StG.sig (exitLimits (H := Mem) b) := by
  unfold exitLimits; keepsSig
/-- The limits of an environment step around a computation `x` that keeps the signal state. -/
@[semwalk] theorem keepsSig_withLimits {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (hx : Fixes StG.sig x) : Fixes StG.sig (withLimits e x stays) := by
  unfold withLimits; keepsSig
/-- **The environment's step keeps the signal state**, in every module. -/
theorem keepsSig_envStep (cfg m e) : Fixes StG.sig (envStep (H := Mem) cfg m e) := by
  unfold envStep; keepsSig

/-- **Resuming an environment frame keeps the signal state**: it begins exit processing (the start
frame), hands a callback's result to the environment, or passes an exception on. -/
@[semwalk] theorem keepsSig_envResume (e : EnvFrame) (r : Ret) :
    Fixes StG.sig (EnvFrame.resume (H := Mem) e r) := by
  unfold EnvFrame.resume; keepsSig

end LLVM2Lean.IR
