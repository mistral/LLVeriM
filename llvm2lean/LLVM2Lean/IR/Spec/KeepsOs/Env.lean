import LLVM2Lean.IR.Spec.KeepsOs.Fn

/-!
# The environment's step keeps the OS state

The second half of the walk `Fixes StG.os` (`IR/Spec/KeepsOs.lean`): `fstep (.env _)` and
`resume (.env _)` of `sem` (`envStep`, `EnvFrame.resume`, `IR/Sem/Env.lean`), with the C
library's built-ins (`Libc.exec` after `Libc.prelude`), the havoc of an external call
(`envEffects`, over environment choices only), the environment frame's step (`EnvFrame.step`) with
its check (`checkEnvStep`), the C++ runtime (`Eh.exec`) and the exit. One lemma per definition, at
the whole memory (`H = Mem`), in the order of the relocation walk (`IR/Refine/Reloc/Env.lean`).
Every built-in but the POSIX entries (`Libc.Fn.callsOs`, which reach the OS entry `Sys.exec`) keeps
the OS state, so the dispatch's lemma and the step's take the hypothesis that the frame's built-in,
or the module's (`Module.noOsCalls`), makes no system call.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {w : Who}

/-- **Noting an environment step keeps the OS state**: both branches of `StG.noteEnvStep` (on
`StG.tagged`) change the pointers the environment holds only. -/
@[simp] theorem StG.os_noteEnvStep (s : St) (ps : List ParamAttrs) (args : List Val)
    (before after : Mem) : (s.noteEnvStep ps args before after).os = s.os := by
  unfold StG.noteEnvStep; split <;> rfl

/-! ### Leaves the environment reaches -/

/-- A memory write keeps the OS state at any instance of the whole memory: the one a heap
offers (`LHeap.wholeMem`) as well as the default. -/
@[semwalk] theorem keepsOs_memWriteAt [HeapMem Mem] (f : Mem → Except Outcome Mem) :
    Fixes StG.os (memWrite (H := Mem) f) := by
  unfold memWrite getMem setMem; keepsOs

/-- At `Mem` the other threads' calls note nothing (`instHeapRegMem`). -/
@[semwalk] theorem keepsOs_freeNote (fs) : Fixes StG.os (HeapReg.freeNote (H := Mem) fs : M Unit) :=
  Fixes.pure' _

/-- At `Mem` an environment step notes nothing for the other threads (`instHeapRegMem`). -/
@[semwalk] theorem keepsOs_envNote (sy b a) :
    Fixes StG.os (HeapReg.envNote (H := Mem) sy b a : M Unit) :=
  Fixes.pure' _

/-- The check of an access through the environment's roots (`checkForeign`) is `pure ()` at the
whole memory (`checkForeign_mem`). -/
@[semwalk] theorem keepsOs_checkForeign (s : St) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w now : Bool) :
    Fixes StG.os (checkForeign s b x cands n w now : M Unit) := by
  rw [checkForeign_mem]; exact Fixes.pure' _

@[semwalk] theorem keepsOs_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (size : Option Nat) (frees noreturn : Bool) :
    Fixes StG.os (Libc.freeGuard (H := Mem) dc pa p fam size frees noreturn) := by
  unfold Libc.freeGuard; keepsOs

/-- The store into the `errno` object (`Libc.errnoStore`). -/
@[semwalk] theorem keepsOs_errnoStore (code : Option Nat) :
    Fixes StG.os (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore; keepsOs

/-- `errno` set on a built-in's failure path (`Libc.errnoSet`). -/
@[semwalk] theorem keepsOs_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool)
    (code : Option Nat) : Fixes StG.os (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet; keepsOs

/-- `__errno_location` (`Libc.execErrno`) reads the state only. -/
@[semwalk] theorem keepsOs_execErrno (args : List Val) :
    Fixes StG.os (Libc.execErrno args : M Libc.Res) := by
  unfold Libc.execErrno; keepsOs

/-- **Registering an exit handler keeps the OS state** (`Eh.atexit`, `__cxa_atexit`). -/
@[semwalk] theorem keepsOs_ehAtexit (dtor obj : Val) :
    Fixes StG.os (Eh.atexit (H := Mem) dtor obj) := by
  unfold Eh.atexit; keepsOs

/-! ### The access check of an environment step -/

@[semwalk] theorem keepsOs_checkEnvAccess (b runs c w f) :
    Fixes StG.os (checkEnvAccess (H := Mem) b runs c w f) := by
  unfold checkEnvAccess; keepsOs

/-! ### `IR/Sem/Libc.lean` -/

@[semwalk] theorem keepsOs_libcNatArg (w' v) :
    Fixes StG.os (Libc.natArg (H := Mem) w' v) := by
  unfold Libc.natArg; keepsOs
@[semwalk] theorem keepsOs_libcAllocSucceeds :
    Fixes StG.os (Libc.allocSucceeds (H := Mem) ) := by
  unfold Libc.allocSucceeds; keepsOs
@[semwalk] theorem keepsOs_libcHeapFits (cfg size freed) :
    Fixes StG.os (Libc.heapFits (H := Mem) cfg size freed) := by
  unfold Libc.heapFits; keepsOs
@[semwalk] theorem keepsOs_libcAllocOk (cfg size freed) :
    Fixes StG.os (Libc.allocOk (H := Mem) cfg size freed) := by
  unfold Libc.allocOk; keepsOs
@[semwalk] theorem keepsOs_libcHeapAlloc (cfg fam size) :
    Fixes StG.os (Libc.heapAlloc (H := Mem) cfg fam size) := by
  unfold Libc.heapAlloc; keepsOs
@[semwalk] theorem keepsOs_libcNewAlloc (cfg fam size) :
    Fixes StG.os (Libc.newAlloc (H := Mem) cfg fam size) := by
  unfold Libc.newAlloc; keepsOs
@[semwalk] theorem keepsOs_libcCStr (p max defer) :
    Fixes StG.os (Libc.cStr (H := Mem) p max defer) := by
  unfold Libc.cStr; keepsOs
@[semwalk] theorem keepsOs_libcOutTarget (fd) :
    Fixes StG.os (Libc.outTarget (H := Mem) fd) := by
  unfold Libc.outTarget; keepsOs
@[semwalk] theorem keepsOs_libcEmitTo (to out) :
    Fixes StG.os (Libc.emitTo (H := Mem) to out) := by
  unfold Libc.emitTo; keepsOs
@[semwalk] theorem keepsOs_libcWrite (out to) :
    Fixes StG.os (Libc.write (H := Mem) out to) := by
  unfold Libc.write; keepsOs
@[semwalk] theorem keepsOs_libcWriteOrFail (out fd) :
    Fixes StG.os (Libc.writeOrFail (H := Mem) out fd) := by
  unfold Libc.writeOrFail; keepsOs
@[semwalk] theorem keepsOs_libcOutEnd? (e) :
    Fixes StG.os (Libc.outEnd? (H := Mem) e) := by
  unfold Libc.outEnd?; keepsOs
@[semwalk] theorem keepsOs_checkArgs (what f params args) :
    Fixes StG.os (checkArgs (H := Mem) what f params args) := by
  unfold checkArgs; keepsOs
@[semwalk] theorem keepsOs_libcPrelude (f e dc) :
    Fixes StG.os (Libc.prelude (H := Mem) f e dc) := by
  unfold Libc.prelude; keepsOs
@[semwalk] theorem keepsOs_libcFreeChecked (dc fam p noreturn) :
    Fixes StG.os (Libc.freeChecked (H := Mem) dc fam p noreturn) := by
  unfold Libc.freeChecked; keepsOs
@[semwalk] theorem keepsOs_libcDeleteChecked (dc fam p size noreturn) :
    Fixes StG.os (Libc.deleteChecked (H := Mem) dc fam p size noreturn) := by
  unfold Libc.deleteChecked; keepsOs
@[semwalk] theorem keepsOs_libcExecAlloc (cfg f e dc args) :
    Fixes StG.os (Libc.execAlloc (H := Mem) cfg f e dc args) := by
  unfold Libc.execAlloc; keepsOs
@[semwalk] theorem keepsOs_libcExecEnd (f args) :
    Fixes StG.os (Libc.execEnd (H := Mem) f args) := by
  unfold Libc.execEnd; keepsOs
@[semwalk] theorem keepsOs_libcExecStdio (cfg f e dc args) :
    Fixes StG.os (Libc.execStdio (H := Mem) cfg f e dc args) := by
  unfold Libc.execStdio; simp only [wholeMem_mem]; keepsOs
@[semwalk] theorem keepsOs_libcExecString (cfg f args) :
    Fixes StG.os (Libc.execString (H := Mem) cfg f args) := by
  unfold Libc.execString; keepsOs
@[semwalk] theorem keepsOs_libcScan (stop q q₂ fuel i) :
    Fixes StG.os (Libc.scan (H := Mem) stop q q₂ fuel i) := by
  induction fuel generalizing i with
  | zero => unfold Libc.scan; keepsOs
  | succ n ih =>
    unfold Libc.scan; keepsOs
    all_goals exact ih _
@[semwalk] theorem keepsOs_libcDerefFirst (a b na nb) :
    Fixes StG.os (Libc.derefFirst (H := Mem) a b na nb) := by
  unfold Libc.derefFirst; keepsOs
@[semwalk] theorem keepsOs_libcReadPair (cfg what a b n) :
    Fixes StG.os (Libc.readPair (H := Mem) cfg what a b n) := by
  unfold Libc.readPair; keepsOs
@[semwalk] theorem keepsOs_libcReadStr (p) :
    Fixes StG.os (Libc.readStr (H := Mem) p) := by
  unfold Libc.readStr; keepsOs
@[semwalk] theorem keepsOs_libcReadStrPair (a b) :
    Fixes StG.os (Libc.readStrPair (H := Mem) a b) := by
  unfold Libc.readStrPair; keepsOs
@[semwalk] theorem keepsOs_libcExecStrRead (cfg op args) :
    Fixes StG.os (Libc.execStrRead (H := Mem) cfg op args) := by
  unfold Libc.execStrRead; keepsOs
@[semwalk] theorem keepsOs_libcLoadPtr (q) :
    Fixes StG.os (Libc.loadPtr (H := Mem) q) := by
  unfold Libc.loadPtr; keepsOs
@[semwalk] theorem keepsOs_libcEnvFind (name a fuel i) :
    Fixes StG.os (Libc.envFind (H := Mem) name a fuel i) := by
  induction fuel generalizing i with
  | zero => unfold Libc.envFind; keepsOs
  | succ n ih =>
    unfold Libc.envFind; keepsOs
    all_goals exact ih _
@[semwalk] theorem keepsOs_libcExecEnv (m op args) :
    Fixes StG.os (Libc.execEnv (H := Mem) m op args) := by
  unfold Libc.execEnv; keepsOs
@[semwalk] theorem keepsOs_libcOverlapUB (what d nd s ns) :
    Fixes StG.os (Libc.overlapUB (H := Mem) what d nd s ns) := by
  unfold Libc.overlapUB; keepsOs
@[semwalk] theorem keepsOs_libcReadStrN (p n) :
    Fixes StG.os (Libc.readStrN (H := Mem) p n) := by
  unfold Libc.readStrN; keepsOs
@[semwalk] theorem keepsOs_libcCopyArea (cfg what dst src n) :
    Fixes StG.os (Libc.copyArea (H := Mem) cfg what dst src n) := by
  unfold Libc.copyArea; keepsOs
@[semwalk] theorem keepsOs_libcCopyNew (cfg what dst src n) :
    Fixes StG.os (Libc.copyNew (H := Mem) cfg what dst src n) := by
  unfold Libc.copyNew; keepsOs
@[semwalk] theorem keepsOs_libcPutStr (cfg what dst src bs m rd) :
    Fixes StG.os (Libc.putStr (H := Mem) cfg what dst src bs m rd) := by
  unfold Libc.putStr; keepsOs
@[semwalk] theorem keepsOs_libcDupOut (cfg e dc what src sq bs m rd) :
    Fixes StG.os (Libc.dupOut (H := Mem) cfg e dc what src sq bs m rd) := by
  unfold Libc.dupOut; keepsOs
@[semwalk] theorem keepsOs_libcExecStrWrite (cfg op e dc args) :
    Fixes StG.os (Libc.execStrWrite (H := Mem) cfg op e dc args) := by
  unfold Libc.execStrWrite; keepsOs
@[semwalk] theorem keepsOs_libcExecMath (cfg op t args) :
    Fixes StG.os (Libc.execMath (H := Mem) cfg op t args) := by
  unfold Libc.execMath; keepsOs

/-! ### `IR/Sem/Havoc.lean` -/


/-! ### `IR/Sem/Libc/Start.lean`, then the dispatch (after `chooseEnvs`, which a start vector
reads) -/

/-- A start vector's bytes, `n` environment answers (`Libc.startVec`). -/
@[semwalk] theorem keepsOs_libcStartVec (n ro) : Fixes StG.os (Libc.startVec (H := Mem) n ro) := by
  unfold Libc.startVec; keepsOs
/-- The start link's operations (`Libc.execStart`). -/
@[semwalk] theorem keepsOs_libcExecStart (op args) :
    Fixes StG.os (Libc.execStart (H := Mem) op args) := by
  unfold Libc.execStart; keepsOs
/-- The ctype built-ins (`Libc.execCtype`). -/
@[semwalk] theorem keepsOs_libcExecCtype (cfg m op args) :
    Fixes StG.os (Libc.execCtype (H := Mem) cfg m op args) := by
  unfold Libc.execCtype; keepsOs
/-- The conversions (`Libc.execConv`): the end of a `strto*` call, then the dispatch. -/
@[semwalk] theorem keepsOs_libcConvEnd (e dc q len k ep code) :
    Fixes StG.os (Libc.convEnd (H := Mem) e dc q len k ep code) := by
  unfold Libc.convEnd; keepsOs
@[semwalk] theorem keepsOs_libcExecConv (e dc op args) :
    Fixes StG.os (Libc.execConv (H := Mem) e dc op args) := by
  unfold Libc.execConv; keepsOs
/-- The fortified names (`Libc.execChk`): the reach's reads, the base built-in, then the
dispatch. -/
@[semwalk] theorem keepsOs_libcChkReach (op args) :
    Fixes StG.os (Libc.chkReach (H := Mem) op args) := by
  unfold Libc.chkReach; keepsOs
@[semwalk] theorem keepsOs_libcChkBound (op args) :
    Fixes StG.os (Libc.chkBound (H := Mem) op args) := by
  unfold Libc.chkBound; keepsOs
@[semwalk] theorem keepsOs_libcExecChkBase (cfg op e dc args) :
    Fixes StG.os (Libc.execChkBase (H := Mem) cfg op e dc args) := by
  unfold Libc.execChkBase; keepsOs
@[semwalk] theorem keepsOs_libcExecChk (cfg op e dc args) :
    Fixes StG.os (Libc.execChk (H := Mem) cfg op e dc args) := by
  unfold Libc.execChk; keepsOs
/-- The C library's state (`Libc.execLibState`): a search of `strtok`, then the dispatch. -/
@[semwalk] theorem keepsOs_libcLoadSaved (sp) :
    Fixes StG.os (Libc.loadSaved (H := Mem) sp) := by
  unfold Libc.loadSaved; keepsOs
@[semwalk] theorem keepsOs_libcTokStep (s d cell sp) :
    Fixes StG.os (Libc.tokStep (H := Mem) s d cell sp) := by
  unfold Libc.tokStep; simp only [wholeMem_mem]; keepsOs
@[semwalk] theorem keepsOs_libcExecLibState (cfg m op args) :
    Fixes StG.os (Libc.execLibState (H := Mem) cfg m op args) := by
  unfold Libc.execLibState; keepsOs
/-- **The C library's dispatch keeps the OS state** for a built-in that makes no system call
(`Libc.Fn.callsOs`): a POSIX entry writes it (`Sys.execPosix`). -/
theorem keepsOs_libcExec (cfg m f e dc args) (hf : f.callsOs = false) :
    Fixes StG.os (Libc.exec (H := Mem) cfg m f e dc args) := by
  unfold Libc.exec; keepsOs
  all_goals simp [Libc.Fn.callsOs] at hf

/-! ### `IR/Sem/Havoc.lean`, continued -/

@[semwalk] theorem keepsOs_envGuard (lim n) :
    Fixes StG.os (envGuard (H := Mem) lim n) := by
  unfold envGuard; keepsOs
@[semwalk] theorem keepsOs_envEffects (a args held frags roots scan frames lim) :
    Fixes StG.os (envEffects (H := Mem) a args held frags roots scan frames lim) := by
  unfold envEffects; keepsOs

/-! ### `IR/Sem/Callback.lean` -/

@[semwalk] theorem keepsOs_freshEnvBlock (kind size c align esc z fill) :
    Fixes StG.os (freshEnvBlock (H := Mem) kind size c align esc z fill) := by
  unfold freshEnvBlock; keepsOs
@[semwalk] theorem keepsOs_envPtr :
    Fixes StG.os (envPtr (H := Mem) ) := by
  unfold envPtr; keepsOs
@[semwalk] theorem keepsOs_envHold (first inits ps args) :
    Fixes StG.os (envHold (H := Mem) first inits ps args) := by
  unfold envHold; keepsOs
@[semwalk] theorem keepsOs_envRelease (ps args mem) :
    Fixes StG.os (envRelease (H := Mem) ps args mem) := by
  unfold envRelease; keepsOs
@[semwalk] theorem keepsOs_envTargets :
    Fixes StG.os (envTargets (H := Mem)) := by
  unfold envTargets; keepsOs
@[semwalk] theorem keepsOs_envVal (ptrOk a x) :
    Fixes StG.os (envVal (H := Mem) ptrOk a x) := by
  unfold envVal; keepsOs
@[semwalk] theorem keepsOs_envResult (fa args ra x) :
    Fixes StG.os (envResult (H := Mem) fa args ra x) := by
  unfold envResult; keepsOs
@[semwalk] theorem keepsOs_checkEnvRead (s₁ b size cands full) :
    Fixes StG.os (checkEnvRead (H := Mem) s₁ b size cands full) := by
  unfold checkEnvRead; keepsOs
@[semwalk] theorem keepsOs_checkEnvReads (s eff params args loads after) :
    Fixes StG.os (checkEnvReads (H := Mem) s eff params args loads after) := by
  unfold checkEnvReads; keepsOs
set_option maxHeartbeats 1000000 in
/-- **The environment step's check** (`checkEnvStep`): its `get` continuation notes the step on
the read state (`StG.noteEnvStep`), which keeps the OS state. Its block of `if`s and `match`es,
each followed by a join point, is walked once per path, which takes more than the default
heartbeats (as `keepsOs_intrinsicExec`). -/
@[semwalk] theorem keepsOs_checkEnvStep (a ps args before after) :
    Fixes StG.os (checkEnvStep (H := Mem) a ps args before after) := by
  unfold checkEnvStep; keepsOs
@[semwalk] theorem keepsOs_envExcEffects (a args frags lim) :
    Fixes StG.os (envExcEffects (H := Mem) a args frags lim) := by
  unfold envExcEffects; keepsOs
@[semwalk] theorem keepsOs_envErrnoEffect (a) :
    Fixes StG.os (envErrnoEffect (H := Mem) a) := by
  unfold envErrnoEffect; keepsOs
@[semwalk] theorem keepsOs_beginExit (e how) :
    Fixes StG.os (beginExit (H := Mem) e how) := by
  unfold beginExit; keepsOs
@[semwalk] theorem keepsOs_exitStep (m e how) :
    Fixes StG.os (exitStep (H := Mem) m e how) := by
  unfold exitStep; keepsOs
@[semwalk] theorem keepsOs_firstChecks (dc e) :
    Fixes StG.os (EnvFrame.firstChecks (H := Mem) dc e) := by
  unfold EnvFrame.firstChecks; keepsOs
@[semwalk] theorem keepsOs_envFrameStep (cfg m dc e) :
    Fixes StG.os (EnvFrame.step (H := Mem) cfg m dc e) := by
  unfold EnvFrame.step; simp only [wholeMem_mem]; keepsOs

/-! ### The C++ runtime -/

/-- **The C++ runtime's built-ins** (`Eh.exec`), over the operations on exception objects of
`IR/Spec/KeepsOs/Fn.lean` and the registration of an exit handler (`Eh.atexit`). -/
@[semwalk] theorem keepsOs_ehExec (f args) :
    Fixes StG.os (Eh.exec (H := Mem) f args) := by
  unfold Eh.exec; keepsOs

/-! ### `IR/Sem/Env.lean` -/

@[semwalk] theorem keepsOs_builtinResult (e dc args v) :
    Fixes StG.os (builtinResult (H := Mem) e dc args v) := by
  unfold builtinResult; keepsOs
@[semwalk] theorem keepsOs_exitLimits (b : Bool) :
    Fixes StG.os (exitLimits (H := Mem) b) := by
  unfold exitLimits; keepsOs
/-- The limits of an environment step around a computation `x` that keeps the OS state. -/
@[semwalk] theorem keepsOs_withLimits {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (hx : Fixes StG.os x) : Fixes StG.os (withLimits e x stays) := by
  unfold withLimits; keepsOs
/-- A declaration of a module without system calls (`Module.noOsCalls`) designates no built-in that
makes one. -/
theorem Module.noOsCalls_builtin {m : Module} (hm : m.noOsCalls = true) {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) {f : Libc.Fn} (hf : dc.builtin? = some f) :
    f.callsOs = false := by
  unfold Module.noOsCalls at hm
  rw [Bool.and_eq_true] at hm
  have h := Array.all_eq_true_iff_forall_mem.mp hm.1 dc (Array.mem_of_getElem? hd)
  simpa [hf] using h
/-- A computation after the lookup of a declaration keeps the OS state when it does on each of
the module's declarations (a lookup that fails raises `illFormed`). -/
theorem keepsOs_decl?_bind {β : Type} (m : Module) (d : DeclId) {k : Decl → M β}
    (hk : ∀ dc, m.decls[d]? = some dc → Fixes StG.os (k dc)) :
    Fixes StG.os (m.decl? d >>= k) := by
  unfold Module.decl?
  split
  · next dc h => simpa only [pure_bind] using hk dc h
  · exact keepsOs_throwIllFormed _
/-- **The environment's step keeps the OS state** in a module without system calls
(`Module.noOsCalls`): the built-in a frame's declaration designates is not a POSIX entry. -/
theorem keepsOs_envStep (cfg m e) (hm : m.noOsCalls = true) :
    Fixes StG.os (envStep (H := Mem) cfg m e) := by
  unfold envStep
  split
  · keepsOs
  · refine keepsOs_decl?_bind m e.decl fun dc hd => ?_
    keepsOs
    all_goals exact keepsOs_libcExec _ _ _ _ _ _ (Module.noOsCalls_builtin hm hd ‹_›)

/-- **Resuming an environment frame keeps the OS state**: it begins exit processing (the start
frame), hands a callback's result to the environment, or passes an exception on. -/
@[semwalk] theorem keepsOs_envResume (e : EnvFrame) (r : Ret) :
    Fixes StG.os (EnvFrame.resume (H := Mem) e r) := by
  unfold EnvFrame.resume; keepsOs

end LLVM2Lean.IR
