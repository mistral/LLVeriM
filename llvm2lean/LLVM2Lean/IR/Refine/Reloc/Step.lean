import LLVM2Lean.IR.Refine.Reloc.Ops

/-!
# A defined function's step is relocatable (docs: refinement, "Calls refine")

`fstep (.fn _)` of `sem` (`fnStep`, `IR/Sem/Step.lean`): the second hypothesis of
`Module.reloc_call` for a defined function's frame. Beside the instruction arms (`Reloc/Ops.lean`):
the C++ runtime's operations on exception objects (`IR/Sem/Eh.lean`), the intrinsics
(`Intrinsic.exec`, variable arguments, the bulk memory operations and `volatile`'s environment
choice), the checks of a call's arguments and attributes (`IR/Sem/Frame.lean`), the start of a
call (`beginCall`, through `Callee.resolve`), the `nosync` checks and leaving a function (`leave`).
At the whole memory (`H = Mem`), one lemma per definition in `IR/Concurrency/Bind/TicksSem.lean`'s
order.
-/

namespace LLVM2Lean.IR

open FVM FVM.SemM

variable {w : Who}

/-! ### `IR/Sem/Eh.lean` -/

@[semwalk] theorem reloc_ehCaught :
    Reloc (Eh.caught (H := Mem) ) := by
  unfold Eh.caught; rwalk
@[semwalk] theorem reloc_ehSetCaught (e) :
    Reloc (Eh.setCaught (H := Mem) e) := by
  unfold Eh.setCaught; rwalk
@[semwalk] theorem reloc_ehAllocate (n) :
    Reloc (Eh.allocate (H := Mem) n) := by
  unfold Eh.allocate; rwalk
@[semwalk] theorem reloc_ehRelease (p) :
    Reloc (Eh.release (H := Mem) p) := by
  unfold Eh.release; rwalk
@[semwalk] theorem reloc_ehFree (obj) :
    Reloc (Eh.free (H := Mem) obj) := by
  unfold Eh.free; rwalk
@[semwalk] theorem reloc_ehThrow (obj tinfo dtor) :
    Reloc (Eh.throw_ (H := Mem) obj tinfo dtor) := by
  unfold Eh.throw_; rwalk
@[semwalk] theorem reloc_ehGetExceptionPtr (exn) :
    Reloc (Eh.getExceptionPtr (H := Mem) exn) := by
  unfold Eh.getExceptionPtr; rwalk
@[semwalk] theorem reloc_ehBeginCatch (exn) :
    Reloc (Eh.beginCatch (H := Mem) exn) := by
  unfold Eh.beginCatch; rwalk
@[semwalk] theorem reloc_ehEndCatch :
    Reloc (Eh.endCatch (H := Mem) ) := by
  unfold Eh.endCatch; rwalk
@[semwalk] theorem reloc_ehCheckResume (e) :
    Reloc (Eh.checkResume (H := Mem) e) := by
  unfold Eh.checkResume; rwalk
@[semwalk] theorem reloc_ehAtexit (dtor obj) :
    Reloc (Eh.atexit (H := Mem) dtor obj) := by
  unfold Eh.atexit; rwalk
@[semwalk] theorem reloc_ehTypeidFor (tinfo) :
    Reloc (Eh.typeidFor (H := Mem) tinfo) := by
  unfold Eh.typeidFor; rwalk

/-! ### `IR/Sem/Intrinsic.lean` -/

@[semwalk] theorem reloc_intLanes (t v) :
    Reloc (intLanes (H := Mem) t v) := by
  unfold intLanes; rwalk
@[semwalk] theorem reloc_ofLanes (w' isVec xs) :
    Reloc (ofLanes (H := Mem) w' isVec xs) := by
  unfold ofLanes; rwalk
@[semwalk] theorem reloc_lanes1 (t f a) :
    Reloc (lanes1 (H := Mem) t f a) := by
  unfold lanes1; rwalk
@[semwalk] theorem reloc_lanes2 (t f a b) :
    Reloc (lanes2 (H := Mem) t f a b) := by
  unfold lanes2; rwalk
@[semwalk] theorem reloc_lanes3 (t f a b c) :
    Reloc (lanes3 (H := Mem) t f a b c) := by
  unfold lanes3; rwalk
@[semwalk] theorem reloc_immBool (v) :
    Reloc (immBool (H := Mem) v) := by
  unfold immBool; rwalk
@[semwalk] theorem reloc_memLen (w' v) :
    Reloc (memLen (H := Mem) w' v) := by
  unfold memLen; rwalk
@[semwalk] theorem reloc_assumeAlignExec (aw ow p a o) :
    Reloc (assumeAlignExec (H := Mem) aw ow p a o) := by
  unfold assumeAlignExec; rwalk
@[semwalk] theorem reloc_checkInlineRanges (i d s len) :
    Reloc (checkInlineRanges (H := Mem) i d s len) := by
  unfold checkInlineRanges; rwalk
@[semwalk] theorem reloc_vaBuild (pr) : Reloc (vaBuild (H := Mem) pr) := by
  unfold vaBuild; rwalk
@[semwalk] theorem reloc_vaFill (p bs) : Reloc (vaFill (H := Mem) p bs) := by
  unfold vaFill; rwalk
@[semwalk] theorem reloc_vaAreas : Reloc (vaAreas (H := Mem)) := by
  unfold vaAreas; rwalk
@[semwalk] theorem reloc_vaStartExec (p) : Reloc (vaStartExec (H := Mem) p) := by
  unfold vaStartExec; rwalk
@[semwalk] theorem reloc_vaEndExec (p) : Reloc (vaEndExec (H := Mem) p) := by
  unfold vaEndExec; rwalk
@[semwalk] theorem reloc_vaCopyBytes (d s) :
    Reloc (vaCopyBytes (H := Mem) d s) := by
  unfold vaCopyBytes; rwalk
@[semwalk] theorem reloc_vaCopyExec (d s) :
    Reloc (vaCopyExec (H := Mem) d s) := by
  unfold vaCopyExec; rwalk
@[semwalk] theorem reloc_copyOverlapUB (d s n) :
    Reloc (copyOverlapUB (H := Mem) d s n) := by
  unfold copyOverlapUB; rwalk
@[semwalk] theorem reloc_volatileBulk (vol i d s n) :
    Reloc (volatileBulk (H := Mem) vol i d s n) := by
  unfold volatileBulk; rwalk
@[semwalk] theorem reloc_volatileAfter (vol) :
    Reloc (volatileAfter (H := Mem) vol) := by
  unfold volatileAfter; rwalk

/-! ### IR/Sem/Sys/Raw.lean: the raw entry

The raw entry's answers read `chooseEnvs`, so its lemma comes here, before `Intrinsic.exec`, and
the answers' and the start's lemmas discharge `Refine/Inst.lean`'s premises. The address words'
pointers (`Sys.rawPointer`, in `Sys.rawDecode`) read the whole state as `inttoptr`'s stamp does
(`reloc_stampR`): `PPtr.stampIn` ignores the internal counter. -/

/-- Environment answers (`chooseEnvs`): recursion on the count. -/
@[semwalk] theorem reloc_chooseEnvs (n : Nat) : Reloc (chooseEnvs (H := Mem) n) := by
  induction n with
  | zero => (unfold chooseEnvs; rwalk)
  | succ n ih => (unfold chooseEnvs; rwalk)
/-- The environment's answer to a question (`Sys.draw`). -/
@[semwalk] theorem reloc_sysDraw (q) : Reloc (Sys.draw (H := Mem) q) :=
  reloc_draw_of reloc_chooseEnvs q
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
@[semwalk] theorem reloc_sysEnsureStarted (cfg) : Reloc (Sys.ensureStarted (H := Mem) cfg) :=
  reloc_ensureStarted_of reloc_chooseEnvs cfg
/-- The source's word at a point of a call (`Sys.src`). -/
@[semwalk] theorem reloc_sysSrc (cfg p) : Reloc (Sys.src (H := Mem) cfg p) :=
  reloc_src_of reloc_chooseEnvs cfg p
/-- The answer to a question (`Sys.answer`). -/
@[semwalk] theorem reloc_sysAnswer (cfg q) : Reloc (Sys.answer (H := Mem) cfg q) :=
  reloc_answer_of reloc_chooseEnvs cfg q
/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
@[semwalk] theorem reloc_rawWords (vs) : Reloc (Sys.rawWords (H := Mem) vs) := by
  induction vs with
  | nil => (unfold Sys.rawWords; rwalk)
  | cons v vs ih => (unfold Sys.rawWords; rwalk)
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
@[semwalk] theorem reloc_rawDecode (mem num args) :
    Reloc (Sys.rawDecode (H := Mem) mem num args) := by
  unfold Sys.rawDecode; rwalk
/-- The caller's bytes read (`Sys.rawCopyIn`). -/
@[semwalk] theorem reloc_rawCopyIn (bulk p n) : Reloc (Sys.rawCopyIn (H := Mem) bulk p n) := by
  unfold Sys.rawCopyIn; rwalk
/-- The bytes stored for the caller (`Sys.rawCopyOut`). -/
@[semwalk] theorem reloc_rawCopyOut (bulk p bs) :
    Reloc (Sys.rawCopyOut (H := Mem) bulk p bs) := by
  unfold Sys.rawCopyOut; rwalk
/-- A section run through the raw entry's instances (`OSOps.run` over `Sys.rawOps`,
`Sys.quietOps`, `Sys.inOps`). -/
@[semwalk] theorem reloc_rawRun (cfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Reloc ((Sys.rawOps (H := Mem) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  rwalk
@[semwalk] theorem reloc_quietRun (cfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Reloc ((Sys.quietOps (H := Mem) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  rwalk
@[semwalk] theorem reloc_inRun (cfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Reloc ((Sys.inOps (H := Mem) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  rwalk
/-- What a section's run gives (`Sys.retOf`), then the sections. -/
@[semwalk] theorem reloc_retOf (r) : Reloc (Sys.retOf (H := Mem) r) := by
  unfold Sys.retOf; rwalk
@[semwalk] theorem reloc_rawSection (cfg c) : Reloc (Sys.rawSection (H := Mem) cfg c) := by
  unfold Sys.rawSection; rwalk
@[semwalk] theorem reloc_quietSection (cfg c) : Reloc (Sys.quietSection (H := Mem) cfg c) := by
  unfold Sys.quietSection; rwalk
@[semwalk] theorem reloc_inSection (cfg c) : Reloc (Sys.inSection (H := Mem) cfg c) := by
  unfold Sys.inSection; rwalk
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
@[semwalk] theorem reloc_rawQuiet (cfg k c) : Reloc (Sys.rawQuiet (H := Mem) cfg k c) := by
  induction k generalizing c with
  | zero => (unfold Sys.rawQuiet; rwalk)
  | succ k ih => (unfold Sys.rawQuiet; rwalk)
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
@[semwalk] theorem reloc_rawCopying (cfg c) : Reloc (Sys.rawCopying (H := Mem) cfg c) := by
  unfold Sys.rawCopying; rwalk
@[semwalk] theorem reloc_rawWhole (cfg c) : Reloc (Sys.rawWhole (H := Mem) cfg c) := by
  unfold Sys.rawWhole; rwalk
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) ignores
the internal counter. -/
@[semwalk] theorem reloc_raw (cfg mem num args) :
    Reloc (Sys.raw (H := Mem) cfg mem num args) := by
  unfold Sys.raw; rwalk
@[semwalk] theorem reloc_rawResume (cfg c) : Reloc (Sys.rawResume (H := Mem) cfg c) := by
  unfold Sys.rawResume; rwalk

/-- `reloc_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "rwalk_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; rwalk)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem reloc_intrinsicExec_0 : ∀ i : Intrinsic,
    Reloc (Intrinsic.exec (H := Mem) i [] fty cfg) := by rwalk_intr
theorem reloc_intrinsicExec_1 : ∀ i : Intrinsic,
    Reloc (Intrinsic.exec (H := Mem) i [a] fty cfg) := by rwalk_intr
theorem reloc_intrinsicExec_2 : ∀ i : Intrinsic,
    Reloc (Intrinsic.exec (H := Mem) i [a, b] fty cfg) := by rwalk_intr
theorem reloc_intrinsicExec_3 : ∀ i : Intrinsic,
    Reloc (Intrinsic.exec (H := Mem) i [a, b, c] fty cfg) := by rwalk_intr
theorem reloc_intrinsicExec_4 : ∀ i : Intrinsic,
    Reloc (Intrinsic.exec (H := Mem) i [a, b, c, d] fty cfg) := by rwalk_intr
theorem reloc_intrinsicExec_5 : ∀ i : Intrinsic,
    Reloc (Intrinsic.exec (H := Mem) i (a :: b :: c :: d :: e :: rest) fty cfg) := by
  rwalk_intr

end IntrShapes

/-- **Every intrinsic's execution is relocatable** (`Intrinsic.exec`, its arms over the lemmas
above and the instruction arms'), one shape of the argument list at a time. -/
@[semwalk] theorem reloc_intrinsicExec (i args fty cfg) :
    Reloc (Intrinsic.exec (H := Mem) i args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact reloc_intrinsicExec_0 i
  · exact reloc_intrinsicExec_1 i
  · exact reloc_intrinsicExec_2 i
  · exact reloc_intrinsicExec_3 i
  · exact reloc_intrinsicExec_4 i
  · exact reloc_intrinsicExec_5 i

/-! ### `IR/Sem/Frame.lean` -/

@[semwalk] theorem reloc_storeBackRead (p n) :
    Reloc (storeBackRead (H := Mem) p n) := by
  unfold storeBackRead; rwalk
@[semwalk] theorem reloc_byvalForbidden (p n al) :
    Reloc (byvalForbidden (H := Mem) p n al) := by
  unfold byvalForbidden; rwalk
@[semwalk] theorem reloc_abiCheck (what as need p) :
    Reloc (abiCheck (H := Mem) what as need p) := by
  unfold abiCheck; rwalk
@[semwalk] theorem reloc_checkAbi (what as v) :
    Reloc (checkAbi (H := Mem) what as v) := by
  unfold checkAbi; rwalk
@[semwalk] theorem reloc_checkArg (what as v) :
    Reloc (checkArg (H := Mem) what as v) := by
  unfold checkArg; rwalk
@[semwalk] theorem reloc_poisonInitializes (pr) :
    Reloc (poisonInitializes (H := Mem) pr) := by
  unfold poisonInitializes; rwalk

/-! ### `IR/Sem/Step.lean` -/

@[semwalk] theorem reloc_codeTy (m x) :
    Reloc (codeTy (H := Mem) m x) := by
  unfold codeTy; rwalk
@[semwalk] theorem reloc_calleeResolve (m ρ fty callee) :
    Reloc (Callee.resolve (H := Mem) m ρ fty callee) := by
  unfold Callee.resolve; rwalk
@[semwalk] theorem reloc_codeParamAttrs (m x) :
    Reloc (Code.paramAttrs (H := Mem) m x) := by
  unfold Code.paramAttrs; rwalk
@[semwalk] theorem reloc_codeRetAttrs (m x) :
    Reloc (Code.retAttrs (H := Mem) m x) := by
  unfold Code.retAttrs; rwalk
@[semwalk] theorem reloc_callTargetRetAttrs (m t) :
    Reloc (CallTarget.retAttrs (H := Mem) m t) := by
  unfold CallTarget.retAttrs; rwalk
@[semwalk] theorem reloc_checkCallArgs (a0 a1 a2 a3) :
    Reloc (checkCallArgs (H := Mem) a0 a1 a2 a3) := by
  induction a3 generalizing a2 with
  | nil => (unfold checkCallArgs; rwalk)
  | cons a as ih => (unfold checkCallArgs; rwalk)
@[semwalk] theorem reloc_checkStoreBacks (xs) : Reloc (checkStoreBacks (H := Mem) xs) := by
  induction xs with
  | nil => (unfold checkStoreBacks; rwalk)
  | cons x xs ih => cases x <;> (unfold checkStoreBacks; rwalk)
@[semwalk] theorem reloc_raiseRefused (pend xs) : Reloc (raiseRefused (H := Mem) pend xs) := by
  induction xs with
  | nil => (unfold raiseRefused; rwalk)
  | cons x xs ih => cases x <;> (unfold raiseRefused; rwalk)
@[semwalk] theorem reloc_makeCopies (pre xs) : Reloc (makeCopies (H := Mem) pre xs) := by
  induction xs with
  | nil => (unfold makeCopies; rwalk)
  | cons x xs ih => cases x <;> (unfold makeCopies; rwalk)
@[semwalk] theorem reloc_evalCallArgs (cfg n a0 a1 a2 a3 pend) :
    Reloc (evalCallArgs (H := Mem) cfg n a0 a1 a2 a3 pend) := by
  unfold evalCallArgs; rwalk
@[semwalk] theorem reloc_vaTailTag (fn ρ tl i args) :
    Reloc (vaTailTag (H := Mem) fn ρ tl i args) := by
  unfold vaTailTag; rwalk
@[semwalk] theorem reloc_vaNoteCall (fty code args) :
    Reloc (vaNoteCall (H := Mem) fty code args) := by
  unfold vaNoteCall; rwalk
@[semwalk] theorem reloc_beginCall (cfg m fn ρ c) :
    Reloc (beginCall (H := Mem) cfg m fn ρ c) := by
  unfold beginCall; rwalk
@[semwalk] theorem reloc_syncCheck (a) :
    Reloc (syncCheck (H := Mem) a) := by
  unfold syncCheck; rwalk
@[semwalk] theorem reloc_nosyncLate (m i) :
    Reloc (nosyncLate (H := Mem) m i) := by
  unfold nosyncLate; rwalk
@[semwalk] theorem reloc_leave (fn ρ r) :
    Reloc (leave (H := Mem) fn ρ r) := by
  unfold leave; rwalk
@[semwalk] theorem reloc_fnStep (cfg m fr) :
    Reloc (fnStep (H := Mem) cfg m fr) := by
  unfold fnStep; rwalk

/-- **A defined function's step is relocatable**: the `.fn` half of `Module.reloc_call`'s second
hypothesis. The `.env` half is the environment step's (`envStep`). -/
theorem reloc_fstepFn (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Reloc ((sem (H := Mem) cfg m).fstep (.fn fr)) :=
  reloc_fnStep cfg m fr

end LLVM2Lean.IR
