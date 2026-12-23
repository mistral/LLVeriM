import LLVM2Lean.IR.Spec.KeepsSig.Sys

/-!
# A defined function's primitives keep the signal state

The second part of the walk `Fixes StG.sig` (`IR/Spec/KeepsSig.lean`): the intrinsics, which
include the raw entry (`Sys.raw`, `IR/Spec/KeepsSig/Sys.lean`), and the primitives of a defined
function's frame (`init`, `fnStep`, `fnResume`) and module initialisation (`initModule`), one lemma
per definition, each by unfolding the definition and walking its body with the tactic `keepsSig`
(`IR/Spec/KeepsSig/Base.lean`). The list and its order are those of `IR/Spec/KeepsOs/Fn.lean`; its
hypotheses (`Intrinsic.callsOs`, `Call.callsOs`, `Module.noOsCalls`) are gone, since the OS entries
keep the signal state.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

section KeepsSig

variable {α β γ : Type}

/-- `keepsSig_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "keepsSig_intr" : tactic => `(tactic| (
  intro i; cases i <;>
    (delta Intrinsic.exec; simp only; keepsSig)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem keepsSig_intrinsicExec_0 : ∀ i : Intrinsic,
    Fixes StG.sig (i.exec [] fty cfg) := by keepsSig_intr
theorem keepsSig_intrinsicExec_1 : ∀ i : Intrinsic,
    Fixes StG.sig (i.exec [a] fty cfg) := by keepsSig_intr
theorem keepsSig_intrinsicExec_2 : ∀ i : Intrinsic,
    Fixes StG.sig (i.exec [a, b] fty cfg) := by keepsSig_intr
theorem keepsSig_intrinsicExec_3 : ∀ i : Intrinsic,
    Fixes StG.sig (i.exec [a, b, c] fty cfg) := by keepsSig_intr
theorem keepsSig_intrinsicExec_4 : ∀ i : Intrinsic,
    Fixes StG.sig (i.exec [a, b, c, d] fty cfg) := by keepsSig_intr
theorem keepsSig_intrinsicExec_5 : ∀ i : Intrinsic,
    Fixes StG.sig (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by keepsSig_intr

end IntrShapes

/-- **An intrinsic keeps the signal state**, the raw entry's `syscall` included (`Sys.raw`). -/
theorem keepsSig_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    Fixes StG.sig (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact keepsSig_intrinsicExec_0 i
  · exact keepsSig_intrinsicExec_1 i
  · exact keepsSig_intrinsicExec_2 i
  · exact keepsSig_intrinsicExec_3 i
  · exact keepsSig_intrinsicExec_4 i
  · exact keepsSig_intrinsicExec_5 i
attribute [semwalk] keepsSig_intrinsicExec

/-! ### Setting up frames: `init` -/

theorem keepsSig_func? (m : Module) (f : FnId) : Fixes StG.sig (m.func? f) := by
  unfold Module.func?; keepsSig
theorem keepsSig_decl? (m : Module) (d : DeclId) : Fixes StG.sig (m.decl? d) := by
  unfold Module.decl?; keepsSig
theorem keepsSig_block? (fn : Func) (l : Label) : Fixes StG.sig (fn.block? l) := by
  unfold Func.block?; keepsSig
attribute [semwalk] keepsSig_func? keepsSig_decl? keepsSig_block?
theorem keepsSig_codeTy (m : Module) (c : Code) : Fixes StG.sig (codeTy m c) := by
  unfold codeTy; keepsSig
attribute [semwalk] keepsSig_codeTy
theorem keepsSig_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.sig (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; keepsSig
attribute [semwalk] keepsSig_checkDerefBytes
theorem keepsSig_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.sig (checkAttrs what a v) := by
  unfold checkAttrs; keepsSig
attribute [semwalk] keepsSig_checkAttrs
theorem keepsSig_storeBackRead (p : Ptr) (n : Nat) : Fixes StG.sig (storeBackRead p n) := by
  unfold storeBackRead; keepsSig
attribute [semwalk] keepsSig_storeBackRead
theorem keepsSig_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes StG.sig (byvalForbidden p n al) := by
  unfold byvalForbidden; simp only [checkForeign_mem]; keepsSig
attribute [semwalk] keepsSig_byvalForbidden
theorem keepsSig_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes StG.sig (abiCheck what as need p) := by
  unfold abiCheck; keepsSig
attribute [semwalk] keepsSig_abiCheck
theorem keepsSig_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes StG.sig (checkDeref what d n v as pend) := by
  unfold checkDeref; keepsSig
attribute [semwalk] keepsSig_checkDeref
theorem keepsSig_poisonArg (n : Option Nat) (v : Val) : Fixes StG.sig (poisonArg n v) := by
  unfold poisonArg; keepsSig
attribute [semwalk] keepsSig_poisonArg
theorem keepsSig_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.sig (poisonParam a u x) := by
  unfold poisonParam; keepsSig
attribute [semwalk] keepsSig_poisonParam
theorem keepsSig_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.sig (poisonRecorded i a u x) := by
  unfold poisonRecorded; keepsSig
attribute [semwalk] keepsSig_poisonRecorded
theorem keepsSig_freeCopy (v : Val) : Fixes StG.sig (freeCopy v) := by
  unfold freeCopy; keepsSig
attribute [semwalk] keepsSig_freeCopy
theorem keepsSig_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.sig (poisonDead a u x) := by
  unfold poisonDead; keepsSig
attribute [semwalk] keepsSig_poisonDead
theorem keepsSig_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.sig (argAtExit a u x) := by
  unfold argAtExit; keepsSig
attribute [semwalk] keepsSig_argAtExit
/-- `List.foldlM` of steps that keep the signal state. -/
theorem keepsSig_foldlM {γ δ : Type} {f : γ → δ → M γ}
    (hf : ∀ a b, Fixes StG.sig (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes StG.sig (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => keepsSig_foldlM hf l c
theorem keepsSig_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes StG.sig (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by keepsSig)) fun _ => ?_
  refine Fixes.bind (keepsSig_foldlM (fun _ _ => by keepsSig) _ _) fun _ => ?_
  keepsSig
attribute [semwalk] keepsSig_checkAttrsAll
theorem keepsSig_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.sig (checkAbi what as v) := by
  unfold checkAbi; keepsSig
attribute [semwalk] keepsSig_checkAbi
theorem keepsSig_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.sig (checkArg what as v) := by
  unfold checkArg; keepsSig
attribute [semwalk] keepsSig_checkArg
theorem keepsSig_pushAct (a : FnAttrs) : Fixes StG.sig (pushAct a) := by
  unfold pushAct; keepsSig
attribute [semwalk] keepsSig_pushAct
theorem keepsSig_poisonInitializes (pr : ParamShadow) :
    Fixes StG.sig (poisonInitializes pr) := by
  unfold poisonInitializes; keepsSig
theorem keepsSig_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    Fixes StG.sig (bindRoots cfg eff ps args) := by
  unfold bindRoots; keepsSig
theorem keepsSig_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Fixes StG.sig (checkFinalize pr x) := by
  unfold checkFinalize; keepsSig
attribute [semwalk] keepsSig_checkFinalize
theorem keepsSig_finalizeInit (i : Nat) (x : Option Val) : Fixes StG.sig (finalizeInit i x) := by
  unfold finalizeInit; keepsSig
attribute [semwalk] keepsSig_bindRoots keepsSig_finalizeInit
/-- The parameters' ends: recursion on the parameter attributes. -/
theorem keepsSig_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes StG.sig (exitParams fin u arg ps i)
  | [], _ => by rw [exitParams]; keepsSig
  | _ :: ps, i => by
    rw [exitParams]
    have := keepsSig_exitParams fin u arg ps (i + 1)
    keepsSig
attribute [semwalk] keepsSig_exitParams
/-- The `norecurse` check walks the (finite) active call stack. -/
theorem keepsSig_enterActive (m : Module) (f : FnId) : Fixes StG.sig (enterActive m f) := by
  unfold enterActive; keepsSig
attribute [semwalk] keepsSig_poisonInitializes keepsSig_enterActive
theorem keepsSig_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.sig (initFn cfg m f args site) := by
  unfold initFn; keepsSig
attribute [semwalk] keepsSig_initFn
/-- A variadic definition's entry (`vaInit`): the extra arguments taken from the caller's
activation, their layout prepared and recorded. -/
theorem keepsSig_vaTakeCall :
    Fixes StG.sig (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; keepsSig
theorem keepsSig_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes StG.sig (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; keepsSig
attribute [semwalk] keepsSig_vaTakeCall keepsSig_vaPrep
theorem keepsSig_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.sig (vaInit cfg m f args site) := by
  unfold vaInit; keepsSig
attribute [semwalk] keepsSig_vaInit
/-- **Setting up a frame keeps the signal state**: a defined function's activation, or an
environment frame (set up here, run by `envStep`). -/
theorem keepsSig_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Fixes StG.sig (init cfg m c) := by
  unfold init; keepsSig

/-! ### Defined functions' frames: `fnStep`, `fnResume` -/

theorem keepsSig_popFrame : Fixes StG.sig popFrame := by rw [popFrame_mem]; keepsSig
attribute [semwalk] keepsSig_popFrame
theorem keepsSig_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes StG.sig (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; keepsSig
attribute [semwalk] keepsSig_takeJump
theorem keepsSig_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes StG.sig (c.resolve m ρ cl) := by
  unfold Callee.resolve; keepsSig
attribute [semwalk] keepsSig_resolve
theorem keepsSig_codeParamAttrs (m : Module) (c : Code) : Fixes StG.sig (c.paramAttrs m) := by
  unfold Code.paramAttrs; keepsSig
theorem keepsSig_codeRetAttrs (m : Module) (c : Code) : Fixes StG.sig (c.retAttrs m) := by
  unfold Code.retAttrs; keepsSig
attribute [semwalk] keepsSig_codeParamAttrs keepsSig_codeRetAttrs
theorem keepsSig_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes StG.sig (t.retAttrs m) := by
  unfold CallTarget.retAttrs; keepsSig
attribute [semwalk] keepsSig_callTargetRetAttrs
theorem keepsSig_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes StG.sig (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; keepsSig
  | i, ⟨_, _, _⟩ :: as => by
    have ih := keepsSig_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; keepsSig
theorem keepsSig_checkStoreBacks : ∀ xs : List ArgPre, Fixes StG.sig (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; keepsSig
  | .val _ :: xs => by have ih := keepsSig_checkStoreBacks xs; unfold checkStoreBacks; keepsSig
  | .copy .. :: xs => by have ih := keepsSig_checkStoreBacks xs; unfold checkStoreBacks; keepsSig
  | .storeBack .. :: xs => by
    have ih := keepsSig_checkStoreBacks xs; unfold checkStoreBacks; keepsSig
  | .refused _ :: xs => by have ih := keepsSig_checkStoreBacks xs; unfold checkStoreBacks; keepsSig
theorem keepsSig_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes StG.sig (raiseRefused pend xs)
  | [] => by unfold raiseRefused; keepsSig
  | .val _ :: xs => by have ih := keepsSig_raiseRefused pend xs; unfold raiseRefused; keepsSig
  | .copy .. :: xs => by have ih := keepsSig_raiseRefused pend xs; unfold raiseRefused; keepsSig
  | .storeBack .. :: xs => by
    have ih := keepsSig_raiseRefused pend xs; unfold raiseRefused; keepsSig
  | .refused _ :: _ => by unfold raiseRefused; keepsSig
theorem keepsSig_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes StG.sig (makeCopies pre xs)
  | [] => by unfold makeCopies; keepsSig
  | .val _ :: xs => by have ih := keepsSig_makeCopies pre xs; unfold makeCopies; keepsSig
  | .copy .. :: xs => by have ih := keepsSig_makeCopies pre xs; unfold makeCopies; keepsSig
  | .storeBack .. :: xs => by have ih := keepsSig_makeCopies pre xs; unfold makeCopies; keepsSig
  | .refused _ :: _ => by unfold makeCopies; keepsSig
attribute [semwalk] keepsSig_checkCallArgs keepsSig_checkStoreBacks keepsSig_raiseRefused
  keepsSig_makeCopies
theorem keepsSig_chargeCopies (cfg : SemCfg) (n : Nat) :
    Fixes StG.sig (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; keepsSig
theorem keepsSig_releaseCopies (n : Nat) : Fixes StG.sig (releaseCopies n : M Unit) := by
  unfold releaseCopies; keepsSig
attribute [semwalk] keepsSig_chargeCopies keepsSig_releaseCopies
theorem keepsSig_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes StG.sig (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; keepsSig
attribute [semwalk] keepsSig_evalCallArgs
theorem keepsSig_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes StG.sig (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; keepsSig
  | _ :: _, [] => by unfold checkReturnedArgs; keepsSig
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keepsSig_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; keepsSig
attribute [semwalk] keepsSig_checkReturnedArgs
theorem keepsSig_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes StG.sig (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; keepsSig
  | _ :: _, [] => by unfold unwindArgs; keepsSig
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keepsSig_unwindArgs as xs
    unfold unwindArgs; keepsSig
attribute [semwalk] keepsSig_unwindArgs
theorem keepsSig_unwindCopies :
    ∀ (as : List Arg) (xs : List Val), Fixes StG.sig (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; keepsSig
  | _ :: _, [] => by unfold unwindCopies; keepsSig
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keepsSig_unwindCopies as xs
    unfold unwindCopies; keepsSig
attribute [semwalk] keepsSig_unwindCopies
theorem keepsSig_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes StG.sig (callResult c cr args v late) := by
  unfold callResult; keepsSig
attribute [semwalk] keepsSig_callResult
theorem keepsSig_syncCheck (a : Atomic) : Fixes StG.sig (syncCheck a) := by
  unfold syncCheck; keepsSig
attribute [semwalk] keepsSig_syncCheck
theorem keepsSig_nosyncLate (m : Module) (i : Inst) : Fixes StG.sig (nosyncLate m i) := by
  unfold nosyncLate; keepsSig
attribute [semwalk] keepsSig_nosyncLate
theorem keepsSig_checkInstEffect (ρ : Env) (i : Inst) : Fixes StG.sig (checkInstEffect ρ i) := by
  unfold checkInstEffect; keepsSig
attribute [semwalk] keepsSig_checkInstEffect
theorem keepsSig_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes StG.sig (checkCasWrite ρ i v) := by
  unfold checkCasWrite; keepsSig
attribute [semwalk] keepsSig_checkCasWrite
theorem keepsSig_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.sig (hideByval fn ρ h) := by
  unfold hideByval; keepsSig
attribute [semwalk] keepsSig_hideByval
theorem keepsSig_markNoModRef (h : Bool) : Fixes StG.sig (markNoModRef h) := by
  unfold markNoModRef; keepsSig
attribute [semwalk] keepsSig_markNoModRef
theorem keepsSig_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.sig (hideFrame fn ρ h) := by
  unfold hideFrame; keepsSig
attribute [semwalk] keepsSig_hideFrame
theorem keepsSig_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes StG.sig (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag; keepsSig
attribute [semwalk] keepsSig_vaTailTag
theorem keepsSig_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes StG.sig (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; keepsSig
theorem keepsSig_vaExit (fn : Func) : Fixes StG.sig (vaExit fn : M Unit) := by
  unfold vaExit; keepsSig
attribute [semwalk] keepsSig_vaNoteCall keepsSig_vaExit
/-- **A call's start keeps the signal state**: its intrinsic is walked as a leaf
(`keepsSig_intrinsicExec`). -/
theorem keepsSig_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes StG.sig (beginCall cfg m fn ρ c) := by
  unfold beginCall; keepsSig
attribute [semwalk] keepsSig_beginCall
theorem keepsSig_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes StG.sig (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; simp only [stackWrite_charge]; keepsSig
theorem keepsSig_leave (fn : Func) (ρ : Env) (r : Ret) : Fixes StG.sig (leave fn ρ r) := by
  unfold leave; keepsSig
attribute [semwalk] keepsSig_allocaStep keepsSig_leave
/-- **One instruction or terminator keeps the signal state**, whatever the module: a call of
the raw entry or of a built-in writes the OS state only. -/
theorem keepsSig_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Fixes StG.sig (fnStep cfg m fr) := by
  unfold fnStep; keepsSig
theorem keepsSig_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes StG.sig (padFor m fn k e) := by
  unfold padFor; keepsSig
attribute [semwalk] keepsSig_padFor
/-- **Taking a callee's result back keeps the signal state.** -/
theorem keepsSig_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Fixes StG.sig (fnResume m fr r) := by
  unfold fnResume; keepsSig

/-! ### Module initialisation -/

/-- `allocCode n u` allocates code blocks: a loop over a range. -/
theorem keepsSig_allocCode (n : Nat) (u : Nat → Bool) : Fixes StG.sig (allocCode n u) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  keepsSig
attribute [semwalk] keepsSig_allocCode
/-- **Module initialisation keeps the signal state**: it allocates, fills the address table and
writes the initialisers. -/
theorem keepsSig_initModule (m : Module) : Fixes StG.sig (initModule m) := by
  unfold initModule
  keepsSig
  -- the initialiser's value: `Const.eval` is no leaf of `keepsSig` (operands are,
  -- `keepsSig_opdEval`)
  exact keepsSig_constEval _

