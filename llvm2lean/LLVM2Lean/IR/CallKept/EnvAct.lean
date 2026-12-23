import LLVM2Lean.IR.CallKept.Attrs

/-!
# The environment's action keeps `CallKept`

An environment frame (docs: calls, "External calls are environment frames") pushes no memory frame
(`init`), so its assertion is `CallKept g` itself (`FrameA`), and every step it takes
(`EnvFrame.step`, `IR/Sem/Callback.lean`) keeps `CallKept` from the state it starts in: it checks
its arguments, escapes and havocs memory (`envEffects`, `envExcEffects`: escape flags, bytes, and
frees of heap blocks), records what the environment got (`checkEnvStep`: state outside the memory,
and `Root.env` marks on bytes), and then returns, exits, aborts, steps again, or calls back an
exported function; a result or an argument may be a fresh environment block (`freshEnvBlock`: a
fresh block, zeroed or not, escaped unless an allocator's). None of these moves the
frames, `used`, `peak` or a `hidden` flag; the havoc reads `hidden` (`Mem.envWritable`) and never
writes it.

Every result of an environment step is an environment frame's (`EnvRes`): the frame again, a
return, or a suspension of the frame on a callback. So `StepA` reduces to `CallKept g` of the
final state (`stepA_of_envRes`); a callback's link (`Link (.env e)`) is `CallKept g` of the
global part at the suspension, the callee's snapshot.

The memory effect's lemmas (`callKept_envCall`, `globOf_markEnvFrags`, …) are
`IR/CallKept/Mem.lean`'s; `KeepsR` and `KeepsSince` are `IR/CallKept/Keeps.lean`'s.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-! ## The results of an environment step -/

/-- **The results of an environment step**: the frame again (`.inl (.env _)`), its end, or its
suspension on a call (`.inr (.inr (_, .env _))`); never a defined function's frame. -/
def EnvRes : StepRes → Prop
  | .inl (.env _) => True
  | .inl (.fn _) => False
  | .inr (.inl _) => True
  | .inr (.inr (_, .env _)) => True
  | .inr (.inr (_, .fn _)) => False

/-- An environment step's result with `CallKept g` of the final state gives `StepA`: an
environment frame's assertion, a call's postcondition, or the link of a suspended environment
frame to the current global part, all `CallKept g`. -/
theorem stepA_of_envRes {m : Module} {g : Glob} {x : StepRes} {s : St} (hx : EnvRes x)
    (h : CallKept g (globOf s.mem)) : StepA m g x s := by
  rcases x with (_ | _) | _ | ⟨_, _ | _⟩
  · exact hx.elim
  · exact h
  · exact h
  · exact hx.elim
  · exact h

/-! ## The environment's memory effect -/

/-- The limit on the environment's choices (`envGuard`) reads the state only. -/
theorem keeps_envGuard {lim : Option Nat} {n : Nat} : Keeps (envGuard lim n) := by
  unfold envGuard; ck_keeps

/-- `envEffects` (`IR/Sem/Havoc.lean`: its wholesale `setMem`) keeps `CallKept`, through
`envEffects_run`. -/
theorem keeps_envEffects {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat} :
    Keeps (envEffects a args held frags roots scan live lim) :=
  keeps_of_run fun _ _ _ _ _ h => by
    obtain ⟨_, _, hc⟩ := envEffects_run h
    exact callKept_envCall hc

/-- `envExcEffects` (its wholesale `setMem`) havocs the thrown values of exception objects: bytes
only. -/
theorem keeps_envExcEffects {a : FnAttrs} {args frags : List BlockId} {lim : Option Nat} :
    Keeps (envExcEffects a args frags lim) := by
  unfold envExcEffects
  refine keeps_getMem_bind fun mm => ?_
  refine KeepsSince.bind (keepsSince_of_keeps Keeps.get mm) fun _ => ?_
  refine KeepsSince.bind (keepsSince_of_keeps keeps_envGuard mm) fun _ => ?_
  refine KeepsSince.bind (keepsSince_of_keeps
    (Keeps.mapM_list fun _ _ => keeps_chooseEnvs _) mm) fun _ => ?_
  refine KeepsSince.setMem (callKept_of_globOf_eq (globOf_foldl _ (fun m x => ?_) _ _))
  obtain ⟨b, cs⟩ := x
  dsimp only
  split
  · exact globOf_havocBlock _ _ _ _ _
  · rfl

/-- `envErrnoEffect` (its wholesale `setMem`) havocs the `errno` object's bytes: bytes only. -/
theorem keeps_envErrnoEffect {a : FnAttrs} : Keeps (envErrnoEffect a) := by
  unfold envErrnoEffect
  refine keeps_getMem_bind fun mm => ?_
  refine KeepsSince.bind (keepsSince_of_keeps Keeps.get mm) fun _ => ?_
  refine KeepsSince.bind (keepsSince_of_keeps
    (Keeps.mapM_list fun _ _ => keeps_chooseEnvs _) mm) fun _ => ?_
  refine KeepsSince.setMem (callKept_of_globOf_eq (globOf_foldl _ (fun m x => ?_) _ _))
  obtain ⟨b, cs⟩ := x
  dsimp only
  split
  · exact globOf_havocBlock _ _ _ _ _
  · rfl

/-! ## The steps of `EnvFrame.step` -/

theorem keeps_poisonInitializes {pr : ParamShadow} : Keeps (poisonInitializes pr) := by
  unfold poisonInitializes
  simp only [show ∀ b o n, LHeap.access (H := Mem) w (.poisonRun b o n) =
    memWrite fun mm => .ok (mm.writeBytes b o (Byte.poisons n)) from fun _ _ _ => rfl]
  repeat' (first
    | keeps_struct
    | ((with_reducible refine Keeps.memWrite ?_) <;>
        (intro mm mm' h; cases h; exact callKept_writeBytes _ _ _ _))
    | ck_keeps_leaf)

theorem keeps_checkEnvAccess {b : BlockId} {runs : List (Nat × Nat)} {cands : List (List Root)}
    {write : Bool} {full : List (List Root)} : Keeps (checkEnvAccess b runs cands write full) := by
  unfold checkEnvAccess; simp only [checkForeign_mem, HeapReg.foreignAccess_mem, pure_bind]; ck_keeps

/-- An environment read (`checkEnvRead`): the access checks, or the other threads' alone. -/
theorem keeps_checkEnvRead {s₁ : St} {b : BlockId} {size : Nat} {cands full : List (List Root)} :
    Keeps (checkEnvRead s₁ b size cands full) := by
  unfold checkEnvRead
  simp only [checkForeign_mem]
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEnvAccess
    | ck_keeps_leaf)

/-- The reads of an environment step (`checkEnvReads`): each judged by `checkEnvRead`. -/
theorem keeps_checkEnvReads {s : St} {eff : MemEffects} {params : List ParamAttrs}
    {args : List Val} {loads : List Ptr} {after : Mem} :
    Keeps (checkEnvReads s eff params args loads after) := by
  unfold checkEnvReads
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEnvRead
    | ck_keeps_leaf)

/-- `checkEnvStep` judges the step against the live activations and records what the environment
got: state outside the memory, and `Root.env` marks on bytes. -/
theorem keeps_checkEnvStep {a : FnAttrs} {params : List ParamAttrs} {args : List Val}
    {before after : Mem} : Keeps (checkEnvStep a params args before after) := by
  unfold checkEnvStep
  simp only [HeapReg.freeNote_mem, HeapReg.envNote_mem, pure_bind]
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEnvAccess
    | with_reducible exact keeps_checkEnvReads
    | ((with_reducible refine Keeps.memWrite ?_) <;>
        (intro mm mm' h; cases h; exact callKept_of_globOf_eq (globOf_markEnvFrags _ _ _)))
    | ((with_reducible refine Keeps.modify ?_) <;>
        (intro _; with_reducible exact (StG.mem_pruneKept _).trans (StG.mem_keepGot _ _)))
    | ck_keeps_leaf)

/-- **A fresh environment block** (`freshEnvBlock`, its wholesale `setMem`): a new block, zeroed
when asked, escaped unless null or asked not to. -/
theorem keeps_freshEnvBlock {kind size c align : Nat} {esc z : Bool} {fill : Option Nat} :
    Keeps (freshEnvBlock kind size c align esc z fill) := by
  unfold freshEnvBlock
  refine keeps_getMem_bind fun mm => ?_
  refine KeepsSince.liftExcept_bind fun ⟨p, mm₁⟩ hr => ?_
  have h₁ : CallKept (globOf mm) (globOf mm₁) := by
    split at hr
    · exact callKept_alloc hr
    · exact callKept_alloc hr
    · exact callKept_malloc hr
  have hz : CallKept (globOf mm) (globOf (if z then mm₁.writeBytes p.blk 0
      (List.replicate size (.ofBits 0)) else match fill with
        | some k => mm₁.writeBytes p.blk 0 (envFillBytes size k)
        | none => mm₁)) := by
    split
    · exact h₁.trans (callKept_writeBytes _ _ _ _)
    · split
      · exact h₁.trans (callKept_writeBytes _ _ _ _)
      · exact h₁
  dsimp only
  refine (KeepsSince.setMem ?_).bind fun _ => keepsSince_of_keeps (Keeps.pure _) mm
  split
  · exact h₁
  · split
    · exact hz.trans (callKept_escape _ _)
    · exact hz

/-- An environment frame's holding of its arguments (`envHold`, `envRelease`) writes the state
outside the memory; its callback targets (`envTargets`) read the state. -/
theorem keeps_envHold {first inits : Bool} {ps : List ParamAttrs} {args : List Val} :
    Keeps (envHold first inits ps args) := by
  unfold envHold; ck_keeps

theorem keeps_envRelease {ps : List ParamAttrs} {args : List Val} {mem : MemEffects} :
    Keeps (envRelease ps args mem) := by
  unfold envRelease; ck_keeps
  all_goals first
    | exact keeps_poisonInitializes
    | exact keeps_checkFinalize

theorem keeps_envTargets : Keeps envTargets := by
  unfold envTargets; ck_keeps

theorem keeps_envPtr : Keeps envPtr := by
  unfold envPtr
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.chooseEnv
    | with_reducible exact keeps_freshEnvBlock
    | ck_keeps_leaf)

/-- **An environment value** (`envVal`): answers, reads, and fresh environment blocks. -/
theorem keeps_envVal {ptrOk : Bool} {a : ParamAttrs} {t : Ty} : Keeps (envVal ptrOk a t) := by
  unfold envVal
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.chooseEnv
    | with_reducible exact keeps_envPtr
    | with_reducible exact keeps_freshEnvBlock
    | ck_keeps_leaf)

/-- **An external call's result** (`envResult`): answers, reads, and fresh environment blocks. -/
theorem keeps_envResult {fa : FnAttrs} {args : List Val} {ra : ParamAttrs} {t : Ty} :
    Keeps (envResult fa args ra t) := by
  unfold envResult
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.chooseEnv
    | with_reducible exact keeps_envPtr
    | with_reducible exact keeps_envVal
    | with_reducible exact keeps_freshEnvBlock
    | ck_keeps_leaf)

/-- **The first step's checks** (`EnvFrame.firstChecks`) read the state and the answers, and check
the arguments. -/
theorem keeps_firstChecks {dc : Decl} {e : EnvFrame} : Keeps (e.firstChecks dc) := by
  unfold EnvFrame.firstChecks
  repeat' (first
    | keepsR_struct
    | with_reducible exact keeps_checkArgs
    | with_reducible exact Keeps.chooseEnv
    | keepsR_leaf)

/-- **Beginning exit processing** writes the exit state, outside the memory, and continues the
frame. -/
theorem keepsR_beginExit {e : EnvFrame} {how : EnvExit} : KeepsR EnvRes (beginExit e how) := by
  unfold beginExit
  repeat' (first | keepsR_struct | keepsR_leaf)

/-! ## The environment's action -/

/-- **The environment's action keeps `CallKept`** and returns an environment frame's result
(`EnvRes`), for every environment answer: the first step's argument checks and `initializes`
poison (bytes); the memory effect (`envEffects`, `envExcEffects`: escape flags, bytes, frees of
heap blocks); `checkEnvStep` (state outside the memory, `Root.env` marks on bytes); then a return
(its value's fresh blocks, the `dead_on_return` poison), `exit` (`beginExit`), `abort`, a silent
step, or a callback, whose arguments may be fresh escaped environment blocks
(`freshEnvBlock`). -/
theorem keepsR_envFrameStep (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) :
    KeepsR EnvRes (EnvFrame.step cfg m dc e) := by
  unfold EnvFrame.step; simp only [wholeMem_mem]
  repeat' (first
    | with_reducible exact keepsR_beginExit.bind_pure
    | with_reducible exact keepsR_beginExit
    | keepsR_struct
    | with_reducible exact keeps_firstChecks
    | with_reducible exact keeps_checkArgs
    | with_reducible exact keeps_poisonInitializes
    | with_reducible exact keeps_envHold
    | with_reducible exact keeps_envRelease
    | with_reducible exact keeps_envTargets
    | with_reducible exact keeps_envEffects
    | with_reducible exact keeps_envExcEffects
    | with_reducible exact keeps_envErrnoEffect
    | with_reducible exact keeps_checkEnvStep
    | with_reducible exact Keeps.getAddrs
    | with_reducible exact Keeps.chooseEnv
    | with_reducible exact keeps_checkAttrs _ _ _
    | with_reducible exact keeps_envVal
    | with_reducible exact keeps_envResult
    | with_reducible exact Keeps.emit _
    | with_reducible exact keeps_exitParams _ _
    | with_reducible exact keeps_func? _ _
    | keepsR_leaf)

end LLVM2Lean.IR.CallKept
