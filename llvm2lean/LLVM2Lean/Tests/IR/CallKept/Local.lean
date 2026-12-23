import LLVM2Lean.IR.CallKept.WfCall

/-!
# Tests for `LLVM2Lean.IR.CallKept.Local` and the `Mem.Wf` walk (`WfInst`, `WfIntrinsic`, `WfStep`,
`WfCall`)

* `Mem.Wf` from the empty memory through module initialisation, read off a run;
* the begin as a local triple carrying a whole-state fact (`OwnedLt`, `ownedLt_init`) and any
  owned frame;
* the return's pop of an empty frame (the normal return at the caller, composed, is
  `call_resume_store` in `LLVM2Lean/Tests/IR/CallKept/Logic.lean`);
* `Mem.Wf` across a whole call, read off a run (`Module.call_wf`), and across the steps it is built
  from: an instruction with its post-read poison, an intrinsic, a call's arguments;
* `Mem.Wf` across the reference run: the machine above the start frame (`runM_rootStack_wf`) and
  `runAt` from the empty memory (`runAt_wf`).
-/

namespace LLVM2Lean.Tests.IR.CallKept.Local

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept FVM.Memory MProp
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- Module initialisation from the empty memory ends in a well-formed memory. -/
example (m : Module) {o : Orc} {l : List Event} {s : St}
    (h : (initModule m : M Unit).run o { mem := Mem.empty } = .ret l (.ok (), s)) : s.mem.Wf :=
  wf_initModule_run m h

/-- The begin of a call with a whole-state fact kept (`ownedLt_init`) and an owned frame `F`. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) (F : LProp) :
    LTriple stL (IR.init cfg m c : M CallFrame)
      (fun _ s _ r => OwnedLt (globOf s.mem) ∧ F r) (fun _ _ s _ r => OwnedLt (globOf s.mem) ∧ F r)
      (fun _ _ _ r => True ∧ F r) DivPost.partial :=
  ltripleL_init cfg m c (ownedLt_init cfg m c) F

/-- The pop of an empty frame keeps an owned frame `F`; every error allowed. -/
example (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => TopFrameEmpty s.mem ∧ F r)
      (fun _ _ _ _ r => True ∧ F r) (fun _ _ _ r => True ∧ F r) DivPost.partial :=
  ltripleL_popFrame (KT.of_post (P := fun s => TopFrameEmpty s.mem) fun _ _ => trivial)
    (fun _ _ _ h => h) F

/-- Every step that keeps the view keeps `Mem.Wf`: the callee's entry. -/
example (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    WfK FnFrame (initFn cfg m f args site : M FnFrame) :=
  (viewK_initFn cfg m f args site).wfK

/-- **A whole call keeps `Mem.Wf`**, read off a run: a call from a well-formed memory that returns
or unwinds to its caller ends in a well-formed memory. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) {o : Orc} {l : List Event} {r : Ret}
    {s s' : St} (hs : s.mem.Wf) (h : (Module.call cfg m c).run o s = .ret l (.ok r, s')) :
    s'.mem.Wf := by
  have := (Module.call_wf (w := Who.main) cfg m c).run (o := o) hs
  rw [h] at this
  exact this

/-- **The reference run ends in a well-formed memory**: `runAt` from the empty memory, read off
the run. -/
example (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) {o : Orc} {l : List Event}
    {r : Ret} {s : St} (h : runAt cfg m f args o = .ret l (.ok r, s)) : s.mem.Wf :=
  runAt_wf cfg m f args h

/-- The machine above the start frame (the entry call, then the exit handlers) keeps `Mem.Wf`. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) :
    WfK Ret (runM (sem cfg m) (.call c rootStack)) :=
  runM_rootStack_wf cfg m c

/-- The steps the call is built from: an instruction step (effect check, instruction, post-read
poison), an intrinsic, a call's arguments (check pass, store-backs, copies). -/
example (cfg : SemCfg) (m : Module) (fr : FnFrame) : WfK StepRes (fnStep cfg m fr : M StepRes) :=
  wfK_fnStep cfg m fr

example (args : List Val) (fty : FnTy) :
    WfK Val (Intrinsic.exec .memcpy args fty {} : M Val) :=
  wfK_intrinsicExec _ _ _ _

example (cfg : SemCfg) (ρ : Env) (ps : List ParamAttrs) (as : List Arg) :
    WfK (List Val) (evalCallArgs cfg 0 ρ ps 0 as : M (List Val)) :=
  wfK_evalCallArgs

/-- The post-read poison of a read lies inside its block, from the state the read starts in. -/
example {s : St} {p : PPtr} {n : Nat} {z : InitPz} (h : s.unmarkedInits p n = some z) :
    z.InBlock s.mem :=
  inBlock_unmarkedInits h

end LLVM2Lean.Tests.IR.CallKept.Local
