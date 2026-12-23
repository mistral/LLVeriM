import LLVM2Lean.IR.CallKept.Ops
import LLVM2Lean.IR.CallKept.VaList

/-!
# The `init` obligation: entering a call

From a call's precondition (`Pre g`: the global part is the snapshot `g`), `init` sets up a frame
satisfying its activation's assertion (`FrameA g`). Everything a defined function's entry does
before pushing its frame keeps `CallKept` (it reads the memory and writes `St.active`, `St.acts`,
the roots); the push makes the running frame's assertion (`fnKept_pushFrameB`,
`IR/CallKept/Mem.lean`). An environment
frame pushes no memory frame: its assertion is `CallKept g` of the unchanged memory.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

theorem keeps_enterActive (m : Module) (f : FnId) : Keeps (enterActive m f) := by
  unfold enterActive
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_func? _ _
    | ck_keeps_leaf)

theorem keeps_pushAct (a : FnAttrs) : Keeps (pushAct a) := by
  unfold pushAct; ck_keeps

theorem keeps_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) : Keeps (bindRoots cfg eff ps args) := by
  unfold bindRoots; ck_keeps

/-- **Entering a defined function**: everything before the push keeps `CallKept`, the push makes a
running frame. -/
theorem initFn_kept (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs)
    (g : Glob) :
    KT (fun s => CallKept g (globOf s.mem)) (initFn cfg m f args site)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold initFn
  dsimp only
  refine (keeps_func? m f).kt_bind (post_ext g) fun fn => ?_
  split
  · refine (Keeps.mapM_list fun _ _ => keeps_checkAttrs _ _ _).kt_bind (post_ext g) fun _ => ?_
    refine (keeps_enterActive m f).kt_bind (post_ext g) fun _ => ?_
    refine (keeps_pushAct _).kt_bind (post_ext g) fun _ => ?_
    refine (keeps_bindRoots _ _ _ _).kt_bind (post_ext g) fun _ => ?_
    refine KT.bind (R := fun _ s => FnKept g (globOf s.mem)) ?_ fun _ => KT.pure _ fun _ h => h
    exact KT.memWrite fun s h mm hm => fnKept_pushFrameB h hm
  · exact KT.throw_bind _

/-- **Entering a variadic definition** (`vaInit`): the note taken and the layout prepared keep
`CallKept`, then `initFn`'s push, then the layout recorded on the activation. -/
theorem vaInit_kept (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs)
    (g : Glob) :
    KT (fun s => CallKept g (globOf s.mem)) (vaInit cfg m f args site)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold vaInit
  refine (keeps_func? m f).kt_bind (post_ext g) fun fn => ?_
  refine keeps_vaTakeCall.kt_bind (post_ext g) fun x => ?_
  split
  all_goals first
    | refine keeps_vaPrep.kt_bind (post_ext g) fun _ => ?_
    | simp only [pure_bind]
  all_goals
    refine KT.bind (initFn_kept cfg m f _ site g) fun _ => ?_
    exact KT.bind (KT.modify fun _ h => h) fun _ => KT.pure _ fun _ h => h

/-- **The `init` obligation.** -/
theorem init_kept (cfg : SemCfg) (m : Module) (g : Glob) (c : CallTarget) :
    KT (Pre g) (IR.init cfg m c) (FrameA g) := by
  refine KT.conseq (P := fun s => CallKept g (globOf s.mem)) ?_
    (fun s hs => hs ▸ CallKept.refl _) (fun _ _ h => h)
  unfold IR.init
  split
  · dsimp only
    refine (keeps_func? m _).kt_bind (post_ext g) fun _ => ?_
    split
    · exact KT.throw_bind _
    · refine (keeps_func? m _).kt_bind (post_ext g) fun _ => ?_
      split
      · exact (vaInit_kept cfg m _ _ _ g).bind fun _ => KT.pure _ fun _ h => h
      · exact (initFn_kept cfg m _ _ _ g).bind fun _ => KT.pure _ fun _ h => h
  · exact ((keeps_decl? m _).post g).bind fun _ => KT.pure _ fun _ h => h
  · exact KT.throw _

end LLVM2Lean.IR.CallKept
