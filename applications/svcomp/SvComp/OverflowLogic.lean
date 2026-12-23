import SvComp.Logic

/-!
# The program logic under no-overflow

Under the no-overflow configuration (`ovConfig`) a defined function's frame step observes signed
arithmetic first (`fnStepOv`), so the block view of `LLVM2Lean` (`fnBody`, `Module.call_fn`) is not
the adapter's call there. This module gives the observed block view: `fnBodyOv` is `fnBody` with
the observation `ovInstM ρ i` before each instruction `i` (`stepIOv`), and `call_fn_ov` is
`SvComp.call_fn` for `ovConfig`. The proof is the one of `IR/Spec/Block.lean`: compression of the
frame loop past mid-block frames is the block body (`comp_insts_ov`), block entries embed into
frames.

`llvm_bwalk` walks `fnBodyOv` as it walks `fnBody` (the last section), with one specification per
operand of a counted operation (`Spec.ovOpdM_*`, `Spec.ovValM_*`): the observation of `add nsw`, `sub nsw`, `mul nsw`, `sdiv` and `srem` on
defined operands is the side condition that the exact result on `BitVec.toInt` is in the signed
range (`InRange`). For `nsw`, the range is LLVM's no-poison condition (`inRange_add_iff`), which
`Spec.binOp_*_nsw_val` use to give the instruction's value as bits.
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

/-! ## The observed block view -/

/-- One instruction under the observation: the observation (`ovInstM`), then `stepI`. -/
def stepIOv (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst) : BMl Ret := do
  liftM (ovInstM ρ i)
  stepI cfg m call f fn l ρ k i

/-- The rest of a block under the observation, as `instsB`. -/
def instsBOv (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (l : Label) (t : Term) : Env → List Inst → BMl Ret
  | ρ, [] => termB cfg m call f fn ρ t
  | ρ, i :: is =>
    stepIOv cfg m call f fn l ρ (fun v => instsBOv cfg m call f fn l t (ρ.push v) is) i

/-- A block under the observation, as `blockB`. -/
def blockBOv (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (l : Label) (b : Block) (ρ : Env) : BMl Ret :=
  instsBOv cfg m call f fn l b.term ρ b.insts

/-- **The body of function `f` under the observation**, as `fnBody`. -/
def fnBodyOv (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) :
    Label × Env → BMl Ret
  | (l, ρ) => do
    let b ← liftM (fn.block? l)
    blockBOv cfg m call f fn l b ρ

/-! ## The frame loop under the observation is the observed block view -/

section Compress
variable {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

theorem fstep_fn_ov (m : Module) (fr : FnFrame) :
    (sem ovConfig m).fstep (.fn fr) = fnStepOv semCfg m fr := rfl

/-- The observation at a running frame of `f`, at instruction `pc` of block `l`. -/
theorem ovFrame_inst (hf : m.funcs[f]? = some fn) {l : Label} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {i : Inst} (hpc : b.insts[pc]? = some i) (ρ : Env) :
    ovFrame m (runFr f l pc ρ) = ovInst ρ i := by
  simp [ovFrame, hf, hb, hpc]

theorem ovFrame_term (hf : m.funcs[f]? = some fn) {l : Label} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} (hpc : b.insts[pc]? = none) (ρ : Env) :
    ovFrame m (runFr f l pc ρ) = .ok := by
  simp [ovFrame, hf, hb, hpc]

/-- A frame step under the observation: the observation, then the reference big step. -/
theorem bigStep_ov (m : Module) (call : CallTarget → M Ret) (fr : FnFrame) :
    bigStep (sem ovConfig m) call (.fn fr) =
      (ovGuard (ovFrame m fr) >>= fun _ => bigStep (IR.sem semCfg m) call (.fn fr)) := by
  simp only [bigStep, fstep_fn_ov, fnStepOv, bind_assoc]
  rfl

/-- **The rest of a block, observed**: `comp_insts` for `ovConfig`. -/
theorem comp_insts_ov (hf : m.funcs[f]? = some fn) {l : Label} {b : Block}
    (hb : fn.blocks[l]? = some b) :
    ∀ (is : List Inst) (pc : Nat) (ρ : Env), b.insts.drop pc = is →
      comp Mid (bigStep (sem ovConfig m) call) (.fn (runFr f l pc ρ)) =
        (blockStep (instsBOv semCfg m call f fn l b.term ρ is) >>= fun x => pure (toStep f x)) := by
  intro is
  induction is with
  | nil =>
    intro pc ρ hd
    have hpc : b.insts[pc]? = none := by
      rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.mp hd
    rw [comp_unfold, bigStep_ov, ovFrame_term hf hb hpc ρ, ovGuard_ok, pure_bind,
      comp_term (cfg := semCfg) hf hb ρ hpc]
    rfl
  | cons i is ih =>
    intro pc ρ hd
    have hlt : pc < b.insts.length := by
      have := congrArg List.length hd; simp at this; omega
    have hpc : b.insts[pc]? = some i := by
      rw [← List.getElem_cons_drop hlt] at hd
      rw [List.getElem?_eq_getElem hlt]; exact congrArg some (List.cons.inj hd).1
    have hd' : b.insts.drop (pc + 1) = is := by
      rw [← List.getElem_cons_drop hlt] at hd; exact (List.cons.inj hd).2
    have ih' := fun ρ => ih (pc + 1) ρ hd'
    rw [comp_unfold, bigStep_ov, ovFrame_inst hf hb hpc ρ]
    simp only [instsBOv, stepIOv, blockStep_lift_bind, ovInstM_eq, bind_assoc]
    congr 1; funext u
    simp only [bigStep]
    show (fnStep semCfg m (runFr f l pc ρ) >>= _) >>= _ = _
    simp only [fnStep, func?_of hf, block?_of hb, pure_bind, hpc]
    cases i with
    | call c =>
      obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
      simp [stepI, bigK, toStep]
      congr 1; funext x
      cases x with
      | inr v => simp [ih', toStep]
      | inl tgt =>
        by_cases htl : (tk = .tail ∨ tk = .musttail)
        all_goals simp [htl, fnResume, resumeI, func?_of hf]
        · congr 1; funext u; congr 1; funext cra; congr 1; funext r; congr 1; funext u'
          cases r with
          | ret v => simp [ih', toStep]
          | unwind e => dsimp only; split <;> (try split) <;> simp
        · congr 1; funext cra; congr 1; funext r
          cases r with
          | ret v => simp [ih', toStep]
          | unwind e => dsimp only; split <;> (try split) <;> simp
    | alloca t cw count al sd => simp [stepI, bigK, compK, toStep, ih']
    | load | store | atomicrmw | fence =>
      simp [stepI, execMemK, checkCasWrite, bigK, compK, toStep, ih', Inst.i2pSlice]
    | cmpxchg => simp [stepI, execCasK, bigK, compK, toStep, ih', Inst.i2pSlice]
    | _ => simp [stepI, IR.execK, checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?,
        bigK, compK, toStep, ih', Inst.i2pSlice]

/-- **A block entry, observed**: `comp_entry` for `ovConfig`. -/
theorem comp_entry_ov (hf : m.funcs[f]? = some fn) (j : Label × Env) :
    comp Mid (bigStep (sem ovConfig m) call) (entry f j) =
      (blockStep (fnBodyOv semCfg m call f fn j) >>= fun x => pure (Sum.map (entry f) id x)) := by
  obtain ⟨l, ρ⟩ := j
  cases hb : fn.blocks[l]? with
  | some b =>
    have h := comp_insts_ov (call := call) hf hb b.insts 0 ρ rfl
    simp only [fnBodyOv, blockBOv, block?_of hb, blockStep_lift_bind, pure_bind]
    exact h
  | none =>
    rw [comp_unfold, entry, bigStep_ov]
    have hv : ovFrame m (runFr f l 0 ρ) = .ok := by simp [ovFrame, hf, hb]
    rw [hv, ovGuard_ok, pure_bind]
    simp only [bigStep]
    show (fnStep semCfg m (runFr f l 0 ρ) >>= _) >>= _ = _
    have hb' : fn.block? l = throwIllFormed "jump: no such block" := by simp [Func.block?, hb]
    simp [fnStep, func?_of hf, hb', fnBodyOv]

/-- The frame loop of `ovConfig` from a block entry is the observed block view. -/
theorem iter_entry_ov (m : Module) (X : CallTarget → M Ret) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) (j : Label × Env) :
    iter (bigStep (sem ovConfig m) X) (entry f j) = runBM (fnBodyOv semCfg m X f fn) j := by
  rw [← iter_comp Mid (bigStep (sem ovConfig m) X)]
  exact iter_embed (entry f) _ (fun j => blockStep (fnBodyOv semCfg m X f fn j))
    (fun j => comp_entry_ov hf j) j

end Compress

/-- **`SvComp.call_fn` under no-overflow**: the big-step call of a defined function is the loop
over its observed blocks, callees by `SvComp.call ovConfig`. No call is monitored. -/
theorem call_fn_ov (m : Module) {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn)
    (args : List Val) (tys : List Ty) (site : FnAttrs) :
    call ovConfig m ⟨.fn f, args, tys, site⟩ =
      (enterFn semCfg m f args site >>= fun ρ =>
        runBM (fnBodyOv semCfg m (call ovConfig m) f fn) (0, ρ)) := by
  rw [call, callBig_unfold, init_unmonitored (by rfl), init_eq, bind_assoc]
  congr 1; funext ρ
  rw [pure_bind]
  exact iter_entry_ov m _ hf (0, ρ)

/-- **A function contract from its observed body**, as `SvComp.call_of_body`. -/
theorem call_of_body_ov {m : Module} {f : FnId} {fn : Func} {args : List Val} {tys : List Ty}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOK m fn args site = true)
    {P : SemM.Assn St Event} {Q : Ret → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (hP : ∀ o s h, P o s h → activeOK m s)
    (hbody : Triple (runBM (fnBodyOv semCfg m (call ovConfig m) f fn) (0, args.toArray))
      (fun o s' h => ∃ s, P o s h ∧ s' = enterSt semCfg f (fn.attrs.meet site) s) Q E) :
    Triple (call ovConfig m ⟨.fn f, args, tys, site⟩) P Q E := by
  rw [call_fn_ov m hf args tys site]
  refine Triple.bind _ _ (fun ρ o s' h => ρ = args.toArray ∧ ∃ s, P o s h ∧
      s' = enterSt semCfg f (fn.attrs.meet site) s)
    ⟨fun o s h hp => (Spec.enterFn hf hok _ E).le_wp o s h
      ⟨hP o s h hp, trivial, rfl, s, hp, rfl⟩⟩
    fun ρ => ⟨fun o s h ⟨hρ, hq⟩ => hρ ▸ hbody.le_wp o s h hq⟩

/-! ## Whole-state specifications

The observed body unfolds as `fnBody` does (`attribute [spec]`), and the observation of an
instruction by its equations (`ovInstM`, `ovCheckM`). The observation of an operand is read off
the constructor (`Spec.ovOpdM_*`): a local is a lookup, as `Spec.opd_loc`, and a defined `iN`
value its bits. On defined operands of a counted operation the check is the `if` on `InRange`,
which a walk splits: the overflow branch is the instruction's side condition. -/

attribute [spec] fnBodyOv instsBOv stepIOv ovInstM ovCheckM ovCheck2

/-- A literal block, observed: its instructions and terminator, read off the constructor. -/
@[spec] theorem Spec.blockBOv_mk (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret)
    (f : FnId) (fn : Func) (l : Label) (d : Option Label) (k : Nat) (ps : List Ty) (is : List Inst)
    (t : Term) (lp : Option LandingPad) (ρ : Env) (Q : Ret → SemM.Assn St Event)
    (E : ((Label × Env) → SemM.Assn St Event) × SemM.EPost Outcome St Event) :
    Triple (blockBOv cfg m call f fn l (Block.mk d k ps is t lp) ρ)
      (wp (instsBOv cfg m call f fn l t ρ is) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

section Opds
variable (E : SemM.EPost Outcome St Event)

@[spec] theorem Spec.ovOpdM_loc (ρ : Env) (w l : Nat) (Q : BitVec w → SemM.Assn St Event) :
    Triple (ovOpdM ρ w (.loc l))
      (wp (match ρ[l]? with
        | some v => ovValM w v
        | none => unsupported overflowOpaque : M (BitVec w)) Q E) Q E :=
  IR.triple_of_eq rfl Q E

@[spec] theorem Spec.ovOpdM_int (ρ : Env) (w : Nat) (k : BitVec w)
    (Q : BitVec w → SemM.Assn St Event) :
    Triple (ovOpdM ρ w (.const (.int w k))) (Q k) Q E :=
  IR.triple_of_eq_wp (y := (pure k : M (BitVec w))) (by simp [ovOpdM, ovConst, ovVal, ovOpdOf])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- A defined `iN` operand of an `iN` operation: its bits. -/
@[spec] theorem Spec.ovValM_val (w : Nat) (x : BitVec w) (Q : BitVec w → SemM.Assn St Event) :
    Triple (ovValM w (.int w (.val x))) (Q x) Q E :=
  IR.triple_of_eq_wp (y := (pure x : M (BitVec w))) (by simp [ovValM, ovVal, ovOpdOf])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- A poison operand of a counted operation: `unsupported`, which no safety triple allows. -/
@[spec] theorem Spec.ovValM_poison (w : Nat) (Q : BitVec w → SemM.Assn St Event) :
    Triple (ovValM w (.int w .poison)) (fun _ s h => E.1 (.unsupported overflowPoison) s h) Q E :=
  IR.triple_of_eq_wp (y := (unsupported overflowPoison : M (BitVec w)))
    (by simp [ovValM, ovVal, ovOpdOf])
    fun o s h hq => by rw [unsupported, M.wp_throw]; exact hq

end Opds

/-! ### `nsw` operations whose observation passed: the value as bits -/

section Nsw
variable (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

/-- `add nsw` on defined operands whose sum is in range: the value, no poison. -/
theorem Spec.binOp_add_nsw_val (w : Nat) (nuw ex dj : Bool) (x y : BitVec w)
    (hr : InRange w (x.toInt + y.toInt)) (hu : nuw = false) :
    Triple (Val.binOp .add ⟨true, nuw, ex, dj⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x + y)))) Q E := by
  subst hu
  have h := (inRange_add_iff x y).mp hr
  exact IR.triple_of_eq_wp (y := (pure (.int w (.val (x + y))) : M Val))
    (by simp [IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval,
      IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, h])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `sub nsw` on defined operands whose difference is in range: the value, no poison. -/
theorem Spec.binOp_sub_nsw_val (w : Nat) (nuw ex dj : Bool) (x y : BitVec w)
    (hr : InRange w (x.toInt - y.toInt)) (hu : nuw = false) :
    Triple (Val.binOp .sub ⟨true, nuw, ex, dj⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x - y)))) Q E := by
  subst hu
  have h := (inRange_sub_iff x y).mp hr
  exact IR.triple_of_eq_wp (y := (pure (.int w (.val (x - y))) : M Val))
    (by simp [IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval,
      IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, h])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `mul nsw` on defined operands whose product is in range: the value, no poison. -/
theorem Spec.binOp_mul_nsw_val (w : Nat) (nuw ex dj : Bool) (x y : BitVec w)
    (hr : InRange w (x.toInt * y.toInt)) (hu : nuw = false) :
    Triple (Val.binOp .mul ⟨true, nuw, ex, dj⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x * y)))) Q E := by
  subst hu
  have h := (inRange_mul_iff x y).mp hr
  exact IR.triple_of_eq_wp (y := (pure (.int w (.val (x * y))) : M Val))
    (by simp [IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval,
      IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, h])
    fun o s h hq => by rw [M.wp_pure]; exact hq

end Nsw

/-! ## The observed block view over owned memory

`llvm_bwalk` walks `fnBodyOv` as it walks `fnBody`: the observed block structure is in its unfold
set, and so are the observation programs (`ovInstM`, `ovCheckM`, `ovCheck2`), each unfolded where
the walk meets it; an operand's observation goes through its specification (`@[bwalk_spec]`): a
local is a lookup (`Spec.ovOpdM_loc`, the walk reads a literal environment) then its bits
(`Spec.ovValM_val`), a constant its bits (`Spec.ovOpdM_int`); the overflow branch of a counted
operation is a split on `InRange`, its `unsupported` branch (`Spec.unsupportedM`) a VC that the
range's hypothesis closes. A defined
function's call under no-overflow comes from its observed body proved over owned memory
(`ltripleL_call_of_body_ov`). -/

attribute [bwalk_unfold] fnBodyOv blockBOv instsBOv stepIOv ovInstM ovCheckM ovCheck2

attribute [bwalk_spec] Spec.ovOpdM_loc Spec.ovOpdM_int Spec.ovValM_val Spec.ovValM_poison
  Spec.unsupportedM

section Own
open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp MemModel

/-- **A call contract under no-overflow from an observed body proved over owned memory**
(`SvComp.ltripleL_call_of_body` for `ovConfig`): the body is `fnBodyOv`, its calls through
`SvComp.call ovConfig`; no call is monitored. -/
theorem ltripleL_call_of_body_ov {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr semCfg fn args site = true) {A : St → Prop}
    (hA : ∀ s, A s → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom semCfg f s.mem)
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBodyOv semCfg m (call ovConfig m) f fn)
        (0, (enterR semCfg f fn site args s₀).1.toArray))
      (fun _ s _ r => s = (enterR semCfg f fn site args s₀).2 ∧ F r) Q QE D) :
    LTriple stL (call ovConfig m ⟨.fn f, args, tys, site⟩ : M Ret) (fun _ s _ r => A s ∧ F r)
      Q QE D := by
  rw [call_fn_ov m hf args tys site]
  refine (ltripleL_enterFn_enterR hf hok hA F QE D).bind fun ρ => ?_
  refine (LTriple.exists (A := St) (P := fun s₀ _ s _ r =>
    (A s₀ ∧ ρ = (enterR semCfg f fn site args s₀).1.toArray) ∧
      s = (enterR semCfg f fn site args s₀).2 ∧ F r) fun s₀ => ?_).pre
    fun _ _ _ _ ⟨⟨s₀, ha, hρ, hs⟩, hF⟩ => ⟨s₀, ⟨ha, hρ⟩, hs, hF⟩
  by_cases h : A s₀ ∧ ρ = (enterR semCfg f fn site args s₀).1.toArray
  · obtain ⟨ha, rfl⟩ := h
    exact (hbody s₀ ha).pre fun _ _ _ _ h => h.2
  · exact LTriple.of_false fun _ _ _ _ h' => h h'.1

/-- **`main` under no-overflow from its observed body** (`ltripleL_main_of_body` for
`ovConfig`), requiring only `f ∉ s.active`. -/
theorem ltripleL_main_of_body_ov {m : Module} {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr semCfg fn [] {} = true)
    (hr : rootsNeeded semCfg fn {} [] = false) {A : St → Prop} (hA : ∀ s, A s → f ∉ s.active)
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBodyOv semCfg m (call ovConfig m) f fn) (0, #[]))
      (fun _ s _ r => s = enterSt semCfg f (fn.attrs.meet {}) s₀ ∧ emp r) Q QE D) :
    LTriple stL (call ovConfig m ⟨.fn f, [], [], {}⟩ : M Ret) (fun _ s _ r => A s ∧ emp r)
      Q QE D :=
  ltripleL_call_of_body_ov hf hok (fun s hs => entryFacts_nil (hA s hs) trivial) fun s₀ hs₀ => by
    rw [enterR_of_unrooted s₀ hr]; exact hbody s₀ hs₀

end Own

end SvComp
