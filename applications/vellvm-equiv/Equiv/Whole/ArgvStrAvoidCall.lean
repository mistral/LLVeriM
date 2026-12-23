import Equiv.Whole.ArgvStrAvoidOps
import Equiv.Whole.ArgvStrAvoidKeep
import Equiv.Whole.UBFreeOracleIndepAReachInit

/-!
# The L-side half of the `argv` lock: a call starting and a call instruction

Two of `ArgvStrAvoid`'s cases, as stated there (no restatement):

* `initCase : InitCase`: `init {} m c` (`IR/Sem/Frame.lean:1444`).
* `callCase : CallCase`: `fnStep` at a call (`IR/Sem/Step.lean:1225`), in `ArgvStrAvoidCallStep`
  (`callCase_of`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.UBFreeOracleIndepAReachInit (rets_mapM_mem fixes_mapM_mem
  checkAttrs_forEntry_empty mfix_checkAttrs mfix_enterActive mfix_pushAct mfix_bindRoots)

/-! ## Entering a defined function -/

/-- `rootArgs` per index keeps `ValOff` (a re-tagged pointer stays in its block). -/
theorem rootArgs_off (A : List BlockId) (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ (j : Nat) (pairs : List (Val × ParamAttrs)) (i : Nat) (w : Val),
      (rootArgs cfg kinds acts act j pairs).1[i]? = some w →
        ∃ x : Val × ParamAttrs, pairs[i]? = some x ∧ (ValOff A x.1 → ValOff A w)
  | _, [], i, w, h => by simp [rootArgs] at h
  | j, (v, a) :: rest, i, w, h => by
    have ih := rootArgs_off A cfg kinds acts act (j + 1) rest
    have hd : ∀ (r : List Val), (v :: r)[i]? = some w → (∀ (k : Nat) (u : Val), r[k]? = some u →
        ∃ x : Val × ParamAttrs, rest[k]? = some x ∧ (ValOff A x.1 → ValOff A u)) →
        ∃ x : Val × ParamAttrs, ((v, a) :: rest)[i]? = some x ∧ (ValOff A x.1 → ValOff A w) := by
      intro r hr hrest
      cases i with
      | zero => cases hr; exact ⟨_, rfl, id⟩
      | succ i => exact hrest i w hr
    unfold rootArgs at h
    split at h
    · split at h
      · cases i with
        | zero =>
          cases h
          refine ⟨_, rfl, fun hv => ?_⟩
          cases hv with
          | ptr _ hp => exact .ptr _ hp
        | succ i => exact ih i w h
      · exact hd _ h ih
    · exact hd _ h ih

section
variable [Who]

omit [Who] in
theorem rets_bindRoots_off (A : List BlockId) (cfg : SemCfg) (eff : MemEffects)
    (ps : List ParamAttrs) (args : List Val) :
    Rets (fun r : List Val => ∀ (i : Nat) (w : Val), r[i]? = some w →
        ∃ v, args[i]? = some v ∧ (ValOff A v → ValOff A w)) (bindRoots cfg eff ps args : M (List Val)) := by
  have hid : ∀ (i : Nat) (w : Val), args[i]? = some w → ∃ v, args[i]? = some v ∧ (ValOff A v → ValOff A w) :=
    fun i w h => ⟨w, h, id⟩
  unfold bindRoots
  dsimp only
  split
  · refine Rets.bind fun s => ?_
    -- a second `unless` on `eff.rootKinds (s.errnoArg args)` (llvm2lean
    -- `IR/Sem/Frame.lean:383-385`)
    split
    · split
      · refine Rets.bind fun _ => Rets.pure fun i w hw => ?_
        obtain ⟨x, hx, hxw⟩ := rootArgs_off A cfg _ _ _ 0 _ i w hw
        obtain ⟨h1, _⟩ := List.getElem?_zip_eq_some.mp hx
        exact ⟨x.1, h1, hxw⟩
      · exact Rets.pure hid
    · exact Rets.pure hid
  · exact Rets.pure hid

theorem rets_checkAttrs_off (A : List BlockId) (v : Val) :
    Rets (fun w => ValOff A v → ValOff A w)
      (checkAttrs "parameter" ({} : ParamAttrs).forEntry v : M Val) := by
  rw [checkAttrs_forEntry_empty]; exact rets_applyPoison_off A v

/-- **A finished `initFn` at default parameter attributes**: the memory is the start's with a frame
pushed and charged (contents and block records unchanged), the frame runs `f`, register `i` is
argument `i` perhaps poisoned or re-tagged in its block (so it keeps `ValOff A` for every `A`), and
there are no pending call arguments. -/
theorem initFn_off (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (site : FnAttrs)
    (hf : m.funcs[f]? = some fn) (hpa : ∀ x ∈ fn.paramAttrs, x = {}) {args : List Val}
    {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (initFn cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    s'.mem.contents = s.mem.contents ∧ s'.mem.blocks = s.mem.blocks ∧ fr.fn = f ∧
      (∀ (A : List BlockId) (i : Nat) (w : Val), fr.env[i]? = some w →
        ∃ v, args[i]? = some v ∧ (ValOff A v → ValOff A w)) ∧
      fr.callArgs = [] := by
  unfold initFn at h
  simp only [func?_of hf, pure_bind] at h
  split at h
  · obtain ⟨l1, args1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    obtain ⟨l3, u3, s3, l4, h3, h⟩ := run_bind_ok_inv h
    obtain ⟨l5, u5, s5, l6, h5, h⟩ := run_bind_ok_inv h
    obtain ⟨l7, args2, s7, l8, h7, h⟩ := run_bind_ok_inv h
    obtain ⟨l9, u9, s9, l10, h9, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hpairs : ∀ x ∈ args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)),
        x.2 = {} := fun x hx => by
      obtain ⟨_, h2⟩ := List.of_mem_zip hx
      rcases List.mem_append.mp h2 with h2 | h2
      · exact hpa _ h2
      · exact List.eq_of_mem_replicate h2
    have hm1 : s1.mem = s.mem :=
      (fixes_mapM_mem (F := StG.mem) _ fun x hx => by
        obtain ⟨v, a⟩ := x
        cases (hpairs _ hx : a = {})
        exact mfix_checkAttrs v).run h1
    have hm3 : s3.mem = s1.mem := (mfix_enterActive m f).run h3
    have hm5 : s5.mem = s3.mem := (mfix_pushAct _).run h5
    have hm7 : s7.mem = s5.mem := (mfix_bindRoots cfg _ _ args1).run h7
    have e : (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) = memWrite (·.pushFrameB cfg f) := rfl
    rw [e, run_memWrite] at h9
    split at h9
    · rename_i m1 hm1'
      simp only [T.ret.injEq, Prod.mk.injEq] at h9
      obtain ⟨-, -, rfl⟩ := h9
      rw [hm7, hm5, hm3, hm1] at hm1'
      obtain rfl := MemInst.charge_ok hm1'
      refine ⟨rfl, rfl, rfl, fun A i v hi => ?_, rfl⟩
      have hr1 := rets_mapM_mem (R := fun x w => ValOff A x.1 → ValOff A w) _ (fun x hx => by
          obtain ⟨v, a⟩ := x
          cases (hpairs _ hx : a = {})
          exact rets_checkAttrs_off A v) o s l1 args1 s1 h1
      have hr7 := rets_bindRoots_off A cfg _ fn.paramAttrs args1 o s5 l7 args2 s7 h7
      rw [Env.getElem?_jump] at hi
      simp only [Array.size_empty, Nat.min_self, ite_false, Nat.sub_zero,
        Nat.not_lt_zero] at hi
      obtain ⟨u, hu, huv⟩ := hr7 i v hi
      obtain ⟨x, hx, hxu⟩ := hr1 i u hu
      obtain ⟨hx1, _⟩ := List.getElem?_zip_eq_some.mp hx
      exact ⟨x.1, hx1, fun h => huv (hxu h)⟩
    · simp at h9
  · obtain ⟨l1, u1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    have : (throwIllFormed "call: argument count" : M Unit).run o s =
        .ret [] (.error (.illFormed "call: argument count"), s) := rfl
    rw [this] at h1; cases h1

end

/-- In the setting, every defined function has default parameter attributes and is not variadic
(`FuncRel`, `FactsF6.hA_of_inF6`). -/
theorem funcFacts_of_avCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    (∀ x ∈ fn.paramAttrs, x = {}) ∧ fn.ty.varargs = false := by
  obtain ⟨p, fn0, l, s1, ⟨hp, ⟨⟨ws, hCW⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨-, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d (List.mem_of_getElem? hd)
  have h := hR.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h
  exact ⟨fun a ha => by simpa using h a ha, hR.va⟩

/-! ## A call starting -/

/-- **`InitCase`** (proved). A defined callee: `initFn` pushes and charges a memory frame
(contents and block records unchanged, so F2 and the bound are kept) and binds register `i` to
argument `i`, perhaps poisoned or re-tagged in its block; an `argv` argument of `@main`
(`ArgvArg`) lands at `@main`'s `argv` register (`ArgvLvl`). A declaration: an environment frame
whose arguments are the call's, none of which is an `argv` argument (`ArgvArg` needs a defined
callee). A block address: UB. -/
theorem initCase : InitCase := by
  intro m f o sb hc x hx hI ⟨c0, st0, hx1⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hadd hstk ⊢
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  simp only [Sum.inl.injEq] at h2
  subst h2
  have htgt := hI.regs.target c0 st0 rfl
  -- the frames below the new one are kept
  have hst : ∀ fr0, CallFrame.fn fr0 ∈ st0 → CallFrame.fn fr0 ∈ cfgFrames (MState.call c0 st0) :=
    fun _ h => h
  -- memory facts from an unchanged content and block table
  have memKeep : ∀ s1 : St, s1.mem.contents = s.mem.contents → s1.mem.blocks = s.mem.blocks →
      sb + 1 < s1.mem.blocks.size ∧ StrMem sb s1.mem := by
    intro s1 hc1 hb1
    refine ⟨hb1 ▸ hI.bound, fun b o' hb => ?_, fun b hb k hk => ?_⟩
    · show ByteOff _ (Mem.byteAt _ b o')
      unfold Mem.byteAt
      rw [hc1]
      exact hI.mem.frag b o' hb
    · have : s1.mem.meta? b = s.mem.meta? b := by simp only [Mem.meta?, hb1]
      rw [this] at hk
      exact hI.mem.notEscaped b hb k hk
  obtain ⟨code, args, argTys, site⟩ := c0
  cases code with
  | fn g =>
    unfold IR.init at h1
    dsimp only at h1
    cases hg : m.funcs[g]? with
    | none =>
      simp only [Module.func?, hg] at h1
      obtain ⟨l1, u1, s1, l2, h1', -⟩ := run_bind_ok_inv h1
      cases h1'
    | some fn =>
      obtain ⟨hpa, hva⟩ := funcFacts_of_avCtx hc hg
      simp only [func?_of hg, pure_bind, hva, Bool.false_eq_true, ite_false] at h1
      have key : ∀ {s0 : St} {l0 : List Event},
          (do let __do_lift ← initFn {} m g args site; pure (CallFrame.fn __do_lift) :
            M CallFrame).run o s0 = .ret l0 (.ok y, s') → s0 = s →
          StrAvAt m sb (MState.exec y st0, s') := by
        intro s0 l0 hr0 hs0
        subst hs0
        obtain ⟨l1, fr0, s1, l2, h1a, h2a⟩ := run_bind_ok_inv hr0
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2a
        obtain ⟨-, rfl, rfl⟩ := h2a
        obtain ⟨hcont, hblk, hfn0, henv, hca0⟩ := initFn_off {} m g fn site hg hpa h1a
        obtain ⟨hbd, hmem⟩ := memKeep s1 hcont hblk
        refine ⟨hbd, ⟨?_, ?_, ?_, ?_, ?_⟩, hmem, hadd, hstk⟩
        · intro fr hfr k w hw
          simp only [cfgFrames, List.mem_cons] at hfr
          rcases hfr with h0 | h0
          · cases h0
            obtain ⟨v, hv, -⟩ := henv (argvBlks sb) k w hw
            rcases htgt k v hv with h3 | ⟨⟨g', hcg, hl⟩, h3⟩
            · obtain ⟨v', hv', hvw⟩ := henv (argvBlks sb) k w hw
              rw [hv] at hv'; cases hv'
              exact .inl (hvw h3)
            · cases hcg
              refine .inr ⟨hfn0 ▸ hl, ?_⟩
              obtain ⟨v', hv', hvw⟩ := henv [sb] k w hw
              rw [hv] at hv'; cases hv'
              exact hvw h3
          · exact hI.regs.env fr (hst fr h0) k w hw
        · intro fr hfr u hu
          simp only [cfgFrames, List.mem_cons] at hfr
          rcases hfr with h0 | h0
          · cases h0; rw [hca0] at hu; cases hu
          · exact hI.regs.callArgs fr h0 u hu
        · intro e he
          simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
          exact hI.regs.envArgs e he
        · intro c1 st1 h0; cases h0
        · intro r0 st1 h0; cases h0
      split at h1
      · obtain ⟨l1, u1, s1, l2, h1', -⟩ := run_bind_ok_inv h1
        cases h1'
      · exact key h1 rfl
  | decl d =>
    unfold IR.init at h1
    dsimp only at h1
    obtain ⟨l1, dc, s1, l2, h1', h2'⟩ := run_bind_ok_inv h1
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2'
    obtain ⟨-, rfl, rfl⟩ := h2'
    have hs1 : s1 = s := by
      unfold Module.decl? at h1'
      split at h1'
      · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h1'
        exact h1'.2.2.symm
      · cases h1'
    subst hs1
    refine ⟨hI.bound, ⟨?_, ?_, ?_, ?_, ?_⟩, hI.mem, hadd, hstk⟩
    · intro fr hfr k w hw
      simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at hfr
      exact hI.regs.env fr hfr k w hw
    · intro fr hfr u hu
      simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at hfr
      exact hI.regs.callArgs fr hfr u hu
    · intro e he
      simp only [cfgFrames, List.mem_cons] at he
      rcases he with h0 | h0
      · cases h0
        refine ⟨fun v hv => ?_, fun v hv => by simp at hv⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        rcases htgt i v hi with h3 | ⟨⟨g', hcg, -⟩, -⟩
        · exact h3
        · cases hcg
      · exact hI.regs.envArgs e h0
    · intro c1 st1 h0; cases h0
    · intro r0 st1 h0; cases h0
  | block _ _ =>
    unfold IR.init at h1
    cases h1

end Equiv.Whole.ArgvStrEq
