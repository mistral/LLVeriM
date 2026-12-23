import Equiv.Whole.Defs
import Equiv.Sim.VVarargs

/-!
# The cross-side lockstep theorem

**Status: proved.**

The two sides' block layers (`Equiv/Sim/VCfg.lean`; `Equiv/Sim/LCfg.lean`)
are put together here: a relation `R` between Vellvm configurations and LLVM2Lean block
configurations that is preserved by one block step on each side gives `Agree` of the two
observations, for terminating and diverging runs alike.

* `lockstep_body` (generic): Vellvm configurations are any type `CV` with a tree `tv cv` (the
  whole program's tree at that configuration); LLVM2Lean configurations are a jump `(l, ρ)` and a
  state `s` of the CFG loop `runBM body`. Each related pair either **ends** on both sides (Vellvm
  observes `fin w e`, LLVM2Lean's block ends the loop with `y` and events `l` showing `w`, and the
  ends agree) or **steps** on both sides to a related pair (Vellvm through at least one `Tau`,
  `Run_ocfg_jump`; LLVM2Lean by a quiet jump, `L.runBM_jump` with no event). Then the loop's run and
  Vellvm's tree end in agreement, or both diverge silently (`ObsV_div_of_TauTo`,
  `L.run_iter_div_of_steps`).
* `BlockLock`: the step hypothesis at `@main`'s blocks. The Vellvm block
  step holds **for every runner** (as in `obs_main0_div`), so that the theorem can place it under
  the function's and the interpreter's continuations itself. A block returns (`RetRel ι` between the
  values; Vellvm's state back in `@main`'s frame, `RetFrame`), raises UB on both sides, or jumps on
  both sides to a related pair. Phis: Vellvm evaluates the target's phis at block entry, LLVM2Lean
  at the jump (`jumpB`), so a related pair is \"Vellvm before the target's phis, LLVM2Lean after
  them\".
* `e1_main0` (`i32 main()`) and `e1_main_argc` (`i32 main(i32, ptr)`): `E1` from `BlockLock` at
  every block of `@main`, for any oracle, Vellvm entry state and LLVM2Lean entry state. Entry:
  `interpreter_main_entry` with `va_ok` / `Run_function_va_enter` on Vellvm's side,
  `startL`, `runAt` / `L.mainSetupL_argc1` / `L.run_call_main_argv` on LLVM2Lean's.

`e1_main0` and `e1_main_argc` assume `@main` is the module's only definition
(`hdefs`, `hd`), so `@main` makes no call. `BlockLock`'s Vellvm step is quantified over **every**
`Runner`, including its call handler, and `Runner.call` only gives a `CallSpec` for the runner's own
context: a block containing a call can never satisfy `BlockLock`.
-/

section VHelpers
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Attributes Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Equiv.Sim
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer

namespace Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem ObsV_raiseUB (msg : string) : ObsV (raiseUB msg : V.Tree) (.fin {} .ub) := by
  refine .done ?_
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, V.node, observe_Vis]
  rfl

/-- The return path of a call: pop the frames, check the return. -/
def retK {R : Type} (df : definition dtyp (cfg dtyp)) (ret_t : dtyp) (args : List (dtyp × dvalue))
    (k : exc ⊕ dvalue → CFGtop R) : exc ⊕ dvalue → CFGtop R :=
  fun rv => ITree.bind (ITree.bind pop_call_frame (fun _ =>
      check_call_return (dc_attrs (df_prototype df)) (dc_param_attrs (df_prototype df)).1 none
        (Vellvm.Syntax.ShowAST.show_raw_id (dc_name (df_prototype df))) ret_t (List.map Prod.snd args) rv)) k

theorem Run_retK {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (ret_t : dtyp)
    (args : List (dtyp × dvalue)) (s s2 : FusedS) (v : dvalue) (f : Frame)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hfs : s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f)
    (hls : s2.2.1.2 = s.2.1.1 :: s.2.1.2) (k : exc ⊕ dvalue → CFGtop R) :
    TauTo (r.run (retK df ret_t args k (.inr v)) s2) (r.run (k (.inr v)) (retSt s s2 f)) := by
  obtain ⟨σ2', ⟨e2, l2⟩, g2⟩ := s2
  simp only at hls hfs; subst hls
  simp only [retK, pop_call_frame, ITree.bind_eq, bind_bind, stack_pop_eq, mem_pop_eq, hra,
    check_call_return_ok _ hfa, bind_ret_l]
  refine (Run_vis_stack r _ _ _ _ () (stack_pop_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ () (pop_ok _ _ _ hfs)).trans (.of_eq ?_)
  rfl

theorem Run_function_va_enter' {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (cc : cconv) (ret_t : dtyp)
    (args : List (dtyp × dvalue)) (s : FusedS)
    (bs : List (local_id × (dtyp × dvalue))) (vs : List (dtyp × dvalue)) (σ1 σ2 : state) (va : ptr)
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hcomb : combine_lists_varargs (df_args df) args = Vellvm.Semantics.EOU.raise_ret (bs, vs))
    (halloca : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Struct true (List.map Prod.fst vs)) 1 none))
      (mkState (pushMS s.1.state_memory_stack) s.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hstore : memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst vs))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst vs)) (List.map Prod.snd vs)))) σ1
      = Ret (σ2, ()))
    (k : exc ⊕ dvalue → CFGtop R) :
      TauTo (r.run (ITree.bind (denote_function df cc ret_t args) k) s)
        (r.run (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some va)))
          (retK df ret_t args k)) (callStV s σ2 bs)) := by
  rw [denote_function_eq]
  simp only [check_cconv, hcc, ite_true, EOU_pure_eq, bind_bind, apply_args_attrs_nil _ hpa, bind_ret_l,
    push_call_frame, hcomb, EOU_to_itree, ITree.bind_eq, ITree.pure_eq]
  simp only [mem_push_eq, stack_push_eq, alloca_eq, store_eq]
  refine (Run_vis_mem r MemPush _ s _ () (push_ok s.1)).trans ?_
  refine (Run_vis_stack r _ _ _ _ () (stack_push_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ _ halloca).trans ?_
  refine (Run_vis_mem r _ _ _ _ () hstore).trans ?_
  simp only [bind_ret_l]
  refine .of_eq ?_
  unfold retK
  simp only [bind_bind]
  rfl

theorem Run_function_enter {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (cc : cconv) (ret_t : dtyp)
    (args : List (dtyp × dvalue)) (s : FusedS)
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hlen : (df_args df).length = args.length)
    (k : exc ⊕ dvalue → CFGtop R) :
      TauTo (r.run (ITree.bind (denote_function df cc ret_t args) k) s)
        (r.run (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some (callVa s))))
          (retK df ret_t args k)) (callSt s df args)) := by
  rw [denote_function_eq]
  simp only [check_cconv, hcc, ite_true, EOU_pure_eq, bind_bind, apply_args_attrs_nil _ hpa, bind_ret_l,
    push_call_frame, combine_lists_varargs_eq _ _ hlen, EOU_to_itree, ITree.bind_eq, ITree.pure_eq]
  simp only [List.map_nil, mem_push_eq, stack_push_eq, alloca_eq, store_eq]
  refine (Run_vis_mem r MemPush _ s _ () (push_ok s.1)).trans ?_
  refine (Run_vis_stack r _ _ _ _ () (stack_push_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ _ (alloca_ok _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ () (store_ok _ _)).trans ?_
  simp only [bind_ret_l]
  refine .of_eq ?_
  unfold retK
  simp only [bind_bind]
  rfl
end Equiv.Sim.VInstr
end VHelpers

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap)
open Vellvm.Semantics.Handlers.Intrinsics (interp_intrinsics)

namespace Equiv.Whole.Glue
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The generic lockstep -/

/-- An end of LLVM2Lean's CFG loop as a block result: `.ok (.inr r)` or an error. -/
def endOf (y : Except Outcome Ret) : Except Outcome ((Label × Env) ⊕ Ret) :=
  y.map .inr

/-- **Lockstep of a block layer.** If every `R`-related pair ends on both sides (Vellvm observes
`fin w e`, LLVM2Lean's block ends the loop with `y` after events `l`, and `Q w e l y s'` holds of the
two ends), or steps on both sides (Vellvm: at least one `Tau`; LLVM2Lean: a quiet jump) to a related
pair, then from a related pair, reached by Vellvm's tree `t` through `Tau`s, both sides end with `Q`
or both diverge **silently**: only quiet blocks step, so programs with output are outside this
lemma (fine at F0). (`Q` is typically `L.events l = (w, none) ∧ End.Agree VR e (L.finish y)`,
with whatever the caller needs of the final state.) -/
theorem lockstep_body {CV : Type} (tv : CV → V.Tree)
    (body : Label × Env → BMl Ret) (o : Orc) (R : CV → (Label × Env) × St → Prop)
    (Q : Out → End dvalue → List Event → Except Outcome Ret → St → Prop)
    (hstep : ∀ cv j s, R cv (j, s) →
      (∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
        ObsV (tv cv) (.fin w e) ∧ (blockStep (body j)).run o s = .ret l (endOf y, s') ∧
        Q w e l y s') ∨
      (∃ cv' j' s', R cv' (j', s') ∧ TauTo (tv cv) (Tau (tv cv')) ∧
        (blockStep (body j)).run o s = .ret [] (.ok (.inl j'), s')))
    {cv : CV} {j : Label × Env} {s : St} (h : R cv (j, s)) (t : V.Tree) (ht : TauTo t (tv cv)) :
    (∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
      ObsV t (.fin w e) ∧ (runBM body j).run o s = .ret l (y, s') ∧ Q w e l y s') ∨
    (ObsV t (.div fun _ => .ok {}) ∧ (runBM body j).run o s = .div Str.empty) := by
  letI : Who := Who.main
  -- the configurations from which the chain of steps reaches an end
  let Stop : CV → (Label × Env) × St → Prop := fun cv x =>
    ∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
      ObsV (tv cv) (.fin w e) ∧ (blockStep (body x.1)).run o x.2 = .ret l (endOf y, s') ∧
      Q w e l y s'
  let Next : CV → (Label × Env) × St → CV → (Label × Env) × St → Prop := fun cv x cv' x' =>
    R cv' x' ∧ TauTo (tv cv) (Tau (tv cv')) ∧ (blockStep (body x.1)).run o x.2 = .ret [] (.ok (.inl x'.1), x'.2)
  let Goal : CV → (Label × Env) × St → Prop := fun cv x =>
    ∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
      ObsV (tv cv) (.fin w e) ∧ (runBM body x.1).run o x.2 = .ret l (y, s') ∧ Q w e l y s'
  let Ends : CV → (Label × Env) × St → Prop := fun cv x =>
    ∃ n : Nat, Nat.rec (motive := fun _ => CV → (Label × Env) × St → Prop) Stop
      (fun _ P cv x => ∃ cv' x', Next cv x cv' x' ∧ P cv' x') n cv x
  have hends : ∀ n : Nat, ∀ cv x, Nat.rec (motive := fun _ => CV → (Label × Env) × St → Prop) Stop
      (fun _ P cv x => ∃ cv' x', Next cv x cv' x' ∧ P cv' x') n cv x → Goal cv x := by
    intro n
    induction n with
    | zero =>
      rintro cv ⟨j, s⟩ ⟨w, e, l, y, s', hV, hL, hQ⟩
      refine ⟨w, e, l, y, s', hV, ?_, hQ⟩
      cases y with
      | ok r =>
        exact Equiv.Sim.L.run_runBM_ret hL
      | error err =>
        rw [runBM_unfold, SemM.run_bind_error hL]
    | succ n ih =>
      rintro cv ⟨j, s⟩ ⟨cv', ⟨j', s'⟩, ⟨-, hT, hL⟩, hn⟩
      obtain ⟨w, e, l, y, s'', hV, hL', hQ⟩ := ih cv' (j', s') hn
      refine ⟨w, e, l, y, s'', ?_, ?_, hQ⟩
      · rw [ObsV_TauTo hT, ObsV_Tau]; exact hV
      · rw [Equiv.Sim.L.run_runBM_jump hL, T.prepend_nil]; exact hL'
  by_cases hE : Ends cv (j, s)
  · obtain ⟨n, hn⟩ := hE
    obtain ⟨w, e, l, y, s', hV, hL, hQ⟩ := hends n cv (j, s) hn
    exact .inl ⟨w, e, l, y, s', (ObsV_TauTo ht w e).2 hV, hL, hQ⟩
  · -- no end is reached: every related pair steps, to a pair that reaches no end either
    have hnext : ∀ p : {p : CV × ((Label × Env) × St) // R p.1 p.2 ∧ ¬ Ends p.1 p.2},
        ∃ q : {p : CV × ((Label × Env) × St) // R p.1 p.2 ∧ ¬ Ends p.1 p.2},
          Next p.1.1 p.1.2 q.1.1 q.1.2 := by
      rintro ⟨⟨cv, j, s⟩, hR, hne⟩
      rcases hstep cv j s hR with hst | ⟨cv', j', s', hR', hT, hL⟩
      · exact absurd ⟨0, hst⟩ hne
      · refine ⟨⟨(cv', j', s'), hR', fun ⟨n, hn⟩ => hne ⟨n + 1, cv', (j', s'), ⟨hR', hT, hL⟩, hn⟩⟩, hR', hT, hL⟩
    let nx := fun p => Classical.choose (hnext p)
    have hnx := fun p => Classical.choose_spec (hnext p)
    let seq : Nat → {p : CV × ((Label × Env) × St) // R p.1 p.2 ∧ ¬ Ends p.1 p.2} :=
      fun i => Nat.rec ⟨(cv, j, s), h, hE⟩ (fun _ p => nx p) i
    have hseq : ∀ i, seq (i + 1) = nx (seq i) := fun _ => rfl
    have h0 : (seq 0).1 = (cv, (j, s)) := rfl
    refine .inr ⟨?_, ?_⟩
    · refine Equiv.Sim.VInstr.ObsV_div_of_TauTo t (fun i => tv (seq i).1.1) (by rw [h0]; exact ht) ?_
      intro i
      rw [hseq]
      exact (hnx (seq i)).2.1
    · have := Equiv.Sim.L.run_iter_div_of_steps (o := o) (fun j => blockStep (body j))
        (fun i => (seq i).1.2.1) (fun i => (seq i).1.2.2) (fun i => by rw [hseq]; exact (hnx (seq i)).2.2)
      exact this

/-! ## `@main`'s blocks -/

/-- A Vellvm block configuration: the block entered from, the current block, the state. -/
abbrev BCfgV := block_id × block_id × FusedS

/-- Vellvm's state is back in `@main`'s frame, called from `s0`: what `obs_main`/`obs_main0`
require of the state at `@main`'s return. -/
def RetFrame (s0 st : FusedS) : Prop :=
  (∃ f, st.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f) ∧
    st.2.1.2 = s0.2.1.1 :: s0.2.1.2

/-- **One block of `@main` in lockstep.** At Vellvm configuration `(fr, cur, st)` (graph `bmap`,
varargs `va`, `@main` called from `s0`) and LLVM2Lean jump `j` in state `s` (loop body `body`,
oracle `o`), the current block `b` exists and

* returns `v` on Vellvm's side, for every runner, in a state back in `@main`'s frame, and the
  LLVM2Lean block returns `w` quietly with no exit handler registered (`L.runMainL_of_call`),
  `RetRel ι v w`; or
* raises UB on both sides, quietly; or
* jumps on both sides, quietly on LLVM2Lean's side, to a pair related by `R`. -/
def BlockLock (ι : PtrMap) (bmap : rmap (block dtyp)) (va : Option ptr) (s0 : FusedS)
    (body : Label × Env → BMl Ret) (o : Orc) (R : BCfgV → (Label × Env) × St → Prop) :
    BCfgV → Label × Env → St → Prop
  | (fr, cur, st), j, s => ∃ b, RM.find cur bmap = some b ∧
    ((∃ (v : dvalue) (w : Val) (l : List Event) (st' : FusedS) (s' : St),
        (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inr v)) st')) ∧
        RetFrame s0 st' ∧
        (blockStep (body j)).run o s = .ret l (.ok (.inr (.ret w)), s') ∧ L.events l = ({}, none) ∧
        s'.atexit.handlers = [] ∧ RetRel ι v w) ∨
     (∃ (msg : string) (msg' : String) (l : List Event) (s' : St),
        (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (raiseUB msg)) ∧
        (blockStep (body j)).run o s = .ret l (.error (.ub msg'), s') ∧ L.events l = ({}, none)) ∨
     (∃ (tgt : block_id) (st' : FusedS) (j' : Label × Env) (s' : St), R (cur, tgt, st') (j', s') ∧
        (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inl tgt)) st')) ∧
        (blockStep (body j)).run o s = .ret [] (.ok (.inl j'), s')))

/-- LLVM2Lean's loop body for `main` (index `f`, function `fn`) of `m`, at the default
configuration, as `runL` runs it. -/
def mainBody (m : Module) (f : FnId) (fn : Func) : Label × Env → BMl Ret :=
  haveI : Who := Who.main
  fnBody {} m (Module.call {} m) f fn

/-! ## Entry and exit helpers -/

theorem runAt_of_call_err {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {o : Orc}
    {l₁ l₂ : List Event} {s₁ s₂ : St} {e : Outcome}
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret l₁ (.ok (), s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m ⟨.fn f, args, [], {}⟩).run o s₁ = .ret l₂ (.error e, s₂)) :
    runAt cfg m f args o = .ret (l₁ ++ l₂) (.error e, s₂) := by
  haveI : Who := Who.main
  unfold runAt LLVM2Lean.IR.run
  rw [SemM.run_bind, hi]
  simp only [T.ret_bind]
  rw [runM_call_rootStack, bind_assoc, SemM.run_bind_error hc]
  rfl

theorem runL_nil (m : Module) (f : FnId) (o : Orc) : runL m f (pure []) o = runAt {} m f [] o := by
  unfold Equiv.Whole.runL runAt
  rw [Exec.run_eq_finish]
  rfl

theorem startL_main0 {m : Module} {file : String} {f : FnId} {fn : Func} (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    startL m file = some (f, pure []) := by
  simp [startL, hmi, hf, mainArgsL, hty]
  rfl

theorem runMainL_of_call_err {cfg : SemCfg} {m : Module} {f : FnId} {file : String} {o : Orc}
    {c : CallTarget} {l : List Event} {s₁ s₂ : St} {e : Outcome}
    (hs : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret [] (.ok c, s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m c).run o s₁ = .ret l (.error e, s₂)) :
    Equiv.Sim.L.runMainL cfg m f file o = .ret l (.error e, s₂) := by
  letI : Who := Who.main
  unfold Equiv.Sim.L.runMainL runSetup
  rw [SemM.run_bind, hs]
  simp only [T.ret_bind, T.prepend_nil]
  rw [runM_call_rootStack, SemM.run_bind_error hc]
  simp only [T.map_ret]
  rfl

theorem runL_argv (m : Module) (f : FnId) (file : String) (o : Orc) :
    runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o = Equiv.Sim.L.runMainL {} m f file o := rfl

theorem startL_argv {m : Module} {file : String} {f : FnId} {fn : Func} (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    startL m file = some (f, do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) := by
  simp [startL, hmi, hf, mainArgsL, hty]

/-! ## Whole programs -/

/-- **E1 by lockstep, `i32 main()`.** Vellvm's `@main` is the module's only definition, takes no
parameter (its varargs block is `(argc, argv)`), has inert attributes; LLVM2Lean's `main` is `fn`
at index `f`, entered without argument; the module has no global and no kernel. If, for every
oracle and every entry state of both sides, some relation `R` holds at the entry blocks and every
related pair is a `BlockLock` step, then `E1`. LLVM2Lean's entry state `s1` is the state after
`main`'s set-up (no exit handler, no active function); `R` may carry those facts. -/
theorem e1_main0 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = [])
    (f : FnId) (fn : Func) (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hlock : ∀ (o : Orc) (s0 : FusedS) (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callStV s0 σ2 [])
          ((0, #[]), haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLock ι (ocfg_map (blks (df_instrs df))) (some va) s0 (mainBody m f fn) o R cv j s) :
    E1 ι p m file := by
  letI : Who := Who.main
  -- for each oracle, an observation of Vellvm's run that agrees with LLVM2Lean's
  have key : ∀ o : Orc, ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := by
    intro o
    obtain ⟨F, dt, fv, a, s0, h1, hdt, hfv, hchk, hfs0, hls0, pa, hp, -⟩ :=
      interpreter_main_entry (link_all [p] []) q df hq hg hd hdefs hn hba
    subst hdt hp
    obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    obtain ⟨_, s1, hi, hh1, ha1⟩ := Equiv.Sim.L.QT.initModule_of_globals
      (I := fun s : St => s.atexit.handlers = [] ∧ s.active = []) hgl hk
      (fun s _ h => h) (fun s _ h => h) (fun s _ h => h) o { mem := Mem.empty } ⟨rfl, rfl⟩
    obtain ⟨R, hR0, hRs⟩ := hlock o s0 σ2 va f' s1 hfs0 hls0 hh1 ha1 hf'
    let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa) σ1 σ2 va
      hcc hpa (by rw [hargs]; rfl) hal hst Ret
    obtain ⟨X, hX, hXr⟩ : ∃ X, denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some va) =
        ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (init (df_instrs df), init (df_instrs df))) X ∧
        ∀ v, X (.inr v) = Ret v :=
      ⟨_, denote_cfg_map_eq _ _ _, fun _ => rfl⟩
    rw [hX] at hK
    let tv : BCfgV → V.Tree := fun cv =>
      (excRunner r0 K).run (ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (cv.1, cv.2.1)) X) cv.2.2
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
    have h0 : TauTo (runV p) (tv (init (df_instrs df), init (df_instrs df), callStV s0 σ2 [])) := by
      have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
        congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
      rw [hrv]; exact h1.trans hK
    let Q : Out → End dvalue → List Event → Except Outcome Ret → St → Prop := fun w e l y s' =>
      L.events l = (w, none) ∧
        ((∃ v w', e = .ret v ∧ y = .ok (.ret w') ∧ s'.atexit.handlers = [] ∧ RetRel ι v w') ∨
         (e = .ub ∧ ∃ msg, y = .error (.ub msg)))
    have hstep : ∀ cv j s, R cv (j, s) →
        (∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
          ObsV (tv cv) (.fin w e) ∧ (blockStep (mainBody m f fn j)).run o s = .ret l (endOf y, s') ∧
          Q w e l y s') ∨
        (∃ cv' j' s', R cv' (j', s') ∧ TauTo (tv cv) (Tau (tv cv')) ∧
          (blockStep (mainBody m f fn j)).run o s = .ret [] (.ok (.inl j'), s')) := by
      rintro ⟨fr, cur, st⟩ j s hR
      obtain ⟨b, hb, hret | hub | hjmp⟩ := hRs _ j s hR
      · obtain ⟨v, w, l, st', s', hV, ⟨⟨fm, hfs⟩, hls⟩, hL, hev, hh, hrel⟩ := hret
        refine .inl ⟨{}, .ret v, l, .ok (.ret w), s', ?_, hL, ?_, .inl ⟨v, w, rfl, rfl, hh, hrel⟩⟩
        · have t1 := Run_ocfg_ret (excRunner r0 K) _ (some va) fr cur b hb st st' v (fun k => hV _ k) X
          rw [ObsV_TauTo t1, hXr]
          show ObsV (r0.run (ITree.bind (run_exc (Ret v)) K) st') _
          rw [run_exc_ret, bind_ret_l]
          rw [ObsV_TauTo (Run_retK r0 df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfs hls Ret)]
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
            and_self]
        · exact hev
      · obtain ⟨msg, msg', l, s', hV, hL, hev⟩ := hub
        refine .inl ⟨{}, .ub, l, .error (.ub msg'), s', ?_, hL, hev, .inr ⟨rfl, msg', rfl⟩⟩
        show ObsV ((excRunner r0 K).run (ITree.bind (denote_ocfg_map _ (some va) (fr, cur)) X) st) _
        rw [denote_ocfg_map_some _ _ fr cur b hb, bind_bind, ObsV_TauTo (hV _ _)]
        exact ObsV_raiseUB msg
      · obtain ⟨tgt, st', j', s', hR', hV, hL⟩ := hjmp
        exact .inr ⟨(cur, tgt, st'), j', s', hR', Run_ocfg_jump (excRunner r0 K) _ (some va) fr cur tgt b hb st st' (fun k => hV _ k) X, hL⟩
    have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 =
        (runBM (mainBody m f fn) (0, #[])).run o (enterSt {} f (fn.attrs.meet {}) s1) :=
      Equiv.Sim.L.run_call_fn hf hok (by simp [ha1]) (by simp [FrameRoom])
    rw [runL_nil]
    rcases lockstep_body tv (mainBody m f fn) o R Q hstep hR0 _ h0 with
      ⟨w, e, l, y, s', hV, hL, hev, hend⟩ | ⟨hV, hL⟩
    · refine ⟨_, hV, ?_⟩
      rcases hend with ⟨v, w', rfl, rfl, hh, hrel⟩ | ⟨rfl, msg, rfl⟩
      · rw [Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
        simp only [Equiv.ObsL, List.nil_append, hev, L.finish, Agree, End.Agree, true_and]
        exact hrel
      · rw [runAt_of_call_err hi (hcall.trans hL)]
        simp only [Equiv.ObsL, List.nil_append, hev, L.finish, Agree, End.Agree, and_self]
    · refine ⟨_, hV, ?_⟩
      rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runAt_of_call_div hi (hcall.trans hL))]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, -⟩ := key Orc.zero
  refine ⟨f, pure [], startL_main0 hmi hf hty, oV, hV, fun o => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o
  rwa [ObsV.unique hV hV']

/-- **E1 by lockstep, `i32 main(i32, ptr)`**, with `argc = 1` on both sides: Vellvm's `@main`
starts with `argc`, `argv` bound to `1` and Vellvm's `argv` pointer `pv` (`mainArgs`), LLVM2Lean's
with the environment `#[1, argv]` for its `argv` pointer `pl`. `main`'s prototype is the one
`L.run_call_main_argv` enters. -/
theorem e1_main_argc (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2)
    (f : FnId) (fn : Func) (hfile : FileOk file)
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hlock : ∀ (o : Orc) (s0 : FusedS) (pv : ptr) (pl : Ptr) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callSt s0 df (mainArgs pv))
          ((0, #[.int 32 (.val 1), .ptr (.val pl)]),
            haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLock ι (ocfg_map (blks (df_instrs df))) (some (callVa s0)) s0 (mainBody m f fn) o R cv j s) :
    E1 ι p m file := by
  letI : Who := Who.main
  -- for each oracle, an observation of Vellvm's run that agrees with LLVM2Lean's
  have key : ∀ o : Orc, ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o)) := by
    intro o
    obtain ⟨F, dt, fv, a, s0, h1, hdt, hfv, hchk, hfs0, hls0, pa, hp, hpv⟩ :=
      interpreter_main_entry (link_all [p] []) q df hq hg hd hdefs hn hba
    subst hdt hp
    obtain ⟨pl, s1, hs1, hh1, ha1, hm1, htg⟩ := Equiv.Sim.L.mainSetupL_argc1 f file hfile hgl hk o
    obtain ⟨R, hR0, hRs⟩ := hlock o s0 pa pl s1 hfs0 hls0 hh1 ha1 hm1 hpv htg
    let va := callVa s0
    let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hK := Run_function_enter r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
      hcc hpa (by simp [mainArgs, hlen]) Ret
    obtain ⟨X, hX, hXr⟩ : ∃ X, denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some va) =
        ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (init (df_instrs df), init (df_instrs df))) X ∧
        ∀ v, X (.inr v) = Ret v :=
      ⟨_, denote_cfg_map_eq _ _ _, fun _ => rfl⟩
    rw [hX] at hK
    let tv : BCfgV → V.Tree := fun cv =>
      (excRunner r0 K).run (ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (cv.1, cv.2.1)) X) cv.2.2
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
    have h0 : TauTo (runV p) (tv (init (df_instrs df), init (df_instrs df), callSt s0 df (mainArgs pa))) := by
      have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
        congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
      rw [hrv]; exact h1.trans hK
    let Q : Out → End dvalue → List Event → Except Outcome Ret → St → Prop := fun w e l y s' =>
      L.events l = (w, none) ∧
        ((∃ v w', e = .ret v ∧ y = .ok (.ret w') ∧ s'.atexit.handlers = [] ∧ RetRel ι v w') ∨
         (e = .ub ∧ ∃ msg, y = .error (.ub msg)))
    have hstep : ∀ cv j s, R cv (j, s) →
        (∃ (w : Out) (e : End dvalue) (l : List Event) (y : Except Outcome Ret) (s' : St),
          ObsV (tv cv) (.fin w e) ∧ (blockStep (mainBody m f fn j)).run o s = .ret l (endOf y, s') ∧
          Q w e l y s') ∨
        (∃ cv' j' s', R cv' (j', s') ∧ TauTo (tv cv) (Tau (tv cv')) ∧
          (blockStep (mainBody m f fn j)).run o s = .ret [] (.ok (.inl j'), s')) := by
      rintro ⟨fr, cur, st⟩ j s hR
      obtain ⟨b, hb, hret | hub | hjmp⟩ := hRs _ j s hR
      · obtain ⟨v, w, l, st', s', hV, ⟨⟨fm, hfs⟩, hls⟩, hL, hev, hh, hrel⟩ := hret
        refine .inl ⟨{}, .ret v, l, .ok (.ret w), s', ?_, hL, ?_, .inl ⟨v, w, rfl, rfl, hh, hrel⟩⟩
        · have t1 := Run_ocfg_ret (excRunner r0 K) _ (some va) fr cur b hb st st' v (fun k => hV _ k) X
          rw [ObsV_TauTo t1, hXr]
          show ObsV (r0.run (ITree.bind (run_exc (Ret v)) K) st') _
          rw [run_exc_ret, bind_ret_l]
          rw [ObsV_TauTo (Run_retK r0 df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfs hls Ret)]
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
            and_self]
        · exact hev
      · obtain ⟨msg, msg', l, s', hV, hL, hev⟩ := hub
        refine .inl ⟨{}, .ub, l, .error (.ub msg'), s', ?_, hL, hev, .inr ⟨rfl, msg', rfl⟩⟩
        show ObsV ((excRunner r0 K).run (ITree.bind (denote_ocfg_map _ (some va) (fr, cur)) X) st) _
        rw [denote_ocfg_map_some _ _ fr cur b hb, bind_bind, ObsV_TauTo (hV _ _)]
        exact ObsV_raiseUB msg
      · obtain ⟨tgt, st', j', s', hR', hV, hL⟩ := hjmp
        exact .inr ⟨(cur, tgt, st'), j', s', hR', Run_ocfg_jump (excRunner r0 K) _ (some va) fr cur tgt b hb st st' (fun k => hV _ k) X, hL⟩
    have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
        (runBM (mainBody m f fn) (0, #[.int 32 (.val 1), .ptr (.val pl)])).run o (enterSt {} f (fn.attrs.meet {}) s1) :=
      Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1
    rw [runL_argv]
    rcases lockstep_body tv (mainBody m f fn) o R Q hstep hR0 _ h0 with
      ⟨w, e, l, y, s', hV, hL, hev, hend⟩ | ⟨hV, hL⟩
    · refine ⟨_, hV, ?_⟩
      rcases hend with ⟨v, w', rfl, rfl, hh, hrel⟩ | ⟨rfl, msg, rfl⟩
      · rw [Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
        simp only [Equiv.ObsL, hev, L.finish, Agree, End.Agree, true_and]
        exact hrel
      · rw [runMainL_of_call_err hs1 (hcall.trans hL)]
        simp only [Equiv.ObsL, hev, L.finish, Agree, End.Agree, and_self]
    · refine ⟨_, hV, ?_⟩
      rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runMainL_of_call_div hs1 (hcall.trans hL))]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, -⟩ := key Orc.zero
  refine ⟨f, _, startL_argv hmi hf hty, oV, hV, fun o => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o
  rwa [ObsV.unique hV hV']

end Equiv.Whole.Glue
