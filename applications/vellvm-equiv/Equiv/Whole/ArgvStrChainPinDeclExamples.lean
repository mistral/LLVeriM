import Equiv.Whole.ArgvStrChainPinDecl
import Equiv.Whole.ArgvStrLockExamples
import Equiv.Ops.HeapCallSite

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# argc-drop C: rule 6 for `RetF6` at a declaration link

`RetF6` at the link `decl c s0 sv sl dt fc` (`RetF6Decl`, ArgvStrChain §2) is the suspended caller
`fc` resumed: `r = .ret w` and `MidF6R` at `fc.blk`, `isp ++ [.call c']`, `fc.env.push w` and the
returned state. `retF6_of_callF6_decl_of_arms` builds it from the two arms `DeclResumeArm`
(`puts`/`putchar`, `malloc`/`free`). Here are reached instances of the `malloc`/`free` arm's
LLVM2Lean premises and of its `r = .ret w` conclusion, with `RetF6` at the reached link, and
mutations. Every run fact is checked by kernel evaluation.

The program is `argc_malloc_free.ll`: `@main(argc, argv)` calls the declared `@malloc(i64 16)`,
stores `%argc` through the result (`align 4`), calls the declared `@free` on it and returns `%argc`.
It is in F6 (`inF6_mfP`, by kernel on its `.v.ast`). The same file is `ArgvStrAccEnvExamples`' fixture,
where it is also proved in `CorrP` (`corrP_PMF` in `ArgvStrAccEnvExamples`). The earlier version
of this fixture had no `align` on the store and was not in F6 (`FragmentX.accessAnnOk`, D-0003).
(`malloc0_free.ll` is not used: `free(malloc(0))` is D-0004, UB in Vellvm.) At `oP` (the
stand-in of `oracleOf6`'s shape, as in `ArgvStrChainPinExamples`), the run reaches:
* step 1, `@main`'s frame at `call @malloc`; step 2, `.call c (.fn fc :: rootStack)`; step 4, its
  return `.ret (.ret w) (.fn fc :: rootStack)` with `w` the new heap pointer;
* step 6, the frame at `call @free`; step 7, the pending call; step 9, its return `.ret (.ret .unit) …`.

**Instances** (`declRet_inst`, at `mf_malloc_ret` and `mf_free_ret`): at the reached call, every
LLVM2Lean premise of `DeclResumeArm (malloc ∨ free)` holds: `c.code = .decl d`, the declaration
`dc` with `dc.builtin? = some .malloc` (resp. `.free`), the head call `c'` of the external `d` at
`fc` (`headInst`), `beginCall` at `fc.env` returning `c` with the state kept, and the pending call's
`Module.call` at that state returning `.ret w` at the state `s'` of the reached return
configuration (so the arm's `r = .ret w` holds there), with `w` plain at `s'` (`PlainVS`: the fresh
mapped pointer at `malloc`, `.unit` at `free`). At that link, the caller's resumed `MidF6R`
at `isp ++ [.call c']`, `fc.env.push w`, `s'` gives `RetF6` (`retF6_decl_iff`).

**Mutations**
* `declRet_inst`'s `¬ (puts ∨ putchar)` field (the arm split is load-bearing): at both reached calls
  the declaration is not `puts`/`putchar`, so `DeclResumeArm (puts ∨ putchar)` does not apply there;
  only the `malloc`/`free` arm does.
* `declRet_inst`'s `.unwind` field: at the reached link, `RetF6` rejects an unwinding result
  (`not_retF6_decl_unwind`: no F6 declaration unwinds, `StrShape.noUnwind`).
* `mf_free_twice` (the run premise is load-bearing): the same pending `@free` call, run at the state
  after the free (a double free), ends in UB, so it has no `.ok` result and `RetF6OfCallDecl` gives
  no `RetF6` at a link at that state.

The Vellvm-side `MidF6R` is a premise, as in `ArgvStrChainPinExamples`: the
instances exercise the link and the LLVM2Lean conjuncts at reached configurations.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainPinDeclExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (argvLow Rq6)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `argc_malloc_free.ll`: `@main(i32 %argc, ptr %argv)` calls `@malloc(i64 16)`, stores `%argc`
through it, frees it and returns `%argc`. -/
def mfM : Module := ll_file% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll"

/-- `argc_malloc_free.ll`'s Vellvm AST (`.v.ast`, Vellvm's parse). -/
def mfP : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll.v.ast"

/-- `argc_malloc_free.ll` is in F6 (with `align 4` on its store; without it the store fails
`FragmentX.accessAnnOk`, D-0003). -/
theorem inF6_mfP : Equiv.Fragment.InF6 mfP := by decide +kernel

/-- `oracleOf6`'s shape at `mfM`: `initTicks = 4`, then `argv`'s two answers. -/
def oP : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

theorem initTicks_mfM : Equiv.Whole.F6OracleTick.initTicks mfM = 4 := by decide +kernel

/-- The environment frame `Module.call` starts for the pending call `c` of declaration `d`. -/
def envFr (d : DeclId) (dc : Decl) (c : CallTarget) : EnvFrame :=
  { decl := d, args := c.args, argTys := c.argTys, attrs := dc.attrs.meet c.site }

/-- The returned value is a pointer into a block with metadata at `s` (`malloc`'s fresh block), or
`.unit` (`free`): either way `PlainVS s w` (`CallF3.plainVS_ptr`, `plainV_unit`). -/
def plainB (s : St) : Val → Bool
  | .ptr (.val q) => (s.mem.meta? q.blk).isSome
  | .unit => true
  | _ => false

theorem plainVS_of_plainB {o : Orc} {s : St} {w : Val} (h : plainB s w = true) :
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s w) := by
  letI : Who := Who.main
  unfold plainB at h
  split at h
  · rename_i q
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    exact Equiv.Sim.CallF3.plainVS_ptr hk
  · exact Equiv.Sim.CallF3.plainVS_of_plainV Equiv.Sim.InstrF2.plainV_unit
  · cases h

/-- At the `n`-th reached configuration, a function frame `fr` whose head is a call of an external
`d`: `beginCall` returns `c` with `c.code = .decl d` and keeps the state, and the machine suspends
`fr` as `fc` (same `fn`/`blk`/`pc`/`env`) at `.call c (.fn fc :: rootStack)`. The declaration is a
built-in `B`, and its environment frame's first step at that state returns `.ret w` at the state of
the `k`-th reached configuration, which is `.ret (.ret w) (.fn fc :: rootStack)`. -/
def declRetB (m : Module) (o : Orc) (n k : Nat) (B : Libc.Fn) : Bool :=
  match at? m "todo" o n, at? m "todo" o k with
  | some (.exec (.fn fr) st, s), some (.ret r st2, s2) =>
    match headInst m fr, m.funcs[fr.fn]? with
    | some (.call c'), some fn =>
      match c'.callee with
      | .external d =>
        match (haveI : Who := Who.main; (beginCall {} m fn fr.env c' : M (CallTarget ⊕ Val)).run o s) with
        | .ret [] (.ok (.inl c), s') =>
          decide (st = rootStack) && decide (s' = s) && decide (c.code = .decl d) &&
          match machineT {} m o (.exec (.fn fr) st, s) with
          | .ret _ (.inl (.call c2 (.fn fc :: st3), s3)) =>
            decide (c2 = c) && decide (st3 = st) && decide (s3 = s) && decide (fc.fn = fr.fn) &&
              decide (fc.blk = fr.blk) && decide (fc.pc = fr.pc) && decide (fc.env = fr.env) &&
              decide (st2 = .fn fc :: st) &&
              match m.decls[d]? with
              | some dc =>
                decide (dc.builtin? = some B) &&
                match (haveI : Who := Who.main; (envStep {} m (envFr d dc c) : M StepRes).run o s) with
                | .ret _ (.ok (.inr (.inl (.ret w))), s4) =>
                  decide (Ret.ret w = r) && decide (s4 = s2) && plainB s2 w
                | _ => false
              | none => false
          | _ => false
        | _ => false
      | _ => false
    | _, _ => false
  | _, _ => false

theorem mf_mallocB : declRetB mfM oP 1 4 .malloc = true := by decide +kernel
theorem mf_freeB : declRetB mfM oP 6 9 .free = true := by decide +kernel

/-- `headInst` reads only the frame's `fn`, `blk` and `pc`. -/
theorem headInst_congr {m : Module} {fr fc : FnFrame} (hf : fc.fn = fr.fn) (hb : fc.blk = fr.blk)
    (hp : fc.pc = fr.pc) : headInst m fc = headInst m fr := by
  unfold headInst; rw [hf, hb, hp]

/-- A pending call of declaration `d` is `Module.call`'s environment frame `envFr d dc c`. -/
theorem call_of_envFr {m : Module} {o : Orc} {c : CallTarget} {d : DeclId} {dc : Decl} {s s' : St}
    {es : List Event} {w : Val} (hc : c.code = .decl d) (hd : m.decls[d]? = some dc)
    (hs : (haveI : Who := Who.main; (envStep {} m (envFr d dc c) : M StepRes).run o s) =
      .ret es (.ok (.inr (.inl (.ret w))), s')) :
    (haveI : Who := Who.main; Module.call {} m c).run o s = .ret es (.ok (.ret w), s') := by
  letI : Who := Who.main
  obtain ⟨code, args, tys, site⟩ := c
  simp only at hc; subst hc
  exact Equiv.Ops.HeapSite.call_env_ret m d dc args tys site o s s' es w hd hs

/-- **The reached declaration call `n` and its return `k`** for the built-in `B`: every LLVM2Lean
premise of `DeclResumeArm` at the reached pending call (state `s`), the call's run returning `.ret w`
at the state `s'` of the reached return configuration, `RetF6` at the link
`decl c s cv'.s0 cl'.s0 cv'.dt fc` from the caller's resumed `MidF6R`, and the two mutations: the
declaration is not `puts`/`putchar` when `B` is not, and `RetF6` rejects `.unwind` there. -/
def DeclRetInst (m : Module) (o : Orc) (B : Libc.Fn) : Prop :=
    ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (d : DeclId) (dc : Decl) (fn : Func) (s s' : St)
      (l : List Event) (w : Val),
    ReachL m 0 (argcArgsL "todo") o (.call c (.fn fc :: rootStack), s) ∧
    ReachL m 0 (argcArgsL "todo") o (.ret (.ret w) (.fn fc :: rootStack), s') ∧
    c.code = .decl d ∧ m.decls[d]? = some dc ∧ dc.builtin? = some B ∧
    m.funcs[fc.fn]? = some fn ∧ headInst m fc = some (.call c') ∧ c'.callee = .external d ∧
    (haveI : Who := Who.main; (beginCall {} m fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
      .ret [] (.ok (.inl c), s) ∧
    (haveI : Who := Who.main; Module.call {} m c).run o s = .ret l (.ok (.ret w), s') ∧
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s' w) ∧
    ((B ≠ .puts ∧ B ≠ .putchar) → ¬ ∃ b, dc.builtin? = some b ∧ (b = .puts ∨ b = .putchar)) ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (cv' : SegV) (cl' : SegL) (isp : List Inst),
      (cl'.f = fc.fn → isp.length = fc.pc →
        MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv fc.blk (isp ++ [.call c']) (fc.env.push w) s' μ x
          cv' cl' →
        RetF6 p ws m F genv o μ x (.decl c s cv'.s0 cl'.s0 cv'.dt fc) (.ret w) s') ∧
      ∀ e, ¬ RetF6 p ws m F genv o μ x (.decl c s cv'.s0 cl'.s0 cv'.dt fc) (.unwind e) s'

/-- `declRetB` gives `DeclRetInst`. -/
theorem declRet_inst {m : Module} {o : Orc} {n k : Nat} {B : Libc.Fn}
    (h : declRetB m o n k B = true) : DeclRetInst m o B := by
  unfold declRetB at h
  split at h
  · rename_i fr st s r st2 s2 hat hat2
    split at h
    · rename_i c' fn hhd hfn
      split at h
      · rename_i d hcal
        split at h
        · rename_i c s'' hbc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨hst, hs'⟩, hcd⟩, h⟩ := h
          subst hs' hst
          split at h
          · rename_i l c2 fc st3 s3 hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h⟩ := h
            subst h1 h2 h3 h8
            split at h
            · rename_i dc hdc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨hb, h⟩ := h
              split at h
              · rename_i es w s4 hs
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                obtain ⟨⟨hr, hs4⟩, hpb⟩ := h
                subst hr hs4
                have hhd' : headInst m fc = some (.call c') := (headInst_congr h4 h5 h6).trans hhd
                refine ⟨fc, c2, c', d, dc, fn, s3, s4, es, w, .step (reach_at hat) hm,
                  reach_at hat2, hcd, hdc, hb, h4 ▸ hfn, hhd', hcal, h7 ▸ hbc,
                  call_of_envFr hcd hdc hs, plainVS_of_plainB hpb, ?_, ?_⟩
                · rintro ⟨hp, hpc⟩ ⟨b, hb', hb''⟩
                  rw [hb] at hb'; cases hb'
                  rcases hb'' with rfl | rfl
                  · exact hp rfl
                  · exact hpc rfl
                · intro p ws F genv μ x cv' cl' isp
                  exact ⟨fun hclf hisp hM => retF6_decl_iff.2
                      ⟨w, rfl, plainVS_of_plainB hpb, cv', cl', isp, c', hclf, hisp, hM, rfl, rfl,
                        rfl⟩,
                    fun e => not_retF6_decl_unwind⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Instance, `malloc`**: `call ptr @malloc(i64 16)` at step 1 of `argc_malloc_free.ll`, its
pending call (step 2) and its return `.ret (.ret w)` (step 4). -/
theorem mf_malloc_ret : DeclRetInst mfM oP .malloc := declRet_inst mf_mallocB

/-- **Instance, `free`**: `call void @free(ptr %p)` at step 6, its pending call (step 7) and its
return `.ret (.ret .unit)` (step 9). -/
theorem mf_free_ret : DeclRetInst mfM oP .free := declRet_inst mf_freeB

/-! ## Mutation: the same `free`, run again -/

/-- At the `n`-th reached configuration, a pending call `c` of a declaration; its environment frame's
first step at the state of the `k`-th reached configuration (a return) ends in UB. -/
def ubAgainB (m : Module) (o : Orc) (n k : Nat) : Bool :=
  match at? m "todo" o n, at? m "todo" o k with
  | some (.call c _, _), some (.ret _ _, s2) =>
    match c.code with
    | .decl d =>
      match m.decls[d]? with
      | some dc =>
        match (haveI : Who := Who.main; (envStep {} m (envFr d dc c) : M StepRes).run o s2) with
        | .ret _ (.error (.ub _), _) => true
        | _ => false
      | none => false
    | _ => false
  | _, _ => false

theorem mf_ubAgainB : ubAgainB mfM oP 7 9 = true := by decide +kernel

/-- **Mutation** (`DeclResumeArm`'s run premise is load-bearing): the reached pending `@free(p)` call
(step 7), run at the state of its own return (step 9, after the free), is a double free: its run is
UB, so it has no `.ok` result and the arm, hence `RetF6OfCallDecl`, gives no `RetF6` at a link at
that state. -/
theorem mf_free_twice : ∃ (c : CallTarget) (st : List CallFrame) (s : St) (r : Ret)
    (st2 : List CallFrame) (s2 : St) (d : DeclId),
    ReachL mfM 0 (argcArgsL "todo") oP (.call c st, s) ∧
    ReachL mfM 0 (argcArgsL "todo") oP (.ret r st2, s2) ∧ c.code = .decl d ∧
    ∀ (l : List Event) (r' : Ret) (s' : St),
      (haveI : Who := Who.main; Module.call {} mfM c).run oP s2 ≠ .ret l (.ok r', s') := by
  have h := mf_ubAgainB
  unfold ubAgainB at h
  split at h
  · rename_i c st s r st2 s2 hat hat2
    split at h
    · rename_i d hcd
      split at h
      · rename_i dc hdc
        split at h
        · rename_i es w s3 hs
          refine ⟨c, st, s, r, st2, s2, d, reach_at hat, reach_at hat2, hcd, ?_⟩
          intro l r' s' hrun
          letI : Who := Who.main
          obtain ⟨code, args, tys, site⟩ := c
          simp only at hcd; subst hcd
          rw [Equiv.Ops.HeapSite.call_env_err mfM d dc args tys site oP s2 s3 es (.ub w) hdc hs] at hrun
          cases hrun
        · cases h
      · cases h
    · cases h
  · cases h

end Equiv.Whole.ArgvStrEq.ChainPinDeclExamples
