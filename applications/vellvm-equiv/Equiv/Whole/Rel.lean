import Equiv.Whole.Glue
import Equiv.Whole.Entry
import Equiv.Whole.RelInit
import Equiv.Corr.Lower

/-!
# The block lock of `@main` from the simulation lemmas

**Status: proved (no `sorry` in this file).**

`equiv_F0` (`Equiv/Whole/F0.lean`) is `entry_of_F0` + the block lock + `Glue.e1_main0` /
`Glue.e1_main_argc`. This file gives the block lock: a relation `R` between Vellvm's block
configurations and LLVM2Lean's jumps, preserved by one block on each side (`blockLock_of_sim`), and
true at `@main`'s entry (`lock_main0`, `lock_main_argc`).

**`R`.** At a Vellvm configuration `(fr, cur, st)` (entered from `fr`, at block `cur`, state `st`)
and an LLVM2Lean jump `((lb, ρ), s)`:
* `lb` names `cur` (`vblockOf w d lb`, `FuncRel`'s labels);
* **phis.** Vellvm evaluates `cur`'s φ-nodes at block entry, LLVM2Lean at the jump (`jumpB`), so the
  relation is "Vellvm before the φs, LLVM2Lean after them" (the convention of `Glue.BlockLock`):
  Vellvm's φ values `vs` from `fr` exist (`phiVals (locals st) fr …`), and `EnvRel` holds on the
  block's entry scope `sc0` between `addAll (locals st) vs` and `ρ`, at LLVM2Lean's entry context
  `fn.inCtx lb ++ b.params`;
* `Frames`: Vellvm's state is in `@main`'s frame called from `s0` (`RetFrame`), LLVM2Lean's has a
  memory frame, an active function `f` and an activation on top, and no exit handler.

`R` takes its own `PtrMap` (`ι'` in `lock_main_argc`): `argv` is related by a map that sends
Vellvm's `argv` allocation to LLVM2Lean's `argv` block. `BlockLock` only reads its `ι` in `RetRel`,
which does not depend on it (`RetRel_indep`, `blockLock_indep`), so `equiv_F0`'s `ι` is unaffected.
This is why `R` is stated on the unmasked entry scope (as `RelInit.BlockAt` is): `code_sim` needs
`EnvRel` on the whole scope.

**`blockLock_of_sim`.** For a function related by `FuncRel` and checked (`Func.wf`), whose blocks are
in F0 (`blockOkD false none`), every `R`-related pair satisfies `BlockLock`: Vellvm's block is
`VRun_block` (φs, then code), LLVM2Lean's is `fnBody_insts`; `code_sim` relates the code (or UB on
both sides), `term_sim_edge` the terminator: `ret` (with `leaveU_ret_F1` on LLVM2Lean's side), UB,
or a jump, after which `R` holds again at the target (`Scope.jump_scope`, `jump_ctx`, `jump_nodup`
for the scope, context and SSA side conditions, `Edge.wf_ok` for the dominator).

`lock_main0` / `lock_main_argc` are the `hlock` premises of `Glue.e1_main0` / `Glue.e1_main_argc`
under `equiv_F0`'s hypotheses. `lock_main_argc` assumes that Vellvm's `argv` has an allocation
(`hpv`) and LLVM2Lean's no tag (`hpl`).
-/

namespace Equiv.Whole.Rel

open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Fragment (InF0)
open Equiv.Corr (CorrP FuncRel FnWit VDef VBlock findBlock phiIds codeSlots blockOkD)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue
open Equiv.Whole.Scope (vblockOf)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The relation -/

/-- The frame invariants of `@main` (function `f`, called from Vellvm's `s0`): Vellvm's state is in
`@main`'s frame (`RetFrame`); LLVM2Lean's has `@main`'s memory frame, active function and activation
on top, and no exit handler. -/
def Frames (s0 : FusedS) (f : FnId) (st : FusedS) (s : St) : Prop :=
  RetFrame s0 st ∧ (∃ fr frs, s.mem.frames = fr :: frs) ∧ (∃ gs, s.active = f :: gs) ∧
    (∃ x xs, s.acts = x :: xs) ∧ s.atexit.handlers = []

/-- **The block relation** of `@main` (module docstring). -/
def R (ι : PtrMap) (w : FnWit) (d : VDef) (fn : Func) (f : FnId) (s0 : FusedS) :
    BCfgV → (Label × Env) × St → Prop
  | (fr, cur, st), ((lb, ρ), s) =>
    ∃ (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue)),
      fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cur ∧
      w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
      phiVals (locals st) fr vb.blk_phis = some vs ∧
      EnvRel ι sc0 (fn.inCtx lb ++ b.params.toArray) (addAll (locals st) vs) ρ ∧
      Frames s0 f st s

/-! ## Vellvm's block map -/

/-- `ocfg_map` keeps the first block with an id, as `findBlock` does. -/
theorem find_ocfg_map {bs : List VBlock} {bid : block_id} {vb : VBlock}
    (h : findBlock bid bs = some vb) : RM.find bid (ocfg_map bs) = some vb := by
  induction bs with
  | nil => simp [findBlock] at h
  | cons b bs ih =>
    simp only [findBlock, List.find?_cons] at h
    simp only [ocfg_map, List.foldr_cons] at ih ⊢
    have e := Equiv.Sim.RMLaw.find_insert bid b.blk_id b
      (List.foldr (fun b => RM.add b.blk_id b) RM.empty bs)
    refine e.trans ?_
    by_cases hb : b.blk_id = bid
    · simp [hb] at h ⊢; exact h
    · simp [hb] at h ⊢; exact ih h

/-! ## One block -/

/-! ## One block, over a runner predicate

`blockLock_of_sim` (F0, every runner) and `F0fr.blockLockFr_of_sim` (F0fr, runners with the draw
law) share one proof, `blockLockP_of_sim`. It is stated over a runner predicate `P` and takes the
code step as a premise (`CodeSimP`). -/

/-- **`BlockLock` over a runner predicate `P`**: as `Glue.BlockLock`, with the Vellvm step only
over the runners satisfying `P`. `BlockLock` is `P = fun _ => True` (`BlockLockP.toBlockLock`);
`F0fr.BlockLockFr` is `P = DrawLaw` (`F0fr.BlockLockP.toFr`). -/
def BlockLockP (P : ∀ {T O : Type}, Runner T O → Prop) (ι : PtrMap) (bmap : rmap (block dtyp))
    (va : Option ptr) (s0 : FusedS) (body : Label × Env → BMl Ret) (o : Orc)
    (R : BCfgV → (Label × Env) × St → Prop) : BCfgV → Label × Env → St → Prop
  | (fr, cur, st), j, s => ∃ b, RM.find cur bmap = some b ∧
    ((∃ (v : dvalue) (w : Val) (l : List Event) (st' : FusedS) (s' : St),
        (∀ {T O : Type} (r : Runner T O), P r → ∀ (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inr v)) st')) ∧
        RetFrame s0 st' ∧
        (blockStep (body j)).run o s = .ret l (.ok (.inr (.ret w)), s') ∧ L.events l = ({}, none) ∧
        s'.atexit.handlers = [] ∧ RetRel ι v w) ∨
     (∃ (msg : string) (msg' : String) (l : List Event) (s' : St),
        (∀ {T O : Type} (r : Runner T O), P r → ∀ (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (raiseUB msg)) ∧
        (blockStep (body j)).run o s = .ret l (.error (.ub msg'), s') ∧ L.events l = ({}, none)) ∨
     (∃ (tgt : block_id) (st' : FusedS) (j' : Label × Env) (s' : St), R (cur, tgt, st') (j', s') ∧
        (∀ {T O : Type} (r : Runner T O), P r → ∀ (k : block_id ⊕ dvalue → CFGtop T),
          TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inl tgt)) st')) ∧
        (blockStep (body j)).run o s = .ret [] (.ok (.inl j'), s')))

/-- `BlockLockP` at the trivial predicate is `BlockLock`. -/
theorem BlockLockP.toBlockLock {ι bmap va s0 body o R cv j s}
    (h : BlockLockP (fun _ => True) ι bmap va s0 body o R cv j s) :
    BlockLock ι bmap va s0 body o R cv j s := by
  obtain ⟨fr, cur, st⟩ := cv
  obtain ⟨b, hb, ⟨v, w, l, st', s', hV, h2⟩ | ⟨msg, msg', l, s', hV, h2⟩ |
    ⟨tgt, st', j', s', hR, hV, h2⟩⟩ := h
  · exact ⟨b, hb, .inl ⟨v, w, l, st', s', fun r k => hV r trivial k, h2⟩⟩
  · exact ⟨b, hb, .inr (.inl ⟨msg, msg', l, s', fun r k => hV r trivial k, h2⟩)⟩
  · exact ⟨b, hb, .inr (.inr ⟨tgt, st', j', s', hR, fun r k => hV r trivial k, h2⟩)⟩

/-- `BlockLockP` reads its `PtrMap` only in `RetRel`, which does not depend on it. `blockLock_indep`
and `F0fr.blockLockFr_indep` are its instances. -/
theorem blockLockP_indep (P : ∀ {T O : Type}, Runner T O → Prop) (ι ι' : PtrMap)
    (bmap : rmap (block dtyp)) (va : Option ptr) (s0 : FusedS)
    (body : Label × Env → BMl Ret) (o : Orc) (R : BCfgV → (Label × Env) × St → Prop)
    (cv : BCfgV) (j : Label × Env) (s : St) :
    BlockLockP P ι' bmap va s0 body o R cv j s → BlockLockP P ι bmap va s0 body o R cv j s := by
  obtain ⟨fr, cur, st⟩ := cv
  rintro ⟨b, hb, h | h | h⟩
  · obtain ⟨v, w, l, st', s', h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨b, hb, .inl ⟨v, w, l, st', s', h1, h2, h3, h4, h5, RetRel_indep ι' ι v w h6⟩⟩
  · exact ⟨b, hb, .inr (.inl h)⟩
  · exact ⟨b, hb, .inr (.inr h)⟩

/-- `BlockLock` is `BlockLockP` at the trivial predicate (the converse of `toBlockLock`). -/
theorem BlockLockP.ofBlockLock {ι bmap va s0 body o R cv j s}
    (h : BlockLock ι bmap va s0 body o R cv j s) :
    BlockLockP (fun _ => True) ι bmap va s0 body o R cv j s := by
  obtain ⟨fr, cur, st⟩ := cv
  obtain ⟨b, hb, ⟨v, w, l, st', s', hV, h2⟩ | ⟨msg, msg', l, s', hV, h2⟩ |
    ⟨tgt, st', j', s', hR, hV, h2⟩⟩ := h
  · exact ⟨b, hb, .inl ⟨v, w, l, st', s', fun r _ k => hV r k, h2⟩⟩
  · exact ⟨b, hb, .inr (.inl ⟨msg, msg', l, s', fun r _ k => hV r k, h2⟩)⟩
  · exact ⟨b, hb, .inr (.inr ⟨tgt, st', j', s', hR, fun r _ k => hV r k, h2⟩)⟩

/-- `BlockLock` reads its `PtrMap` only in `RetRel`, which does not depend on it
(`blockLockP_indep` at the trivial predicate). -/
theorem blockLock_indep (ι ι' : PtrMap) (bmap : rmap (block dtyp)) (va : Option ptr) (s0 : FusedS)
    (body : Label × Env → BMl Ret) (o : Orc) (R : BCfgV → (Label × Env) × St → Prop)
    (cv : BCfgV) (j : Label × Env) (s : St) :
    BlockLock ι' bmap va s0 body o R cv j s → BlockLock ι bmap va s0 body o R cv j s := fun h =>
  BlockLockP.toBlockLock (blockLockP_indep _ ι ι' bmap va s0 body o R cv j s (BlockLockP.ofBlockLock h))

/-- **The code step over a runner predicate** (the premise of `blockLockP_of_sim`): straight-line
code in the fragment `instrOkD frg none` either reaches the terminator, for the runners satisfying
`P`, with LLVM2Lean's state changed in its choice counters only (`s.setTicks tk`), or raises UB on
both sides. `code_sim` gives it at `P = fun _ => True`, `frg = false`, every `o` (`codeSimP_F0`);
`InstrFr.code_sim_fr` at `P = DrawLaw`, `frg = true`, `o = Orc.zero` (`F0fr.codeSimP_F0fr`). -/
def CodeSimP (P : ∀ {T O : Type}, Runner T O → Prop) (frg : Bool) (ι : PtrMap) (m : Module)
    (f : FnId) (fn : Func) (o : Orc) : Prop :=
  haveI : Who := Who.main
  ∀ {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {c : code dtyp} {is : List Inst}
    (lb : Label) (t : Term) (k : Nat),
    EnvRel ι sc Γ l ρ → Equiv.Corr.CodeRel m sc c is →
    c.all (fun p => Equiv.Corr.instrOkD frg none p.1) = true →
    ((sc ++ codeSlots c).filterMap id).Nodup →
    LLVM2Lean.IR.Inst.wfList m Γ k is = .ok () → ∀ s : St,
    (∃ (l' : Vellvm.Semantics.Handlers.Local.local_env) (ρ' : Env) (tk : FVM.Ticks),
      (∀ {T O : Type} (r : Runner T O), P r → ∀ (va : Option ptr) (kv : Unit → CFGtop T)
          (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code c va) kv) st) (r.run (kv ()) (withLocals st l'))) ∧
      EnvRel ι (sc ++ codeSlots c) (Γ ++ (is.map Inst.resultTy).toArray) l' ρ' ∧
      (blockStep (instsB {} m (Module.call {} m) f fn lb t ρ is)).run o s =
        (blockStep (termB {} m (Module.call {} m) f fn ρ' t)).run o (s.setTicks tk)) ∨
    (∃ (msg : string) (why : String) (tk : FVM.Ticks),
      (∀ {T O : Type} (r : Runner T O), P r → ∀ (va : Option ptr) (kv : Unit → CFGtop T)
          (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code c va) kv) st) (raiseUB msg)) ∧
      (blockStep (instsB {} m (Module.call {} m) f fn lb t ρ is)).run o s =
        .ret [] (.error (.ub why), s.setTicks tk))

/-- `code_sim` (F0) as a `CodeSimP`: every runner, every oracle, no counter change. -/
theorem codeSimP_F0 (ι : PtrMap) (m : Module) (f : FnId) (fn : Func) (o : Orc) :
    CodeSimP (fun _ => True) false ι m f fn o := by
  letI : Who := Who.main
  intro sc Γ l ρ c is lb t k hE hC hF hN hw s
  rcases code_sim (cfg := {}) (call := Module.call {} m) (f := f) (fn := fn) lb t k hE hC hF hN hw
      o s with ⟨l', ρ', hcl, hE', hstep⟩ | ⟨msg, why, hV, hL⟩
  · refine .inl ⟨l', ρ', s.ticks, fun r _ va kv st hst => ?_, hE', ?_⟩
    · exact VRun_code r c va kv st l' (hst ▸ hcl)
    · rw [hstep]; cases s; rfl
  · refine .inr ⟨msg, why, s.ticks, fun r _ va kv st hst => hV r va kv st hst, ?_⟩
    rw [hL]; cases s; rfl

/-- **The block step over a runner predicate.** For `@main` (index `f`, function `fn`, related to
`d` by `FuncRel` with witness `w`, checked, its blocks in `blockOkD frg none`), every pair related
by `R` satisfies `BlockLockP P`, with `R` again after a jump, given the code step `hcs` for `P`
(`CodeSimP`). Vellvm's block is `VRun_phis` then `hcs`'s code; LLVM2Lean's is `fnBody_insts`;
`term_sim_edge` relates the terminator: `ret` (with `leaveU_ret_F1`), UB, or a jump, after which
`R` holds again at the target (`Scope.jump_scope`, `jump_ctx`, `jump_nodup`, `Edge.wf_ok`). -/
theorem blockLockP_of_sim (P : ∀ {T O : Type}, Runner T O → Prop) (frg : Bool) (o : Orc)
    (ι : PtrMap) (m : Module) (w : FnWit) (d : VDef) (f : FnId) (fn : Func)
    (hcs : CodeSimP P frg ι m f fn o)
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hD : d.df_instrs.blks.all (blockOkD frg none) = true) (hret : fn.ty.ret = .int 32)
    (hA : d.df_prototype.dc_param_attrs.1 = [] ∧
      d.df_prototype.dc_param_attrs.2.all List.isEmpty = true ∧
      d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true)
    (va : Option ptr) (s0 : FusedS) :
    ∀ cv j s, R ι w d fn f s0 cv (j, s) →
      BlockLockP P ι (ocfg_map d.df_instrs.blks) va s0 (mainBody m f fn) o
        (R ι w d fn f s0) cv j s := by
  letI : Who := Who.main
  rintro ⟨fr, cur, st⟩ ⟨lb, ρ⟩ s ⟨b, vb, sc0, vs, hb, hvb, hcur, hsc, hφ, hE, hFr⟩
  subst hcur
  -- the block's relation and the checker's facts
  obtain ⟨vb', hvb', sc0', hhead, -, -, hcode, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hok : blockOkD frg none vb = true := List.all_eq_true.1 hD vb hmem
  have hfind : RM.find vb.blk_id (ocfg_map d.df_instrs.blks) = some vb := by
    apply find_ocfg_map
    simp only [Equiv.Whole.Scope.vblockOf, Option.bind_eq_some_iff] at hvb
    obtain ⟨bid, hl, hf⟩ := hvb
    have hid : vb.blk_id = bid := by simpa [findBlock] using List.find?_some hf
    rw [hid]; exact hf
  have hokc : vb.blk_code.all (fun p => Equiv.Corr.instrOkD frg none p.1) = true := by
    simp only [blockOkD, Bool.and_eq_true, List.all_eq_true] at hok ⊢
    intro x hx; exact (hok.1.2 x hx).1
  have hN := Equiv.Whole.Scope.scope_nodup hR hW hsc
  have hbody : mainBody m f fn (lb, ρ) =
      instsB {} m (Module.call {} m) f fn lb b.term ρ b.insts :=
    Equiv.Sim.L.fnBody_insts hb ρ
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD p.1.2) = true := by
    intro v hv
    have h := Equiv.Corr.phis_of_blockOk (List.all_eq_true.1 hD v hv)
    rw [List.all_eq_true] at h ⊢
    intro x hx; exact h x hx
  have hva := hR.va
  have hpa := hR.paramAttrs_empty hA.2.1
  have hra := hR.retAttrs_empty hA.1
  have hpa' : fn.paramAttrs.all (· == {}) = true := by simpa [List.all_eq_true] using hpa
  have hnr : fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hA.2.2)
  have hokt : Equiv.Corr.termOkD false vb.blk_term.1.2 = true := by
    simp only [blockOkD, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hctx : fn.endCtx lb =
      (fn.inCtx lb ++ b.params.toArray) ++ (b.insts.map Inst.resultTy).toArray := by
    rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]; simp [LLVM2Lean.IR.Block.ctx, Array.append_assoc]
  obtain ⟨hRF, ⟨fr0, frs, hfr⟩, ⟨gs, hac⟩, ⟨x0, xs, hxs⟩, hat0⟩ := hFr
  refine ⟨vb, hfind, ?_⟩
  rw [hbody]
  -- Vellvm's φs, then the code (`hcs`, for the runners satisfying `P`)
  rcases hcs lb b.term 0 hE hcode hokc hN hfacts.insts s with
    ⟨l', ρ', tk, hcV, hE', hstep⟩ | ⟨msg, why, tk, hcV, hL⟩
  · rw [hstep]
    have hE'' : Equiv.Sim.Instr.EnvRel ι (sc0' ++ codeSlots vb.blk_code) (fn.endCtx lb) l' ρ' := by
      rw [hctx]; exact hE'
    have hVb : ∀ {T O : Type} (r : Runner T O), P r → ∀ (k : block_id ⊕ dvalue → CFGtop T),
        TauTo (r.run (ITree.bind (denote_block vb fr va) k) st)
          (r.run (ITree.bind (denote_terminator vb.blk_term) k) (withLocals st l')) := by
      intro T O r hDr k
      rw [denote_block_eq, bind_bind]
      refine (VRun_phis r fr _ _ st vs hφ).trans ?_
      rw [bind_bind]
      have := hcV r hDr va (fun _ => ITree.bind (denote_terminator vb.blk_term) k)
        (withLocals st (addAll (locals st) vs)) (by simp)
      simpa using this
    rcases Equiv.Sim.Term.term_sim_edge (cfg := {}) (call := Module.call {} m) (f := f)
        (iid := vb.blk_term.1.1) (md := vb.blk_term.2) hE'' hterm hokt hφall hra hfacts.term
        o (s.setTicks tk) with
      ⟨dt, v, x, hty, hv, hV, hL⟩ | ⟨msg, why, hV, hL⟩ |
      ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV, hL, hφ', hEnv, hedge⟩
    · -- ret
      obtain ⟨s', hlv, -, -, -, -, hax⟩ := Equiv.Sim.L.leaveU_ret_F1 (fn := fn) (o := o)
        (ρ := ρ') (v := x) (s := s.setTicks tk) hva hnr hpa' hra hfr hac hxs
      have hdt : dt = .DTYPE_Base (.DTYPE_I 32) :=
        Equiv.Sim.Instr.TyRel.inj' hty (Equiv.Bridge.TyRel.int 32) (by rw [hret]; rfl)
      subst hdt
      refine .inl ⟨v, x, [], withLocals st l', s', fun r hDr k => (hVb r hDr k).trans (hV r k _ rfl),
        hRF, ?_, rfl, by rw [hax]; exact hat0, hv⟩
      rw [hL]
      simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
      rw [run_bind_ret hlv]; rfl
    · -- UB in the terminator
      exact .inr (.inl ⟨msg, why, [], s.setTicks tk, fun r hDr k => (hVb r hDr k).trans (hV r k _ rfl),
        hL, rfl⟩)
    · -- jump
      obtain ⟨tt, htt, hne, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
      have htt' : fn.blocks[jj.target]? = some tt := htt
      rw [htb] at htt'; cases htt'
      have hvbt : Equiv.Whole.Scope.vblockOf w d jj.target = some vbt := by simp [Equiv.Whole.Scope.vblockOf, hlab, hft]
      have hid : vbt.blk_id = tgt := by simpa [findBlock] using List.find?_some hft
      obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hp hdom
      rw [hvbt] at hvb2; cases hvb2
      obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
      rw [hvbt] at hvb3; cases hvb3
      simp only [hne, ↓reduceIte] at hhead3
      obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
      have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hp hdom
      have hEj := hEnv hpp hnd
      rw [Equiv.Whole.Scope.jump_ctx hW htb hp hdom] at hEj
      refine .inr (.inr ⟨tgt, withLocals st l', (jj.target, ρ''), s.setTicks tk, ?_,
        fun r hDr k => (hVb r hDr k).trans (hV r k _ rfl), hL⟩)
      exact ⟨tb, vbt, _, vs', htb, hvbt, hid, hsc2, by simpa using hφ', hEj,
        hRF, ⟨fr0, frs, hfr⟩, ⟨gs, hac⟩, ⟨x0, xs, hxs⟩, hat0⟩
  · -- UB in the code
    refine .inr (.inl ⟨msg, why, [], s.setTicks tk, fun r hDr k => ?_, hL, rfl⟩)
    rw [denote_block_eq, bind_bind]
    refine (VRun_phis r fr _ _ st vs hφ).trans ?_
    rw [bind_bind]
    exact hcV r hDr va _ _ (by simp)

/-- **The block step.** For `@main` (index `f`, function `fn`, related to `d` by `FuncRel` with
witness `w`, checked, its blocks in F0), every pair related by `R` satisfies `BlockLock`, with `R`
again after a jump: `blockLockP_of_sim` at the trivial runner predicate, with `code_sim`
(`codeSimP_F0`). -/
theorem blockLock_of_sim (ι : PtrMap) (m : Module) (w : FnWit) (d : VDef) (f : FnId) (fn : Func)
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hD : d.df_instrs.blks.all (blockOkD false none) = true) (hret : fn.ty.ret = .int 32)
    (hA : d.df_prototype.dc_param_attrs.1 = [] ∧
      d.df_prototype.dc_param_attrs.2.all List.isEmpty = true ∧
      d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true)
    (va : Option ptr) (s0 : FusedS) (o : Orc) :
    ∀ cv j s, R ι w d fn f s0 cv (j, s) →
      BlockLock ι (ocfg_map d.df_instrs.blks) va s0 (mainBody m f fn) o (R ι w d fn f s0) cv j s :=
  fun cv j s h => BlockLockP.toBlockLock
    (blockLockP_of_sim (fun _ => True) false o ι m w d f fn (codeSimP_F0 ι m f fn o) hR hW hD hret
      hA va s0 cv j s h)

/-! ## The locks of `equiv_F0` -/

/-- What `CorrP` and `f0frD? fr` give for `@main`: its witness, `FuncRel`, `Func.wf` and the blocks
in `blockOkD fr none`. One proof for F0 (`main_facts`, `fr = false`) and F0fr (`F0fr.main_facts`,
`fr = true`). -/
theorem main_factsD (fr : Bool) (p : Equiv.Fragment.Prog) (m : Module)
    (hD : Equiv.Corr.f0frD? fr (Equiv.Corr.lower p) = true) (hc : CorrP p m)
    (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df]) (hf : m.funcs[f]? = some fn) :
    ∃ w, FuncRel m w df fn ∧ Func.wf m fn = .ok () ∧
      df.df_instrs.blks.all (blockOkD fr none) = true := by
  obtain ⟨ws, hC⟩ := hc.1
  obtain ⟨d, w, hd, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hdefs] at hd
  have e : d = df := by
    cases f with
    | zero => simpa using hd.symm
    | succ k => simp at hd
  subst e
  refine ⟨w, hR, hW, ?_⟩
  unfold Equiv.Corr.f0frD? at hD
  simp only [Bool.and_eq_true, List.all_eq_true, hdefs, List.mem_singleton, forall_eq] at hD
  have := hD.1.2
  simp only [Equiv.Corr.defOkD, Bool.and_eq_true] at this
  exact this.2

/-- `@main`'s definition in `f0frD? fr` has no return or parameter attribute (`defOkD`). One proof
for F0 and F0fr. -/
theorem main_noAttrsD (fr : Bool) (p : Equiv.Fragment.Prog)
    (hD : Equiv.Corr.f0frD? fr (Equiv.Corr.lower p) = true) (df : definition dtyp (cfg dtyp))
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df]) :
    df.df_prototype.dc_param_attrs.1 = [] ∧
      df.df_prototype.dc_param_attrs.2.all List.isEmpty = true ∧
      df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
  unfold Equiv.Corr.f0frD? at hD
  simp only [Bool.and_eq_true, List.all_eq_true, hdefs, List.mem_singleton, forall_eq] at hD
  have := hD.1.2
  simp only [Equiv.Corr.defOkD, Bool.and_eq_true, List.isEmpty_iff] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2⟩

/-- What `CorrP` and F0 give for `@main`: its witness, `FuncRel`, `Func.wf` and the blocks in F0
(`main_factsD` at `fr = false`). -/
theorem main_facts (p : Equiv.Fragment.Prog) (m : Module) (hp : InF0 p) (hc : CorrP p m)
    (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df]) (hf : m.funcs[f]? = some fn) :
    ∃ w, FuncRel m w df fn ∧ Func.wf m fn = .ok () ∧
      df.df_instrs.blks.all (blockOkD false none) = true :=
  main_factsD false p m (Equiv.Corr.lower_F0 p hp) hc df f fn hdefs hf

/-- `@main`'s definition in F0 has no return or parameter attribute (`main_noAttrsD`). -/
theorem main_noAttrs (p : Equiv.Fragment.Prog) (hp : InF0 p) (df : definition dtyp (cfg dtyp))
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df]) :
    df.df_prototype.dc_param_attrs.1 = [] ∧
      df.df_prototype.dc_param_attrs.2.all List.isEmpty = true ∧
      df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true :=
  main_noAttrsD false p (Equiv.Corr.lower_F0 p hp) df hdefs

/-- `R` at `@main`'s entry block, from the entry facts (`RelInit.entry_block`): no φ-node, the
arguments' scope, the frames. -/
theorem R_entry (ι : PtrMap) {m : Module} {w : FnWit} {d : VDef} {fn : Func} (f : FnId)
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) (s0 st : FusedS) (ρ : Env) (s : St)
    (hE : EnvRel ι (d.df_args.map some) fn.ty.params.toArray (locals st) ρ)
    (hFr : Frames s0 f st s) :
    R ι w d fn f s0 (d.df_instrs.init, d.df_instrs.init, st) ((0, ρ), s) := by
  obtain ⟨b, vb, hb, hvb, hid, -, hphi, -, -, hpar, hin, -, hsc⟩ :=
    Equiv.Whole.RelInit.entry_block hR hW
  refine ⟨b, vb, _, [], hb, hvb, hid, hsc, by rw [hphi]; rfl, ?_, hFr⟩
  rw [hin, hpar]; simpa [addAll] using hE

/-- `@main`'s LLVM2Lean frames after `enterSt`. -/
theorem frames_enter [Who] (s0 st : FusedS) (f : FnId) (a : FnAttrs) (s1 : St)
    (hv : RetFrame s0 st) (hh : s1.atexit.handlers = []) :
    Frames s0 f st (enterSt {} f a s1) := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := Equiv.Sim.L.enterSt_frame (cfg := {}) (f := f) a s1
  exact ⟨hv, ⟨fr, _, hfr⟩, ⟨_, hac⟩, ⟨_, _, hxs⟩, by rw [hat]; exact hh⟩

/-- The lock for `i32 main()`: the `hlock` premise of `Glue.e1_main0`. -/
theorem lock_main0 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF0 p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df])
    (_hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (s0 : FusedS) (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callStV s0 σ2 [])
          ((0, #[]), haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLock ι (ocfg_map (blks (df_instrs df))) (some va) s0 (mainBody m f fn) o R cv j s := by
  intro o s0 σ2 va f' s1 _ _ hh _ hσ
  letI : Who := Who.main
  obtain ⟨w, hR, hW, hD⟩ := main_facts p m hp hc df f fn hdefs hf
  have hret : fn.ty.ret = .int 32 := by rw [hty]
  refine ⟨R ι w df fn f s0, ?_, fun cv j s h =>
    blockLock_of_sim ι m w df f fn hR hW hD hret (main_noAttrs p hp df hdefs) (some va) s0 o cv j s h⟩
  refine R_entry ι f hR hW s0 _ _ _ ?_ (frames_enter s0 _ f _ s1 ⟨⟨f', hσ⟩, rfl⟩ hh)
  rw [hargs, hty]; exact EnvRel.nil ι _

/-- The map relating `argv`: Vellvm's allocation `aid` goes to LLVM2Lean's block of `pl`, based so
that the offsets agree. -/
def argvMap (aid : N) (a : Z) (pl : Ptr) : PtrMap :=
  ⟨fun x => if x = aid then some (pl.blk, Z.ofInt (a.toInt - pl.off.toInt)) else none⟩

theorem ptrRel_argv (a : Z) (aid : N) (pl : Ptr) (hpl : pl.tags = []) :
    Equiv.Bridge.PtrRel (argvMap aid a pl) (a, some [aid]) (.val pl) := by
  have h := Equiv.Bridge.PtrRel.alloc (ι := argvMap aid a pl) a aid pl.blk
    (Z.ofInt (a.toInt - pl.off.toInt)) (by simp [argvMap])
  have e : (⟨pl.blk, BitVec.ofInt 64 (a.toInt - (Z.ofInt (a.toInt - pl.off.toInt)).toInt), []⟩ : Ptr) = pl := by
    obtain ⟨b, off, tags⟩ := pl
    simp only at hpl; subst hpl
    simp only [Z.toInt_ofInt, Int.sub_sub_self, BitVec.ofInt_toInt]
  rw [e] at h; exact h

/-- The lock for `i32 main(i32, ptr)` (`argc = 1`): the `hlock` premise of `Glue.e1_main_argc`,
with `hpv`/`hpl`: Vellvm's `argv` has one allocation, LLVM2Lean's `argv`
pointer no tag. `R` relates `argv` with its own map `ι'` (`argvMap`). -/
theorem lock_main_argc (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF0 p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df])
    (_hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    ∀ (o : Orc) (s0 : FusedS) (pv : ptr) (pl : Ptr) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callSt s0 df (mainArgs pv))
          ((0, #[.int 32 (.val 1), .ptr (.val pl)]),
            haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLock ι (ocfg_map (blks (df_instrs df))) (some (callVa s0)) s0 (mainBody m f fn) o R cv j s := by
  intro o s0 pv pl s1 _ _ hh _ _ ⟨a, aid, hpv⟩ hpl
  letI : Who := Who.main
  obtain ⟨w, hR, hW, hD⟩ := main_facts p m hp hc df f fn hdefs hf
  have hret : fn.ty.ret = .int 32 := by rw [hty]
  obtain ⟨x0, x1, hargs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
    match h : df_args df, hlen with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  let ι' := argvMap aid a pl
  refine ⟨R ι' w df fn f s0, ?_, fun cv j s h =>
    blockLock_indep ι ι' _ _ s0 _ o _ cv j s
      (blockLock_of_sim ι' m w df f fn hR hW hD hret (main_noAttrs p hp df hdefs) _ s0 o cv j s h)⟩
  refine R_entry ι' f hR hW s0 _ _ _ ?_ (frames_enter s0 _ f _ s1 ⟨⟨_, rfl⟩, rfl⟩ hh)
  rw [Equiv.Whole.RelInit.locals_callSt_main s0 df pv hargs, hargs, hty]
  refine ⟨rfl, rfl, fun lvl x hx => ?_⟩
  match lvl, hx with
  | 0, hx =>
    simp at hx; subst hx
    exact ⟨_, _, _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl, _, TyRel.int 32,
      Equiv.Whole.RelInit.valRel_argc ι'⟩
  | 1, hx =>
    obtain rfl : x1 = x := by simpa using hx
    have hne : x0 ≠ x1 := by
      have hnd := hR.defsNodup
      rw [hargs] at hnd
      intro e; subst e
      simp [List.nodup_cons] at hnd
    refine ⟨DVALUE_Base (DVALUE_Pointer pv), _, _, ?_, rfl, rfl, _, TyRel.ptr, ?_⟩
    · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hne, Equiv.Sim.RMLaw.lookup_add_eq]
    · rw [hpv]; exact .ptr _ _ (ptrRel_argv a aid pl hpl)
  | n+2, hx => simp at hx


/-- `R` reads no oracle counter of the LLVM2Lean state: it is preserved by `setTicks`
(the `TicksOnly` step of the float `code_sim`). `Frames` reads `mem.frames`,
`active`, `acts` and `atexit` only, which `setTicks` leaves unchanged by `rfl`. -/
theorem R_setTicks (ι : PtrMap) (w : FnWit) (d : VDef) (fn : Func) (f : FnId) (s0 : FusedS)
    (c : BCfgV) (lb : Label) (ρ : Env) (s : St) (t : Ticks)
    (h : R ι w d fn f s0 c ((lb, ρ), s)) : R ι w d fn f s0 c ((lb, ρ), HasTicks.setTicks s t) := by
  obtain ⟨fr, cur, st⟩ := c
  exact h

end Equiv.Whole.Rel
