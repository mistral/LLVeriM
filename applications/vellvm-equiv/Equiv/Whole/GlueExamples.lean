import Equiv.Whole.Glue
import Equiv.Sim.VExamples
import Equiv.Sim.LExamples
import Equiv.Corr.FragmentExamples

/-!
# Examples of the glue

`e1_main0` on real programs, and two mutations where its premise `hlock` cannot be discharged:

* `e1_ret42`: `define i32 @main() { ret i32 42 }` on both sides, `E1` proved with a concrete
  relation `R` (one configuration, the `ret` case of `BlockLock`).
* `e1_inf`: `entry: br label %h; h: br label %h`, `E1` proved with a two-configuration `R` (the jump
  case of `BlockLock` at every block); `lockstep_body` takes its `.div` branch.
* `e1_loop10`: `loop10.ll`, a `phi` loop summing `0..9`, `E1` with a relation indexed by the
  iteration (the jump case of `BlockLock` ten times, then the `ret` case); returns 45 on both sides.
* `e1_poisonBr`: `poison_br.ll` (`add nsw` overflow, `icmp` on poison, `br` on poison), `E1` with UB
  on both sides (the UB case of `BlockLock` at the entry block).
* `no_hlock_ret43`: Vellvm's `ret i32 42` against LLVM2Lean's `ret i32 43`. `RetRel` fails, and
  since Vellvm's block result is unique (`TauTo_ret_det`), no `R` satisfies `BlockLock` at the entry.
* `no_hlock_unreach`: Vellvm's `ret i32 42` against LLVM2Lean's `unreachable`, UB on one side only:
  neither the `ret`, the UB nor the jump case of `BlockLock` holds (`TauTo_ret_vis`).

The `TauTo` determinism lemmas (`TauTo_det` and corollaries) are general.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap)
open Equiv.Whole Equiv.Whole.Glue

namespace Equiv.Whole.GlueExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 100000

open Equiv.Sim.L.Examples (ret42)
abbrev retP := Equiv.Sim.Examples.ret1
/-- `ret42`'s `@main` after conversion (`conv_ret1`). -/
def retD : definition dtyp (cfg dtyp) :=
  {
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32),
                                EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D4)))),
                          []),
                      blk_comments := none }],
                args := [] } }

theorem retD_eq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS retP)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations := [], m_definitions := [retD] } := by
  exact Equiv.Sim.Examples.conv_ret1

theorem e1_ret42 (ι : PtrMap) (file : String) : E1 ι retP ret42 file := by
  refine e1_main0 ι retP ret42 file _ retD retD_eq rfl rfl rfl rfl (by decide +kernel) rfl rfl rfl rfl rfl
    0 ret42.f0 (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ?_
  intro o s0 σ2 va f' s1 _ _ hh1 ha1 hf'
  letI : Who := Who.main
  obtain ⟨m', hp⟩ : ∃ m', (enterSt {} 0 (ret42.f0.attrs.meet {}) s1).mem.popFrame = .ok m' := by
    simp [enterSt, pushMem, Mem.popFrame]
  refine ⟨fun cv x => cv = (Anon 0, Anon 0, callStV s0 σ2 []) ∧
      x = ((0, #[]), enterSt {} 0 (ret42.f0.attrs.meet {}) s1), ⟨rfl, rfl⟩, ?_⟩
  rintro cv j s ⟨rfl, hx⟩
  cases hx
  refine ⟨_, by simp only [retD, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl, .inl ⟨DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 42),
    .int 32 (.val 42), [], callStV s0 σ2 [],
    ((StG.setMem (enterSt {} 0 (ret42.f0.attrs.meet {}) s1) m').setActive
      (StG.setMem (enterSt {} 0 (ret42.f0.attrs.meet {}) s1) m').active.tail).setActs
      (StG.setMem (enterSt {} 0 (ret42.f0.attrs.meet {}) s1) m').acts.tail, ?_, ⟨⟨f', hf'⟩, rfl⟩, ?_, rfl, ?_, ?_⟩⟩
  · intro T O r k
    refine (VRun_block r _ _ _ k _ [] _ rfl rfl).trans ?_
    exact VRun_term_ret r _ _ _ _ k _ _ rfl
  · unfold mainBody
    rw [Equiv.Sim.L.fnBody_insts (fn := ret42.f0) (b := ret42.f0.blocks[0]) rfl]
    exact Equiv.Sim.L.run_blockStep_ret rfl (Equiv.Sim.L.run_leaveU_ret rfl rfl rfl rfl rfl hp)
  · exact hh1
  · exact (Equiv.Bridge.ValRel.int_iff _ _).2 (by decide)


ll_def ret43 "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  ret i32 43
}
"

ll_def unreach "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  unreachable
}
"

ll_def infM "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  br label %h
h:
  br label %h
}
"


/-! ### Determinism of `TauTo` towards a final tree -/
section Det
variable {E : Type → Type} {A : Type}

theorem tau_ne_ret (t : itree E A) (a : A) : Tau t ≠ Ret a := fun h => by
  have := congrArg observe h; simp at this

theorem tau_ne_vis {X : Type} (t : itree E A) (e : E X) (k : X → itree E A) : Tau t ≠ Vis e k := fun h => by
  have := congrArg observe h; simp at this

theorem ret_ne_vis {X : Type} (a : A) (e : E X) (k : X → itree E A) : Ret a ≠ Vis e k := fun h => by
  have := congrArg observe h; simp at this

theorem ret_inj' {a b : A} (h : (Ret a : itree E A) = Ret b) : a = b := by
  have := congrArg observe h; simpa using this

theorem tau_inj' {t u : itree E A} (h : Tau t = Tau u) : t = u := by
  have := congrArg observe h; simpa using this

theorem TauTo_tau_inv {x t v : itree E A} (h : TauTo x v) (hx : x = Tau t) : v = Tau t ∨ TauTo t v := by
  cases h with
  | refl => exact .inl hx
  | tau h' => exact .inr (tau_inj' hx ▸ h')

/-- A tree reaches at most one final tree that is not a `Tau`: two `TauTo`s from `t` to trees
that start with no `Tau` end at the same tree. -/
theorem TauTo_det {t u v : itree E A} (h1 : TauTo t u) (h2 : TauTo t v)
    (hu : ∀ w, u ≠ Tau w) (hv : ∀ w, v ≠ Tau w) : u = v := by
  induction h1 with
  | refl t => cases h2 with
    | refl => rfl
    | tau _ => exact absurd rfl (hu _)
  | tau _ ih =>
    rcases TauTo_tau_inv h2 rfl with e | h
    · exact absurd e (hv _)
    · exact ih h hu

theorem ret_ne_tau (a : A) (w : itree E A) : Ret a ≠ Tau w := fun h => tau_ne_ret _ _ h.symm
theorem vis_ne_tau {X : Type} (e : E X) (k : X → itree E A) (w : itree E A) : Vis e k ≠ Tau w :=
  fun h => tau_ne_vis _ _ _ h.symm

theorem TauTo_ret_det {t : itree E A} {a b : A} (h1 : TauTo t (Ret a)) (h2 : TauTo t (Ret b)) : a = b :=
  ret_inj' (TauTo_det h1 h2 (ret_ne_tau _) (ret_ne_tau _))

theorem TauTo_ret_vis {t : itree E A} {a : A} {X : Type} {e : E X} {k : X → itree E A}
    (h1 : TauTo t (Ret a)) (h2 : TauTo t (Vis e k)) : False :=
  ret_ne_vis _ _ _ (TauTo_det h1 h2 (ret_ne_tau _) (vis_ne_tau _ _))
end Det

theorem raiseUB_vis {T : Type} (m : string) : ∃ (X : Type) (e : MCFGEbot X) (k : X → MCFGbot T),
    (raiseUB m : MCFGbot T) = Vis e k := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact ⟨_, _, _, rfl⟩

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal in
/-- `define i32 @main() { entry: br label %h  h: br label %h }`, Vellvm's AST. -/
def infP : Vellvm.Semantics.TopLevel.ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := raw_id.Name (string.ofString "main"),
                       dc_type := typ.TYPE_Function (typ.TYPE_I 32) [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({ blk_id := raw_id.Name (string.ofString "entry"), blk_phis := [], blk_code := [],
                     blk_term := ((instr_id.IVoid 0, terminator.TERM_Br_1 (raw_id.Name (string.ofString "h"))), []),
                     blk_comments := none },
       [{ blk_id := raw_id.Name (string.ofString "h"), blk_phis := [], blk_code := [],
          blk_term := ((instr_id.IVoid 1, terminator.TERM_Br_1 (raw_id.Name (string.ofString "h"))), []),
          blk_comments := none }]) }]

def infE : block dtyp :=
  { blk_id := Name (string.ofString "entry"), blk_phis := [], blk_code := [],
    blk_term := ((IVoid 0, TERM_Br_1 (Name (string.ofString "h"))), []), blk_comments := none }
def infH : block dtyp :=
  { blk_id := Name (string.ofString "h"), blk_phis := [], blk_code := [],
    blk_term := ((IVoid 1, TERM_Br_1 (Name (string.ofString "h"))), []), blk_comments := none }
def infD : definition dtyp (cfg dtyp) :=
  { df_prototype :=
      { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
        dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
    df_args := [],
    df_instrs := { init := Name (string.ofString "entry"), blks := [infE, infH], args := [] } }

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal in
theorem infD_eq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS infP)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations := [], m_definitions := [infD] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, infP, infD, infE, infH, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of,
    target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of]

theorem infM_body (l : Label) (hl : l = 0 ∨ l = 1) : mainBody infM 0 infM.f0 (l, #[]) = (haveI : Who := Who.main; jump 1 #[]) := by
  letI : Who := Who.main
  unfold mainBody
  rcases hl with rfl | rfl
  · rw [Equiv.Sim.L.fnBody_insts (fn := infM.f0) (b := infM.f0.blocks[0]) rfl]
    simp [instsB, termB, jumpB, Func.block?, Opd.evalList, Env.jump, liftM, monadLift, MonadLift.monadLift]
  · rw [Equiv.Sim.L.fnBody_insts (fn := infM.f0) (b := infM.f0.blocks[1]) rfl]
    simp [instsB, termB, jumpB, Func.block?, Opd.evalList, Env.jump, liftM, monadLift, MonadLift.monadLift]

/-- **G2, a loop**: `entry: br label %h; h: br label %h`, through `e1_main0`. BlockLock's jump
case holds at every block, so `lockstep` takes the `.div` branch on both sides. -/
theorem e1_inf (ι : PtrMap) (file : String) : E1 ι infP infM file := by
  refine e1_main0 ι infP infM file _ infD infD_eq rfl rfl rfl rfl (by decide +kernel) rfl rfl rfl rfl rfl
    0 infM.f0 (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ?_
  intro o s0 σ2 va f' s1 _ _ _ _ _
  letI : Who := Who.main
  let st := callStV s0 σ2 []
  let sL := enterSt {} 0 (infM.f0.attrs.meet {}) s1
  refine ⟨fun cv x => ((cv.2.1 = Name (string.ofString "entry") ∧ x.1 = (0, #[])) ∨
      (cv.2.1 = Name (string.ofString "h") ∧ x.1 = (1, #[]))) ∧ cv.2.2 = st ∧ x.2 = sL,
    ⟨.inl ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨fr, cur, st'⟩ ⟨l, ρ⟩ s ⟨hc, h2, h3⟩
  simp only at h2 h3
  subst h2 h3
  rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> simp only [Prod.mk.injEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj
  · refine ⟨infE, by simp only [infD, infE, infH, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl, .inr (.inr
      ⟨Name (string.ofString "h"), st, (1, #[]), sL, ⟨.inr ⟨rfl, rfl⟩, rfl, rfl⟩, ?_, ?_⟩)⟩
    · intro T O r k
      refine (VRun_block r _ _ _ k _ [] _ rfl rfl).trans (TauTo.of_eq ?_)
      exact VRun_term_br1 r _ _ _ k _
    · rw [infM_body 0 (.inl rfl), blockStep_jump]; rfl
  · refine ⟨infH, by simp only [infD, infE, infH, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl, .inr (.inr
      ⟨Name (string.ofString "h"), st, (1, #[]), sL, ⟨.inr ⟨rfl, rfl⟩, rfl, rfl⟩, ?_, ?_⟩)⟩
    · intro T O r k
      refine (VRun_block r _ _ _ k _ [] _ rfl rfl).trans (TauTo.of_eq ?_)
      exact VRun_term_br1 r _ _ _ k _
    · rw [infM_body 1 (.inr rfl), blockStep_jump]; rfl

/-! ### Mutations: no relation `R` can make `BlockLock` hold -/

/-- A context for `VRunner` when the block makes no call. -/
def noCtx : CallE ~> CFGtop := fun _ => ITree.spin

/-- If Vellvm's block returns `v0` and LLVM2Lean's returns `w0` with `¬ RetRel v0 w0`,
`BlockLock` fails at that configuration, whatever `R` is. -/
theorem not_lock_ret {ι : PtrMap} {bmap : rmap (block dtyp)} {va : Option ptr} {s0 : FusedS}
    {body : Label × Env → BMl Ret} {o : Orc} {R : BCfgV → (Label × Env) × St → Prop}
    {fr cur : block_id} {st : FusedS} {j : Label × Env} {s : St} {b : block dtyp}
    (hb : RM.find cur bmap = some b) (v0 : dvalue) (st0 : FusedS)
    (hV0 : ∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T),
      TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inr v0)) st0))
    (w0 : Val) (s0' : St) (hL0 : (blockStep (body j)).run o s = .ret [] (.ok (.inr (.ret w0)), s0'))
    (hne : ¬ RetRel ι v0 w0) : ¬ BlockLock ι bmap va s0 body o R (fr, cur, st) j s := by
  rintro ⟨b', hb', h⟩
  rw [hb] at hb'; cases hb'
  rcases h with ⟨v, w, l, st', s', hV, _, hL, _, _, hR⟩ | ⟨_, _, l, s', _, hL, _⟩ | ⟨_, _, _, s', _, _, hL⟩
  · rw [hL0] at hL
    cases hL
    have h1 := hV (VRunner noCtx (block_id ⊕ dvalue)) Ret
    have h2 := hV0 (VRunner noCtx (block_id ⊕ dvalue)) Ret
    simp only [VRunner, VRun_ret] at h1 h2
    cases TauTo_ret_det h1 h2
    exact hne hR
  · rw [hL0] at hL; cases hL
  · rw [hL0] at hL; cases hL

/-- If Vellvm's block returns and LLVM2Lean's raises UB, `BlockLock` fails, whatever `R` is. -/
theorem not_lock_ub_L {ι : PtrMap} {bmap : rmap (block dtyp)} {va : Option ptr} {s0 : FusedS}
    {body : Label × Env → BMl Ret} {o : Orc} {R : BCfgV → (Label × Env) × St → Prop}
    {fr cur : block_id} {st : FusedS} {j : Label × Env} {s : St} {b : block dtyp}
    (hb : RM.find cur bmap = some b) (v0 : dvalue) (st0 : FusedS)
    (hV0 : ∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T),
      TauTo (r.run (ITree.bind (denote_block b fr va) k) st) (r.run (k (.inr v0)) st0))
    (msg : String) (s0' : St) (hL0 : (blockStep (body j)).run o s = .ret [] (.error (.ub msg), s0')) :
    ¬ BlockLock ι bmap va s0 body o R (fr, cur, st) j s := by
  rintro ⟨b', hb', h⟩
  rw [hb] at hb'; cases hb'
  rcases h with ⟨_, _, _, _, _, _, _, hL, _⟩ | ⟨m, _, _, _, hV, _, _⟩ | ⟨_, _, _, s', _, _, hL⟩
  · rw [hL0] at hL; cases hL
  · have h1 := hV (VRunner noCtx (block_id ⊕ dvalue)) Ret
    have h2 := hV0 (VRunner noCtx (block_id ⊕ dvalue)) Ret
    simp only [VRunner, VRun_ret] at h1 h2
    obtain ⟨X, e, k, hk⟩ := raiseUB_vis (T := FusedS × (block_id ⊕ dvalue)) m
    rw [hk] at h1
    exact TauTo_ret_vis h2 h1
  · rw [hL0] at hL; cases hL

/-- Vellvm's `ret i32 42` block returns `42`, under any runner. -/
theorem retD_block {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (fr : block_id)
    (va : Option ptr) (st : FusedS) :
    TauTo (r.run (ITree.bind (denote_block (retD.df_instrs.blks.head!) fr va) k) st)
      (r.run (k (.inr (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 42)))) st) :=
  (VRun_block r _ _ _ k _ [] _ rfl rfl).trans (VRun_term_ret r _ _ _ _ k _ _ rfl)

/-- **G2, mutation 1**: Vellvm's `ret i32 42` against LLVM2Lean's `ret i32 43`. At `@main`'s
entry, no relation `R` satisfies `BlockLock`, so `e1_main0` cannot prove `E1 retP ret43`. -/
theorem no_lock_ret43 (ι : PtrMap) (o : Orc) (s0 st : FusedS) (fr : block_id) (va : ptr) (s1 : St)
    (R : BCfgV → (Label × Env) × St → Prop) :
    haveI : Who := Who.main
    ¬ BlockLock ι (ocfg_map (blks (df_instrs retD))) (some va) s0 (mainBody ret43 0 ret43.f0) o R
      (fr, init (df_instrs retD), st) (0, #[]) (enterSt {} 0 (ret43.f0.attrs.meet {}) s1) := by
  letI : Who := Who.main
  obtain ⟨m', hp⟩ : ∃ m', (enterSt {} 0 (ret43.f0.attrs.meet {}) s1).mem.popFrame = .ok m' := by
    simp [enterSt, pushMem, Mem.popFrame]
  refine not_lock_ret (b := retD.df_instrs.blks.head!)
    (by simp only [retD, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl) _ st
    (fun r k => retD_block r k fr _ st) (.int 32 (.val 43))
    (((StG.setMem (enterSt {} 0 (ret43.f0.attrs.meet {}) s1) m').setActive
      (StG.setMem (enterSt {} 0 (ret43.f0.attrs.meet {}) s1) m').active.tail).setActs
      (StG.setMem (enterSt {} 0 (ret43.f0.attrs.meet {}) s1) m').acts.tail) ?_ ?_
  · unfold mainBody
    rw [Equiv.Sim.L.fnBody_insts (fn := ret43.f0) (b := ret43.f0.blocks[0]) rfl]
    exact Equiv.Sim.L.run_blockStep_ret rfl (Equiv.Sim.L.run_leaveU_ret rfl rfl rfl rfl rfl hp)
  · rw [RetRel, Equiv.Bridge.ValRel.int_iff]; decide

/-- **G2, mutation 2**: Vellvm's `ret i32 42` against LLVM2Lean's `unreachable` (UB on one side
only). No relation `R` satisfies `BlockLock` at `@main`'s entry. -/
theorem no_lock_unreach (ι : PtrMap) (o : Orc) (s0 st : FusedS) (fr : block_id) (va : ptr) (s1 : St)
    (R : BCfgV → (Label × Env) × St → Prop) :
    haveI : Who := Who.main
    ¬ BlockLock ι (ocfg_map (blks (df_instrs retD))) (some va) s0 (mainBody unreach 0 unreach.f0) o R
      (fr, init (df_instrs retD), st) (0, #[]) (enterSt {} 0 (unreach.f0.attrs.meet {}) s1) := by
  letI : Who := Who.main
  refine not_lock_ub_L (b := retD.df_instrs.blks.head!)
    (by simp only [retD, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl) _ st
    (fun r k => retD_block r k fr _ st) "unreachable" (enterSt {} 0 (unreach.f0.attrs.meet {}) s1) ?_
  unfold mainBody
  rw [Equiv.Sim.L.fnBody_insts (fn := unreach.f0) (b := unreach.f0.blocks[0]) rfl]
  exact Equiv.Sim.L.blockStep_unreachable _ _

/-- So `e1_main0`'s premise `hlock` has no witness for `retP`/`ret43`: an `R` holding at the entry
configuration must satisfy `BlockLock` there. -/
theorem no_hlock_ret43 (ι : PtrMap) (o : Orc) (s0 st : FusedS) (va : ptr) (s1 : St) :
    haveI : Who := Who.main
    ¬ ∃ R : BCfgV → (Label × Env) × St → Prop,
      R (init (df_instrs retD), init (df_instrs retD), st) ((0, #[]), enterSt {} 0 (ret43.f0.attrs.meet {}) s1) ∧
      ∀ cv j s, R cv (j, s) → BlockLock ι (ocfg_map (blks (df_instrs retD))) (some va) s0
        (mainBody ret43 0 ret43.f0) o R cv j s :=
  fun ⟨R, h0, hR⟩ => no_lock_ret43 ι o s0 st _ va s1 R (hR _ _ _ h0)

/-- The same for `retP`/`unreach`. -/
theorem no_hlock_unreach (ι : PtrMap) (o : Orc) (s0 st : FusedS) (va : ptr) (s1 : St) :
    haveI : Who := Who.main
    ¬ ∃ R : BCfgV → (Label × Env) × St → Prop,
      R (init (df_instrs retD), init (df_instrs retD), st) ((0, #[]), enterSt {} 0 (unreach.f0.attrs.meet {}) s1) ∧
      ∀ cv j s, R cv (j, s) → BlockLock ι (ocfg_map (blks (df_instrs retD))) (some va) s0
        (mainBody unreach 0 unreach.f0) o R cv j s :=
  fun ⟨R, h0, hR⟩ => no_lock_unreach ι o s0 st _ va s1 R (hR _ _ _ h0)


/-! ### `poison_br`: undefined behaviour on both sides

`%a = add nsw i32 2147483647, 1` is poison on both sides, so is `%c = icmp sgt i32 %a, 0`, and
`br i1 %c` is UB: the `ub` case of `BlockLock` at the entry block, with a one-configuration `R`. -/
section PoisonBr
open Equiv.Corr Equiv.Corr.Examples Equiv.Corr.FragmentExamples Vellvm.Syntax.Traversal

/-- `poison_br`'s conversion is the dump's AST. -/
theorem pb_eq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS poisonBrP)) = poisonBrV := by
  simp [poisonBrV, poisonBrP, convert_types, mcfg_of_tle, link,
    PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in, mcfg_of_modul,
    modul_of_toplevel_entities, convert_typ, tfmap, cfg_of_definition, init_of_definition,
    annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of,
    datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, typ_to_dtyp, typ_to_dtyp_base_option]
/-- LLVM2Lean's `@main` of `poison_br`. -/
abbrev pbF : Func := poisonBrM.funcs[0]!
theorem pbF_eq : poisonBrM.funcs[0]? = some pbF := by rfl
/-- LLVM2Lean's entry block of `poison_br` raises UB (`br on poison`). -/
theorem pb_L (o : Orc) (s : St) : ∃ msg, (blockStep (mainBody poisonBrM 0 pbF (0, #[]))).run o s = .ret [] (.error (.ub msg), s) := by
  letI : Who := Who.main
  unfold mainBody
  rw [Equiv.Sim.L.fnBody_insts (fn := pbF) (b := pbF.blocks[0]!) (by rfl)]
  simp [pbF, poisonBrM, instsB, stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.Inst.exec, termB, jumpB, Func.block?, Opd.evalList, Env.jump, liftM, monadLift, MonadLift.monadLift]
  simp [IBinOp.run, IBinOp.ubDec, IBinOp.evalBits, Val.asInt, PVal.lift2, PVal.getDefined, icmpVal, Val.icmp, Val.asCond, ICmpPred.eval]
  have h2 : IBinOp.add.poisonCond { nsw := true } 2147483647#32 1#32 = true := by decide
  simp [h2, PVal.poisonIf]
  exact ⟨_, rfl⟩


/-- Vellvm's `@main` of `poison_br`. -/
abbrev pbD := poisonBrV.m_definitions.head!
theorem pb_defs : poisonBrV.m_definitions = [pbD] := rfl

/-- **`E1` for `poison_br`**: UB on both sides. -/
theorem e1_poisonBr (ι : PtrMap) (file : String) : E1 ι poisonBrP poisonBrM file := by
  refine e1_main0 ι poisonBrP poisonBrM file _ pbD pb_eq rfl rfl pb_defs (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
    0 pbF (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ?_
  intro o s0 σ2 va f' s1 _ _ hh1 ha1 hf'
  letI : Who := Who.main
  refine ⟨fun cv x => cv = (init (df_instrs pbD), init (df_instrs pbD), callStV s0 σ2 []) ∧
      x = ((0, #[]), enterSt {} 0 (pbF.attrs.meet {}) s1), ⟨rfl, rfl⟩, ?_⟩
  rintro cv j s ⟨rfl, hx⟩
  cases hx
  obtain ⟨msg', hL⟩ := pb_L o (enterSt {} 0 (pbF.attrs.meet {}) s1)
  obtain ⟨b, hb⟩ : ∃ b, RM.find (init (df_instrs pbD)) (ocfg_map (blks (df_instrs pbD))) = some b :=
    ⟨_, by simp only [pbD, poisonBrV, Equiv.Sim.vfind]; rfl⟩
  have hb' := hb
  simp only [pbD, poisonBrV, Equiv.Sim.vfind, Option.some.injEq] at hb'
  have hV : ∃ m, ∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T),
      TauTo (r.run (ITree.bind (denote_block b (init (df_instrs pbD)) (some va)) k) (callStV s0 σ2 [])) (raiseUB m) := by
    obtain ⟨l', hc, ha⟩ : ∃ l', codeLocals (addAll (locals (callStV s0 σ2 [])) []) (blk_code b) = some l' ∧
        atomVal l' (some (DTYPE_Base (DTYPE_I 1))) (EXP_Ident (ID_Local (Name (string.ofString "c")))) =
          some (DVALUE_Base DVALUE_Poison) := by
          subst hb'
          rw [show locals (callStV s0 σ2 []) = Maps.empty from rfl]
          refine ⟨_, rfl, ?_⟩
          simp only [atomVal, Equiv.Sim.vstr, Equiv.Sim.vfind, Maps.lookup, Maps.add, addAll, Maps.empty]
    obtain ⟨iid, b1, b2, md, ht⟩ : ∃ iid b1 b2 md, blk_term b =
        ((iid, TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "c")))) b1 b2), md) := by
      subst hb'; simp only [Equiv.Sim.vstr]; exact ⟨_, _, _, _, rfl⟩
    refine ⟨set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++
      string% ": Branching on poison.", fun r k => ?_⟩
    refine (VRun_block r _ _ _ k _ [] _ (by subst hb'; rfl) hc).trans ?_
    rw [ht]
    simp only [denote_terminator, ITree.bind_eq, bind_bind]
    exact (VRun_atom r _ _ _ (withLocals (callStV s0 σ2 []) l') _ ha).trans (.of_eq (TauTo_raiseUB_bind r _ _ _))
  obtain ⟨m, hV⟩ := hV
  exact ⟨_, hb, .inr (.inl ⟨m, msg', [], _, hV, hL, rfl⟩)⟩
end PoisonBr


/-! ### `loop10`: a terminating `phi` loop

Vellvm's local environment after `k` iterations is computed (`Lk k`), and its per-iteration facts
(the phis, the code, the branch condition) are checked by `decide +kernel` for `k < 10`;
LLVM2Lean's side is `loop10_loop`, symbolic in the counter and the sum. -/
section Loop10
open Equiv.Sim.L.Examples (tri loop10_loop loop10_facts)

/-- `loop10`'s converted `mcfg` (`conv_loop10`). -/
def lpQ : mcfg dtyp :=
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{ df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [], blk_code := [],
                      blk_term := ((IVoid 0, TERM_Br_1 (Name (string.ofString "loop"))), []), blk_comments := none },
                    { blk_id := Name (string.ofString "loop"),
                      blk_phis :=
                        [((Name (string.ofString "i"), Phi [] (DTYPE_Base (DTYPE_I 32))
                                [(Name (string.ofString "entry"), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                  (Name (string.ofString "loop"), EXP_Ident (ID_Local (Name (string.ofString "i1"))))]), []),
                          ((Name (string.ofString "s"), Phi [] (DTYPE_Base (DTYPE_I 32))
                                [(Name (string.ofString "entry"), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                  (Name (string.ofString "loop"), EXP_Ident (ID_Local (Name (string.ofString "s1"))))]), [])],
                      blk_code :=
                        [((IId (Name (string.ofString "s1")), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string.ofString "s")))) (EXP_Ident (ID_Local (Name (string.ofString "i")))))), []),
                          ((IId (Name (string.ofString "i1")), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string.ofString "i"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), []),
                          ((IId (Name (string.ofString "c")), INSTR_Op (OP_ICmp false Slt (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string.ofString "i1"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D1))))), [])],
                      blk_term := ((IVoid 1, TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "c")))) (Name (string.ofString "loop")) (Name (string.ofString "exit"))), []),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "exit"), blk_phis := [], blk_code := [],
                      blk_term := ((IVoid 2, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "s1"))))), []),
                      blk_comments := none }],
                args := [] } }] } 
theorem lpQ_eq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS Equiv.Sim.Examples.loop10)) = lpQ :=
  Equiv.Sim.Examples.conv_loop10

abbrev lpD := lpQ.m_definitions.head!
abbrev lpLoop := lpD.df_instrs.blks[1]!
abbrev lpExit := lpD.df_instrs.blks[2]!
def nmE : block_id := Name (string.ofString "entry")
def nmL : block_id := Name (string.ofString "loop")
/-- The predecessor of the loop block at iteration `k`. -/
def frK (k : Nat) : block_id := if k = 0 then nmE else nmL
/-- Vellvm's local environment after `k` iterations of the loop block. -/
def Lk : Nat → Vellvm.Semantics.Handlers.local_env
  | 0 => Maps.empty
  | k + 1 =>
    let l := Lk k
    (codeLocals (addAll l ((phiVals l (frK k) lpLoop.blk_phis).getD [])) lpLoop.blk_code).getD Maps.empty

def nmX : block_id := Name (string.ofString "exit")
def cK (k : Nat) : Integers.bit_int 1 := if k < 9 then Integers.repr 1 1 else Integers.repr 1 0
open Equiv.Sim.L.Examples (tri loop10_loop loop10_facts)
/-- LLVM2Lean's environment of the loop block at iteration `k`. -/
def ρK (k : Nat) : Env := #[.int 32 (.val (BitVec.ofNat 32 k)), .int 32 (.val (BitVec.ofNat 32 (tri k)))]
def ρX : Env := #[.int 32 (.val 9#32), .int 32 (.val 36#32), .int 32 (.val 45#32), .int 32 (.val 10#32), .int 1 (.val 0#1)]

theorem lk_phis : ∀ k, k < 10 → (phiVals (Lk k) (frK k) lpLoop.blk_phis).isSome = true := by decide +kernel
theorem lk_code : ∀ k, k < 10 → (codeLocals (addAll (Lk k) ((phiVals (Lk k) (frK k) lpLoop.blk_phis).getD []))
    lpLoop.blk_code).isSome = true := by decide +kernel
def condOK (o : Option dvalue) (b : Bool) : Bool :=
  match o with
  | some (DVALUE_Base (DVALUE_I xH c)) => Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one == b
  | _ => false
theorem condOK_spec {o : Option dvalue} {b : Bool} (h : condOK o b = true) :
    ∃ c, o = some (DVALUE_Base (DVALUE_I 1 c)) ∧ Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one = b := by
  unfold condOK at h
  split at h
  · exact ⟨_, rfl, beq_iff_eq.mp h⟩
  · cases h
theorem lk_cond : ∀ k, k < 10 →
    condOK (atomVal (Lk (k + 1)) (some (DTYPE_Base (DTYPE_I 1))) (EXP_Ident (ID_Local (Name (string.ofString "c")))))
      (decide (k < 9)) = true := by decide +kernel
section
set_option warn.classDefReducibility false
attribute [local instance] dvalue_eq_dec
theorem lk_ret : atomVal (Lk 10) (some (DTYPE_Base (DTYPE_I 32))) (EXP_Ident (ID_Local (Name (string.ofString "s1")))) =
    some (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 45))) := by
  decide +kernel
end

theorem lk_step (k : Nat) (hk : k < 10) : ∃ vs, phiVals (Lk k) (frK k) lpLoop.blk_phis = some vs ∧
    codeLocals (addAll (Lk k) vs) lpLoop.blk_code = some (Lk (k + 1)) := by
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (lk_phis k hk)
  have hc := lk_code k hk
  rw [hvs, Option.getD_some] at hc
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hc
  refine ⟨vs, hvs, ?_⟩
  rw [hl']
  simp only [Lk, hvs, Option.getD_some, hl']

/-- **`E1` for `loop10`** through `e1_main0`: a relation `R` indexed by the iteration `k ≤ 9`,
with Vellvm's locals `Lk k` against LLVM2Lean's `ρK k`; the jump case of `BlockLock` at the
entry and loop blocks, the `ret` case at the exit. -/
theorem e1_loop10 (ι : PtrMap) (file : String) : E1 ι Equiv.Sim.Examples.loop10 Equiv.Sim.L.Examples.loop10 file := by
  refine e1_main0 ι Equiv.Sim.Examples.loop10 Equiv.Sim.L.Examples.loop10 file lpQ lpD lpQ_eq rfl rfl rfl
    (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
    0 Equiv.Sim.L.Examples.loop10.f0 (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl ?_
  intro o s0 σ2 va f' s1 _ _ hh1 ha1 hf'
  letI : Who := Who.main
  let st := callStV s0 σ2 []
  let sL := enterSt {} 0 (Equiv.Sim.L.Examples.loop10.f0.attrs.meet {}) s1
  refine ⟨fun cv x => x.2 = sL ∧ ((cv = (init (df_instrs lpD), init (df_instrs lpD), st) ∧ x.1 = (0, #[])) ∨
      (∃ k, k < 10 ∧ cv = (frK k, nmL, withLocals st (Lk k)) ∧ x.1 = (1, ρK k)) ∨
      (cv = (nmL, nmX, withLocals st (Lk 10)) ∧ x.1 = (2, ρX))), ⟨rfl, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro cv ⟨l, ρ⟩ s ⟨hs, hc⟩
  simp only at hs
  subst hs
  rcases hc with ⟨rfl, hj⟩ | ⟨k, hk, rfl, hj⟩ | ⟨rfl, hj⟩ <;> simp only [Prod.mk.injEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj
  · -- entry: `br label %loop`
    refine ⟨_, by simp only [lpD, lpQ, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl, .inr (.inr
      ⟨nmL, st, (1, ρK 0), sL, ⟨rfl, .inr (.inl ⟨0, by omega, rfl, rfl⟩)⟩, ?_, ?_⟩)⟩
    · intro T O r k
      refine (VRun_block r _ _ _ k _ [] _ rfl rfl).trans (TauTo.of_eq ?_)
      simp only [nmL, Equiv.Sim.vstr]
      exact VRun_term_br1 r _ _ _ k st
    · unfold mainBody
      rw [Equiv.Sim.L.Examples.loop10_entry, blockStep_jump]; rfl
  · -- loop, iteration `k`
    have hfind : RM.find nmL (ocfg_map (blks (df_instrs lpD))) = some lpLoop := by
      simp only [nmL, lpLoop, lpD, lpQ, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl
    obtain ⟨vs, hφ, hcode⟩ := lk_step k hk
    obtain ⟨c, hcv, hceq⟩ := condOK_spec (lk_cond k hk)
    have hterm : blk_term lpLoop = ((IVoid 1, TERM_Br (DTYPE_Base (DTYPE_I 1),
        EXP_Ident (ID_Local (Name (string.ofString "c")))) nmL nmX), []) := by
      simp only [lpLoop, lpD, lpQ, nmL, nmX, Equiv.Sim.vstr]; rfl
    have hV : ∀ {T O : Type} (r : Runner T O) (kk : block_id ⊕ dvalue → CFGtop T),
        TauTo (r.run (ITree.bind (denote_block lpLoop (frK k) (some va)) kk) (withLocals st (Lk k)))
          (r.run (kk (.inl (if k < 9 then nmL else nmX))) (withLocals st (Lk (k + 1)))) := by
      intro T O r kk
      refine (VRun_block r _ _ _ kk (withLocals st (Lk k)) vs _ (by simpa using hφ) (by simpa using hcode)).trans ?_
      rw [hterm]
      have := VRun_term_br r (IVoid 1) _ _ nmL nmX [] kk (withLocals (withLocals st (Lk k)) (Lk (k + 1))) c
        (by simpa using hcv)
      rw [hceq] at this
      simpa using this
    have hL := Equiv.Sim.L.Examples.loop10_loop (cfg := {}) (call := Module.call {} Equiv.Sim.L.Examples.loop10)
      (BitVec.ofNat 32 k) (BitVec.ofNat 32 (tri k))
    by_cases h9 : k < 9
    · obtain ⟨h1, h2, h3⟩ := loop10_facts k h9
      refine ⟨lpLoop, hfind, .inr (.inr ⟨nmL, withLocals st (Lk (k + 1)), (1, ρK (k + 1)), sL,
        ⟨rfl, .inr (.inl ⟨k + 1, by omega, by simp [frK], rfl⟩)⟩, ?_, ?_⟩)⟩
      · intro T O r kk; simpa [h9] using hV r kk
      · unfold mainBody
        rw [show ρK k = #[.int 32 (.val (BitVec.ofNat 32 k)), .int 32 (.val (BitVec.ofNat 32 (tri k)))] from rfl, hL]
        simp only [h1, ↓reduceIte]; rw [h2, h3, blockStep_jump]; rfl
    · have hk9 : k = 9 := by omega
      subst hk9
      refine ⟨lpLoop, hfind, .inr (.inr ⟨nmX, withLocals st (Lk 10), (2, ρX), sL,
        ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩, ?_, ?_⟩)⟩
      · intro T O r kk; simpa using hV r kk
      · unfold mainBody
        rw [show ρK 9 = #[.int 32 (.val (BitVec.ofNat 32 9)), .int 32 (.val (BitVec.ofNat 32 (tri 9)))] from rfl, hL]
        have : (BitVec.ofNat 32 9 + 1).slt 10#32 = false := by decide
        simp only [this, Bool.false_eq_true, ↓reduceIte, blockStep_jump]; rfl
  · -- exit: `ret i32 %s1`
    obtain ⟨m', hp⟩ : ∃ m', sL.mem.popFrame = .ok m' := by
      simp [sL, enterSt, pushMem, Mem.popFrame]
    have hb := Equiv.Sim.L.run_blockStep_ret (cfg := {}) (m := Equiv.Sim.L.Examples.loop10)
      (call := Module.call {} Equiv.Sim.L.Examples.loop10) (f := 0)
      (fn := Equiv.Sim.L.Examples.loop10.f0) (ρ := ρX) (op := .loc 2)
      (v := .int 32 (.val 45#32)) (o := o) (s := sL) (s₁ := sL) rfl (Equiv.Sim.L.run_leaveU_ret rfl rfl rfl rfl rfl hp)
    refine ⟨lpExit, by simp only [nmX, lpExit, lpD, lpQ, Equiv.Sim.vstr, Equiv.Sim.vfind]; rfl,
      .inl ⟨DVALUE_I 32 (Integers.repr 32 45), .int 32 (.val 45), [], withLocals st (Lk 10),
        ((StG.setMem sL m').setActive (StG.setMem sL m').active.tail).setActs (StG.setMem sL m').acts.tail, ?_,
        ⟨⟨f', hf'⟩, rfl⟩, ?_, rfl, ?_, ?_⟩⟩
    · intro T O r kk
      refine (VRun_block r _ _ _ kk _ [] _ rfl rfl).trans ?_
      have hterm : blk_term lpExit = ((IVoid 2, TERM_Ret (DTYPE_Base (DTYPE_I 32),
          EXP_Ident (ID_Local (Name (string.ofString "s1"))))), []) := by
        simp only [lpExit, lpD, lpQ, Equiv.Sim.vstr]; rfl
      rw [hterm]
      exact VRun_term_ret r _ _ _ _ kk _ _ lk_ret
    · unfold mainBody
      rw [Equiv.Sim.L.fnBody_insts (fn := Equiv.Sim.L.Examples.loop10.f0)
        (b := Equiv.Sim.L.Examples.loop10.f0.blocks[2]) rfl]
      exact hb
    · exact hh1
    · exact (Equiv.Bridge.ValRel.int_iff _ _).2 (by decide)
end Loop10

end Equiv.Whole.GlueExamples
