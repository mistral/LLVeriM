import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.RunHypF3fr
import Equiv.Examples.P3dF3
import Equiv.Sim.InstrFr

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.VFreeze Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3fr
open Equiv.Whole.RunHypF3Reach (i32 al4 al8 pId)
open Equiv.Examples.P3dF3 (F3_uninit_loadP F3_uninit_loadV lower_F3_uninit_load)

/-!
# `RunHypF3fr`'s machine on a real `freeze` program (rule 6)

`RunHypF3fr` quantifies its clauses over `ReachFr`, whose steps hold for every `F1fr.Good` runner
(`ctx = mcfg_ctx F` and `InstrFr.DrawLaw`). This file shows on `data/p3d-programs/F3/uninit_load.ll`
(`%p = alloca i32, align 8; %x = load i32, ptr %p; %f = freeze i32 %x; …`) why the `DrawLaw` half is
needed, and that `ReachFr` reaches positions `RunHypF3.Reach` cannot.

* **Mutation: `drawRunner`.** A `Runner` with every field and `ctx = mcfg_ctx F`, which answers
  `freeze`'s draw with `poison` (so it violates `DrawLaw`). Under it `%f` is `poison`
  (`runF_D`); under `VRunner` it is `0` (`runF_V`). So no state follows the `freeze` for all runners
  with `ctx = mcfg_ctx F` (`not_runsTo_frz`): `RunsTo` across a `freeze` of a poison local is empty.
* **F3's machine stops before the `freeze`** (`uninit_not_reach_after`): every `Reach` position is
  one of the first three (`InvU`, preserved by `VStep`).
* **F3fr's machine passes it** (`uninit_reachFr_after`), from the real `interpreter ["todo"]` run's
  `@main` entry (`interpreter_main_entry_F3`), the `freeze` step being `run_freeze_poison` under
  `DrawLaw` with Vellvm's `default_dvalue_of_dtyp`.
* `uninit_reachFr_not_reach`: the two machines differ on this file, so `RunHypF3fr` constrains
  positions `RunHypF3` does not see.
* **Freeze-free control: `runHypF3fr_si`.** `RunHypF3fr` in full on `struct_insert.ll`
  (`runHypF3fr_quiet`, `RunHypF3Reach.runHypF3_quiet` over `ReachFr`), so `equiv_F3fr`'s run
  hypothesis is satisfiable; `runHypF3_si'` gives back `RunHypF3` (`runHypF3_of_fr`).
-/

namespace Equiv.Whole.RunHypF3frExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## A runner that answers `freeze`'s draw with `poison` -/

def drawMut : {X : Type} → DrawE X → CFGtop X
  | _, Draw _ => Ret (DVALUE_Base DVALUE_Poison)

def drawH : CFGEtop ~> CFGtop := fun e =>
  match e with
  | .inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 d)))))) => drawMut d
  | e => trigger e

def pre {R : Type} (t : CFGtop R) : CFGtop R := interp drawH t

theorem pre_vis_other {R X : Type} (e : CFGEtop X) (k : X → CFGtop R) (he : drawH e = trigger e) :
    pre (Vis e k) = Vis e (fun x => Tau (pre (k x))) := by
  simp only [pre, interp_vis, he, bind_trigger]; rfl

theorem pre_draw {R : Type} (dt : dtyp) (k : dvalue → CFGtop R) :
    pre (Vis (drawE dt) k) = Tau (pre (k (DVALUE_Base DVALUE_Poison))) := by
  simp only [pre, interp_vis]
  show ITree.bind (Ret _) _ = _
  rw [bind_ret_l]

theorem pre_raiseUB {R : Type} (m : string) : pre (raiseUB m : CFGtop R) = raiseUB m := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', bind_trigger]
  rw [pre_vis_other _ _ rfl]
  congr 1; funext x; exact nomatch x

theorem pre_ret {R : Type} (x : R) : pre (Ret x : CFGtop R) = Ret x := by simp only [pre, interp_ret]

/-- The mutant runner: `VRun ctx` after `pre`. -/
def drawRunner (ctx : CallE ~> CFGtop) (R : Type) : Runner R (FusedS × R) where
  run t s := VRun ctx (pre t) s
  tau t s := by simp only [pre, interp_tau]; exact VRun_tau ctx _ s
  read x k s v h := by
    rw [pre_vis_other _ _ rfl, VRun_read ctx x _ s v h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  write x v k s := by
    rw [pre_vis_other _ _ rfl, VRun_write, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  gread x k s v h := by
    rw [pre_vis_other _ _ rfl, VRun_gread ctx x _ s v h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  ub m s := by rw [pre_raiseUB]; exact VRun_raiseUB ctx m s
  ctx := ctx
  call c k s y s' h := by
    rw [pre_vis_other _ _ rfl, VRun_call_event]
    refine .tau ((h _).trans ?_)
    rw [VRun_tau]; exact .tau (.refl _)
  mem e k s σ' x h := by
    rw [pre_vis_other _ _ rfl, VRun_mem ctx e _ s σ' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  intr t f args va fam hf hfam k s σ' x h := by
    rw [pre_vis_other _ _ rfl]
    refine (VRun_intr ctx t f args va fam hf hfam _ s σ' x h).trans ?_
    rw [VRun_tau]; exact .tau (.refl _)
  stack e k s ls' x h := by
    rw [pre_vis_other _ _ rfl, VRun_stack ctx e _ s ls' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))

theorem drawRunner_draw (ctx : CallE ~> CFGtop) {R : Type} (dt : dtyp) (k : dvalue → CFGtop R) (s : FusedS) :
    TauTo ((drawRunner ctx R).run (Vis (drawE dt) k) s) ((drawRunner ctx R).run (k (DVALUE_Base DVALUE_Poison)) s) := by
  show TauTo (VRun ctx (pre _) s) _
  rw [pre_draw, VRun_tau]; exact .tau (.refl _)

theorem vrunner_draw (ctx : CallE ~> CFGtop) {R : Type} (sz : positive) (k : dvalue → CFGtop R) (s : FusedS) :
    TauTo ((VRunner ctx R).run (Vis (drawE (DTYPE_Base (DTYPE_I sz))) k) s)
      ((VRunner ctx R).run (k (DVALUE_Base (default_dvalue_of_dtyp_i sz))) s) := by
  show TauTo (VRun ctx _ s) _
  rw [VRun_draw _ _ _ _ _ (InstrFr.default_int sz)]; exact .tau (.tau (.tau (.refl _)))

/-- `%f = freeze iN %x` with `%x` poison, under a runner that answers the draw with `v`. -/
theorem run_freeze_poison {R O : Type} (r : Runner R O) (sz : positive) (v : dvalue)
    (hD : ∀ (k : dvalue → CFGtop R) (s : FusedS), TauTo (r.run (Vis (drawE (DTYPE_Base (DTYPE_I sz))) k) s) (r.run (k v) s))
    (f x : raw_id) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS)
    (hx : Maps.lookup x (locals s) = some (DVALUE_Base DVALUE_Poison)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId f, INSTR_Op (OP_Freeze (DTYPE_Base (DTYPE_I sz), EXP_Ident (ID_Local x)))), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add f v (locals s)))) := by
  rw [denote_instr_op, InstrFr.denote_exp'_freeze]
  simp only [bind_bind]
  refine (VRun_atom r (some (DTYPE_Base (DTYPE_I sz))) (EXP_Ident (ID_Local x)) _ s _ hx).trans ?_
  have : (withCall (Vellvm.Semantics.Operations.Freeze.freeze (.DTYPE_Base (.DTYPE_I sz))
      (.DVALUE_Base .DVALUE_Poison)) : CFGtop dvalue) = Vis (drawE (.DTYPE_Base (.DTYPE_I sz))) Ret := by
    rw [← withCall_draw]
    simp only [Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
      Vellvm.Semantics.Operations.Freeze.freeze_base]
  rw [this, bind_vis]
  refine (hD _ s).trans ?_
  rw [bind_ret_l, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]


/-! ## `uninit_load.ll` -/

def uDf : definition dtyp (cfg dtyp) := F3_uninit_loadV.m_definitions[0]!
def ub0 : block dtyp := (blks (df_instrs uDf))[0]!
set_option maxRecDepth 10000 in
theorem u_defs : F3_uninit_loadV.m_definitions = [uDf] := by unfold uDf F3_uninit_loadV; rfl
abbrev xId : raw_id := Name (string% "x")
abbrev fId : raw_id := Name (string% "f")
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev loadI (md : List (metadata dtyp)) : VInstrT :=
  ((IId xId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local pId)) [al4]), md)
abbrev frzI (md : List (metadata dtyp)) : VInstrT :=
  ((IId fId, INSTR_Op (OP_Freeze (i32, EXP_Ident (ID_Local xId)))), md)
set_option maxRecDepth 10000 in
theorem ufacts : RM.find (init (df_instrs uDf)) (ocfg_map (blks (df_instrs uDf))) = some ub0 ∧
    df_args uDf = [] ∧ ∃ mdA mdL mdF iA,
    ub0.blk_code = [((IId pId, INSTR_Alloca i32 [al8]), mdA), loadI mdL, frzI mdF, iA] ∧
    Equiv.Corr.loadMdNone mdL = true ∧ isCall iA = false :=
  ⟨rfl, rfl, _, _, _, _, rfl, by decide +kernel, rfl⟩

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)
theorem nk_dvd8 {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) : (8:Int) ∣ (next_key_with_alignment mem 8).toInt := by
  have key : ∀ x : N, (8:Int) ∣ (Z.of_N (Vellvm.Semantics.Handlers.Memory.pad_to 8 x)).toInt := by
    intro x
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    have : (Vellvm.Semantics.Handlers.Memory.pad_to 8 x).toNat = LLVM2Lean.IR.alignTo x.toNat (8:N).toNat :=
      Equiv.Ops.pad_to_toNat _ _
    rw [this]
    have h8 : (8:N).toNat = 8 := rfl
    rw [h8]; exact Int.natCast_dvd_natCast.2 (LLVM2Lean.IR.alignTo_dvd _ _ (by decide))
  unfold next_key_with_alignment
  split <;> exact key _

open Vellvm.Semantics.MemoryBytes in
theorem poison_i32 : memory_bytes_to_dvalue (List.replicate 4 poison_memory_byte) (DTYPE_Base (DTYPE_I 32)) =
    raise_ret (DVALUE_Base DVALUE_Poison) := by
  rw [Equiv.Sim.memory_bytes_to_dvalue_base_eq]
  simp [memory_bytes_to_dvalue_base, absorb_pois,
    Vellvm.Semantics.EOU.catch_pois, Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base, memory_bytes_to_int]
  rfl

/-! ## Vellvm's `load` step (as `InstrF3LoadGep`, over F3fr's atoms) -/

theorem load_eq (t : dtyp) (a : dvalue) : (load t a : CFGtop dvalue) = Vis (memE (Load t a)) Ret := rfl

theorem apply_value_attrs_nil (msg : string) (dt : dtyp) (v : dvalue) :
    Vellvm.Semantics.Attributes.apply_value_attrs [] msg dt v = raise_ret v := by
  simp only [Vellvm.Semantics.Attributes.apply_value_attrs, Vellvm.Semantics.Attributes.value_attrs_poison,
    Vellvm.Semantics.Attributes.value_attr_nofpclass, Vellvm.Semantics.Attributes.value_attr_range,
    Vellvm.Semantics.Attributes.value_attr_align, Vellvm.Semantics.Attributes.value_attr_nonnull,
    Vellvm.Utils.ListUtil.find_option, List.any_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> simp_all <;> split <;> rfl

def loadAlignMsg (md : List (metadata dtyp)) : string :=
  set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++
    string% ": Load with overestimated alignment."

theorem denote_instr_load (id : raw_id) (dt du : dtyp) (e : exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option _) (hmd : Equiv.Corr.loadMdNone md = true) :
    denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va =
      ITree.bind (denote_exp' (some du) e) (fun a =>
        ITree.bind (EOU_to_itree (Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md))) (fun _ =>
        ITree.bind (load dt a) (fun v => ITree.bind (lwrite id v) (fun _ => Ret ())))) := by
  simp only [Equiv.Corr.loadMdNone, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hmd
  obtain ⟨⟨h1, h2⟩, h3⟩ := hmd
  simp only [denote_instr, ITree.bind_eq, h1, h2]
  congr 1; funext a; congr 1; funext _; congr 1; funext v
  simp only [Vellvm.Semantics.Attributes.value_metadata_range, apply_value_attrs_nil, EOU_to_itree,
    ITree.pure_eq, bind_ret_l, Vellvm.Semantics.Attributes.assert_load_dereferenceable, h3]
  exact (bind_ret_r _).symm

theorem load_step (F : FTab) (id : raw_id) (dt du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (a v : dvalue) (σ' : state)
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : atomVal (locals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ret ())
    (hm : memM_interp (E := MCFGEbot) (handle_memoryM (Load dt a)) s.1 = Ret (σ', v)) :
    RunsTo F (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) s ()
      (withLocals (σ', s.2) (Maps.add id v (locals s))) := by
  intro T O r _ k
  rw [denote_instr_load id dt du e anns md va hmd, bind_bind]
  refine (VRun_atom r _ e _ s a ha).trans ?_
  rw [hal, bind_bind, VRun_EOU_ret, bind_bind, load_eq, bind_vis]
  refine (r.mem _ _ s σ' v hm).trans ?_
  rw [bind_ret_l, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ _).trans (.of_eq ?_)
  simp only [bind_ret_l]; rfl


/-! ## The run of `@main`'s block from any state -/

open Vellvm.Semantics.Interfaces.Provenance (next_provenance)

def addrA (s : FusedS) : Z := next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8
def aidA (s : FusedS) : N := next_provenance s.1.state_provenance
def bytesA : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))
def σA (s : FusedS) : state :=
  Equiv.Bridge.VState.allocStack { state_memory_stack := s.1.state_memory_stack, state_provenance := aidA s }
    (aidA s) (addrA s) bytesA
def pvA (s : FusedS) : dvalue := DVALUE_Base (DVALUE_Pointer (addrA s, some [aidA s]))
/-- After the `alloca`. -/
def S1 (s : FusedS) : FusedS := withLocals (σA s, s.2) (Maps.add pId (pvA s) (locals s))
/-- After the `load`: `%x` is `poison`. -/
def S2 (s : FusedS) : FusedS := withLocals (σA s, (S1 s).2) (Maps.add xId (DVALUE_Base DVALUE_Poison) (locals (S1 s)))
/-- After the `freeze`, as Vellvm's handler answers it: `%f` is `0`. -/
def S3 (s : FusedS) : FusedS :=
  withLocals (S2 s) (Maps.add fId (DVALUE_Base (default_dvalue_of_dtyp_i 32)) (locals (S2 s)))

theorem runA (F : FTab) (s : FusedS) (md : List (metadata dtyp)) (va : Option _) :
    RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al8]), md) va) s () (S1 s) :=
  RunHypF3Reach.alloca_step F pId i32 [al8] md va rfl s (σA s) (pvA s) (RunHypF3Reach.alloca_al i32 8 s.1 rfl)

theorem bytesA_poison : ∀ b ∈ bytesA, b = Vellvm.Semantics.MemoryBytes.poison_memory_byte := by
  intro b hb
  rw [bytesA, Equiv.Ops.AllocaAux.bytes_eq] at hb
  exact List.eq_of_mem_replicate hb

theorem load_mem (s : FusedS) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Load i32 (pvA s))) (σA s) = Ret (σA s, DVALUE_Base DVALUE_Poison) := by
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (σA s)) (Z.ofInt ((addrA s).toInt + i)) = some (mb, some (aidA s)) := by
    intro i hi
    rw [σA, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, bytesA, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes (σA s) (addrA s) (aidA s) _ hown
  have hvbs : vbs = List.replicate 4 Vellvm.Semantics.MemoryBytes.poison_memory_byte := by
    have h4 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
    apply List.ext_getElem
    · rw [hl, h4]; rfl
    · intro i h1 _
      rw [List.getElem_replicate]
      have h := hv i (by rw [← hl]; exact h1)
      rw [σA, Equiv.Ops.MainEntryF4.read_alloc, dite_eq_left_of_eq_true ?_] at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact bytesA_poison _ (List.getElem_mem _)
      · rw [Z.toInt_ofInt, bytesA, Equiv.Ops.MainEntryF4.alloc_bytes_len]
        simp only [List.length_replicate, h4] at *; exact eq_true ⟨by omega, by omega⟩
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  show EOU_to_itree (Equiv.Ops.runMemE (handle_memoryM (Load i32 (Equiv.Ops.vptr (addrA s, some [aidA s])))) (σA s)) = _
  rw [Equiv.Ops.load_run, hr, hvbs]
  show EOU_to_itree ((fun v => ((σA s), v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue
    (List.replicate 4 Vellvm.Semantics.MemoryBytes.poison_memory_byte) i32) = _
  rw [poison_i32]; rfl

theorem runL (F : FTab) (s : FusedS) (md : List (metadata dtyp)) (va : Option _)
    (hmd : Equiv.Corr.loadMdNone md = true) :
    RunsTo F (denote_instr (loadI md) va) (S1 s) () (S2 s) :=
  load_step F xId i32 ptrT (EXP_Ident (ID_Local pId)) [al4] md va (S1 s) (pvA s) _ (σA s) hmd
    (RMLaw.lookup_add_eq _ _ _)
    (RunHypF3Reach.hal4 _ _ (Int.dvd_trans (by decide) (nk_dvd8 _)) _)
    (load_mem s)


/-- `%f`'s value after the `freeze` under Vellvm's own handler. -/
theorem runF_V (F : FTab) (s : FusedS) (md : List (metadata dtyp)) (va : Option _) :
    TauTo (VRun (mcfg_ctx F) (denote_instr (frzI md) va) (S2 s)) (Ret (S3 s, ())) := by
  have h := run_freeze_poison (VRunner (mcfg_ctx F) Unit) 32 _ (vrunner_draw (mcfg_ctx F) 32) fId xId md va Ret (S2 s)
    (RMLaw.lookup_add_eq _ _ _)
  simpa only [bind_ret_r, VRunner, VRun_ret, frzI, S3] using h

/-- The same `freeze` under `drawRunner`: `%f` is `poison`. -/
theorem runF_D (F : FTab) (s : FusedS) (md : List (metadata dtyp)) (va : Option _) :
    TauTo (VRun (mcfg_ctx F) (pre (denote_instr (frzI md) va)) (S2 s))
      (Ret (withLocals (S2 s) (Maps.add fId (DVALUE_Base DVALUE_Poison) (locals (S2 s))), ())) := by
  have h := run_freeze_poison (drawRunner (mcfg_ctx F) Unit) 32 _ (drawRunner_draw (mcfg_ctx F) _) fId xId md va Ret (S2 s)
    (RMLaw.lookup_add_eq _ _ _)
  simpa only [bind_ret_r, drawRunner, pre_ret, VRun_ret, frzI] using h

/-- **No `s'` is reached by every runner with call handler `mcfg_ctx F`** across the `freeze`. -/
theorem not_runsTo_frz (F : FTab) (s s' : FusedS) (md : List (metadata dtyp)) (va : Option _) :
    ¬ RunsTo F (denote_instr (frzI md) va) (S2 s) () s' := by
  intro h
  have h1 := h (VRunner (mcfg_ctx F) Unit) rfl Ret
  have h2 := h (drawRunner (mcfg_ctx F) Unit) rfl Ret
  simp only [bind_ret_r, VRunner, VRun_ret] at h1
  simp only [bind_ret_r, drawRunner, pre_ret, VRun_ret] at h2
  have e1 := Equiv.Whole.GlueExamples.TauTo_ret_det (runF_V F s md va) h1
  have e2 := Equiv.Whole.GlueExamples.TauTo_ret_det (runF_D F s md va) h2
  simp only [Prod.mk.injEq, and_true] at e1 e2
  have := congrArg (fun t => Maps.lookup fId (locals t)) (e1.trans e2.symm)
  simp only [S3, locals_withLocals, RMLaw.lookup_add_eq, Option.some.injEq] at this
  cases this

/-! ## F3's machine stops before the `freeze` -/

/-- The positions of F3's run from `@main`'s entry frame `fr0` and state `s`. -/
def InvU (fr0 : VFrm) (mdA mdL mdF : List (metadata dtyp)) (iA : VInstrT) (s : FusedS) (x : VPos) : Prop :=
  x.callers = [] ∧
  ((x.top = { fr0 with code := [((IId pId, INSTR_Alloca i32 [al8]), mdA), loadI mdL, frzI mdF, iA] } ∧ x.st = s) ∨
   (x.top = { fr0 with code := [loadI mdL, frzI mdF, iA] } ∧ x.st = S1 s) ∨
   (x.top = { fr0 with code := [frzI mdF, iA] } ∧ x.st = S2 s))

theorem invU_step {q : mcfg dtyp} {F : FTab} {fr0 : VFrm} {mdA mdL mdF : List (metadata dtyp)} {iA : VInstrT}
    {s : FusedS} (hmd : Equiv.Corr.loadMdNone mdL = true) {x y : VPos}
    (hx : InvU fr0 mdA mdL mdF iA s x) (h : VStep q F x y) : InvU fr0 mdA mdL mdF iA s y := by
  obtain ⟨hcs, hx⟩ := hx
  cases h with
  | instr fr i c cs st st' log log' hc hi hr hl =>
    simp only at hcs hx ⊢
    refine ⟨hcs, ?_⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨-, rfl⟩ := RunHypF3Reach.RunsTo.det hr (runA F st mdA _)
      exact .inr (.inl ⟨rfl, rfl⟩)
    · simp only [List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨-, rfl⟩ := RunHypF3Reach.RunsTo.det hr (runL F s mdL _ hmd)
      exact .inr (.inr ⟨rfl, rfl⟩)
    · simp only [List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact (not_runsTo_frz F s st' mdF _ hr).elim
  | call fr i c cs st s1 log dt cc fv args kV dfg b0 hc hi =>
    simp only at hx
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · simp only [List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      simp [isCall] at hi
  | jump fr cs st st' st'' log tgt b hc =>
    simp only at hx
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hc
  | ret fr c cs st s2 s3 log v fm =>
    simp at hcs

theorem invU_steps {q : mcfg dtyp} {F : FTab} {fr0 : VFrm} {mdA mdL mdF : List (metadata dtyp)} {iA : VInstrT}
    {s : FusedS} (hmd : Equiv.Corr.loadMdNone mdL = true) {x y : VPos}
    (hx : InvU fr0 mdA mdL mdF iA s x) (h : VSteps q F x y) : InvU fr0 mdA mdL mdF iA s y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (invU_step hmd hx h1)


/-- **F3's machine never passes the `freeze`** of `uninit_load.ll`: every position `Reach` admits
still has the `freeze` ahead of it (its code is a suffix of the entry block's of length `≥ 2`). -/
theorem uninit_not_reach_after (F : FTab) (x : VPos) (h : Reach F3_uninit_loadP F x) :
    x.top.code ≠ ub0.blk_code.drop 3 := by
  obtain ⟨fv, a, s0, x0, -, ⟨df, b0', bs, vs, σ1, σ2, va, hdf, -, -, hb, -, -, -, rfl⟩, hs, -, -⟩ := h
  rw [lower_F3_uninit_load, u_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  obtain ⟨hb0, -, mdA, mdL, mdF, iA, hcode, hmd, -⟩ := ufacts
  rw [hb0] at hb; cases hb
  have hI := invU_steps (fr0 := entryFrm uDf ub0 (some va)) (mdA := mdA) (mdF := mdF) (iA := iA) hmd
    ⟨rfl, .inl ⟨by simp only [entryFrm, hcode], rfl⟩⟩ hs.vsteps
  obtain ⟨-, ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩⟩ := hI <;>
  · rw [ht, hcode]; simp


/-! ## F3fr's machine passes it -/

/-- **F3fr's machine passes the `freeze`**: on `uninit_load.ll`'s real run (`interpreter ["todo"]`),
`ReachFr` holds at the position after `%f = freeze i32 %x`, whose state has `%f = 0`
(Vellvm's `default_dvalue_of_dtyp`, what every `F1fr.Good` runner answers). -/
theorem uninit_reachFr_after : ∃ F x, ReachFr F3_uninit_loadP F x ∧ x.top.code = ub0.blk_code.drop 3 := by
  have hrv : runV F3_uninit_loadP = interpreter [string.ofString "todo"] (link_all [F3_uninit_loadP] []) :=
    congrArg (fun a => interpreter [a] (link_all [F3_uninit_loadP] [])) (by decide +kernel)
  obtain ⟨F, fv, pa, s0, h1, hfv, -, -, -, -, -, -, hVE, hprov⟩ :=
    Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [F3_uninit_loadP] []) F3_uninit_loadV [uDf] uDf
      lower_F3_uninit_load rfl rfl u_defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  have hpin : EntryPin (lower F3_uninit_loadP) s0 :=
    lower_F3_uninit_load ▸ entryPin_of_entry rfl rfl hVE (by rw [u_defs]; exact hprov)
  obtain ⟨hfind, hargs, mdA, mdL, mdF, iA, hcode, hmd, -⟩ := ufacts
  have hcomb : combine_lists_varargs (df_args uDf) (mainArgs pa) = raise_ret ([], mainArgs pa) := by
    rw [hargs]; rfl
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  obtain ⟨σv1, va, hva1, σv2, hva2, -⟩ := Equiv.Sim.VInstr.va_ok σp pa _ _ rfl
  let s := callStV s0 σv2 []
  have hx0 : VMainEntry F3_uninit_loadV F fv (mainArgs pa) s0 ⟨entryFrm uDf ub0 (some va), [], s, fun _ => none⟩ :=
    ⟨uDf, ub0, [], mainArgs pa, σv1, σv2, va, by rw [u_defs]; simp, by rw [Equiv.Sim.VMainF1.main_str]; rfl,
      hfv, hfind, hcomb, hva1, hva2, rfl⟩
  let fr0 := entryFrm uDf ub0 (some va)
  let log1 : N → Option LogE := fun a => if a = aidA s then
    some ⟨addrA s, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al8]⟩ else none
  have st1 : VStepFr F3_uninit_loadV F ⟨fr0, [], s, fun _ => none⟩
      ⟨{ fr0 with code := [loadI mdL, frzI mdF, iA] }, [], S1 s, log1⟩ :=
    .instr fr0 _ _ [] s (S1 s) _ log1 (by show ub0.blk_code = _; rw [hcode]) rfl (runsTo_fr (runA F s mdA _))
      ⟨1, pvA s, addrA s, aidA s, rfl, RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩
  have st2 : VStepFr F3_uninit_loadV F ⟨{ fr0 with code := [loadI mdL, frzI mdF, iA] }, [], S1 s, log1⟩
      ⟨{ fr0 with code := [frzI mdF, iA] }, [], S2 s, log1⟩ :=
    .instr _ _ _ [] (S1 s) (S2 s) log1 log1 rfl rfl (runsTo_fr (runL F s mdL _ hmd)) rfl
  have st3 : VStepFr F3_uninit_loadV F ⟨{ fr0 with code := [frzI mdF, iA] }, [], S2 s, log1⟩
      ⟨{ fr0 with code := [iA] }, [], S3 s, log1⟩ :=
    .instr _ _ _ [] (S2 s) (S3 s) log1 log1 rfl rfl
      (fun r hr k => run_freeze_poison r 32 _ (fun k s => hr.2 _ k s _ (InstrFr.default_int 32)) fId xId mdF _ k (S2 s)
        (RMLaw.lookup_add_eq _ _ _)) rfl
  refine ⟨F, ⟨{ fr0 with code := [iA] }, [], S3 s, log1⟩,
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_F3_uninit_load ▸ hx0,
      lower_F3_uninit_load ▸ .step (st1.pin rfl rfl) (.step (st2.pin rfl rfl) (.step (st3.pin rfl rfl) (.refl _))), hpin, ⟨_, rfl⟩⟩, ?_⟩
  show [iA] = ub0.blk_code.drop 3
  rw [hcode]; rfl

/-- **The two machines differ on `uninit_load.ll`**: F3fr's reaches a position F3's does not. -/
theorem uninit_reachFr_not_reach : ∃ F x, ReachFr F3_uninit_loadP F x ∧ ¬ Reach F3_uninit_loadP F x := by
  obtain ⟨F, x, hx, hc⟩ := uninit_reachFr_after
  exact ⟨F, x, hx, fun h => uninit_not_reach_after F x h hc⟩

/-! ## The freeze-free control: `RunHypF3fr` on `struct_insert.ll` (rule 6)

`RunHypF3Reach.runHypF3_quiet`'s argument over F3fr's machine: a one-definition program whose
entry block is quiet and ends in `ret` keeps every `ReachFr` position on that block's straight
line, so no clause fires. `runHypF3fr_si` is the full `RunHypF3fr` on the real file, the
freeze-free half of the rule-6 pair (`uninit_reachFr_not_reach` is the `freeze` half), and
`runHypF3_si'` recovers `RunHypF3` from it (`runHypF3_of_fr`). -/

/-- Vellvm's own runner is `Good`: its draw handler answers with the type's default value. -/
theorem good_VRunner (F : FTab) (R : Type) : F1fr.Good F (VRunner (mcfg_ctx F) R) :=
  ⟨rfl, fun dt k s v h => by
    show TauTo (VRun _ _ s) _
    rw [VRun_draw _ _ _ _ _ h]; exact .tau (.tau (.tau (.refl _)))⟩

theorem RunsToFr.vrun {X : Type} {F : FTab} {t : CFGtop X} {s s' : FusedS} {x : X}
    (h : RunsToFr F t s x s') : TauTo (VRun (mcfg_ctx F) t s) (Ret (s', x)) := by
  have := h (VRunner (mcfg_ctx F) X) (good_VRunner F X) Ret
  simpa only [bind_ret_r, VRunner, VRun_ret] using this

theorem ret_term_not_jump_fr {F : FTab} (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (md : List (metadata dtyp)) (s s' : FusedS) (tgt : block_id) :
    ¬ RunsToFr F (denote_terminator ((iid, TERM_Ret (dt, op)), md)) s (.inl tgt) s' := by
  intro h
  have h := RunsToFr.vrun h
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, VRun_bind, VRun_ret] at h
  obtain ⟨_, _, h2⟩ := Equiv.Whole.RunHypF3Reach.TauTo_bind_ret_inv h
  have e := Equiv.Whole.GlueExamples.TauTo_ret_det h2 (.refl _)
  simp at e

open Equiv.Whole.RunHypF3Reach (StraightInv quietI not_bad_of_quiet) in
theorem straightInv_stepsFr {q : mcfg dtyp} {F : FTab} {fr : VFrm}
    (hnc : ∀ i ∈ fr.code, isCall i = false)
    (hterm : ∀ s s' tgt, ¬ RunsToFr F (denote_terminator fr.term) s (.inl tgt) s')
    {x y : VPos} (hx : StraightInv fr x) (h : VStepsFr q F x y) : StraightInv fr y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih =>
    apply ih
    obtain ⟨hcs, c, hsuf, htop⟩ := hx
    cases h1 with
    | instr fr1 i c1 cs s s' log log' hc _ _ _ =>
      simp only at hcs htop ⊢
      subst htop
      refine ⟨hcs, c1, ?_, rfl⟩
      simp only at hc; subst hc
      exact (List.suffix_cons i c1).trans hsuf
    | call fr1 i c1 cs s s1 log dt cc fv args kV dfg b0 hc hi =>
      simp only at htop
      subst htop
      simp only at hc; subst hc
      exact absurd (hnc i (hsuf.subset (List.mem_cons_self))) (by simp [hi])
    | jump fr1 cs s s' s'' log tgt b hc ht _ _ =>
      simp only at htop; subst htop
      exact (hterm _ _ _ ht).elim
    | ret fr1 c1 cs s s2 s3 log v fm _ _ _ _ =>
      simp at hcs

open Equiv.Whole.RunHypF3Reach (StraightInv quietI not_bad_of_quiet) in
/-- **`RunHypF3fr` on a program with no memory access**: `RunHypF3Reach.runHypF3_quiet` over
`ReachFr`. -/
theorem runHypF3fr_quiet {p : Equiv.Fragment.Prog} {df0 : definition dtyp (cfg dtyp)}
    {b0 : block dtyp}
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df0])
    (hb0 : RM.find (init (df_instrs df0)) (ocfg_map (blks (df_instrs df0))) = some b0)
    (hq : ∀ i ∈ b0.blk_code, quietI i = true)
    (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : b0.blk_term = ((iid, TERM_Ret (dt, op)), md)) :
    RunHypF3fr p := by
  have hnc : ∀ i ∈ b0.blk_code, isCall i = false := by
    intro i hi; have := hq i hi; unfold quietI at this; unfold isCall; split <;> simp_all
  have key : ∀ F x, ReachFr p F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, ⟨df, b0', bs, vs, σ1, σ2, va, hdf, -, -, hb, -, -, -, rfl⟩, hs, -, -⟩ := hx
    rw [hdefs] at hdf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
    subst df
    rw [hb0] at hb; cases hb
    obtain ⟨-, c, hsuf, htop⟩ := straightInv_stepsFr (fr := entryFrm df0 b0 (some va)) hnc
      (fun s s' tgt => by rw [show (entryFrm df0 b0 (some va)).term = b0.blk_term from rfl, ht]
                          exact ret_term_not_jump_fr _ _ _ _ _ _ _)
      ⟨rfl, b0.blk_code, List.suffix_refl _, rfl⟩ hs.vstepsFr
    refine not_bad_of_quiet fun i c' hc => hq i (hsuf.subset ?_)
    rw [htop] at hc; simp only at hc; rw [hc]; exact List.mem_cons_self
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))),
    fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

open Equiv.Whole.RunHypF3Reach (siP lower_si si_defs si_b0 si_quiet) in
/-- **`RunHypF3fr` holds in full on a real freeze-free file** (`struct_insert.ll`), so
`equiv_F3fr`'s run hypothesis is satisfiable. -/
theorem runHypF3fr_si : RunHypF3fr siP :=
  runHypF3fr_quiet (lower_si ▸ si_defs) si_b0
    (fun i hi => List.all_eq_true.1 si_quiet i hi) _ _ _ _ rfl

open Equiv.Whole.RunHypF3Reach (siP) in
/-- On the freeze-free file, `RunHypF3fr` gives back `RunHypF3` (`runHypF3_of_fr`). -/
theorem runHypF3_si' : GlueF3.RunHypF3 siP := runHypF3_of_fr runHypF3fr_si

end Equiv.Whole.RunHypF3frExamples
