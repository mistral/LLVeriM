import Equiv.Sim.VLaws

/-!
# The denotation's structure, generically

The equations that unfold Vellvm's denotation of a block, of a control-flow graph and of a
function, for **any** program. They are stated at two levels, so that the simulation proofs and
the difference theorems can use them at whatever layer of the interpretation stack they work:

* **uninterpreted** (`CFGtop`): `denote_block` as a sequence of phis, code and terminator,
  `denote_code` instruction by instruction, `denote_ocfg_map` one block per round of its `iter`
  (`denote_ocfg_map_none`, `denote_ocfg_map_some`), `denote_cfg_map`, and `denote_mcfg` as an
  `interp_mrec`;
* **through the interpreters, for an arbitrary handler and state**: `interp`, `interp_state` and
  `interp_mrec` commute with `ITree.iter` (`interp_iter`, `interp_state_iter`,
  `interp_mrec_iter`, Rocq: `interp_iter'`, `interp_state_iter'`), with the ITree laws for
  `bind`, `Ret`, `Tau`, `Vis` and `trigger` (`Equiv/Sim/VLaws.lean`, `ITree/Laws.lean`).

All are equalities of trees (Rocq's `eq_itree`), proved from the ITree library's unfolding laws
and its uniqueness principles (`iter_unique`). None is an equivalence statement.
-/

namespace ITree

universe u

variable {E F : Type → Type}

/-! ## The interpreters commute with `iter` -/

/-- `interp` of an iteration is the iteration of the interpreted body (Rocq: `interp_iter'`). -/
theorem interp_iter {I R : Type} (h : E ~> itree F) (body : I → itree E (I ⊕ R)) (i : I) :
    interp h (ITree.iter body i) = ITree.iter (fun i => interp h (body i)) i := by
  refine iter_unique (fun i => interp h (body i)) (fun i => interp h (ITree.iter body i)) ?_ i
  intro i
  rw [iter_step, interp_bind]
  congr 1
  funext lr
  cases lr <;> simp only [iter_k_inl, iter_k_inr, interp_tau, interp_ret]

/-- `interp_state` of an iteration is an iteration over the pairs of an index and a state
(Rocq: `interp_state_iter'`). -/
theorem interp_state_iter {S I R : Type} (h : E ~> stateT S (itree F))
    (body : I → itree E (I ⊕ R)) (i : I) (s : S) :
    interp_state h (ITree.iter body i) s =
      ITree.iter (fun (is : I × S) =>
        ITree.bind (interp_state h (body is.1) is.2) (fun sx => match sx.2 with
          | .inl i' => Ret (.inl (i', sx.1))
          | .inr r => Ret (.inr (sx.1, r)))) (i, s) := by
  refine iter_unique _ (fun (is : I × S) => interp_state h (ITree.iter body is.1) is.2) ?_ (i, s)
  rintro ⟨i, s⟩
  dsimp only
  rw [iter_step, interp_state_bind, bind_bind]
  congr 1
  funext sx
  rcases sx with ⟨s', lr⟩
  cases lr <;> simp only [iter_k_inl, iter_k_inr, interp_state_tau, interp_state_ret, bind_ret_l]

/-- `interp_mrec` of an iteration is the iteration of the interpreted body. -/
theorem interp_mrec_iter {D : Type → Type} {I R : Type} (ctx : D ~> itree (D +' E))
    (body : I → itree (D +' E) (I ⊕ R)) (i : I) :
    interp_mrec ctx (ITree.iter body i) = ITree.iter (fun i => interp_mrec ctx (body i)) i := by
  refine iter_unique (fun i => interp_mrec ctx (body i))
    (fun i => interp_mrec ctx (ITree.iter body i)) ?_ i
  intro i
  rw [iter_step, interp_mrec_bind]
  congr 1
  funext lr
  cases lr <;> simp only [iter_k_inl, iter_k_inr, interp_mrec_tau, interp_mrec_ret]

/-- `translate` distributes over `bind`. -/
theorem translate_bind {T U : Type} (h : {X : Type} → E X → F X) (t : itree E T)
    (k : T → itree E U) :
    translate h (ITree.bind t k) = ITree.bind (translate h t) (fun x => translate h (k x)) := by
  refine coinduct_upto (fun a b => ∃ t, a = translate h (ITree.bind t k) ∧
      b = ITree.bind (translate h t) (fun x => translate h (k x))) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, rfl, rfl⟩
  rcases itree_cases t with ⟨r, rfl⟩ | ⟨t', rfl⟩ | ⟨Y, e, kk, rfl⟩
  · simp only [bind_ret_l, translate_ret]; exact eqF.refl (fun _ => .inr rfl) _
  · simp only [bind_tau, translate_tau, observe_Tau]; exact .tau (.inl ⟨t', rfl, rfl⟩)
  · simp only [bind_vis, translate_vis, observe_Vis]
    exact .vis _ (fun x => .inl ⟨kk x, rfl, rfl⟩)

end ITree

namespace Vellvm.Semantics.Denotation
open ITree Vellvm.Numeric
open Vellvm.Utils.StringUtil (Show)
open Vellvm.Utils.ListUtil (map_monad loop_monad)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.AstLib
open Vellvm.Syntax.RawIdMaps Vellvm.Syntax.CFG Vellvm.Syntax.ShowAST
open Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Attributes

variable [Vellvm.Semantics.Interfaces.Params.Params]

/-! ## Blocks -/

/-- A block is its phis, then its code, then its terminator. -/
theorem denote_block_eq (b : block dtyp) (bid_from : block_id) (va : Option _) :
    denote_block b bid_from va =
      ITree.bind (denote_phis bid_from (blk_phis b)) (fun _ =>
      ITree.bind (denote_code (blk_code b) va) (fun _ =>
      denote_terminator (blk_term b))) := rfl

@[simp] theorem denote_code_nil (va : Option _) : denote_code [] va = Ret () := rfl

theorem denote_code_cons (i : (instr_id × instr dtyp) × List (metadata dtyp)) (c : code dtyp)
    (va : Option _) :
    denote_code (i :: c) va = ITree.bind (denote_instr i va) (fun _ => denote_code c va) := rfl

/-- `denote_code` of a concatenation is the sequence of the two. -/
theorem denote_code_append (c₁ c₂ : code dtyp) (va : Option _) :
    denote_code (c₁ ++ c₂) va =
      ITree.bind (denote_code c₁ va) (fun _ => denote_code c₂ va) := by
  induction c₁ with
  | nil => simp only [List.nil_append, denote_code_nil, bind_ret_l]
  | cons i c ih => simp only [List.cons_append, denote_code_cons, ih, bind_bind]

/-! ## Control-flow graphs: one block per round of `iter` -/

/-- The body of `denote_ocfg_map`'s `iter`: one block. -/
def ocfg_body (bmap : rmap (block dtyp)) (va : Option (@ptr Params.PROV Params.PTR))
    (p : block_id × block_id) :
    CFGtop ((block_id × block_id) ⊕ ((block_id × block_id) ⊕ dvalue)) :=
  match RM.find p.2 bmap with
  | none => Ret (.inr (.inl p))
  | some b => ITree.bind (denote_block b p.1 va) (fun bd => match bd with
      | .inr dv => Ret (.inr (.inr dv))
      | .inl tgt => Ret (.inl (p.2, tgt)))

theorem denote_ocfg_map_eq_iter (bmap : rmap (block dtyp)) (va : Option _)
    (p : block_id × block_id) :
    denote_ocfg_map bmap va p = ITree.iter (ocfg_body bmap va) p := by
  unfold denote_ocfg_map ocfg_body
  congr 1

/-- Leaving the graph: the target block is not in it. -/
theorem denote_ocfg_map_none (bmap : rmap (block dtyp)) (va : Option _) (f s : block_id)
    (h : RM.find s bmap = none) :
    denote_ocfg_map bmap va (f, s) = Ret (.inl (f, s)) := by
  rw [denote_ocfg_map_eq_iter, iter_step]
  simp only [ocfg_body, h, bind_ret_l, iter_k_inr]

/-- One block of the graph: run it; a return ends the graph, a jump takes a `Tau` and goes on. -/
theorem denote_ocfg_map_some (bmap : rmap (block dtyp)) (va : Option _) (f s : block_id)
    (b : block dtyp) (h : RM.find s bmap = some b) :
    denote_ocfg_map bmap va (f, s) =
      ITree.bind (denote_block b f va) (fun bd => match bd with
        | .inr dv => Ret (.inr dv)
        | .inl tgt => Tau (denote_ocfg_map bmap va (s, tgt))) := by
  rw [denote_ocfg_map_eq_iter, iter_step]
  simp only [ocfg_body, h, bind_bind]
  congr 1
  funext bd
  cases bd <;> simp only [bind_ret_l, iter_k_inl, iter_k_inr, denote_ocfg_map_eq_iter]

/-- A graph is entered at its `init` block; leaving it without a return is an error. -/
theorem denote_cfg_map_eq (bmap : rmap (block dtyp)) (f : cfg dtyp) (va : Option _) :
    denote_cfg_map bmap f va =
      ITree.bind (denote_ocfg_map bmap va (init f, init f)) (fun r => match r with
        | .inl bid => raise (string% "Can't find block in denote_cfg " ++ Show.show bid.2)
        | .inr uv => Ret uv) := rfl

/-! ## Functions and the call knot -/

/-- The body of a call, `denote_function df cc ret_t args`: check the calling convention and the
arguments' attributes, push the frame, run the graph catching its unwind, pop the frame and check
the return. -/
theorem denote_function_eq (df : definition dtyp (cfg dtyp)) (cc : cconv) (ret_t : dtyp)
    (args : List (dtyp × dvalue)) :
    denote_function df cc ret_t args =
      ITree.bind (EOU_to_itree (check_cconv
          (anns_cconv (dc_annotations (df_prototype df))) cc
          (show_raw_id (dc_name (df_prototype df))))) (fun _ =>
      ITree.bind (apply_args_attrs (dc_param_attrs (df_prototype df)).2
          (string% "Argument of " ++ (show_raw_id (dc_name (df_prototype df)) ++
            string% " violates noundef.")) args) (fun args =>
      ITree.bind (push_call_frame df args) (fun varg =>
      ITree.bind
        (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some varg)))
        (fun rv =>
      ITree.bind pop_call_frame (fun _ =>
      check_call_return (dc_attrs (df_prototype df))
        (dc_param_attrs (df_prototype df)).1 none
        (show_raw_id (dc_name (df_prototype df))) ret_t
        (List.map Prod.snd args) rv))))) := rfl

/-- The handler of `denote_mcfg`'s `mrec`: a call checks its callee, then runs the callee's
denotation if it is defined in the module, or else stays an external call. -/
def mcfg_ctx (fundefs : Vellvm.Utils.IntMaps.IntMap function_denotation) :
    CallE ~> CFGtop :=
  fun call => match call with
    | Call dt cc fv args => do
        EOU_to_itree (check_callee fv)
        match lookup_defn fv fundefs with
        | some f_den => f_den cc dt args
        | none => Sum.inr <$> external_call dt fv args

/-- A module runs `main` through the call knot: `mrec` of its handler. -/
theorem denote_mcfg_eq (fundefs : Vellvm.Utils.IntMaps.IntMap function_denotation) (dt : dtyp)
    (f_value : dvalue) (args : List (dtyp × dvalue)) :
    denote_mcfg fundefs dt f_value args =
      mrec (D := CallE) (E := ExternalCallE +' _) (mcfg_ctx fundefs)
        (Call dt CC_Ccc f_value args) :=
  rfl

/-- An internal call: the callee is checked, then its body runs. -/
theorem mcfg_ctx_internal (fundefs : Vellvm.Utils.IntMaps.IntMap function_denotation) (dt : dtyp)
    (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue)) (f_den : function_denotation)
    (hf : lookup_defn fv fundefs = some f_den) :
    mcfg_ctx fundefs (Call dt cc fv args) =
      ITree.bind (EOU_to_itree (check_callee fv)) (fun _ => f_den cc dt args) := by
  simp only [mcfg_ctx, hf]
  rfl

/-- An external call: the callee is checked, then the call stays an event. -/
theorem mcfg_ctx_external (fundefs : Vellvm.Utils.IntMaps.IntMap function_denotation) (dt : dtyp)
    (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
    (hf : lookup_defn fv fundefs = none) :
    mcfg_ctx fundefs (Call dt cc fv args) =
      ITree.bind (EOU_to_itree (check_callee fv)) (fun _ =>
        Sum.inr <$> external_call dt fv args) := by
  simp only [mcfg_ctx, hf]
  rfl

/-- A call event inside the knot is replaced by the handler's tree, behind one `Tau`. -/
theorem interp_mrec_mcfg_call (fundefs : Vellvm.Utils.IntMaps.IntMap function_denotation)
    {R : Type} (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
    (k : exc ⊕ dvalue → CFGtop R) :
    interp_mrec (mcfg_ctx fundefs) (Vis (.inl1 (Call dt cc fv args)) k) =
      Tau (interp_mrec (mcfg_ctx fundefs) (ITree.bind (mcfg_ctx fundefs (Call dt cc fv args)) k)) :=
  interp_mrec_vis_inl _ _ _

/-! ## One block of a graph, through an arbitrary interpreter

The corollaries of `denote_ocfg_map_some` under `interp` and `interp_state`, for any handler and
state: the simulation of a block (Phase 3c) works at the layer it chooses. -/

section interpreted
variable {F : Type → Type}

theorem interp_denote_ocfg_map_some (h : CFGEtop ~> itree F) (bmap : rmap (block dtyp))
    (va : Option (@ptr Params.PROV Params.PTR)) (f s : block_id) (b : block dtyp)
    (hb : RM.find s bmap = some b) :
    interp h (denote_ocfg_map bmap va (f, s)) =
      ITree.bind (interp h (denote_block b f va)) (fun bd => match bd with
        | .inr dv => Ret (.inr dv)
        | .inl tgt => Tau (interp h (denote_ocfg_map bmap va (s, tgt)))) := by
  rw [denote_ocfg_map_some bmap va f s b hb, interp_bind]
  congr 1
  funext bd
  cases bd <;> simp only [interp_ret, interp_tau]

theorem interp_state_denote_ocfg_map_some {S : Type} (h : CFGEtop ~> stateT S (itree F))
    (bmap : rmap (block dtyp)) (va : Option (@ptr Params.PROV Params.PTR)) (f s : block_id)
    (b : block dtyp) (hb : RM.find s bmap = some b) (st : S) :
    interp_state h (denote_ocfg_map bmap va (f, s)) st =
      ITree.bind (interp_state h (denote_block b f va) st) (fun sx => match sx.2 with
        | .inr dv => Ret (sx.1, .inr dv)
        | .inl tgt => Tau (interp_state h (denote_ocfg_map bmap va (s, tgt)) sx.1)) := by
  rw [denote_ocfg_map_some bmap va f s b hb, interp_state_bind]
  congr 1
  funext sx
  rcases sx with ⟨st', bd⟩
  cases bd <;> simp only [interp_state_ret, interp_state_tau]

theorem interp_state_denote_ocfg_map_none {S : Type} (h : CFGEtop ~> stateT S (itree F))
    (bmap : rmap (block dtyp)) (va : Option (@ptr Params.PROV Params.PTR)) (f s : block_id)
    (hb : RM.find s bmap = none) (st : S) :
    interp_state h (denote_ocfg_map bmap va (f, s)) st = Ret (st, .inl (f, s)) := by
  rw [denote_ocfg_map_none bmap va f s hb, interp_state_ret]

/-- A block's code, instruction by instruction, under `interp_state`. -/
theorem interp_state_denote_code_cons {S : Type} (h : CFGEtop ~> stateT S (itree F))
    (i : (instr_id × instr dtyp) × List (metadata dtyp)) (c : code dtyp)
    (va : Option (@ptr Params.PROV Params.PTR)) (st : S) :
    interp_state h (denote_code (i :: c) va) st =
      ITree.bind (interp_state h (denote_instr i va) st) (fun sx =>
        interp_state h (denote_code c va) sx.1) := by
  rw [denote_code_cons, interp_state_bind]

theorem interp_state_denote_block {S : Type} (h : CFGEtop ~> stateT S (itree F))
    (b : block dtyp) (bid_from : block_id) (va : Option (@ptr Params.PROV Params.PTR)) (st : S) :
    interp_state h (denote_block b bid_from va) st =
      ITree.bind (interp_state h (denote_phis bid_from (blk_phis b)) st) (fun sx =>
      ITree.bind (interp_state h (denote_code (blk_code b) va) sx.1) (fun sx =>
      interp_state h (denote_terminator (blk_term b)) sx.1)) := by
  rw [denote_block_eq, interp_state_bind]
  congr 1
  funext sx
  rw [interp_state_bind]

end interpreted

end Vellvm.Semantics.Denotation
