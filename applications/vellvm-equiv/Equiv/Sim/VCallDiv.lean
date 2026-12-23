import Equiv.Sim.VLibCall
import Equiv.Sim.VNoundef
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Attributes Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Equiv.Sim
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Provenance Vellvm.Utils.IntMaps
open Vellvm.Syntax.RawIdMaps

/-!
# Divergence inside a call, Vellvm side

`obs_main0_div` covers an `@main` whose own graph loops for ever. A program whose `@main` calls a
function that loops for ever (D-0035's `isqrt_newton_osc` programs: `isqrt(3)` never ends) needs the
divergence to pass through the call knot. This file states that once, for any call depth.

* `Spins t`: `t` reaches an infinite chain of guarded `Tau` steps (`ObsV_div_of_TauTo`'s premise as
  a predicate). It is closed under `Tau`-prefixes (`Spins.tauTo`) and `bind` (`Spins.bind`), and a
  spinning Vellvm tree diverges without output (`Spins.obs`).
* `CallSpins ctx c s`: the call event `c`, handled by `ctx` from `s`, spins whatever the caller does
  next (the analogue of `CallUbSpec`).
* `CallSpinLaw ctx r`: a call event that spins under the handler `ctx` spins under the runner `r`. `VRunner` has it
  (`callSpinLaw_VRunner`), and `excRunner`/`bindRunner` keep it.
* `BodySpins ctx body s`: a function body spins under every runner with the law for `ctx`.
  It holds when the body runs an infinite sequence of jumping blocks (`bodySpins_of_blocks`) or
  reaches a spinning call event (`bodySpins_of_call`).
* `inertAttrs`, `apply_attrs_inert`: parameter attributes that `apply_attrs` ignores on a
  well-defined value (`noundef`, `nofree`, `readnone`, `readonly`, `writeonly`, `noalias`,
  `nocapture`, `captures(..)`), as clang -O1 and above put on `@main`'s `argv`.
* `callSpins_of_body`: a call to a defined function whose body spins, spins. Parameter attributes
  must be `inertAttrs`, on well-defined arguments.
* `obs_main_spins`: if the top-level call of `@main` spins, the program diverges without output.

The axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Parameter attributes that `apply_attrs` ignores: they constrain memory effects or aliasing,
not the value (`noundef` holds on a well-defined value). -/
def attrInert (a : param_attr) : Bool :=
  match a with
  | PARAMATTR_Noundef | PARAMATTR_Nofree | PARAMATTR_Readnone | PARAMATTR_Readonly
  | PARAMATTR_Writeonly | PARAMATTR_Noalias | PARAMATTR_Nocapture | PARAMATTR_Captures _ => true
  | _ => false

/-- Attribute lists made only of `attrInert` attributes (e.g. clang -O1's
`ptr nofree noundef readnone captures(none) %argv`). -/
def inertAttrs (attrs : List param_attr) : Bool := attrs.all attrInert

theorem find_option_inert {B : Type} (f : param_attr → Option B) (hf : ∀ a, attrInert a = true → f a = none)
    (l : List param_attr) (hl : inertAttrs l = true) : Vellvm.Utils.ListUtil.find_option f l = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [inertAttrs, List.all_cons, Bool.and_eq_true] at hl
    simp only [Vellvm.Utils.ListUtil.find_option, hf a hl.1]
    exact ih hl.2

/-- isqrt_newton_osc.O1's `@main` `argv` attributes are inert; `nonnull` (which can make poison) is not. -/
example : inertAttrs [PARAMATTR_Nofree, PARAMATTR_Noundef, PARAMATTR_Readnone, PARAMATTR_Captures ([], [])] = true := rfl
example : inertAttrs [PARAMATTR_Noundef, PARAMATTR_Nonnull] = false := rfl

/-- On a well-defined value, inert attributes return the value unchanged. -/
theorem apply_attrs_inert {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (attrs : List param_attr) (ha : inertAttrs attrs = true)
    (msg : string) (t : dtyp) (v : dvalue) (hv : dvalue_well_defined v = true) :
    (apply_attrs attrs msg t v : itree E dvalue) = Ret v := by
  have hn : attrs.any attr_is_nonnull = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨a, hm, h⟩ := List.any_eq_true.mp h
    have := List.all_eq_true.mp ha a hm
    cases a <;> simp_all [attr_is_nonnull, attrInert]
  have h1 : value_attr_nonnull attrs v = v := by
    unfold value_attr_nonnull; split <;> simp [hn]
  have h2 : ∀ w, value_attr_align attrs w = w := fun w => by
    have := find_option_inert attr_align (fun a h => by cases a <;> simp_all [attr_align, attrInert]) attrs ha
    unfold value_attr_align; rw [this]; split <;> first | rfl | (rename_i heq; cases heq)
  have h3 : ∀ w, value_attr_range attrs w = w := fun w => by
    have := find_option_inert attr_range (fun a h => by cases a <;> simp_all [attr_range, attrInert]) attrs ha
    unfold value_attr_range; rw [this]; split <;> first | rfl | (rename_i heq; cases heq)
  have h4 : ∀ w, value_attr_nofpclass attrs t w = w := fun w => by
    have := find_option_inert attr_nofpclass (fun a h => by cases a <;> simp_all [attr_nofpclass, attrInert]) attrs ha
    unfold value_attr_nofpclass; rw [this]
  have h5 := find_option_inert attr_dereferenceable (fun a h => by cases a <;> simp_all [attr_dereferenceable, attrInert]) attrs ha
  simp only [apply_attrs, apply_value_attrs, value_attrs_poison, h1, h2, h3, h4, hv,
    assert_attrs_dereferenceable, h5, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ite_false, EOU_to_itree, ITree.pure_eq, ITree.bind_eq]
  show ITree.bind (Ret v) (fun v => ITree.bind (Ret ()) fun _ => Ret v) = _
  simp only [bind_ret_l]

theorem apply_args_attrs_inert {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (attrss : List (List param_attr)) (h : attrss.all inertAttrs = true) (msg : string)
    (args : List (dtyp × dvalue)) (hv : args.all (fun a => dvalue_well_defined a.2) = true) :
    (apply_args_attrs attrss msg args : itree E _) = Ret args := by
  induction args generalizing attrss with
  | nil => rfl
  | cons a args ih =>
    obtain ⟨t, v⟩ := a
    simp only [List.all_cons, Bool.and_eq_true] at hv
    cases attrss with
    | nil => simp only [apply_args_attrs, apply_attrs_nil, ITree.bind_eq, bind_ret_l, ih [] rfl hv.2, ITree.pure_eq]
    | cons a r =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [apply_args_attrs, apply_attrs_inert a h.1 _ _ _ hv.1, ITree.bind_eq, bind_ret_l,
        ih r h.2 hv.2, ITree.pure_eq]

/-- **`t` spins**: it reaches, through `Tau`s, an infinite chain of guarded `Tau` steps. -/
def Spins {E : Type → Type} {R : Type} (t : itree E R) : Prop :=
  ∃ X : Nat → itree E R, TauTo t (X 0) ∧ ∀ i, TauTo (X i) (Tau (X (i + 1)))

theorem Spins.tauTo {E : Type → Type} {R : Type} {t u : itree E R} (h : TauTo t u) (hu : Spins u) :
    Spins t := by
  obtain ⟨X, h0, hX⟩ := hu
  exact ⟨X, h.trans h0, hX⟩

theorem Spins.bind {E : Type → Type} {R S : Type} {t : itree E R} (h : Spins t) (k : R → itree E S) :
    Spins (ITree.bind t k) := by
  obtain ⟨X, h0, hX⟩ := h
  refine ⟨fun i => ITree.bind (X i) k, TauTo.bind_left h0 k, fun i => ?_⟩
  have := TauTo.bind_left (hX i) k
  rw [bind_tau] at this
  exact this

/-- **A spinning Vellvm tree diverges without output.** -/
theorem Spins.obs {t : V.Tree} (h : Spins t) : ObsV t (.div fun _ => .ok {}) := by
  obtain ⟨X, h0, hX⟩ := h
  exact ObsV_div_of_TauTo t X h0 hX

/-- **The call `c`, handled by `ctx` from `s`, spins**, under every continuation. -/
def CallSpins (ctx : CallE ~> CFGtop) (c : CallE (exc ⊕ dvalue)) (s : FusedS) : Prop :=
  ∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T), Spins (VRun ctx (ITree.bind (ctx c) k) s)

/-- **The call-spin law** of a runner, for the handler `ctx`: a call event whose handling by `ctx`
spins, spins under `r`. -/
def CallSpinLaw {R O : Type} (ctx : CallE ~> CFGtop) (r : Runner R O) : Prop :=
  ∀ (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS),
    CallSpins ctx c s → Spins (r.run (Vis (.inl1 c) k) s)

theorem callSpinLaw_VRunner (ctx : CallE ~> CFGtop) (R : Type) : CallSpinLaw ctx (VRunner ctx R) := by
  intro c k s h
  show Spins (VRun ctx (Vis (.inl1 c) k) s)
  rw [VRun_call_event]
  exact Spins.tauTo (.tau (.refl _)) (h k)

theorem CallSpinLaw.exc {R O A : Type} {ctx : CallE ~> CFGtop} {r : Runner R O} (h : CallSpinLaw ctx r)
    (K : exc ⊕ A → CFGtop R) : CallSpinLaw ctx (excRunner r K) := by
  intro c k s hc
  show Spins (r.run (ITree.bind (run_exc (Vis (.inl1 c) k)) K) s)
  rw [run_exc_vis]
  simp only [exc_of_event, bind_vis]
  exact h c _ s hc

theorem CallSpinLaw.bind {R O O' : Type} {ctx : CallE ~> CFGtop} {r : Runner R O} (h : CallSpinLaw ctx r)
    (K : O → MCFGbot O') : CallSpinLaw ctx (bindRunner r K) := by
  intro c k s hc
  exact (h c k s hc).bind K

/-- **A function body spins** from `s` under every runner with the call-spin law for `ctx`. -/
def BodySpins (ctx : CallE ~> CFGtop) (body : CFGtop dvalue) (s : FusedS) : Prop :=
  ∀ {O : Type} (r : Runner dvalue O), CallSpinLaw ctx r → Spins (r.run body s)

/-- An infinite run of jumping blocks spins (`ObsV_div_of_blocks`' chain). -/
theorem spins_of_blocks {R O : Type} (r : Runner R O) (bmap : rmap (block dtyp))
    (va : Option _) (K : (block_id × block_id) ⊕ dvalue → CFGtop R)
    (f s : Nat → block_id) (b : Nat → block dtyp) (st : Nat → FusedS)
    (hf : ∀ i, f (i + 1) = s i)
    (hb : ∀ i, RM.find (s i) bmap = some (b i))
    (hblk : ∀ i (k : block_id ⊕ dvalue → CFGtop R),
      TauTo (r.run (ITree.bind (denote_block (b i) (f i) va) k) (st i))
        (r.run (k (.inl (s (i + 1)))) (st (i + 1)))) :
    Spins (r.run (ITree.bind (denote_ocfg_map bmap va (f 0, s 0)) K) (st 0)) := by
  refine ⟨fun i => r.run (ITree.bind (denote_ocfg_map bmap va (f i, s i)) K) (st i), .refl _, fun i => ?_⟩
  have := Run_ocfg_jump r bmap va (f i) (s i) (s (i + 1)) (b i) (hb i) (st i) (st (i + 1)) (hblk i) K
  simpa only [hf] using this

/-- **(a) A graph whose blocks jump for ever spins**: from its `init` block, in state `st 0`, block
`b i` (at `s i`, entered from `f i`) jumps to `s (i + 1)` in state `st (i + 1)`, under every
runner. -/
theorem bodySpins_of_blocks (ctx : CallE ~> CFGtop) (g : cfg dtyp) (va : Option ptr)
    (f s : Nat → block_id) (b : Nat → block dtyp) (st : Nat → FusedS)
    (hf0 : f 0 = init g) (hs0 : s 0 = init g)
    (hf : ∀ i, f (i + 1) = s i)
    (hb : ∀ i, RM.find (s i) (ocfg_map (blks g)) = some (b i))
    (hbody : ∀ {R O : Type} (r : Runner R O) (i : Nat) (k : block_id ⊕ dvalue → CFGtop R),
      TauTo (r.run (ITree.bind (denote_block (b i) (f i) va) k) (st i))
        (r.run (k (.inl (s (i + 1)))) (st (i + 1)))) :
    BodySpins ctx (denote_cfg_map (ocfg_map (blks g)) g va) (st 0) := by
  intro O r _
  obtain ⟨X, hX⟩ : ∃ X, denote_cfg_map (ocfg_map (blks g)) g va =
      ITree.bind (denote_ocfg_map (ocfg_map (blks g)) va (init g, init g)) X :=
    ⟨_, denote_cfg_map_eq _ _ _⟩
  have := spins_of_blocks r (ocfg_map (blks g)) va X f s b st hf hb (fun i k => hbody r i k)
  rw [hf0, hs0] at this
  rw [hX]; exact this

/-- **(b) A body that reaches a spinning call event spins**: under every runner, the body reaches, through `Tau`s, the call event `c` in state `s'`, and `c` spins from `s'`. -/
theorem bodySpins_of_call (ctx : CallE ~> CFGtop) (body : CFGtop dvalue) (s : FusedS)
    (c : CallE (exc ⊕ dvalue)) (s' : FusedS) (hc : CallSpins ctx c s')
    (hpre : ∀ {O : Type} (r : Runner dvalue O),
      ∃ k : exc ⊕ dvalue → CFGtop dvalue, TauTo (r.run body s) (r.run (Vis (.inl1 c) k) s')) :
    BodySpins ctx body s := by
  intro O r hl
  obtain ⟨k, hk⟩ := hpre r
  exact Spins.tauTo hk (hl c k s' hc)

/-- Entering a defined function whose parameter attributes are inert (`inertAttrs`), on
well-defined arguments: `Run_function_enter` (Whole/Glue.lean) with the `inertAttrs` check. -/
private theorem Run_function_enter_inert {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (cc : cconv)
    (ret_t : dtyp) (args : List (dtyp × dvalue)) (s : FusedS)
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hpa : (dc_param_attrs (df_prototype df)).2.all inertAttrs = true)
    (hwd : args.all (fun a => dvalue_well_defined a.2) = true)
    (hlen : (df_args df).length = args.length)
    (k : exc ⊕ dvalue → CFGtop R) :
    ∃ K : exc ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_function df cc ret_t args) k) s)
        (r.run (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df)
          (some (callVa s)))) K) (callSt s df args)) := by
  refine ⟨fun rv => ITree.bind (ITree.bind pop_call_frame (fun _ =>
      check_call_return (dc_attrs (df_prototype df)) (dc_param_attrs (df_prototype df)).1 none
        (Vellvm.Syntax.ShowAST.show_raw_id (dc_name (df_prototype df))) ret_t (List.map Prod.snd args) rv)) k, ?_⟩
  rw [denote_function_eq]
  simp only [check_cconv, hcc, ite_true, EOU_pure_eq, bind_bind,
    apply_args_attrs_inert _ hpa _ args hwd, bind_ret_l,
    push_call_frame, combine_lists_varargs_eq _ _ hlen, EOU_to_itree, ITree.bind_eq, ITree.pure_eq]
  simp only [List.map_nil, mem_push_eq, stack_push_eq, alloca_eq, store_eq]
  refine (Run_vis_mem r MemPush _ s _ () (push_ok s.1)).trans ?_
  refine (Run_vis_stack r _ _ _ _ () (stack_push_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ _ (alloca_ok _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ () (store_ok _ _)).trans ?_
  simp only [bind_ret_l]
  exact .refl _

/-- **A call to a defined function whose body spins, spins.** The callee `df` is `fv`'s definition
in `F`; the call passes the callee, calling-convention, parameter-attribute and arity checks, and
`df`'s graph spins from the callee's entry state `callSt s df args` with varargs block
`callVa s`. -/
theorem callSpins_of_body (F : IntMap function_denotation) (df : definition dtyp (cfg dtyp))
    (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue)) (s : FusedS)
    (hfv : lookup_defn fv F = some (denote_function df))
    (hchk : check_callee fv = raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hpa : (dc_param_attrs (df_prototype df)).2.all inertAttrs = true)
    (hwd : args.all (fun a => dvalue_well_defined a.2) = true)
    (hlen : (df_args df).length = args.length)
    (hbody : BodySpins (mcfg_ctx F)
      (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some (callVa s))) (callSt s df args)) :
    CallSpins (mcfg_ctx F) (Call dt cc fv args) s := by
  intro T k
  show Spins (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt cc fv args)) k) s)
  rw [mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk]
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
  let r := VRunner (mcfg_ctx F) T
  obtain ⟨K, hK⟩ := Run_function_enter_inert r df cc dt args s hcc hpa hwd hlen k
  exact Spins.tauTo hK (hbody (excRunner r K) ((callSpinLaw_VRunner _ _).exc K))

/-- **(c) A program whose `@main` call spins diverges without output.** `t` reaches Vellvm's run of
the call of `@main` (`fv`, arguments `a`, from `s0`) followed by `mainK`, as
`interpreter_main_entry`/`interpreter_main_entry_F4` give it. -/
theorem obs_main_spins (t : V.Tree) (F : IntMap function_denotation) (dt : dtyp) (fv : dvalue)
    (a : List (dtyp × dvalue)) (s0 : FusedS)
    (h1 : TauTo t (ITree.bind (interp_mcfg (denote_mcfg F dt fv a) s0) mainK))
    (hc : CallSpins (mcfg_ctx F) (Call dt CC_Ccc fv a) s0) :
    ObsV t (.div fun _ => .ok {}) := by
  have he : interp_mcfg (denote_mcfg F dt fv a) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt CC_Ccc fv a)) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he] at h1
  exact (Spins.tauTo h1 ((hc Ret).bind mainK)).obs

end Equiv.Sim.VInstr
