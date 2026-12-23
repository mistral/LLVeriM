import Equiv.Whole.GlueF1
import Equiv.Sim.Call

/-!
# Call glue for GlueF1: the callee definition; the `tail` hide

`call_site_sim` (`Equiv/Sim/Instr.lean`) identifies a call's callee **by name**: Vellvm's callee
operand is the global `@s`, LLVM2Lean's is `.defined g` with `m.funcs[g]? = some fn` and
`fn.name = s`. `GlueF1.StepF1`'s call alternative needs the Vellvm callee as a **definition**:
`lookup_defn fv F = some (denote_function dfg)` where `fv` is `@s`'s value in the global
environment, plus `dfg`'s prototype facts (`Run_function_enter`'s conditions). This file closes
that gap under `Corr` and `GlueF1.FunTable`:

* `findBlock_ocfg_map`: Vellvm's block map finds the block `Corr`'s `findBlock` finds.
* `Forall3.get`: a position of a `Forall3` (`CorrWith` relates definitions, functions and
  witnesses by position).
* `callee_defn`: for `CorrWith ws q m`, a function `g` (`fn`) of `m` and a table `F` of `q` at the
  global environment `genv` (`FunTable q F genv`), the value `fv` of `@fn.name` in `genv` resolves
  to the definition `dfg` of `q` at the same position, which is `FuncRel`-related to `fn`; so `dfg`
  has `fn`'s name and arity, no parameter, return or function attribute, the C calling
  convention, and its entry block in the block map.
* `callee_of_site`: the two together at a call site (`call_site_sim`'s `@s`, with `s = fn.name`).
* `check_callee_of_lookup`: `check_callee` passes for a non-null `fv`. Whether `fv` is null is a
  fact of Vellvm's global allocation, not of `Corr`; `FunTable` records it as its first field
  (`callee_of_site` takes it from there; `interpreter`'s table gives non-null addresses).

Who discharges `FunTable`: it is a premise here, discharged once at the whole-program entry
(the whole-program builder, from Vellvm's global allocation of the program's definitions). `FunTable`
looks definitions up by name (`RM.find`), so it is satisfiable for a program with two definitions
of the same name only if their denotations agree; well-formed LLVM modules have unique function
names, and the whole-program builder must use that uniqueness when it constructs `FunTable`.

Axioms: propext, Classical.choice, Quot.sound only.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation
open Equiv.Corr

set_option autoImplicit false

namespace Equiv.Whole.CallGlue

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Vellvm's block map (`ocfg_map`, a `foldr` of `RM.add`: the first block with an id wins) finds
the block `findBlock` finds. -/
theorem findBlock_ocfg_map (bid : block_id) (bs : List (block dtyp)) :
    RM.find bid (ocfg_map bs) = findBlock bid bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h := Equiv.Sim.RMLaw.find_insert bid (blk_id b) b (ocfg_map bs)
    show Std.TreeMap.get? (Std.TreeMap.insert (ocfg_map bs) (blk_id b) b) bid = _
    rw [h]
    unfold findBlock at ih ⊢
    rw [List.find?_cons]
    by_cases hb : blk_id b = bid
    · simp [hb]
    · simp only [hb, ite_false, decide_false]
      exact ih

/-- A position of a `Forall3`. -/
theorem Forall3.get {α β γ : Type} {R : α → β → γ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ}, Forall3 R as bs cs →
    ∀ {i : Nat} {b : β}, bs[i]? = some b → ∃ a c, as[i]? = some a ∧ cs[i]? = some c ∧ R a b c
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons hr hs, 0, _, h => by simp at h; subst h; exact ⟨_, _, rfl, rfl, hr⟩
  | _, _, _, .cons _ hs, i + 1, _, h => by simpa using Forall3.get hs (i := i) (by simpa using h)

/-- **The callee's Vellvm definition.** Under `CorrWith ws q m`, the function `g` (`fn`) of `m` is
related (`FuncRel`) to the definition `dfg` of `q` at the same position, and a function table `F`
of `q` at the global environment `genv` (`GlueF1.FunTable`) holds `dfg` at the address `fv` that
`genv` gives `@fn.name`, the global a call site of `g` names (`call_site_sim`). `dfg` then satisfies
`StepF1`'s call conditions: the C calling convention, no return or parameter attribute, no
function attribute, `fn`'s arity, and (when `fn` has an entry block) an entry block in its block
map. -/
theorem callee_defn {ws : List FnWit} {q : VProg} {m : LLVM2Lean.IR.Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {g : LLVM2Lean.IR.FnId} {fn : LLVM2Lean.IR.Func}
    (hC : CorrWith ws q m) (hT : Equiv.Whole.GlueF1.FunTable q F genv) (hg : m.funcs[g]? = some fn)
    (hA : ∀ d ∈ q.m_definitions, (dc_param_attrs (df_prototype d)).1 = [] ∧
      (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true) :
    ∃ (dfg : definition dtyp (cfg dtyp)) (w : FnWit) (fv : dvalue),
      q.m_definitions[g]? = some dfg ∧ ws[g]? = some w ∧ FuncRel m w dfg fn ∧
      dfg ∈ q.m_definitions ∧
      dc_name (df_prototype dfg) = Name (string.ofString fn.name) ∧
      RM.find (Name (string.ofString fn.name)) genv = some fv ∧
      lookup_defn fv F = some (denote_function dfg) ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype dfg))) = true ∧
      (dc_param_attrs (df_prototype dfg)).1 = [] ∧
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true ∧
      (df_args dfg).length = fn.ty.params.length ∧
      (∀ b, fn.blocks[0]? = some b →
        ∃ b0, RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h3, -⟩ := hC
  have hg' : m.funcs.toList[g]? = some fn := by simpa using hg
  obtain ⟨dfg, w, hd, hw, hF⟩ := Forall3.get h3 hg'
  have hmem : dfg ∈ q.m_definitions := List.mem_of_getElem? hd
  obtain ⟨fv, hfv, hl⟩ := hT.2 dfg hmem
  have hn := hF.name
  have hl0 := hF.label0
  obtain ⟨hpa1, hpa2, hat⟩ := hA dfg hmem
  refine ⟨dfg, w, fv, hd, hw, hF, hmem, hn, hn ▸ hfv, hl, ?_, hpa1, hpa2, hat, hF.len, ?_⟩
  · show cconv_eqb CC_Ccc (anns_cconv dfg.df_prototype.dc_annotations) = true
    rw [hF.cconv]; rfl
  · intro b hb
    obtain ⟨bid, vb, hb1, hb2, -⟩ := hF.blocks 0 b hb
    rw [hl0] at hb1; cases hb1
    exact ⟨vb, by rw [findBlock_ocfg_map]; exact hb2⟩

/-- **`check_callee` passes** for a callee found in a table `F` that has no function at the null
address (`hnull`). `lookup_defn` finds only pointers, and a pointer whose address `F` maps is not
null. `hnull` is a fact of Vellvm's allocation of the functions' globals (`interpreter`'s table
maps non-null addresses), not of `Corr`; `GlueF1.FunTable` records it as its first field. -/
theorem check_callee_of_lookup {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {fv : dvalue}
    {d : function_denotation} (hl : lookup_defn fv F = some d)
    (hnull : Vellvm.Utils.IntMaps.lookup
      (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) F = none) :
    Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () := by
  match fv, hl with
  | DVALUE_Base (DVALUE_Pointer a), hl =>
    apply Equiv.Sim.VInstr.check_callee_ptr
    simp only [lookup_defn] at hl
    cases h : Z.eqb (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int a)
        (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null)
    · rfl
    · have : Vellvm.Semantics.Interfaces.Pointer.ptr_to_int a =
          Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null := by
        rw [Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq] at h
        exact Equiv.Bridge.Num.Z_toInt_inj h
      rw [this, hnull] at hl; cases hl

/-- **A call site's callee value** (the form `call_sim` and `StepF1` use): at a call site of `g`
(`call_site_sim`: the Vellvm callee is the global `@s`, `string.ofString fn.name = s`), the value
`fv` that the global environment `genv` gives `@s` is the address of `g`'s Vellvm definition `dfg`
in `F`, and `check_callee` passes (`FunTable`'s first field: `F` maps nothing at the null address). -/
theorem callee_of_site {ws : List FnWit} {q : VProg} {m : LLVM2Lean.IR.Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {g : LLVM2Lean.IR.FnId} {fn : LLVM2Lean.IR.Func} {s : string} {fv : dvalue}
    (hC : CorrWith ws q m) (hT : Equiv.Whole.GlueF1.FunTable q F genv) (hg : m.funcs[g]? = some fn)
    (hn : string.ofString fn.name = s) (hfv : RM.find (Name s) genv = some fv) :
    ∃ (dfg : definition dtyp (cfg dtyp)) (w : FnWit),
      q.m_definitions[g]? = some dfg ∧ ws[g]? = some w ∧ FuncRel m w dfg fn ∧
      lookup_defn fv F = some (denote_function dfg) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h3, -⟩ := hC
  have hg' : m.funcs.toList[g]? = some fn := by simpa using hg
  obtain ⟨dfg, w, hd, hw, hF⟩ := Forall3.get h3 hg'
  obtain ⟨fv', hfv', hl⟩ := hT.2 dfg (List.mem_of_getElem? hd)
  rw [hF.name, hn, hfv] at hfv'; cases hfv'
  exact ⟨dfg, w, hd, hw, hF, hl, check_callee_of_lookup hl hT.1⟩

/-! ## The `tail` hide in F1

`call_sim`'s `tail` conjunct runs the callee from `s₀.setMem (s₀.hideMem true)` and resumes at
`s₂.setMem (s₂.hideMem false)`; Vellvm ignores `tail`. Of the two ways to reconcile them
the cheaper one in F1 is **`TopFrameEmpty`** (the caller's frame owns
no block; F1 has no `alloca`): `St.hideMem_of_empty` makes both hides the identity, so the `tail`
conjunct is the plain one, and no `MemRel` is needed. The invariant costs nothing to carry:
`TopFrameEmpty` reads only `mem.frames`; it holds at entry (`enterSt_topFrameEmpty`), F1's code
does not change the state (`code_sim` runs `instsB` at the same `s`), and a call returns the
caller's frames (`GlueF1.FrameBack`, `topFrameEmpty_of_frameBack`). At F3+ (an `alloca` before a
`tail` call) this no longer holds and the glue must carry the hidden state instead.
-/

/-- `TopFrameEmpty` reads only the memory's frames. -/
theorem topFrameEmpty_of_frames {m₁ m₂ : LLVM2Lean.IR.Mem} (h : m₂.frames = m₁.frames)
    (ht : LLVM2Lean.IR.TopFrameEmpty m₁) : LLVM2Lean.IR.TopFrameEmpty m₂ := by
  obtain ⟨fr, frs, hf, he⟩ := ht
  exact ⟨fr, frs, h.trans hf, he⟩

/-- A call that returns the caller's frames (`FrameBack`) keeps `TopFrameEmpty`. -/
theorem topFrameEmpty_of_frameBack {s₀ s : LLVM2Lean.IR.St} (h : Equiv.Whole.GlueF1.FrameBack s₀ s)
    (ht : LLVM2Lean.IR.TopFrameEmpty s₀.mem) : LLVM2Lean.IR.TopFrameEmpty s.mem :=
  topFrameEmpty_of_frames h.2.2.2 ht

/-- **The hide and the reveal of a `tail` call are the identity** on a state whose innermost
frame owns no block. -/
theorem hide_of_topFrameEmpty {s : LLVM2Lean.IR.St} (ht : LLVM2Lean.IR.TopFrameEmpty s.mem)
    (h : Bool) : s.setMem (s.hideMem h) = s := by
  rw [LLVM2Lean.IR.St.hideMem_of_empty ht]; rfl

/-- `TopFrameEmpty` holds at a function's entry. -/
theorem topFrameEmpty_enterSt (cfg : LLVM2Lean.IR.SemCfg) (f : LLVM2Lean.IR.FnId)
    (a : LLVM2Lean.IR.FnAttrs) (s : LLVM2Lean.IR.St) :
    LLVM2Lean.IR.TopFrameEmpty (LLVM2Lean.IR.enterSt cfg f a s).mem :=
  LLVM2Lean.IR.enterSt_topFrameEmpty cfg f a s

end Equiv.Whole.CallGlue
