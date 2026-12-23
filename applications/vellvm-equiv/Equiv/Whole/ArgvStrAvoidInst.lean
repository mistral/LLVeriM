import Equiv.Whole.ArgvStrAvoidTerm
import Equiv.Whole.FopSimF6
import Equiv.Whole.ArgvStrAvoidStore

/-!
# The L-side half of the `argv` lock: the head instruction's operands

Shared by the instruction cases of `ArgvStrAvoid` (`OpCase`, `LoadCase`, `StoreCase`): the
instruction at a function frame's `pc` reads no `@main` `argv` level, and each of its operands is
`OpdOff` (a register off the `argv` blocks, or a `ConstRel` constant). The instruction analogue of
`ArgvStrAvoidTerm.termRel_of`.

* `inst_noloc6`: `FragmentF5.inst_noloc5` with F6's facts in place of `instrOkD5`: `fbin` carries no
  flag (so no contraction list, `fop_facts6`) and an `alloca` no element count
  (`FactsF6.allocaMalloc_ok`).
* `instRel_of`: the head is `InstRel`-related, an `fbin` has no contraction, and it reads no
  `ArgvLvl` level (`argvUnusedD` of F6).
* `inst_opds`: every operand of a related instruction that is not a `call` or an `alloca` is an
  `OpdRel` operand.
* `opdOff_head`: hence, under F1 (`StrRegs`), each operand of the head is `OpdOff`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (OpdRel InstRel GepIdxsRel instUsesLoc opdIsLoc)

/-- **A related instruction reads no `argv` register** (`FragmentF5.inst_noloc5`), from F6's facts:
an `fbin` has no fast-math flag and an `alloca` no element count. -/
theorem inst_noloc6 {m sc id ins md i} {av : Equiv.Corr.LocalId} (h : InstRel m sc id ins md i)
    (hs : sc[1]? = some (some av))
    (hfm : ∀ x fop fm t e1 e2, id = .IId x → ins = .INSTR_Op (.OP_FBinop fop fm t e1 e2) → fm = [])
    (hal : ∀ t anns, ins = .INSTR_Alloca t anns →
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_num_elements anns = none)
    (hm : Equiv.Corr.instrMentionsD av ins = false) : instUsesLoc 1 i = false := by
  cases h with
  | op he =>
    simp only [Equiv.Corr.instrMentionsD] at hm
    have hx : ∀ {dt e o}, OpdRel m sc dt e o → Equiv.Corr.mentionsD av e = false →
        opdIsLoc 1 o = false :=
      fun h hm => Equiv.Corr.opd_noloc h hs hm
    cases he with
    | bin h1 h2 | vbin h1 h2 =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | icmp _ h1 h2 =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | shuffleVector _ h1 h2 _ =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2]
    | extractElement _ h1 h2 =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | insertValue _ _ h1 h2 _ =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | cast _ _ _ h1 | bitcastF _ _ _ h1 =>
      simp only [Equiv.Corr.mentionsD] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm]
    | freeze _ h1 =>
      simp only [Equiv.Corr.mentionsD] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm]
    | extractValue _ h1 _ =>
      simp only [Equiv.Corr.mentionsD] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm]
    | select _ _ h1 h2 h3 =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | insertElement _ _ h1 h2 h3 =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | gep _ h1 hi =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      have := Equiv.Corr.gepIdxs_noloc hi hs hm.2
      simp only [List.any_map, Function.comp_def, List.any_eq_false] at this
      simp only [instUsesLoc, Inst.opdTys, List.any_cons, List.any_map,
        Function.comp_def, hx h1 hm.1, Bool.false_or, List.any_eq_false]
      exact this
    | fneg _ _ h1 | fpext _ h1 | fptrunc _ _ h1 | fptoi _ _ h1 | itofp _ _ h1 =>
      simp only [Equiv.Corr.mentionsD] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm]
    | fcmp _ _ h1 h2 =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | fbin _ _ _ hcs h1 h2 =>
      simp only [Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at hm
      obtain rfl := hcs (by rw [hfm _ _ _ _ _ _ rfl rfl]; rfl)
      simp [instUsesLoc, Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
  | call hc =>
    obtain ⟨s, rfl, -, hcal, -, hargs, -⟩ := hc
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at hm
    have hA := Equiv.Corr.args_noloc hargs hs hm.2
    simp only [List.any_map, Function.comp_def] at hA
    simp only [instUsesLoc, Inst.opdTys, Call.opdTys]
    split
    · rename_i p he; rw [he] at hcal; cases hcal
    · simpa [Function.comp_def] using hA
  | alloca _ _ hcnt _ =>
    rw [hal _ _ rfl] at hcnt
    cases hcnt
    simp [instUsesLoc, Inst.opdTys, opdIsLoc]
  | load _ _ ho =>
    simp only [Equiv.Corr.instrMentionsD] at hm
    simp [instUsesLoc, Inst.opdTys, Equiv.Corr.opd_noloc ho hs hm]
  | store _ _ hv hp =>
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at hm
    simp [instUsesLoc, Inst.opdTys, Equiv.Corr.opd_noloc hv hs hm.1,
      Equiv.Corr.opd_noloc hp hs hm.2]

/-- **The instruction at `pc` of a block of a defined function**: `InstRel`-related to a Vellvm one,
an `fbin` without contraction list (F6 has no fast-math flag on `fbin`, `fop_facts6`), and it reads
no `@main` `argv` level (`argvUnusedD` of F6, through `sc0_argv` and `inst_noloc6`). -/
theorem instRel_of {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {i : Inst} (hi : b.insts[pc]? = some i) :
    (∃ sc id ins md, InstRel m sc id ins md i) ∧
      (∀ op fl ft a c cs, i = .fbin op fl ft a c cs → cs = []) ∧
      ∀ lvl, ArgvLvl m g lvl → instUsesLoc lvl i = false := by
  obtain ⟨p, fn0, l1, s1, ⟨hp, ⟨⟨ws, hCW⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  have hdm := List.mem_of_getElem? hd
  have hvb := List.mem_of_find?_eq_some hf
  have hB' := hB
  obtain ⟨sc0, -, -, -, hC, -, -⟩ := hB'
  -- F6's facts at a statement of the block
  have hfm : ∀ {id ins md}, ((id, ins), md) ∈ vb.blk_code →
      ∀ x fop fm t e1 e2, id = .IId x → ins = .INSTR_Op (.OP_FBinop fop fm t e1 e2) → fm = [] := by
    rintro id ins md hmem x fop fm t e1 e2 rfl rfl
    have h5 := FopSimF6.fop_facts6 hp hdm hvb hmem rfl
    simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at h5
    exact h5.1.1.1.2
  have hal : ∀ {id ins md}, ((id, ins), md) ∈ vb.blk_code → ∀ t anns, ins = .INSTR_Alloca t anns →
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_num_elements anns = none :=
    fun hmem t anns he => ((Equiv.Corr.FactsF6.allocaMalloc_ok hp hdm hvb hmem).1 t anns he).2
  obtain ⟨sc', id, ins, md, hI, hmem, -⟩ := codeRel_get_memS hC hi
  refine ⟨⟨_, _, _, _, hI⟩, ?_, ?_⟩
  · rintro op fl ft a c cs rfl
    cases hI with
    | op he =>
      cases he with
      | fbin _ _ _ hcs _ _ => exact hcs (by rw [hfm hmem _ _ _ _ _ _ rfl rfl]; rfl)
  · rintro lvl ⟨fn', hfn', rfl, hn, hl⟩
    rw [hg] at hfn'
    cases hfn'
    have hlen := hR.len
    rw [hl] at hlen
    obtain ⟨a0, av, hargs⟩ : ∃ a0 av, d.df_args = [a0, av] := by
      match h : d.df_args, hlen with
      | [a0, av], _ => exact ⟨a0, av, rfl⟩
    have hmain : Equiv.Fragment.isMain d.df_prototype.dc_name = true := by
      rw [hR.name, hn]; exact Equiv.Corr.name_main_iff.2 rfl
    have hargv : Equiv.Corr.argvOf d = some av := by simp [Equiv.Corr.argvOf, hmain, hargs]
    have hav := Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm
    have h0 := Equiv.Corr.argvUnusedD_of hav hargv
    rw [List.any_eq_false] at h0
    obtain ⟨sc1, h1, hC1, -, -⟩ :=
      Equiv.Corr.sc0_argv hR hW hargs (fun p _ => Equiv.Corr.scope_argv hR hW hargs p) hb hB
    have hvm := Bool.eq_false_iff.2 (h0 vb hvb)
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at hvm
    obtain ⟨sc2, id2, ins2, md2, hI2, hmem2, hsc⟩ := codeRel_get_memS hC1 hi
    have hins := List.any_eq_false.1 hvm.1.2 _ hmem2
    exact inst_noloc6 hI2 (hsc _ h1) (hfm hmem2) (hal hmem2) (by simpa using hins)


/-- The index operands of a related `getelementptr` are `OpdRel` operands. -/
theorem gepIdxs_opds {m sc} : ∀ {es os}, GepIdxsRel m sc es os →
    ∀ o ∈ os, ∃ dt e, OpdRel m sc dt e o.2
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
    intro o ho
    simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ⟨_, _, h⟩
    · exact gepIdxs_opds hs o ho

/-- **Every operand of a related instruction is an `OpdRel` operand**, except for a `call`'s and an
`alloca`'s (an `alloca`'s count may be a literal the scope does not relate) and an `fbin`'s
contraction operands (none, by `instRel_of`). -/
theorem inst_opds {m sc id ins md i} (h : InstRel m sc id ins md i) (hnc : ∀ c, i ≠ .call c)
    (hna : ∀ t cw n al sd, i ≠ .alloca t cw n al sd)
    (hcs : ∀ op fl ft a c cs, i = .fbin op fl ft a c cs → cs = []) :
    ∀ p ∈ i.opdTys, ∃ sc dt e, OpdRel m sc dt e p.1 := by
  cases h with
  | call _ => exact absurd rfl (hnc _)
  | alloca _ _ _ _ => exact absurd rfl (hna _ _ _ _ _)
  | load _ _ ho => simp [Inst.opdTys]; exact ⟨_, _, _, ho⟩
  | store _ _ hv hp _ =>
    simp only [Inst.opdTys, List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl)
    · exact ⟨_, _, _, hv⟩
    · exact ⟨_, _, _, hp⟩
  | op he =>
    cases he <;> simp only [Inst.opdTys, List.forall_mem_cons,
      List.forall_mem_append] <;>
      (repeat' apply And.intro) <;>
      (try exact ⟨_, _, _, by assumption⟩)
    all_goals (try simp only [List.not_mem_nil, false_imp_iff, imp_true_iff])
    case op.gep.right =>
      intro x hx
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      obtain ⟨dt, e, h⟩ := gepIdxs_opds (by assumption) o ho
      exact ⟨_, _, _, h⟩
    case op.fbin.right =>
      rw [hcs _ _ _ _ _ _ rfl]
      simp

/-- **The head's operands are off the `argv` blocks** (F1): every operand of the instruction at a
function frame's `pc`, other than a `call` or an `alloca`, is `OpdOff` in the frame's registers. A
register operand is not an `ArgvLvl` level (`instRel_of`), so `StrRegs` puts it off the blocks
(`regsOff`); a constant operand is `ConstRel` (`opdOff_of_rel`). -/
theorem opdOff_head {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {x : MCfg} (hR : StrRegs m sb x) {fr : FnFrame} (hfrm : .fn fr ∈ cfgFrames x.1) {fn : Func}
    (hfe : m.funcs[fr.fn]? = some fn) {b : Block} (hb : fn.blocks[fr.blk]? = some b) {i : Inst}
    (hi : b.insts[fr.pc]? = some i) (hnc : ∀ c, i ≠ .call c)
    (hna : ∀ t cw n al sd, i ≠ .alloca t cw n al sd) :
    ∀ p ∈ i.opdTys, OpdOff sb fr.env p.1 := by
  obtain ⟨⟨sc, id, ins, md, hI⟩, hcs, hu⟩ := instRel_of hc hfe hb hi
  intro p hp
  obtain ⟨sc', dt, e, ho⟩ := inst_opds hI hnc hna hcs p hp
  refine opdOff_of_rel ho fun lvl he v hv => regsOff hR hfrm (fun hA => ?_) v hv
  have h := hu lvl hA
  simp only [instUsesLoc, List.any_eq_false] at h
  have := h p hp
  rw [he] at this
  simp [opdIsLoc] at this

end Equiv.Whole.ArgvStrEq
