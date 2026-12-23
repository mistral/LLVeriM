import Equiv.Corr.Defs
import LLVM2Lean.IR.Syntax.Sound

/-!
# Scopes along the dominator tree

**Status: fully proved.** `of_corrWith` gives the premises
(`FuncRel`, `Func.wf`) for each function of a module related by `CorrWith`. Instance:
`Equiv/Whole/ScopeExamples.lean` (`phi2.ll`).

`Equiv.Corr.BlockRel` gives each block `l` the scope of its terminator, `w.scopes[l]`, as the entry
scope `sc0` followed by the code's slots, where `sc0` is the inherited prefix `dsc.take b.inherit` of
the immediate dominator's scope `dsc`, then the φ-nodes (the arguments for the entry block). On the
LLVM2Lean side the same structure is `Func.endCtx` (`IR/Syntax/Wf.lean:575`), and the checker
(`Func.wf`) makes `inherit` the size of the dominator's end context (`Block.certOk_ok`).

This file proves what the block-by-block simulation of a whole function
(`Equiv/Whole/Rel.lean`) needs about these scopes, for a function with `FuncRel m w d fn` and
`Func.wf m fn = .ok ()`:

* **(b) lengths** (`scope_length`): `w.scopes[l]` has the size of `fn.endCtx l`, so `inherit` takes
  the whole dominator scope (`take_inherit`).
* **(a) prefixes** (`scope_entry`, `scope_prefix`, `jump_scope`, `jump_ctx`): a block's scope is its
  dominator's scope followed by its φ-nodes and code; the scope of an ancestor in the dominator tree
  is a prefix of a descendant's; and at a jump from `src` to `tgt` (whose idom dominates `src`,
  `Edge.wf_ok`), the source scope cut at `tgt`'s `inherit` is the target's inherited scope, on both
  sides (`Scope` and `Ctx`).
* **(c) SSA** (`scope_nodup`, `jump_nodup`, `code_fresh`): the locals of a scope are distinct, which
  gives the `Nodup`/freshness premises of `EnvRel.jump` and `EnvRel.push`.
-/

namespace Equiv.Whole.Scope

open Equiv.Corr (FuncRel FnWit Scope VDef VBlock findBlock phiIds codeSlots slotOf)
open LLVM2Lean.IR (Func Module Block Label Ctx)

variable {m : Module} {w : FnWit} {d : VDef} {fn : Func}

/-- The Vellvm block of label `l` (`FuncRel`'s last clause). -/
def vblockOf (w : FnWit) (d : VDef) (l : Label) : Option VBlock :=
  (w.labels[l]?).bind fun bid => findBlock bid d.df_instrs.blks

/-! ## What `FuncRel` and `Func.wf` give per block -/

theorem codeRel_length {sc : Scope} {code : Equiv.Corr.VCode} {is : List LLVM2Lean.IR.Inst}
    (h : Equiv.Corr.CodeRel m sc code is) : code.length = is.length := by
  induction h <;> simp_all

theorem phiParams_length {ps : Equiv.Corr.VPhis} {ts : List LLVM2Lean.IR.Ty}
    (h : Equiv.Corr.PhiParamsRel ps ts) : ps.length = ts.length := by
  induction h <;> simp_all

/-- `FuncRel`'s clause for the block at label `l`. -/
theorem blockRel_at (hR : FuncRel m w d fn) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) :
    ∃ vb, vblockOf w d l = some vb ∧
      Equiv.Corr.BlockRel m d.df_instrs.blks w d.df_args fn.ty.ret l vb b := by
  obtain ⟨bid, vb, hl, hf, hB⟩ := hR.blocks l b hb
  exact ⟨vb, by simp [vblockOf, hl, hf], hB⟩

/-- A label with a scope has a block. -/
theorem block_of_scope (hR : FuncRel m w d fn) {l : Label} {sc : Scope} (hs : w.scopes[l]? = some sc) :
    ∃ b, fn.blocks[l]? = some b := by
  have hsl := hR.scopesLen
  have hlt : l < w.scopes.length := (List.getElem?_eq_some_iff.1 hs).1
  have hl : l < fn.blocks.size := hsl ▸ hlt
  exact ⟨fn.blocks[l], Array.getElem?_eq_getElem hl⟩

/-- The checker's certificate for block `l`. -/
theorem cert (hW : Func.wf m fn = .ok ()) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) :
    b.inherit = (fn.inCtx l).size ∧
      (l = 0 → b.idom = none ∧ b.landing = none ∧ b.params = fn.ty.params) ∧
      (l ≠ 0 → ∃ p, b.idom = some p ∧ p < l) :=
  LLVM2Lean.IR.Block.certOk_ok (LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)).cert

theorem idom_lt (hW : Func.wf m fn = .ok ()) {l p : Label} {b : Block} (hb : fn.blocks[l]? = some b)
    (hp : b.idom = some p) : p < l ∧ l ≠ 0 := by
  obtain ⟨-, h0, h1⟩ := cert hW hb
  by_cases hl : l = 0
  · rw [(h0 hl).1] at hp; cases hp
  · obtain ⟨p', hp', hlt⟩ := h1 hl
    rw [hp] at hp'; cases hp'; exact ⟨hlt, hl⟩

theorem inCtx_of_idom {l p : Label} {b : Block} (hb : fn.blocks[l]? = some b) (hp : b.idom = some p)
    (hpl : p < l) : fn.inCtx l = fn.endCtx p := by
  simp [Func.inCtx, Func.idomOf, hb, hp, hpl]

theorem inCtx_of_none {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) (hp : b.idom = none) :
    fn.inCtx l = #[] := by
  simp [Func.inCtx, Func.idomOf, hb, hp]

theorem endCtx_size {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) :
    (fn.endCtx l).size = (fn.inCtx l).size + b.params.length + b.insts.length := by
  rw [Func.endCtx_eq, hb]; simp [Block.localTys]; omega

/-! ## SSA facts of `FuncRel` -/

open Equiv.Corr (blockDefs) in
/-- The SSA clause of `FuncRel`, unfolded: arguments and each block's definitions are distinct, and
two different Vellvm blocks define disjoint locals, also disjoint from the arguments. -/
theorem ssa (hR : FuncRel m w d fn) :
    d.df_args.Nodup ∧ (∀ vb ∈ d.df_instrs.blks, (blockDefs vb).Nodup) ∧
    (∀ vb ∈ d.df_instrs.blks, ∀ x ∈ blockDefs vb, x ∉ d.df_args) ∧
    (∀ vb₁ ∈ d.df_instrs.blks, ∀ vb₂ ∈ d.df_instrs.blks, vb₁ ≠ vb₂ →
      ∀ x ∈ blockDefs vb₁, x ∉ blockDefs vb₂) := by
  have hN := hR.defsNodup
  rw [List.nodup_append] at hN
  obtain ⟨hA, hB, hAB⟩ := hN
  have hP := List.pairwise_flatMap.1 hB
  refine ⟨hA, hP.1, fun vb hvb x hx hxa => hAB x hxa x (List.mem_flatMap.2 ⟨vb, hvb, hx⟩) rfl, ?_⟩
  intro vb₁ h₁ vb₂ h₂ hne x hx₁ hx₂
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have hPw := List.pairwise_iff_getElem.1 hP.2
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hPw i j hi hj h x hx₁ x hx₂ rfl
  · exact hPw j i hj hi h x hx₂ x hx₁ rfl

/-- Different labels have different Vellvm blocks, which are blocks of the function. -/
theorem vblockOf_mem {l : Label} {vb : VBlock} (h : vblockOf w d l = some vb) :
    vb ∈ d.df_instrs.blks ∧ w.labels[l]? = some vb.blk_id := by
  simp only [vblockOf, Option.bind_eq_some_iff] at h
  obtain ⟨bid, hl, hf⟩ := h
  have hid : vb.blk_id = bid := by simpa [findBlock] using List.find?_some hf
  exact ⟨List.mem_of_find?_eq_some hf, hid ▸ hl⟩

theorem vblockOf_ne (hR : FuncRel m w d fn) {l₁ l₂ : Label} {v₁ v₂ : VBlock}
    (h₁ : vblockOf w d l₁ = some v₁) (h₂ : vblockOf w d l₂ = some v₂) (hne : l₁ ≠ l₂) : v₁ ≠ v₂ := by
  have hL := hR.labelsNodup
  rintro rfl
  have e₁ := (vblockOf_mem h₁).2
  have e₂ := (vblockOf_mem h₂).2
  have hlt : l₁ < w.labels.length := (List.getElem?_eq_some_iff.1 e₁).1
  exact hne ((hL.getElem?_inj hlt).1 (e₁.trans e₂.symm))

/-! ## The invariant, by induction along the dominator tree -/

open Equiv.Corr (blockDefs) in
/-- The scope of block `l`: its length is the end context's size, its locals are distinct, and each
is an argument or defined by a block whose label is at most `l` (one on its dominator chain). -/
theorem scope_inv (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) (l : Label) :
    ∀ sc : Scope, w.scopes[l]? = some sc →
      sc.length = (fn.endCtx l).size ∧ (sc.filterMap id).Nodup ∧
      ∀ x ∈ sc.filterMap id, x ∈ d.df_args ∨
        ∃ l' vb', l' ≤ l ∧ vblockOf w d l' = some vb' ∧ x ∈ blockDefs vb' := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro sc hs
  obtain ⟨b, hb⟩ := block_of_scope hR hs
  obtain ⟨vb, hvb, sc0, hif, -, -, hC, hsc, -⟩ := blockRel_at hR hb
  rw [hs] at hsc; cases hsc
  obtain ⟨hA, hD, hDA, hDD⟩ := ssa hR
  have hvm := (vblockOf_mem hvb).1
  have hcode := codeRel_length hC
  obtain ⟨hinh, h0, -⟩ := cert hW hb
  have hsz := endCtx_size (fn := fn) hb
  split at hif
  · rename_i hl0
    subst hl0
    obtain ⟨hid, -, hphi, hpl, rfl⟩ := hif
    have hin : fn.inCtx 0 = #[] := inCtx_of_none hb hid
    have hdefs : blockDefs vb = (codeSlots vb.blk_code).filterMap id := by
      simp [blockDefs, hphi, phiIds]
    refine ⟨?_, ?_, ?_⟩
    · simp [hsz, hin, hpl, codeSlots, hcode]
    · rw [List.filterMap_append, List.filterMap_map]
      simp only [Function.comp_def, id, List.filterMap_some]
      rw [← hdefs]
      exact List.nodup_append.2 ⟨hA, hD vb hvm, fun x hx y hy hxy => hDA vb hvm y hy (hxy ▸ hx)⟩
    · intro x hx
      rw [List.filterMap_append, List.filterMap_map] at hx
      simp only [Function.comp_def, id, List.filterMap_some, List.mem_append] at hx
      rcases hx with hx | hx
      · exact .inl hx
      · exact .inr ⟨0, vb, Nat.le_refl _, hvb, hdefs ▸ hx⟩
  · rename_i hl0
    obtain ⟨p, dsc, hp, hpl, hd, hpp, rfl⟩ := hif
    obtain ⟨hdl, hdN, hdX⟩ := ih p hpl dsc hd
    have hin : fn.inCtx l = fn.endCtx p := inCtx_of_idom hb hp hpl
    have htk : dsc.take b.inherit = dsc := by
      rw [hinh, hin, ← hdl]; exact List.take_length
    rw [htk]
    have hfm : (dsc ++ (phiIds vb.blk_phis).map some ++ codeSlots vb.blk_code).filterMap id =
        dsc.filterMap id ++ blockDefs vb := by
      simp [List.filterMap_append, blockDefs, Function.comp_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsz, hin, ← hdl]
      simp [codeSlots, hcode, phiIds, phiParams_length hpp]
      omega
    · rw [hfm]
      refine List.nodup_append.2 ⟨hdN, hD vb hvm, fun x hx y hy hxy => ?_⟩
      subst hxy
      rcases hdX x hx with hxa | ⟨l', vb', hl', hv', hx'⟩
      · exact hDA vb hvm x hy hxa
      · exact hDD vb' (vblockOf_mem hv').1 vb hvm (vblockOf_ne hR hv' hvb (Nat.ne_of_lt (Nat.lt_of_le_of_lt hl' hpl))) x hx' hy
    · intro x hx
      rw [hfm, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases hdX x hx with hxa | ⟨l', vb', hl', hv', hx'⟩
        · exact .inl hxa
        · exact .inr ⟨l', vb', Nat.le_of_lt (Nat.lt_of_le_of_lt hl' hpl), hv', hx'⟩
      · exact .inr ⟨l, vb, Nat.le_refl _, hvb, hx⟩

/-! ## (b) Lengths -/

/-- **(b)** The scope of block `l` has one slot per value of LLVM2Lean's end context. -/
theorem scope_length (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {l : Label} {sc : Scope}
    (hs : w.scopes[l]? = some sc) : sc.length = (fn.endCtx l).size :=
  (scope_inv hR hW l sc hs).1

/-- Every label has a scope. -/
theorem scope_exists (hR : FuncRel m w d fn) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) :
    ∃ sc, w.scopes[l]? = some sc := by
  obtain ⟨vb, -, sc0, -, -, -, -, hsc, -⟩ := blockRel_at hR hb
  exact ⟨_, hsc⟩

/-- `inherit` is the length of the immediate dominator's scope, so `BlockRel`'s `take` keeps it all. -/
theorem take_inherit (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {l p : Label} {b : Block}
    {dsc : Scope} (hb : fn.blocks[l]? = some b) (hp : b.idom = some p) (hd : w.scopes[p]? = some dsc) :
    b.inherit = dsc.length ∧ dsc.take b.inherit = dsc := by
  have hpl := (idom_lt hW hb hp).1
  have e : b.inherit = dsc.length := by
    rw [(cert hW hb).1, inCtx_of_idom hb hp hpl, scope_length hR hW hd]
  exact ⟨e, by rw [e]; exact List.take_length⟩

/-! ## (a) Prefixes -/

/-- **(a)** The scope of the entry block: the arguments, then the code's slots. -/
theorem scope_entry (hR : FuncRel m w d fn) {b : Block} (hb : fn.blocks[0]? = some b) :
    ∃ vb, vblockOf w d 0 = some vb ∧
      w.scopes[0]? = some (d.df_args.map some ++ codeSlots vb.blk_code) := by
  obtain ⟨vb, hvb, sc0, hif, -, -, -, hsc, -⟩ := blockRel_at hR hb
  simp only [↓reduceIte] at hif
  obtain ⟨-, -, -, -, rfl⟩ := hif
  exact ⟨vb, hvb, hsc⟩

/-- **(a)** The scope of a non-entry block: its immediate dominator's whole scope, then its φ-nodes,
then its code's slots. -/
theorem scope_entry_succ (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {l : Label} {b : Block}
    (hb : fn.blocks[l]? = some b) (hl : l ≠ 0) :
    ∃ p dsc vb, b.idom = some p ∧ p < l ∧ w.scopes[p]? = some dsc ∧ vblockOf w d l = some vb ∧
      w.scopes[l]? = some (dsc ++ (phiIds vb.blk_phis).map some ++ codeSlots vb.blk_code) := by
  obtain ⟨vb, hvb, sc0, hif, -, -, -, hsc, -⟩ := blockRel_at hR hb
  simp only [hl, ↓reduceIte] at hif
  obtain ⟨p, dsc, hp, hpl, hd, -, rfl⟩ := hif
  rw [(take_inherit hR hW hb hp hd).2] at hsc
  exact ⟨p, dsc, vb, hp, hpl, hd, hvb, by simpa [List.append_assoc] using hsc⟩

/-- **(a)** Dominance is a prefix of scopes, as `Func.endCtx_prefix` is of contexts. -/
theorem scope_prefix (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {a : Label} (b : Label)
    (h : fn.dominates a b = true) {sa sb : Scope} (ha : w.scopes[a]? = some sa)
    (hb : w.scopes[b]? = some sb) : sa <+: sb := by
  rw [Func.dominates] at h
  by_cases hab : a = b
  · subst hab; rw [ha] at hb; cases hb; exact List.prefix_refl _
  · simp only [Bool.or_eq_true, beq_iff_eq, hab, false_or] at h
    split at h
    · rename_i p hp
      by_cases hpb : p < b
      · simp only [hpb, ↓reduceIte] at h
        obtain ⟨bk, hbk⟩ := block_of_scope hR hb
        have hidom : bk.idom = some p := by simpa [Func.idomOf, hbk] using hp
        obtain ⟨p', dsc, vb, hp', -, hd, -, hsc⟩ :=
          scope_entry_succ hR hW hbk (idom_lt hW hbk hidom).2
        rw [hidom] at hp'; cases hp'
        rw [hb] at hsc; cases hsc
        have := scope_prefix hR hW p h ha hd
        exact this.trans (by rw [List.append_assoc]; exact List.prefix_append _ _)
      · simp [hpb] at h
    · cases h
termination_by b
decreasing_by all_goals omega

/-- **(a) at a jump.** If the target's idom dominates the source (`Edge.wf_ok`), the source's scope
cut at the target's `inherit` is the target's inherited scope, so the scope `term_sim` gives after
the jump is the target's entry scope, and the target's terminator scope extends it by its code. -/
theorem jump_scope (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {src tgt p : Label}
    {tb : Block} {sc : Scope} (hs : w.scopes[src]? = some sc) (ht : fn.blocks[tgt]? = some tb)
    (hp : tb.idom = some p) (hdom : fn.dominates p src = true) :
    ∃ vb, vblockOf w d tgt = some vb ∧
      w.scopes[tgt]? = some (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some ++
        codeSlots vb.blk_code) := by
  obtain ⟨p', dsc, vb, hp', -, hd, hvb, hsc⟩ := scope_entry_succ hR hW ht (idom_lt hW ht hp).2
  rw [hp] at hp'; cases hp'
  have hpre := scope_prefix hR hW src hdom hd hs
  rw [(take_inherit hR hW ht hp hd).1, ← List.prefix_iff_eq_take.1 hpre]
  exact ⟨vb, hvb, hsc⟩

/-- The LLVM2Lean side of `jump_scope`: the source's end context cut at the target's `inherit` is the
target's inherited context. -/
theorem jump_ctx (hW : Func.wf m fn = .ok ()) {src tgt p : Label} {tb : Block}
    (ht : fn.blocks[tgt]? = some tb) (hp : tb.idom = some p) (hdom : fn.dominates p src = true) :
    (fn.endCtx src).take tb.inherit = fn.inCtx tgt := by
  obtain ⟨δ, hδ⟩ := Func.endCtx_prefix src hdom
  rw [(cert hW ht).1, inCtx_of_idom ht hp (idom_lt hW ht hp).1, hδ]
  simp

/-! ## (c) SSA -/

/-- **(c)** The locals of a scope are distinct (`FuncRel`'s SSA clause, along the dominator chain). -/
theorem scope_nodup (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {l : Label} {sc : Scope}
    (hs : w.scopes[l]? = some sc) : (sc.filterMap id).Nodup :=
  (scope_inv hR hW l sc hs).2.1

/-- The `Nodup` premise of `EnvRel.jump` / `term_sim` at a jump from `src` to `tgt`. -/
theorem jump_nodup (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {src tgt p : Label}
    {tb : Block} {sc : Scope} {vb : VBlock} (hs : w.scopes[src]? = some sc)
    (ht : fn.blocks[tgt]? = some tb) (hv : vblockOf w d tgt = some vb) (hp : tb.idom = some p)
    (hdom : fn.dominates p src = true) :
    ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup := by
  obtain ⟨vb', hv', hsc⟩ := jump_scope hR hW hs ht hp hdom
  rw [hv] at hv'; cases hv'
  have hN := scope_nodup hR hW hsc
  rw [List.filterMap_append, List.filterMap_append] at hN
  have e : (List.map some (phiIds vb.blk_phis)).filterMap id = phiIds vb.blk_phis := by
    simp [Function.comp_def]
  rw [e] at hN
  exact (List.nodup_append.1 hN).1

/-- The freshness premise of `EnvRel.push` for the `j`-th instruction of block `l`: its local is not
in the scope it is evaluated in. -/
theorem code_fresh (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {l : Label} {sc0 : Scope}
    {vb : VBlock} (_hv : vblockOf w d l = some vb)
    (hs : w.scopes[l]? = some (sc0 ++ codeSlots vb.blk_code)) {j : Nat} {x : Equiv.Corr.LocalId}
    (hx : (codeSlots vb.blk_code)[j]? = some (some x)) :
    x ∉ (sc0 ++ codeSlots (vb.blk_code.take j)).filterMap id := by
  have hN := scope_nodup hR hW hs
  have htk : codeSlots (vb.blk_code.take j) = (codeSlots vb.blk_code).take j := by
    simp [codeSlots, List.map_take]
  have hpre : (codeSlots vb.blk_code).take j ++ [some x] <+: codeSlots vb.blk_code := by
    have e : (codeSlots vb.blk_code).take (j + 1) = (codeSlots vb.blk_code).take j ++ [some x] := by
      rw [List.take_add_one, hx]; rfl
    exact e ▸ List.take_prefix (j + 1) _
  have hsub := ((List.prefix_append_right_inj sc0).2 hpre).filterMap id
  rw [← List.append_assoc, List.filterMap_append] at hsub
  have hN' := hN.sublist hsub.sublist
  rw [htk]
  intro hm
  have := (List.nodup_append.1 hN').2.2 x hm x (by simp) rfl
  exact this

/-! ## From `CorrWith` -/

theorem forall3_get {α β γ : Type} {R : α → β → γ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ}, Equiv.Corr.Forall3 R as bs cs →
      ∀ {k : Nat} {b : β}, bs[k]? = some b → ∃ a c, as[k]? = some a ∧ cs[k]? = some c ∧ R a b c
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons hr hs, k, b, h => by
    cases k with
    | zero => simp at h; subst h; exact ⟨_, _, rfl, rfl, hr⟩
    | succ k => simpa using forall3_get hs (by simpa using h)

/-- The premises of this file for the `k`-th function of a module related by `CorrWith`. -/
theorem of_corrWith {ws : List FnWit} {p : Equiv.Corr.VProg} (hC : Equiv.Corr.CorrWith ws p m)
    {k : Nat} {fn : Func} (hf : m.funcs[k]? = some fn) :
    ∃ d w, p.m_definitions[k]? = some d ∧ ws[k]? = some w ∧ FuncRel m w d fn ∧
      Func.wf m fn = .ok () := by
  have hchk := hC.check
  have hF := hC.funcs
  obtain ⟨d, w, hd, hw, hR⟩ := forall3_get hF (k := k) (by simpa using hf)
  exact ⟨d, w, hd, hw, hR,
    LLVM2Lean.IR.Module.wf_func ((LLVM2Lean.IR.Module.check_iff m).1 hchk) hf⟩

end Equiv.Whole.Scope
