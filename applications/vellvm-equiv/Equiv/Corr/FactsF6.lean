import Equiv.Corr.FragmentF5
import Equiv.FragmentXMono

/-!
# F6's per-block facts on the lowered program

F6 (`FragmentX.fxfr? 6`) has no Vellvm-side fragment of its own (`f6frD?`): F6's instructions
(`opF6`: `ptrtoint`, `inttoptr`, pointer comparisons; `memTyOk 6`: pointers in memory) are not
`instrOkD5`, so `lower p` of an F6 program is not `InF5D` in general. The F6 proofs (the terminator
step `TermStep6`, the code and call steps) still need F5's facts on everything F6 does not widen.
This file derives them from `InF6 p` directly, on every block of every definition of `lower p`:

* **Terminators and φ-nodes** (`termOkD5`, `phiOkD5`, positional metadata): F6 does not widen
  them. `tyOk`, `atomX`, `tatom`, `termX` and `phiX` at 6 imply them at 5 (`tyOk_six`,
  `atomX_six`, `termX_six`, `phiX_six`: no clause has a threshold above 5), so F5's lowering lemmas
  `LowerF5.termX5_ft`/`phiX5_ft` apply (`termPhisOkD5_lowB`). The result is `termPhisOkD5`
  (`blockOkD5` without its code conjunct), with the projections `termOkD5_of_inF6`,
  `phiOkD5_of_inF6` in the shapes `TermF5Edge.term_sim_edge5` takes.
* **The definition-level clauses**: `argvUnusedD` and `ptrConstOkD` (`x3Ok`, part of `defX k` for
  `k ≥ 3`; `termOpdPtrOk_of_inF6`/`phiOpdPtrOk_of_inF6` in `term_sim_edge5`'s shapes), the
  prototype's attributes (`hA_of_inF6`, `RelF4.inF4D_hA`'s shape), D-0019's unused
  `puts`/`putchar` results (`outputUnusedD_of_inF6`, `noDead_of_inF6`, with `deadF4`).
* **Globals** (`globals_storeSize_pos_F6`): every global of `lower p` has a positive Vellvm store
  size (`memTyOk 6` has no zero-size part, D-0044), for `RelF6Entry.addrLive_entry`'s `hsz`.

Only `InF6 p` is assumed; all proofs reuse the F3–F5 lowering lemmas. Axioms: the three standard
ones.
-/

namespace Equiv.Corr.FactsF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)

/-! ## F6 adds nothing to the terminator and φ clauses -/

theorem tyOk_six (t : typ) (h : tyOk 6 t = true) : tyOk 5 t = true := by
  refine tyOk.induct (motive_1 := fun t => tyOk 6 t = true → tyOk 5 t = true)
    (motive_2 := fun ts => tyOkL 6 ts = true → tyOkL 5 ts = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  all_goals intros
  all_goals (try simp_all [tyOk, tyOkL])

theorem atomX_six (gl : List global_id) (e : exp typ) (h : atomX 6 gl e = true) :
    atomX 5 gl e = true := by
  refine atomX.induct (motive_1 := fun e => atomX 6 gl e = true → atomX 5 gl e = true)
    (motive_2 := fun fs => atomXL 6 gl fs = true → atomXL 5 gl fs = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e h
  all_goals intros
  all_goals (try simp_all [atomX, atomXL, tyOk_six])

theorem tatom_six {gl : List global_id} {x : typ × exp typ} (h : tatom 6 gl x = true) :
    tatom 5 gl x = true := by
  rcases x with ⟨t, e⟩
  simp only [tatom, Bool.and_eq_true] at h ⊢
  exact ⟨tyOk_six t h.1, atomX_six gl e h.2⟩

theorem termX_six {gl : List global_id} {rt : Option typ} {t : terminator typ}
    (h : termX 6 gl rt t = true) : termX 5 gl rt t = true := by
  unfold termX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨-, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, ?_⟩
    split at h2 <;> simp_all [tatom_six]

theorem phiX_six {gl : List global_id} {ph : phi typ} (h : phiX 6 gl ph = true) :
    phiX 5 gl ph = true := by
  unfold phiX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨-, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, ?_⟩
    rcases ph with ⟨fm, t, args⟩
    simp only [List.all_eq_true] at h2 ⊢
    exact ⟨⟨h2.1.1, tyOk_six _ h2.1.2⟩, fun x hx => atomX_six gl _ (h2.2 x hx)⟩

/-! ## A definition of F6 -/

/-- `defX 6`'s clauses used here: the bare prototype attributes, `blockX 6` on every block at the
definition's result type `rt`, `outputUnused` and `x3Ok`. -/
theorem defX6_parts {p : Prog} {fr : Bool} {envX : Env}
    {d : definition typ (block typ × List (block typ))} (h : defX 6 p fr envX d = true) :
    ∃ rt : Option typ,
      (d.df_prototype.dc_param_attrs.1.isEmpty = true ∧
        d.df_prototype.dc_param_attrs.2.all List.isEmpty = true ∧
        d.df_prototype.dc_attrs.all (fnAttrOk p) = true) ∧
      (∀ b ∈ blocksOf d, blockX 6 fr envX (hasAllocaDef d) rt b = true) ∧
      outputUnused envX.libs d = true ∧ x3Ok d = true := by
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  rename_i rt _
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hpa1, hpa2⟩, hat⟩, -⟩, hbs⟩, hout, hx3⟩, -⟩ := h
  refine ⟨rt, ⟨hpa1, ?_, ?_⟩, hbs, hout, hx3.resolve_left (by decide)⟩
  · simpa [List.all_eq_true] using hpa2
  · simpa [List.all_eq_true] using hat

/-- The FragX environment of `p`, as `fxfr?` builds it. -/
def envOf (p : Prog) : Env :=
  { sigs := defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)),
    gl := (globals p).map (·.g_ident), libs := (decls p).map (·.dc_name) }

theorem defX6_of_inF6 {p : Prog} (hp : InF6 p) {d : definition typ (block typ × List (block typ))}
    (hd : d ∈ defs p) : defX 6 p false (envOf p) d = true := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.2 d hd

/-- A definition of `lower p` is the lowering of a definition of `p`. -/
theorem lower_def_mem {p : Prog} {d : VDef} (hd : d ∈ (lower p).m_definitions) :
    ∃ d0 ∈ defs p, d = Lower.lowerDef ((resolve_module_refs p).flatMap type_defs_of)
      (metadata_defs p) (attribute_groups p) (callee_attrs p) d0 := by
  rw [Lower.lower_defs, List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  exact ⟨d0, hd0, rfl⟩

/-! ## Terminators and φ-nodes -/

/-- `blockOkD5` without its code conjunct: F5's φ-nodes and terminator, with positional metadata. -/
def termPhisOkD5 (gl : List global_id) (b : block dtyp) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiOkD5 gl ph && mdPosOnly md)
  && (let ((_, t), md) := b.blk_term; termOkD5 gl t && mdPosOnly md)

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

/-- **The lowering of a block of F6 has F5's φ-nodes and terminator.** -/
theorem termPhisOkD5_lowB (D : MD) (G : GR) (C : CA) (fn : function_id) {fr : Bool} {envX : Env}
    {ha : Bool} {rt : Option typ} (b : block typ) (h : blockX 6 fr envX ha rt b = true) :
    termPhisOkD5 envX.gl (LowerF4.lowB env D G C fn b) = true := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hp, -⟩, ht, htmd⟩ := h
  have hann : annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩)
      = resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩ := by
    cases t <;> simp [termX, termOk] at ht <;> rfl
  simp only [LowerF4.lowB]
  rw [hann]
  simp only [resolve_block, tfmap, termPhisOkD5, Bool.and_eq_true, List.all_eq_true, List.map_map,
    List.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨⟨⟨pid, ph⟩, md⟩, hm, rfl⟩
    have := hp _ hm
    simp only [Function.comp]
    exact ⟨LowerF5.phiX5_ft env envX.gl ph (phiX_six this.1), Lower.md_ok env D md this.2⟩
  · exact LowerF5.termX5_ft env G C envX.gl rt t (termX_six ht)
  · exact Lower.md_ok env D tmd htmd

end Env

/-- **F5's φ-nodes and terminator on every block of every definition of `lower p`, for `p` in F6.** -/
theorem termPhisOkD5_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) :
    termPhisOkD5 (globNamesD (lower p)) vb = true := by
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  rw [LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [LowerF4.globNamesD_lower]
  exact termPhisOkD5_lowB _ _ _ _ _ b (hbs b hb)

/-- The terminator of a block of `lower p` is `termOkD5` (for `TermF5Edge.term_sim_edge5`'s `hF`). -/
theorem termOkD5_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) :
    termOkD5 (globNamesD (lower p)) vb.blk_term.1.2 = true := by
  have h := termPhisOkD5_of_inF6 hp hd hvb
  simp only [termPhisOkD5, Bool.and_eq_true] at h
  simpa using h.2.1

/-- The φ-nodes of every block of a definition of `lower p` are `phiOkD5` (for
`TermF5Edge.term_sim_edge5`'s `hφ`). -/
theorem phiOkD5_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions) :
    ∀ vb ∈ d.df_instrs.blks,
      vb.blk_phis.all (fun ph => phiOkD5 (globNamesD (lower p)) ph.1.2) = true := by
  intro vb hvb
  have h := termPhisOkD5_of_inF6 hp hd hvb
  simp only [termPhisOkD5, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro y hy
  exact (h.1 y hy).1

/-- The terminator's metadata of a block of `lower p` is positional. -/
theorem termMd_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) : mdPosOnly vb.blk_term.2 = true := by
  have h := termPhisOkD5_of_inF6 hp hd hvb
  simp only [termPhisOkD5, Bool.and_eq_true] at h
  simpa using h.2.2

/-! ## Definition-level clauses -/

theorem argvUnusedD_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions) :
    argvUnusedD d = true := by
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨-, -, -, -, hx3⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  rw [LowerF3.argvUnusedD_lower]
  simp only [x3Ok, Bool.and_eq_true] at hx3
  exact hx3.1

theorem ptrConstOkD_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions) :
    ptrConstOkD d = true := by
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨-, -, -, -, hx3⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  simp only [x3Ok, Bool.and_eq_true] at hx3
  exact LowerF3.ptrConstOkD_lower _ _ _ _ d0 hx3.2

/-- The terminator's operands of a block of `lower p` pass `opdPtrOkD` (for
`TermF5Edge.term_sim_edge5`'s `hFP`). -/
theorem termOpdPtrOk_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) :
    (termOpdsD vb.blk_term.1.2).all opdPtrOkD = true := by
  have h := List.all_eq_true.1 (ptrConstOkD_of_inF6 hp hd) vb hvb
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- The φ operands of every block of a definition of `lower p` pass `opdPtrOkD` at the φ's type
(for `TermF5Edge.term_sim_edge5`'s `hφP`). -/
theorem phiOpdPtrOk_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions) :
    ∀ vb ∈ d.df_instrs.blks, ∀ y fm t args md, ((y, Phi fm t args), md) ∈ vb.blk_phis →
      ∀ a ∈ args, opdPtrOkD (t, a.2) = true := by
  intro vb hvb y fm t args md hm a ha
  have h := List.all_eq_true.1 (ptrConstOkD_of_inF6 hp hd) vb hvb
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1 _ hm
  simp only at h1
  exact h1 a ha

/-- D-0019 at F6: `outputUnusedD` at the declared names of `lower p`. -/
theorem outputUnusedD_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef}
    (hd : d ∈ (lower p).m_definitions) : outputUnusedD (declNamesD (lower p)) d = true := by
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨-, -, -, hout, -⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  rw [LowerF4.declNamesD_lower, LowerF4.outputUnused_low]
  exact hout

/-- **D-0019 at F6**: no block of a definition of `lower p` mentions one of its dead locals
(`FragmentF4.noDead_of_f4frD`, `InF5Facts.noDead_of_f5frD`). -/
theorem noDead_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {x : local_id} (hx : x ∈ deadF4 (lower p) d) {b : block dtyp} (hb : b ∈ d.df_instrs.blks) :
    blockMentionsD x b = false := by
  have hu := outputUnusedD_of_inF6 hp hd
  rw [outputUnusedD_eq, List.all_eq_true] at hu
  have := hu x hx
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  simpa using this b hb

/-- The prototype of a definition of `lower p`: no parameter attributes, inert function attributes
(`RelF4.inF4D_hA`, `InF5Facts.inF5D_hA`). -/
theorem hA_of_inF6 {p : Prog} (hp : InF6 p) : ∀ d ∈ (lower p).m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨-, ⟨hpa1, hpa2, hat⟩, -⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  rcases d0 with ⟨dc, args, b0, bs⟩
  simp only [Lower.lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap,
    Lower.endo_pa, Lower.endo_fa] at hpa1 hpa2 hat ⊢
  refine ⟨List.isEmpty_iff.1 hpa1, hpa2, ?_⟩
  exact Lower.expand_inert p _ (Lower.groups_inert p) _ hat

/-! ## Global types have a positive store size -/

section GlobalSize
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp)

theorem memTyOk6_cases {t : typ} (h : memTyOk 6 t = true) :
    (∃ sz, t = TYPE_I sz ∧ byteWidth sz = true) ∨
    (∃ n sz, t = TYPE_Vector n (TYPE_I sz) ∧ n.toNat ≠ 0 ∧ byteWidth sz = true) ∨
    (∃ n u, t = TYPE_Array n u ∧ n.toNat ≠ 0 ∧ memTyOk 6 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ ts ≠ [] ∧ memTyOkL 6 ts = true) ∨
    (∃ u, t = TYPE_Pointer u) ∨
    t = TYPE_FP FP_float ∨ t = TYPE_FP FP_double := by
  unfold memTyOk at h
  split at h <;> simp_all
  · exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

/-- Vellvm's `vEnd` never moves below its start offset. -/
theorem le_vEnd (p : Bool) : ∀ (ds : List dtyp) (o : N), o.toNat ≤ (Equiv.Ops.vEnd p ds o).toNat
  | [], _ => Nat.le_refl _
  | d :: ds, o => by
    refine Nat.le_trans ?_ (le_vEnd p ds _)
    simp only [Equiv.Ops.vAlign, Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add']
    split
    · omega
    · simp only [Vellvm.Semantics.Interfaces.Sizeof.pad_to_align,
        Vellvm.Semantics.Interfaces.Sizeof.pad_to_toNat]; omega

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
/-- **A memory type of F6 has a positive store size** after lowering (no zero-size part:
`memTyOk` rejects `[0 x t]`, `<0 x t>` and `{}`, D-0044). -/
theorem storeSize_pos6 : (t : typ) → memTyOk 6 t = true → 0 < (Store_size_dtyp (τ t)).toNat
  | t, h => by
    rcases memTyOk6_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hn, hw⟩ | ⟨n, u, he, hn, hu⟩ |
      ⟨ts, he, hne, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I, (GcostF4.int_ft w hw).1]
      have := Equiv.Ops.LayoutMemTy.bw_cases hw; omega
    · rw [Equiv.Corr.typ_to_dtyp_VecI,
        Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp_vector_base]
      simp only [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_div',
        Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add', Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul']
      show 0 < (n.toNat * (Npos w).toNat + 7) / 8
      have := Equiv.Ops.LayoutMemTy.bw_cases hw
      have hw' : (Npos w).toNat = w.toNat := rfl
      have : 8 ≤ n.toNat * (Npos w).toNat := by
        rw [hw']; rcases this with h8 | h8 | h8 | h8 <;> rw [h8] <;>
          exact Nat.le_trans (by omega) (Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 hn))
      omega
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array, Store_size_dtyp.eq_def]
      show 0 < (n * Vellvm.Semantics.Interfaces.Sizeof.pad_to _ (Store_size_dtyp (τ u))).toNat
      rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul', Vellvm.Semantics.Interfaces.Sizeof.pad_to_toNat]
      have := storeSize_pos6 u hu
      exact Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega)
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      have := Equiv.Ops.store_size_struct false (ts.map τ)
      simp only [Bool.false_eq_true, ite_false] at this
      show 0 < (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (.DTYPE_Struct false (ts.map τ))).toNat
      rw [this, Vellvm.Semantics.Interfaces.Sizeof.pad_to_toNat]
      obtain ⟨t0, ts', rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [memTyOkL, Bool.and_eq_true] at hts
      have h0 := storeSize_pos6 t0 hts.1
      simp only [List.map_cons, Equiv.Ops.vEnd]
      have hle := le_vEnd false (ts'.map τ)
        (Equiv.Ops.vAlign false (τ t0) 0 + Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp (τ t0))
      have ha : (Store_size_dtyp (τ t0)).toNat ≤
          (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp (τ t0)).toNat := by
        show _ ≤ (Vellvm.Semantics.Interfaces.Sizeof.pad_to
          (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
            (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment (τ t0))) (Store_size_dtyp (τ t0))).toNat
        rw [Vellvm.Semantics.Interfaces.Sizeof.pad_to_toNat]; omega
      have hc := Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add' (Equiv.Ops.vAlign false (τ t0) 0)
        (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp (τ t0))
      omega
    · rw [Equiv.Corr.typ_to_dtyp_Pointer, Store_size_dtyp.eq_def]; decide
    · rw [LowerF3.typ_to_dtyp_FP env, Store_size_dtyp.eq_def]; decide
    · rw [LowerF3.typ_to_dtyp_FP env, Store_size_dtyp.eq_def]; decide
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
end

end Env

/-- **Every global of `lower p` has a positive store size** (`hsz`, for
`RelF6Entry.addrLive_entry`): F6's `globalOk 6` has `memTyOk 6` on the global's type, which has no
zero-size part (D-0044). F3/F5 analogues: `RelF3Excused.memTyD_storeSize_pos`,
`MemF5Helpers.memTyD5_storeSize_pos`. -/
theorem globals_storeSize_pos_F6 (p : Equiv.Fragment.Prog) (hp : Equiv.Fragment.InF6 p) :
    ∀ g ∈ (Equiv.Corr.lower p).m_globals,
      0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat := by
  intro g hg
  rw [LowerF4.lower_globals', List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hgo := h.1.1.1.1.1 _ (LowerF4.mem_globals hg0)
  have hok : globalOk 6 ((globals p).map (·.g_ident)) g0 = true := by
    simpa [tleX, tleOk] using hgo
  simp only [globalOk, Bool.and_eq_true] at hok
  rcases g0 with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  exact storeSize_pos6 _ gt hok.1.1.1.2

end GlobalSize

end Equiv.Corr.FactsF6
