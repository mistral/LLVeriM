import Equiv.Whole.UBFreeOracleIndep
import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Corr.MemIntrDec

/-!
# Oracle independence, part B: the M4 bridges from the program premises to the module premises

The shares of `UBFreeOracleIndepBShares` state their syntactic premises on LLVM2Lean's module
(`NoWrapGepL m`, `NoDynAllocL m`). The assembly has them on the Vellvm program
(`UBFreeOracleIndep.NoWrapGep p`, `UBFreeOracleIndep.NoDynAlloc p`) together with
`UBFreeF4.Setting p m file`. This file transfers them through the lowering and `Corr`.

* `noWrapGepL_of_setting`: `NoWrapGep p` gives `NoWrapGepL m`. Every LLVM2Lean `gep` comes from a
  Vellvm `getelementptr` with the same flags (`ExpInstRel.gep`, `gepTr`), and the lowering keeps the
  flags (`ft_exp`, `resolve_instr` touches only calls).
* `noAllocaL_of_setting`: `NoDynAlloc p` gives the first conjunct of `NoDynAllocL m` (no `alloca`),
  through `hasAllocaL_le` and `hasAlloca_lower`.
* `noMallocCallL_of_setting`: `NoDynAlloc p` gives that no call of the module names a `malloc`
  declaration (an unused `declare @malloc` survives `keptDecls`, so the module
  side forbids the call, not the declaration).

The last two are the two conjuncts of `NoDynAllocL m`.
* `volFalseL_of_setting`: `VolFalseL m` (no volatile memory intrinsic) from `Setting`
  alone: `InF4D`'s `libArgsOkD` memory-intrinsic arm (`falseLitD`, through
  `memIntrCallsOk_of_f4frD`) and the call relation (`CalleeRel.intrinsic`, `ArgsRel`, `ConstRel`).
* `noFreeCallL_of_setting`: `NoDynAlloc p` and F4's `freeOkD`
  (D-0042) give that no call of the module names a `free` declaration.
* `syntaxL_of_setting`: the first three together (with `noFreeCallL_of_setting`),
  `NoDynAllocL m ∧ NoWrapGepL m` from the premises of
  (B), which is the form M4 consumes as `hL`.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX Equiv.Corr
open Equiv.Corr.Lower (MD GR CA)
set_option autoImplicit false

/-! ### `NoWrapGep`: the Vellvm side after lowering -/

/-- The lowered (`dtyp`) image of `UBFreeOracleIndep.noWrapGepI` at the top of an instruction: an
`INSTR_Op` of a `getelementptr` does not read the address. Deeper operands are constants or locals
in `Corr`, so the top level is all `gepOkL` needs. -/
def gepTopOkD : instr dtyp → Bool
  | INSTR_Op (OP_GetElementPtr fl _ _ _) => !UBFreeOracleIndep.gepReadsAddr fl
  | _ => true

theorem gepOkL_of_inst {m sc id ins md i} (h : InstRel m sc id ins md i)
    (hok : gepTopOkD ins = true) : gepOkL i = true := by
  cases h with
  | op he =>
    cases he <;> simp_all [gepOkL, gepTopOkD, UBFreeOracleIndep.gepReadsAddr, gepTr]
  | call | alloca | load | store => rfl

theorem gepOkL_of_code {m sc code is} (h : CodeRel m sc code is)
    (hok : code.all (fun (i, _) => gepTopOkD i.2) = true) : ∀ i ∈ is, gepOkL i = true := by
  induction h with
  | nil => simp
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    intro i hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact gepOkL_of_inst hi hok.1
    · exact ih hok.2 i hm

/-- The function's blocks have only address-free `gep`s if its Vellvm definition's blocks have. -/
theorem gepOkL_of_func {m w d fn} (h : FuncRel m w d fn)
    (hd : ∀ vb ∈ d.df_instrs.blks, vb.blk_code.all (fun (i, _) => gepTopOkD i.2) = true) :
    ∀ b ∈ fn.blocks.toList, ∀ i ∈ b.insts, gepOkL i = true := by
  intro b hb
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hb
  rw [Array.getElem?_toList] at hl
  obtain ⟨bid, vb, _, hf, sc0, _, _, _, hcode, _⟩ := h.blocks l b hl
  exact gepOkL_of_code hcode (hd vb (List.mem_of_find?_eq_some hf))

section Lowering
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

/-- The top-level `gep` check of a source instruction (the part of `noWrapGepI` that `gepTopOkD`
sees after lowering). -/
def gepTopOk : instr typ → Bool
  | INSTR_Op (OP_GetElementPtr fl _ _ _) => !UBFreeOracleIndep.gepReadsAddr fl
  | _ => true

theorem gepTopOk_of_noWrapGepI (i : instr typ) (h : UBFreeOracleIndep.noWrapGepI i = true) :
    gepTopOk i = true := by
  cases i with
  | INSTR_Op e =>
    cases e <;> simp_all [gepTopOk, UBFreeOracleIndep.noWrapGepI, UBFreeOracleIndep.noWrapGepE]
  | _ => rfl

theorem gepTopOk_ft (G : GR) (C : CA) (i : instr typ) :
    gepTopOkD (tfmap (T := instr) (τ) (resolve_instr G C i)) = gepTopOk i := by
  cases i with
  | INSTR_Call fn args anns obs =>
    simp only [resolve_instr]; rfl
  | INSTR_Op e =>
    cases e <;> simp [resolve_instr, tfmap, ft_exp, gepTopOkD, gepTopOk]
  | _ => simp [resolve_instr, tfmap, gepTopOkD, gepTopOk]

theorem code_gep_ft (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ) :
    (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))).blk_code.all
        (fun (i, _) => gepTopOkD i.2) =
      b.blk_code.all (fun ((_, i), _) => gepTopOk i) := by
  have hc : (annotate_indirectbr fn (resolve_block D G C b)).blk_code =
      (resolve_block D G C b).blk_code := by
    unfold annotate_indirectbr; split <;> rfl
  have : (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))).blk_code =
      tfmap (T := code) (τ) (annotate_indirectbr fn (resolve_block D G C b)).blk_code := rfl
  rw [this, hc]
  rcases b with ⟨bid, phis, code, term, cm⟩
  simp only [resolve_block, tfmap, List.map_map, List.all_map]
  congr 1
  funext x
  rcases x with ⟨⟨iid, i⟩, md⟩
  exact gepTopOk_ft env G C i

/-- Lowering keeps the top-level `gep` check of every block. -/
theorem gepTop_lower (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ)))
    (h : ∀ b ∈ blocksOf d, b.blk_code.all (fun ((_, i), _) => gepTopOk i) = true) :
    ∀ vb ∈ (Lower.lowerDef env D G C d).df_instrs.blks,
      vb.blk_code.all (fun (i, _) => gepTopOkD i.2) = true := by
  rcases d with ⟨dc, args, b0, bs⟩
  have hb : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_instrs.blks =
      (b0 :: bs).map fun b => tfmap (T := block) (τ)
        (annotate_indirectbr (expand_declaration G dc).dc_name (resolve_block D G C b)) := by
    simp [Lower.lowerDef, resolve_definition, cfg_of_definition, tfmap]
  rw [hb]
  intro vb hvb
  obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hvb
  rw [code_gep_ft]
  exact h b hbm

end Lowering

/-- **(3) The `NoWrapGep` bridge**: the program-level `NoWrapGep` (the hypothesis of
`ubfreeL_of_zero_noalloc_stmt`) gives `NoWrapGepL m` for the module related by `Setting`. -/
theorem noWrapGepL_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : UBFreeF4.Setting p m file) (h : UBFreeOracleIndep.NoWrapGep p) : NoWrapGepL m := by
  obtain ⟨-, -, ⟨⟨_ws, hc⟩, -⟩, -, -⟩ := hs
  intro fn hfn
  obtain ⟨-, hm⟩ := forall3_mem hc.funcs
  obtain ⟨d, w, hd, hR⟩ := hm fn hfn
  rw [Lower.lower_defs] at hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  refine gepOkL_of_func hR (gepTop_lower _ _ _ _ d0 ?_)
  intro b hb
  unfold UBFreeOracleIndep.NoWrapGep UBFreeOracleIndep.noWrapGep at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hbk := (h.1 d0 hd0 b hb).1.2
  simp only [List.all_eq_true] at hbk ⊢
  intro x hx
  exact gepTopOk_of_noWrapGepI _ (hbk x hx)

/-- **(2) The `alloca` half of `NoDynAllocL`**: the program-level `NoDynAlloc` gives no `alloca` in
any function of the module related by `Setting`. -/
theorem noAllocaL_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : UBFreeF4.Setting p m file) (h : UBFreeOracleIndep.NoDynAlloc p) :
    ∀ fn ∈ m.funcs.toList, hasAllocaL fn = false := by
  obtain ⟨-, -, ⟨⟨_ws, hc⟩, -⟩, -, -⟩ := hs
  intro fn hfn
  obtain ⟨-, hm⟩ := forall3_mem hc.funcs
  obtain ⟨d, w, hd, hR⟩ := hm fn hfn
  rw [Lower.lower_defs] at hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  apply Bool.eq_false_iff.2
  intro ha
  have h1 := hasAllocaL_le hR.blocks ha
  rw [LowerF3.hasAlloca_lower] at h1
  unfold UBFreeOracleIndep.NoDynAlloc UBFreeOracleIndep.noDynAlloc at h
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  have := (h d0 hd0).1
  simp [h1] at this

/-! ### The `malloc` call half of `NoDynAllocL`

`NoDynAlloc p` forbids `call @malloc`, not its declaration (`keptDecls` keeps an unused one). So the
module side states that no F4 call names a `malloc` declaration, which transfers through
`CallRel`/`CalleeRel.external` (the callee's name is the Vellvm global's) and the lowering
(`resolve_instr` keeps the callee). -/
def callNotMalloc : instr typ → Bool
  | INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _ => f != Equiv.FragX.nm "malloc"
  | _ => true

def callNotMallocD : instr dtyp → Bool
  | INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _ => f != Equiv.FragX.nm "malloc"
  | _ => true

/-- An LLVM2Lean call of a declaration named `malloc` comes from a Vellvm `call @malloc`. -/
theorem callNotMalloc_of_inst {m sc id ins md i} (h : InstRel m sc id ins md i)
    (hok : callNotMallocD ins = true) :
    ∀ c, i = .call c → ∀ d dc, c.callee = .external d → m.decls[d]? = some dc →
      dc.name ≠ "malloc" := by
  intro c hc d dc hcd hdc hn
  cases h with
  | op he => cases he <;> cases hc
  | alloca | load | store => cases hc
  | call hr =>
    cases hc
    obtain ⟨s, hf, -, hcr, -⟩ := hr
    subst hf
    rw [hcd] at hcr
    cases hcr with
    | external hd' hs =>
      rw [hdc] at hd'; cases hd'
      rw [hn] at hs
      subst hs
      simp [callNotMallocD, Equiv.FragX.nm] at hok

theorem callNotMalloc_of_code {m sc code is} (h : CodeRel m sc code is)
    (hok : code.all (fun (i, _) => callNotMallocD i.2) = true) :
    ∀ c, LLVM2Lean.IR.Inst.call c ∈ is → ∀ d dc, c.callee = .external d →
      m.decls[d]? = some dc → dc.name ≠ "malloc" := by
  induction h with
  | nil => simp
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    intro c hm
    rcases List.mem_cons.1 hm with he | hm
    · exact callNotMalloc_of_inst hi hok.1 c he.symm
    · exact ih hok.2 c hm

section Lowering
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

theorem callNotMalloc_ft (G : GR) (C : CA) (i : instr typ) :
    callNotMallocD (tfmap (T := instr) (τ) (resolve_instr G C i)) = callNotMalloc i := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, e⟩
    simp only [resolve_instr]
    cases e <;> simp [tfmap, ft_exp, callNotMallocD, callNotMalloc]
    rename_i id; cases id <;> simp [endo]
  | _ => simp [resolve_instr, tfmap, callNotMallocD, callNotMalloc]

theorem code_callNotMalloc_ft (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ) :
    (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))).blk_code.all
        (fun (i, _) => callNotMallocD i.2) =
      b.blk_code.all (fun ((_, i), _) => callNotMalloc i) := by
  have hc : (annotate_indirectbr fn (resolve_block D G C b)).blk_code =
      (resolve_block D G C b).blk_code := by
    unfold annotate_indirectbr; split <;> rfl
  have : (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))).blk_code =
      tfmap (T := code) (τ) (annotate_indirectbr fn (resolve_block D G C b)).blk_code := rfl
  rw [this, hc]
  rcases b with ⟨bid, phis, code, term, cm⟩
  simp only [resolve_block, tfmap, List.map_map, List.all_map]
  congr 1
  funext x
  rcases x with ⟨⟨iid, i⟩, md⟩
  exact callNotMalloc_ft env G C i

theorem callNotMalloc_lower (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ)))
    (h : ∀ b ∈ blocksOf d, b.blk_code.all (fun ((_, i), _) => callNotMalloc i) = true) :
    ∀ vb ∈ (Lower.lowerDef env D G C d).df_instrs.blks,
      vb.blk_code.all (fun (i, _) => callNotMallocD i.2) = true := by
  rcases d with ⟨dc, args, b0, bs⟩
  have hb : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_instrs.blks =
      (b0 :: bs).map fun b => tfmap (T := block) (τ)
        (annotate_indirectbr (expand_declaration G dc).dc_name (resolve_block D G C b)) := by
    simp [Lower.lowerDef, resolve_definition, cfg_of_definition, tfmap]
  rw [hb]
  intro vb hvb
  obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hvb
  rw [code_callNotMalloc_ft]
  exact h b hbm

end Lowering

/-- **No F4 call names a `malloc` declaration** (the second conjunct of `NoDynAllocL`): from
`NoDynAlloc p` through `Setting`. -/
theorem noMallocCallL_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : UBFreeF4.Setting p m file) (h : UBFreeOracleIndep.NoDynAlloc p) :
    ∀ fn ∈ m.funcs.toList, ∀ b ∈ fn.blocks.toList, ∀ c, LLVM2Lean.IR.Inst.call c ∈ b.insts →
      ∀ d dc, c.callee = .external d → m.decls[d]? = some dc → dc.name ≠ "malloc" := by
  obtain ⟨-, -, ⟨⟨_ws, hc⟩, -⟩, -, -⟩ := hs
  intro fn hfn b hb
  obtain ⟨-, hm⟩ := forall3_mem hc.funcs
  obtain ⟨d, w, hd, hR⟩ := hm fn hfn
  rw [Lower.lower_defs] at hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hb
  rw [Array.getElem?_toList] at hl
  obtain ⟨bid, vb, _, hf, sc0, _, _, _, hcode, _⟩ := hR.blocks l b hl
  refine callNotMalloc_of_code hcode (callNotMalloc_lower _ _ _ _ d0 ?_ vb
    (List.mem_of_find?_eq_some hf))
  intro b hb
  unfold UBFreeOracleIndep.NoDynAlloc UBFreeOracleIndep.noDynAlloc at h
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  have hbk := (h d0 hd0).2 b hb
  simp only [List.all_eq_true] at hbk ⊢
  intro x hx
  have := hbk x hx
  rcases x with ⟨⟨iid, i⟩, md⟩
  revert this
  rcases i with _ | _ | ⟨⟨t, e⟩, args, anns, obs⟩ <;> try (intro; rfl)
  rcases e with ⟨_ | g⟩ <;> try (intro; rfl)
  all_goals (intro hh; first | rfl | exact hh)

/-! ### No call of `free` (`NotMallocD`)

llvm2lean v0.2.0's `Libc.freeChecked` maps its argument through `deallocArg`, which reads the
pointer's address (`addrF`): a `.val` pointer whose address is 0 becomes null, so `free(gep @g, -k)`
is a no-op at one placement and UB at another. (B) has
no such call: F4's `freeOkD` (D-0042) makes every call of a declared `free` take a local of
`mallocRootsD`, and `NoDynAlloc p` (no `call @malloc`) leaves no root (`mallocRootsD_nil`).
-/

/-- The lowered (`dtyp`) test: the instruction is not a call of `@free`. -/
def callNotFreeD : instr dtyp → Bool
  | INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _ => f != Equiv.FragX.nm "free"
  | _ => true

/-- With no `malloc` call, one `mallocStepD` from no root finds none. -/
theorem mallocStepD_nil (bs : List (block dtyp))
    (h : ∀ b ∈ bs, b.blk_code.all (fun (i, _) => callNotMallocD i.2) = true) :
    mallocStepD bs [] = [] := by
  unfold mallocStepD
  simp only [List.flatMap_eq_nil_iff, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
  intro b hb
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases x with ⟨⟨x, ⟨_, _, args⟩⟩, md⟩
    simp only
    split
    · rename_i hh
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
      obtain ⟨hne, hall⟩ := hh
      cases args with
      | nil => simp at hne
      | cons a _ =>
        simp only [List.all_cons, Bool.and_eq_true] at hall
        rcases a with ⟨_, e⟩
        revert hall; cases e <;> try simp
        rename_i id; cases id <;> simp
    · rfl
  · intro x hx
    have := List.all_eq_true.1 (h b hb) x hx
    rcases x with ⟨⟨iid, i⟩, md⟩
    revert this
    intro hh
    cases iid <;> cases i <;> try rfl
    all_goals (split <;> first | rfl | (simp_all [callNotMallocD]))

/-- With no `malloc` call, a definition has no `malloc` root. -/
theorem mallocRootsD_nil (d : VDef)
    (h : ∀ b ∈ d.df_instrs.blks, b.blk_code.all (fun (i, _) => callNotMallocD i.2) = true) :
    mallocRootsD d = [] := by
  unfold mallocRootsD
  simp only
  generalize List.range _ = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, mallocStepD_nil _ h]; exact ih


/-- An LLVM2Lean call of a declaration named `free` comes from a Vellvm `call @free`. -/
theorem callNotFree_of_inst {m sc id ins md i} (h : InstRel m sc id ins md i)
    (hok : callNotFreeD ins = true) :
    ∀ c, i = .call c → ∀ d dc, c.callee = .external d → m.decls[d]? = some dc →
      dc.name ≠ "free" := by
  intro c hc d dc hcd hdc hn
  cases h with
  | op he => cases he <;> cases hc
  | alloca | load | store => cases hc
  | call hr =>
    cases hc
    obtain ⟨s, hf, -, hcr, -⟩ := hr
    subst hf
    rw [hcd] at hcr
    cases hcr with
    | external hd' hs =>
      rw [hdc] at hd'; cases hd'
      rw [hn] at hs
      subst hs
      simp [callNotFreeD, Equiv.FragX.nm] at hok

theorem callNotFree_of_code {m sc code is} (h : CodeRel m sc code is)
    (hok : code.all (fun (i, _) => callNotFreeD i.2) = true) :
    ∀ c, LLVM2Lean.IR.Inst.call c ∈ is → ∀ d dc, c.callee = .external d →
      m.decls[d]? = some dc → dc.name ≠ "free" := by
  induction h with
  | nil => simp
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    intro c hm
    rcases List.mem_cons.1 hm with he | hm
    · exact callNotFree_of_inst hi hok.1 c he.symm
    · exact ih hok.2 c hm

/-- With no `malloc` root, `freeOkD` (D-0042) forbids every call of a declared `free`. -/
theorem callNotFree_of_freeOkD {libs : List function_id} {d : VDef} (h : freeOkD libs d = true)
    (hl : libs.contains (Equiv.FragX.nm "free") = true) (hr : mallocRootsD d = [])
    {b} (hb : b ∈ d.df_instrs.blks) :
    b.blk_code.all (fun (i, _) => callNotFreeD i.2) = true := by
  unfold freeOkD at h
  rw [hl, hr] at h
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h ⊢
  intro x hx
  have := h b hb x hx
  rcases x with ⟨⟨iid, i⟩, md⟩
  revert this
  cases i <;> try (intro; rfl)
  rename_i fn args anns obs
  rcases fn with ⟨t, e⟩
  cases e <;> try (intro; rfl)
  rename_i id; cases id <;> try (intro; rfl)
  rename_i f
  simp only [callNotFreeD]
  intro hh
  revert hh
  split <;> simp

/-- **No F4 call of (B) names a `free` declaration**: `NoDynAlloc p` leaves no `malloc` root, and
F4's `freeOkD` (D-0042) makes every call of a declared `free` take a root. -/
theorem noFreeCallL_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : UBFreeF4.Setting p m file) (h : UBFreeOracleIndep.NoDynAlloc p) :
    ∀ fn ∈ m.funcs.toList, ∀ b ∈ fn.blocks.toList, ∀ c, LLVM2Lean.IR.Inst.call c ∈ b.insts →
      ∀ d dc, c.callee = .external d → m.decls[d]? = some dc → dc.name ≠ "free" := by
  obtain ⟨hp, -, ⟨⟨_ws, hc⟩, -⟩, -, -⟩ := hs
  have hD := Equiv.Corr.lower_F4 p hp
  intro fn hfn b hb c hcm d dc hcd hdc hn
  obtain ⟨-, hm⟩ := forall3_mem hc.funcs
  obtain ⟨d', w, hd, hR⟩ := hm fn hfn
  have hd'' := hd
  rw [Lower.lower_defs] at hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hb
  rw [Array.getElem?_toList] at hl
  obtain ⟨bid, vb, _, hf, sc0, _, _, _, hcode, _⟩ := hR.blocks l b hl
  have hmal : ∀ b ∈ blocksOf d0, b.blk_code.all (fun ((_, i), _) => callNotMalloc i) = true := by
    intro b hb
    unfold UBFreeOracleIndep.NoDynAlloc UBFreeOracleIndep.noDynAlloc at h
    simp only [List.all_eq_true, Bool.and_eq_true] at h
    have hbk := (h d0 hd0).2 b hb
    simp only [List.all_eq_true] at hbk ⊢
    intro x hx
    have := hbk x hx
    rcases x with ⟨⟨iid, i⟩, md⟩
    revert this
    rcases i with _ | _ | ⟨⟨t, e⟩, args, anns, obs⟩ <;> try (intro; rfl)
    rcases e with ⟨_ | g⟩ <;> try (intro; rfl)
    all_goals (intro hh; first | rfl | exact hh)
  have hroots := mallocRootsD_nil _ (callNotMalloc_lower
    ((resolve_module_refs p).flatMap type_defs_of) (metadata_defs p) (attribute_groups p)
    (callee_attrs p) d0 hmal)
  unfold InF4D f4frD? at hD
  simp only [Bool.and_eq_true] at hD
  have hdef := List.all_eq_true.1 hD.1.2 _ hd''
  simp only [defOkD4, Bool.and_eq_true] at hdef
  have hlib : (declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "free") = true := by
    obtain ⟨vd, hvd, hrel⟩ := hc.decl_at hdc
    have hvd' := (List.mem_filter.1 hvd).1
    have h1 : vd.dc_name = Equiv.FragX.nm "free" := by rw [hrel.1, hn]; rfl
    exact List.contains_iff_mem.2 (List.mem_map.2 ⟨vd, hvd', h1⟩)
  exact callNotFree_of_code hcode
    (callNotFree_of_freeOkD hdef.2 hlib hroots (List.mem_of_find?_eq_some hf)) c hcm d dc hcd hdc hn

/-- **M4's syntactic premise `hL`**: in the setting of (B)
(`ubfreeL_of_zero_noalloc_stmt`), the program premises `NoWrapGep p` and `NoDynAlloc p` give the
module premises the shares take, as one conjunction. `NoDynAllocL m` has the form: no `alloca`, and
no external call names a `malloc` declaration, nor a `free` one. -/
theorem syntaxL_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : UBFreeF4.Setting p m file) (hg : UBFreeOracleIndep.NoWrapGep p)
    (hd : UBFreeOracleIndep.NoDynAlloc p) : NoDynAllocL m ∧ NoWrapGepL m :=
  ⟨⟨noAllocaL_of_setting hs hd, fun fn hfn b hb c hc d hcd dc hdc =>
      ⟨noMallocCallL_of_setting hs hd fn hfn b hb c hc d dc hcd hdc,
        noFreeCallL_of_setting hs hd fn hfn b hb c hc d dc hcd hdc⟩⟩,
    noWrapGepL_of_setting hs hg⟩

/-! ### Ruling 4: no volatile memory intrinsic (`VolFalseL`)

`Setting` gives `InF4 p`, so the lowered program passes `f4frD? false`, whose call check
(`libArgsOkD`'s memory-intrinsic arm) makes `isvolatile` the literal `false` (`falseLitD`);
`memIntrCallsOk_of_f4frD` states it on the lowered blocks as `memIntrCallOk`. Through `CallRel`
(the callee `@s` with `memIntr? s = some i`, `CalleeRel.intrinsic`) and `ArgsRel` (the last
argument's operand, `OpdRel`), the literal is LLVM2Lean's constant `i1 0` (`ConstRel.bool`, or
`ConstRel.int` with `litBV 1 x = 0`). -/

/-- The last arguments of two calls related by `ArgsRel` are related operands. -/
theorem argsRel_getLast {m : Module} {sc : Equiv.Corr.Scope}
    {cps : List ParamAttrs} {args : List ((dtyp × Equiv.Corr.VExp) × List param_attr)}
    {cargs : List Arg} (h : Equiv.Corr.ArgsRel m sc cps args cargs) :
    ∀ y, args.getLast? = some y →
      ∃ a, cargs.getLast? = some a ∧ Equiv.Corr.OpdRel m sc y.1.1 y.1.2 a.val := by
  induction h with
  | nil => intro y hy; simp at hy
  | @cons cps dt e pas a rest as _ _ _ ho hrest ih =>
    intro y hy
    cases hrest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      exact ⟨a, rfl, ho⟩
    | cons =>
      rw [List.getLast?_cons_cons] at hy
      obtain ⟨a', ha', h'⟩ := ih y hy
      exact ⟨a', by rw [List.getLast?_cons_cons]; exact ha', h'⟩

/-- The false literal at `i1` is LLVM2Lean's `i1 0`. -/
theorem opd_falseLit {m : Module} {sc : Equiv.Corr.Scope} {e : Equiv.Corr.VExp} {o : Opd}
    (h : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I .xH)) e o)
    (hf : Equiv.Corr.memIntrFalseLit e = true) : o = .const (.int 1 0) := by
  cases h with
  | loc => simp [Equiv.Corr.memIntrFalseLit] at hf
  | const hc =>
    cases hc with
    | bool =>
      rename_i b
      cases b <;> simp_all [Equiv.Corr.memIntrFalseLit]
    | int =>
      rename_i x
      simp only [Equiv.Corr.memIntrFalseLit, beq_iff_eq] at hf
      have : Equiv.Corr.litBV 1 x = 0 := by
        unfold Equiv.Corr.litBV
        have h0 : (Z.of_num_int x).toInt = 0 := hf
        rw [h0]; rfl
      change Opd.const (Const.int 1 (Equiv.Corr.litBV 1 x)) = _
      rw [this]
    | _ => simp [Equiv.Corr.memIntrFalseLit] at hf

/-- A memory-intrinsic call that passes `memIntrCallOk` is non-volatile on LLVM2Lean's side. -/
theorem volFalse_of_inst {m sc id ins md i} (h : Equiv.Corr.InstRel m sc id ins md i)
    (hok : (!Equiv.Corr.isMemIntrCall ins || Equiv.Corr.memIntrCallOk (id, ins)) = true) :
    ∀ c, i = .call c → VolFalseC c := by
  intro c hc ii hci
  cases h with
  | op he => cases he <;> cases hc
  | alloca | load | store => cases hc
  | call hr =>
    cases hc
    rename_i dt f args anns obs
    obtain ⟨s, hf, -, hcr, -, ha, -⟩ := hr
    subst hf
    rw [hci] at hcr
    cases hcr with
    | intrinsic hs =>
      simp only [Equiv.Corr.isMemIntrCall, hs, Option.isSome_some, Bool.not_true,
        Bool.false_or] at hok
      have hl : (args.getLast?.map Equiv.Corr.volFalseArg).getD false = true := by
        unfold Equiv.Corr.memIntrCallOk at hok
        split at hok
        · rename_i heq
          simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
          obtain ⟨-, ⟨-, -⟩, rfl, -, -⟩ := heq
          simp only [Bool.and_eq_true] at hok
          exact hok.1.1.2
        · cases hok
      cases hy : args.getLast? with
      | none => rw [hy] at hl; cases hl
      | some y =>
        rw [hy] at hl
        obtain ⟨a, haL, ho⟩ := argsRel_getLast ha y hy
        rw [haL]
        rcases y with ⟨⟨yt, ye⟩, ya⟩
        simp only [Option.map_some, Option.getD_some] at hl
        unfold Equiv.Corr.volFalseArg at hl
        split at hl
        · rename_i heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
          simp only [Bool.and_eq_true] at hl
          simp only [Option.map_some, opd_falseLit ho hl.1]
        · cases hl

theorem volFalse_of_code {m sc code is} (h : Equiv.Corr.CodeRel m sc code is)
    (hok : code.all (fun (i, _) => !Equiv.Corr.isMemIntrCall i.2 || Equiv.Corr.memIntrCallOk i)
      = true) :
    ∀ c, LLVM2Lean.IR.Inst.call c ∈ is → VolFalseC c := by
  induction h with
  | nil => simp
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    intro c hm
    rcases List.mem_cons.1 hm with he | hm
    · exact volFalse_of_inst hi hok.1 c he.symm
    · exact ih hok.2 c hm

/-- **The module premise**: no call of the module is a volatile memory
intrinsic. From `Setting` alone (`InF4 p`'s `libArgsOkD`); no program premise of (B) is needed. -/
theorem volFalseL_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : UBFreeF4.Setting p m file) : VolFalseL m := by
  obtain ⟨hp, -, ⟨⟨_ws, hc⟩, -⟩, -, -⟩ := hs
  have hM := Equiv.Corr.memIntrCallsOk_of_f4frD (Equiv.Corr.lower_F4 p hp)
  intro fn hfn b hb
  obtain ⟨-, hm⟩ := forall3_mem hc.funcs
  obtain ⟨d, w, hd, hR⟩ := hm fn hfn
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hb
  rw [Array.getElem?_toList] at hl
  obtain ⟨bid, vb, _, hf, sc0, _, _, _, hcode, _⟩ := hR.blocks l b hl
  refine volFalse_of_code hcode ?_
  simp only [Equiv.Corr.memIntrCallsOkD, List.all_eq_true] at hM
  exact List.all_eq_true.2 (hM d hd vb (List.mem_of_find?_eq_some hf))

end Equiv.Whole.UBFreeOracleIndepB
