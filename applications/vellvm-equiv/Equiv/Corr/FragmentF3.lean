import Equiv.Corr.FragmentF2
import Equiv.Whole.Scope

/-!
# F3 on both sides: `InF3D`, `InF3L` (deciders)

F3 (`Equiv.FragmentX.fxfr? 3`; `CLAIMS.md`, "The fragments") is F2 with stack memory: `alloca`,
`load`, `store`, `getelementptr`, pointer registers and pointer parameters. As for F2
(`Equiv.Corr.FragmentF2`), the fragment is restated on the two sides the proofs run on:

* `InF3D q` on Vellvm's `mcfg dtyp` (the image of `lower`), mirroring `f2frD?` with the memory
  instructions and `ptr` added to the register types, and D-0046's `is_intrinsic` clause;
* `InF3L m` on LLVM2Lean's `IR.Module` (the `Corr` image), mirroring `bodyL2?`/`sigL2?`, with
  `ptr` parameters allowed (F2's `sigL2?` allows only integers outside `@main`).

The clauses are F2's plus `FragmentX`'s F3 clauses (`tyOk 3`, `memTyOk 3`, `atomX 3`, `opF3`,
`instrF3`, `accessAnnOk`). Two clauses matter to `RelF3`:
* `tail` only in a function without `alloca` (D-0021; `FragmentX`'s `callX`): with it, the
  caller's frame owns no block at a `tail` call, so `CallGlue.hide_of_topFrameEmpty` still applies.
  Both sides compute "has an `alloca`" per function (`hasAllocaD`, `hasAllocaL`);
* pointer parameters only with default parameter attributes (`rootsNeeded` is then `false`, so
  entering is `enterSt`, `enterR_of_unrooted`): `defOkD3` and `funcL3` ask for empty parameter
  attributes, as F2's.

`sigL3?` asks for integer or pointer parameters outside `@main`; `InF3` also admits aggregate
parameters, so the signature transfer takes the decidable premise `scalarParamsD p` (as F2's
`intParamsD`).

**Status:** `inF3D_of_inF2D`, `sigF3L_of_protoRel(_fr)` and `lower_F3(_fr)`
(section `LowerF3Proof`, mirroring `LowerF2`) are proved with propext, Classical.choice and
Quot.sound only. `bodyF3L_of_corr(_fr)` is proved there too (`body_of_f3`, section
`BodyProofsF3`), so `inF3L_of_corrP` and `inF3frL_of_corrP` use no `sorry`.
-/

namespace Equiv.Corr

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

section D3

open Vellvm.Syntax.LLVMAst

mutual
/-- The register types of F3 on `dtyp` (`FragmentX.tyOk 3` after `typ_to_dtyp`): F2's and `ptr`,
also inside arrays and structs. -/
def tyD3 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I _) => true
  | .DTYPE_Base .DTYPE_Pointer => true
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)) => true
  | .DTYPE_Array false _ t => tyD3 t
  | .DTYPE_Struct false ts => tyD3L ts
  | _ => false
def tyD3L : List dtyp → Bool
  | [] => true
  | t :: ts => tyD3 t && tyD3L ts
end

mutual
/-- The memory types of F3 (`FragmentX.memTyOk 3`): `i8`/`i16`/`i32`/`i64`, integer vectors of
them, arrays and structs of memory types; no `ptr` (F6); no zero-size part (D-0044: at least one
element or field). -/
def memTyD : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I sz) => Equiv.FragX.byteWidth sz
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) => n.toNat != 0 && Equiv.FragX.byteWidth sz
  | .DTYPE_Array false n t => n.toNat != 0 && memTyD t
  | .DTYPE_Struct false ts => !ts.isEmpty && memTyDL ts
  | _ => false
def memTyDL : List dtyp → Bool
  | [] => true
  | t :: ts => memTyD t && memTyDL ts
end

/-- `ptr`. -/
def ptrD : dtyp → Bool
  | .DTYPE_Base .DTYPE_Pointer => true
  | _ => false

mutual
/-- The atoms of F3 (`FragmentX.atomX 3`): F2's, and `null`. -/
def atomD3 : exp dtyp → Bool
  | EXP_Struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs => atomD3L fs
  | EXP_Zero_initializer => true
  | EXP_Null => true
  | e => atomD e
def atomD3L : List (dtyp × exp dtyp) → Bool
  | [] => true
  | (t, e) :: r => tyD3 t && atomD3 e && atomD3L r
end

/-- A typed atom of F3 (`FragmentX.tatom 3`). -/
def tatomD3 : dtyp × exp dtyp → Bool
  | (t, e) => tyD3 t && atomD3 e

/-- G6's scope bound on `getelementptr`'s source type (`FragmentX.gepSizeOk`): its store size is
below `2^63`, so no struct field offset reaches `2^63` (`GepSizeF3.gepStepBound_of_opOkD3`). -/
def gepSizeD (t : dtyp) : Bool :=
  decide ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat < 2 ^ 63)

/-- The operations of F3 (`FragmentX.opX 3` = `opOk`, `opF2` or `opF3`). -/
def opOkD3 (fr : Bool) (e : exp dtyp) : Bool :=
  opOkD fr e ||
  match e with
  | OP_IBinop _ t a b => vecIntD t && atomD3 a && atomD3 b
  | OP_ICmp _ _ t a b => vecIntD t && atomD3 a && atomD3 b
  | OP_Conversion (CONV_Pure (Trunc _ _)) t a t'
  | OP_Conversion (CONV_Pure (Zext _)) t a t'
  | OP_Conversion (CONV_Pure Sext) t a t' => vecIntD t && vecIntD t' && atomD3 a
  | OP_Select fm (tc, c) x y =>
      fm.isEmpty && (i1TyD tc || vecI1D tc) && atomD3 c && tatomD3 x && tatomD3 y
  | OP_ExtractValue v _ => tatomD3 v
  | OP_InsertValue v x _ => tatomD3 v && tatomD3 x
  | OP_ExtractElement v i => vecIntD v.1 && tatomD3 v && intTyD i.1 && atomD3 i.2
  | OP_InsertElement v x i => vecIntD v.1 && tatomD3 v && tatomD3 x && intTyD i.1 && atomD3 i.2
  | OP_ShuffleVector v w m =>
      vecIntD v.1 && tatomD3 v && tatomD3 w && vecIntD m.1 && atomD3 m.2
  | OP_Freeze x => fr && tyD2 x.1 && atomD3 x.2
  | OP_GetElementPtr _ t (pt, p) idxs =>
      memTyD t && ptrD pt && atomD3 p && !idxs.isEmpty
      && idxs.all (fun (ti, i) => intTyD ti && atomD3 i) && gepSizeD t
  | _ => false

/-- A direct call of F3: `callOkD2` with F3's register types, and `tail` only in a function
without `alloca` (`ha = false`, D-0021). -/
def callOkD3 (defs : List function_id) (ha : Bool) (id : instr_id) : instr dtyp → Bool
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs =>
      defs.contains f
      && obs.isEmpty
      && args.all (fun (a, attrs) => tatomD3 a && attrs.isEmpty)
      && anns.all (fun
          | ANN_tail Tail => !ha
          | ANN_tail Notail => true
          | _ => false)
      && (match t, id with
          | .DTYPE_Base .DTYPE_Void, IVoid _ => true
          | .DTYPE_Base .DTYPE_Void, IId _ => false
          | t, IId _ => tyD3 t
          | _, _ => false)
  | _ => false

/-- `FragmentX.alignOk`: `align a` with `a ∈ {1, 2, 4, 8}`. -/
def alignOkD : annotation dtyp → Bool
  | ANN_align a => [1, 2, 4, 8].contains (Equiv.FragX.litInt a)
  | _ => false

/-- `FragmentX.accessAnnOk`. -/
def accessAnnOkD (anns : List (annotation dtyp)) : Bool :=
  !anns.isEmpty && anns.all alignOkD

/-- An `alloca`'s annotations (`FragmentX.allocaAlignOk`): `align a` only, with `a` a power of
two, `1 ≤ a ≤ 2^32`. -/
def allocaAnnD : annotation dtyp → Bool
  | ANN_align a => Equiv.FragX.pow2Le32 (Equiv.FragX.litInt a)
  | _ => false

/-- An instruction of F3 (`ha`: the function has an `alloca`). -/
def instrOkD3 (fr : Bool) (defs : List function_id) (ha : Bool) : instr_id × instr dtyp → Bool
  | (_, INSTR_Comment _) => true
  | (IId _, INSTR_Op op) => opOkD3 fr op
  | (id, i@(INSTR_Call ..)) => callOkD3 defs ha id i
  | (IId _, INSTR_Alloca t anns) => memTyD t && anns.all allocaAnnD
  | (IId _, INSTR_Load t (pt, p) anns) => memTyD t && ptrD pt && atomD3 p && accessAnnOkD anns
  | (IVoid _, INSTR_Store (t, v) (pt, p) anns) =>
      memTyD t && atomD3 v && ptrD pt && atomD3 p && accessAnnOkD anns
  | _ => false

/-- A terminator of F3: F1's, or a `ret` of a typed atom of F3. -/
def termOkD3 : terminator dtyp → Bool
  | TERM_Ret v => tatomD3 v
  | t => termOkD true t

/-- A φ-node of F3. -/
def phiOkD3 : phi dtyp → Bool
  | Phi fm t args => fm.isEmpty && tyD3 t && args.all (fun (_, e) => atomD3 e)

def blockOkD3 (fr : Bool) (defs : List function_id) (ha : Bool) (b : block dtyp) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiOkD3 ph && mdPosOnly md)
  && b.blk_code.all (fun (i, md) => instrOkD3 fr defs ha i && mdPosOnly md)
  && (let ((_, t), md) := b.blk_term; termOkD3 t && mdPosOnly md)

/-- An instruction is an `alloca`. -/
def isAllocaD : instr dtyp → Bool
  | INSTR_Alloca .. => true
  | _ => false

/-- The definition has an `alloca` (`FragmentX.hasAllocaDef`). -/
def hasAllocaD (d : VDef) : Bool :=
  d.df_instrs.blks.any fun b => b.blk_code.any fun (i, _) => isAllocaD i.2

/-! ### `argv` unused (`FragmentX.argvUnused`, D-0020)

`FragmentX.mentions` and its relatives on `exp dtyp`, clause by clause, so that `lower` maps one to
the other (`LowerF3.argvUnusedD_lower`). -/

mutual
/-- `FragmentX.mentions` on `dtyp`: `e` mentions the local `x`. -/
def mentionsD (x : local_id) : exp dtyp → Bool
  | EXP_Ident (ID_Local y) => y == x
  | EXP_Struct fs | EXP_Packed_struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs =>
      mentionsDL x fs
  | OP_IBinop _ _ a b | OP_ICmp _ _ _ a b | OP_FBinop _ _ _ a b | OP_FCmp _ _ _ a b =>
      mentionsD x a || mentionsD x b
  | OP_Fneg _ (_, a) | OP_Conversion _ _ a _ | OP_Freeze (_, a) | OP_ExtractValue (_, a) _
  | EXP_Splat (_, a) => mentionsD x a
  | OP_GetElementPtr _ _ (_, p) idxs => mentionsD x p || mentionsDL x idxs
  | OP_ExtractElement (_, a) (_, b) | OP_InsertValue (_, a) (_, b) _ =>
      mentionsD x a || mentionsD x b
  | OP_InsertElement (_, a) (_, b) (_, c) | OP_ShuffleVector (_, a) (_, b) (_, c)
  | OP_Select _ (_, a) (_, b) (_, c) => mentionsD x a || mentionsD x b || mentionsD x c
  | _ => false
def mentionsDL (x : local_id) : List (dtyp × exp dtyp) → Bool
  | [] => false
  | (_, e) :: r => mentionsD x e || mentionsDL x r
end

/-- `FragmentX.instrMentions` on `dtyp`. -/
def instrMentionsD (x : local_id) : instr dtyp → Bool
  | INSTR_Op e => mentionsD x e
  | INSTR_Call (_, f) args _ _ => mentionsD x f || args.any (fun ((_, e), _) => mentionsD x e)
  | INSTR_Load _ (_, p) _ => mentionsD x p
  | INSTR_Store (_, v) (_, p) _ => mentionsD x v || mentionsD x p
  | _ => false

/-- `FragmentX.termMentions` on `dtyp`. -/
def termMentionsD (x : local_id) : terminator dtyp → Bool
  | TERM_Ret (_, v) | TERM_Br (_, v) _ _ | TERM_Switch (_, v) _ _ => mentionsD x v
  | _ => false

/-- `FragmentX.blockMentions` on `dtyp`. -/
def blockMentionsD (x : local_id) (b : block dtyp) : Bool :=
  b.blk_phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => mentionsD x e))
  || b.blk_code.any (fun ((_, i), _) => instrMentionsD x i)
  || termMentionsD x b.blk_term.1.2

/-- `@main`'s `argv` local: its second parameter when it has two, `none` otherwise and in every
other definition. The prototype check `Equiv.Fragment.mainProtoOk` (`i32 ()` or `i32 (i32, ptr)`)
makes a two-parameter `@main` exactly the `argc`/`argv` form, so the second parameter is `argv`. -/
def argvOf (d : VDef) : Option local_id :=
  if Equiv.Fragment.isMain d.df_prototype.dc_name then
    match d.df_args with
    | [_, a] => some a
    | _ => none
  else none

/-- **`argv` unused** (`FragmentX.argvUnused`, D-0020): `@main`'s `argv` (`argvOf`) is mentioned
in none of its blocks. -/
def argvUnusedD (d : VDef) : Bool :=
  !Equiv.Fragment.isMain d.df_prototype.dc_name ||
    match d.df_args with
    | [_, a] => !d.df_instrs.blks.any (blockMentionsD a)
    | _ => true

theorem argvUnusedD_of {d : VDef} {a : local_id} (h : argvUnusedD d = true)
    (ha : argvOf d = some a) : d.df_instrs.blks.any (blockMentionsD a) = false := by
  unfold argvOf at ha; unfold argvUnusedD at h
  split at ha
  · rename_i hm; rw [hm] at h
    split at ha
    · rename_i x y hx; cases ha; simpa [hx] using h
    · cases ha
  · cases ha

/-! #### Soundness: `argv` is no operand (`InstrF3.NotArgv`)

`∀ y, argvOf d = some y → e ≠ EXP_Ident (ID_Local y)` is `InstrF3.NotArgv (argvOf d) e` unfolded:
the premise `hxa` of `load_sim3`/`store_sim3`/`gep_sim3` for an instruction of `d`'s blocks. -/

theorem not_ident_of_mentionsD {x : local_id} {e : exp dtyp} (h : mentionsD x e = false) :
    e ≠ EXP_Ident (ID_Local x) := by
  rintro rfl; simp [mentionsD] at h

/-- Under `argvUnusedD`, no instruction of `d`'s blocks mentions `argv`. -/
theorem instr_not_mentions_argv {d : VDef} {b : block dtyp} {iid : instr_id} {i : instr dtyp}
    {md : List (metadata dtyp)} {y : local_id} (h : argvUnusedD d = true) (hy : argvOf d = some y)
    (hb : b ∈ d.df_instrs.blks) (hi : ((iid, i), md) ∈ b.blk_code) : instrMentionsD y i = false := by
  have h0 := argvUnusedD_of h hy
  rw [List.any_eq_false] at h0
  have h1 : blockMentionsD y b = false := Bool.eq_false_iff.2 (h0 b hb)
  simp only [blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h1
  simpa using h1.1.2 _ hi

/-- `argv` is not the address of a load of `d`. -/
theorem load_notArgv {d : VDef} {b : block dtyp} {iid : instr_id} {md : List (metadata dtyp)} {t τ : dtyp} {p : exp dtyp}
    {al : List (annotation dtyp)} (h : argvUnusedD d = true) (hb : b ∈ d.df_instrs.blks)
    (hi : ((iid, INSTR_Load t (τ, p) al), md) ∈ b.blk_code) :
    ∀ y, argvOf d = some y → p ≠ EXP_Ident (ID_Local y) := fun _ hy =>
  not_ident_of_mentionsD (by
    have := instr_not_mentions_argv h hy hb hi; simpa only [instrMentionsD] using this)

/-- `argv` is neither the value nor the address of a store of `d`. -/
theorem store_notArgv {d : VDef} {b : block dtyp} {iid : instr_id} {md : List (metadata dtyp)} {τv τp : dtyp} {v p : exp dtyp}
    {al : List (annotation dtyp)} (h : argvUnusedD d = true) (hb : b ∈ d.df_instrs.blks)
    (hi : ((iid, INSTR_Store (τv, v) (τp, p) al), md) ∈ b.blk_code) :
    (∀ y, argvOf d = some y → v ≠ EXP_Ident (ID_Local y)) ∧
    (∀ y, argvOf d = some y → p ≠ EXP_Ident (ID_Local y)) := by
  constructor <;> intro y hy <;> apply not_ident_of_mentionsD <;>
    have := instr_not_mentions_argv h hy hb hi <;> simp_all [instrMentionsD]

/-- `argv` is not the base of a `getelementptr` of `d` (at the top of an instruction). -/
theorem gep_notArgv {d : VDef} {b : block dtyp} {iid : instr_id} {md : List (metadata dtyp)} {fl} {t τ : dtyp} {p : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} (h : argvUnusedD d = true) (hb : b ∈ d.df_instrs.blks)
    (hi : ((iid, INSTR_Op (OP_GetElementPtr fl t (τ, p) idxs)), md) ∈ b.blk_code) :
    ∀ y, argvOf d = some y → p ≠ EXP_Ident (ID_Local y) := fun _ hy =>
  not_ident_of_mentionsD (by
    have := instr_not_mentions_argv h hy hb hi
    simp only [instrMentionsD, mentionsD, Bool.or_eq_false_iff] at this; exact this.1)

/-! ### No aggregate constant with a pointer leaf (`FragmentX.ptrConstOk`)

The twins of `FragmentX.ptrFreeTy`, `noPtrLeaf`, `opdPtrOk`, `opOpds`, `instrOpds`, `termOpds` and
`ptrConstOk` on `dtyp`; `lower` maps the one to the other (`LowerF3.ptrConstOkD_lower`). With
`tatomD3`, an operand that passes `opdPtrOkD` is a `ptr`, a local, or an F2 atom
(`opd3_cases`): Vellvm's F3 atoms (`InstrF3.atomVal3`) add `null` only at the top level. -/

mutual
/-- `FragmentX.ptrFreeTy` on `dtyp`: no `ptr` part. -/
def ptrFreeD : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I _) | .DTYPE_Base (.DTYPE_FP _) => true
  | .DTYPE_Array _ _ t => ptrFreeD t
  | .DTYPE_Struct _ ts => ptrFreeDL ts
  | _ => false
def ptrFreeDL : List dtyp → Bool
  | [] => true
  | t :: ts => ptrFreeD t && ptrFreeDL ts
end

mutual
/-- `FragmentX.noPtrLeaf` on `dtyp`. -/
def noPtrLeafD : exp dtyp → Bool
  | EXP_Struct fs | EXP_Packed_struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs =>
      noPtrLeafDL fs
  | EXP_Null => false
  | EXP_Ident (ID_Global _) => false
  | _ => true
def noPtrLeafDL : List (dtyp × exp dtyp) → Bool
  | [] => true
  | (t, e) :: r => ptrFreeD t && noPtrLeafD e && noPtrLeafDL r
end

/-- `e` is a local. -/
def isLocalD : exp dtyp → Bool
  | EXP_Ident (ID_Local _) => true
  | _ => false

/-- `FragmentX.opdPtrOk` on `dtyp`: a `ptr` operand, a local, or a constant with no pointer leaf at
a pointer-free type. -/
def opdPtrOkD : dtyp × exp dtyp → Bool
  | (t, e) => ptrD t || isLocalD e || (ptrFreeD t && noPtrLeafD e)

/-- `FragmentX.opOpds` on `dtyp`. -/
def opOpdsD : exp dtyp → List (dtyp × exp dtyp)
  | OP_IBinop _ t a b | OP_ICmp _ _ t a b | OP_FBinop _ _ t a b | OP_FCmp _ _ t a b => [(t, a), (t, b)]
  | OP_Fneg _ x | OP_Freeze x | OP_ExtractValue x _ | EXP_Splat x => [x]
  | OP_Conversion _ t a _ => [(t, a)]
  | OP_GetElementPtr _ _ p idxs => p :: idxs
  | OP_ExtractElement a b | OP_InsertValue a b _ => [a, b]
  | OP_InsertElement a b c | OP_ShuffleVector a b c | OP_Select _ a b c => [a, b, c]
  | _ => []

/-- `FragmentX.instrOpds` on `dtyp`. -/
def instrOpdsD : instr dtyp → List (dtyp × exp dtyp)
  | INSTR_Op e => opOpdsD e
  | INSTR_Call _ args _ _ => args.map Prod.fst
  | INSTR_Load _ p _ => [p]
  | INSTR_Store v p _ => [v, p]
  | _ => []

/-- `FragmentX.termOpds` on `dtyp`. -/
def termOpdsD : terminator dtyp → List (dtyp × exp dtyp)
  | TERM_Ret v | TERM_Br v _ _ | TERM_Switch v _ _ => [v]
  | _ => []

/-- **No aggregate constant with a pointer leaf** (`FragmentX.ptrConstOk`): every typed operand of
`d`'s φ-nodes, instructions and terminators passes `opdPtrOkD`. -/
def ptrConstOkD (d : VDef) : Bool :=
  d.df_instrs.blks.all fun b =>
    b.blk_phis.all (fun ((_, Phi _ t args), _) => args.all (fun (_, e) => opdPtrOkD (t, e)))
    && b.blk_code.all (fun ((_, i), _) => (instrOpdsD i).all opdPtrOkD)
    && (termOpdsD b.blk_term.1.2).all opdPtrOkD

mutual
theorem tyD2_of_ptrFree : (t : dtyp) → tyD3 t = true → ptrFreeD t = true → tyD2 t = true
  | .DTYPE_Base (.DTYPE_I _), _, _ => rfl
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), _, _ => rfl
  | .DTYPE_Array false _ t, h, hp => by
    simp only [tyD3, ptrFreeD, tyD2] at h hp ⊢; exact tyD2_of_ptrFree t h hp
  | .DTYPE_Struct false ts, h, hp => by
    simp only [tyD3, ptrFreeD, tyD2] at h hp ⊢; exact tyD2L_of_ptrFree ts h hp
  | .DTYPE_Base .DTYPE_Pointer, _, hp => by simp [ptrFreeD] at hp
  | .DTYPE_Base .DTYPE_Iptr, h, _ | .DTYPE_Base .DTYPE_Void, h, _ | .DTYPE_Base (.DTYPE_FP _), h, _
  | .DTYPE_Base .DTYPE_Label, h, _ | .DTYPE_Base .DTYPE_Token, h, _
  | .DTYPE_Base .DTYPE_Metadata, h, _ | .DTYPE_Base .DTYPE_X86_mmx, h, _
  | .DTYPE_Base .DTYPE_Opaque, h, _ | .DTYPE_Base (.DTYPE_B _), h, _
  | .DTYPE_Struct true _, h, _ => by simp [tyD3] at h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), _, hp => by simp [ptrFreeD] at hp
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h, _
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h, _
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h, _
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h, _
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h, _
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h, _
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h, _
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h, _
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h, _
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h, _
  | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h, _ => by simp [tyD3] at h
theorem tyD2L_of_ptrFree : (ts : List dtyp) → tyD3L ts = true → ptrFreeDL ts = true → tyD2L ts = true
  | [], _, _ => rfl
  | t :: ts, h, hp => by
    simp only [tyD3L, ptrFreeDL, tyD2L, Bool.and_eq_true] at h hp ⊢
    exact ⟨tyD2_of_ptrFree t h.1 hp.1, tyD2L_of_ptrFree ts h.2 hp.2⟩
end

mutual
theorem atomD2_of_noPtrLeaf : (e : exp dtyp) → atomD3 e = true → noPtrLeafD e = true → atomD2 e = true
  | EXP_Struct fs, h, hp | EXP_Array fs, h, hp | EXP_Vector fs, h, hp | EXP_Cstring fs, h, hp => by
    simp only [atomD3, noPtrLeafD, atomD2] at h hp ⊢; exact atomD2L_of_noPtrLeaf fs h hp
  | EXP_Zero_initializer, _, _ => rfl
  | EXP_Null, _, hp => by simp [noPtrLeafD] at hp
  | e, h, hp => by
    cases e <;> first
      | (simp_all [atomD2, atomD3]; done)
      | (simp only [atomD2, atomD3, noPtrLeafD] at h hp ⊢; exact atomD2L_of_noPtrLeaf _ h hp)
      | (simp [noPtrLeafD] at hp)
termination_by e => sizeOf e
theorem atomD2L_of_noPtrLeaf : (fs : List (dtyp × exp dtyp)) → atomD3L fs = true →
    noPtrLeafDL fs = true → atomD2L fs = true
  | [], _, _ => rfl
  | (t, e) :: r, h, hp => by
    simp only [atomD3L, noPtrLeafDL, atomD2L, Bool.and_eq_true] at h hp ⊢
    exact ⟨⟨tyD2_of_ptrFree t h.1.1 hp.1.1, atomD2_of_noPtrLeaf e h.1.2 hp.1.2⟩,
      atomD2L_of_noPtrLeaf r h.2 hp.2⟩
termination_by fs => sizeOf fs
end

/-- **An F3 operand is a `ptr`, a local or an F2 atom** (`argsOk3`,
`op_sim3`): a typed atom of F3 (`tatomD3`) that passes `opdPtrOkD`. -/
theorem opd3_cases {x : dtyp × exp dtyp} (h : tatomD3 x = true) (hp : opdPtrOkD x = true) :
    ptrD x.1 = true ∨ isLocalD x.2 = true ∨ tatomD2 x = true := by
  rcases x with ⟨t, e⟩
  simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
  simp only [tatomD3, Bool.and_eq_true] at h
  rcases hp with (hp | hp) | ⟨ht, he⟩
  · exact .inl hp
  · exact .inr (.inl hp)
  · exact .inr (.inr (by simp only [tatomD2, Bool.and_eq_true]
                         exact ⟨tyD2_of_ptrFree t h.1 ht, atomD2_of_noPtrLeaf e h.2 he⟩))

/-- **`argvFree_of_argvUnused`**: every run of code `pre`
taken from one block of `d` mentions `argv` (`argvOf d`) nowhere, under `argvUnusedD d`. With
`instrMentionsD` this conclusion is `InstrF3.ArgvFree (argvOf d) pre` (`prefix_sim3`,
`code_call_sim3`'s `hxa`), for the prefix up to a call and for every later segment alike. -/
theorem argvFree_of_argvUnused {d : VDef} {b : block dtyp} {pre : code dtyp}
    (h : argvUnusedD d = true) (hb : b ∈ d.df_instrs.blks) (hpre : ∀ x ∈ pre, x ∈ b.blk_code) :
    ∀ y, argvOf d = some y → pre.all (fun p => !instrMentionsD y p.1.2) = true := by
  intro y hy
  rw [List.all_eq_true]
  rintro ⟨⟨iid, i⟩, md⟩ hx
  simp [instr_not_mentions_argv h hy hb (hpre _ hx)]

/-- `argvFree_of_argvUnused` for a prefix of a block's code (`pre ++ rest = b.blk_code`). -/
theorem argvFree_of_argvUnused_prefix {d : VDef} {b : block dtyp} {pre rest : code dtyp}
    (h : argvUnusedD d = true) (hb : b ∈ d.df_instrs.blks) (hpre : pre ++ rest = b.blk_code) :
    ∀ y, argvOf d = some y → pre.all (fun p => !instrMentionsD y p.1.2) = true :=
  argvFree_of_argvUnused h hb fun x hx => hpre ▸ List.mem_append_left _ hx

/-- `defOkD2` with F3's blocks. -/
def defOkD3 (fr : Bool) (defs : List function_id) (d : VDef) : Bool :=
  let dc := d.df_prototype
  dc.dc_param_attrs.1.isEmpty && dc.dc_param_attrs.2.all List.isEmpty
  && dc.dc_attrs.all Equiv.Fragment.inertFnAttr && dc.dc_annotations.all defAnnOkD
  && d.df_instrs.blks.all (blockOkD3 fr defs (hasAllocaD d))

/-- F3 on `mcfg dtyp`, with `freeze` or not (`fr`): `f2frD?` with F3's definitions. -/
def f3frD? (fr : Bool) (q : VProg) : Bool :=
  q.m_globals.isEmpty && q.m_declarations.isEmpty
  && (defNamesD q).contains (Name (string% "main")) && (defNamesD q).Nodup
  && q.m_definitions.all (defOkD3 fr (defNamesD q))
  && ((defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)
    && (q.m_definitions.all argvUnusedD && q.m_definitions.all ptrConstOkD))

/-- **`InF3D q`**: the lowered program `q` is in F3. -/
def InF3D (q : VProg) : Prop := f3frD? false q = true
def InF3frD (q : VProg) : Prop := f3frD? true q = true

instance (q : VProg) : Decidable (InF3D q) := inferInstanceAs (Decidable (_ = true))
instance (q : VProg) : Decidable (InF3frD q) := inferInstanceAs (Decidable (_ = true))

/-- In F3/F3fr every definition has inert function attributes only (`defOkD3`), as
`f2frD?_inert`. -/
theorem f3frD?_inert {fr : Bool} {q : VProg} (h : f3frD? fr q = true) :
    ∀ d ∈ q.m_definitions, d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  unfold f3frD? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 d hd
  simp only [defOkD3, Bool.and_eq_true] at this
  exact this.1.1.2

/-- Every definition of an F3 program (with `freeze` or not) leaves `argv` unused; with
`load_notArgv`/`store_notArgv`/`gep_notArgv` this gives `InstrF3`'s `NotArgv (argvOf d)`. -/
theorem argvUnusedD_of_f3frD {fr : Bool} {q : VProg} (h : f3frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) : argvUnusedD d = true := by
  simp only [f3frD?, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2.2.1 d hd

/-- Every definition of an F3 program (with `freeze` or not) has no aggregate constant with a
pointer leaf (`FragmentX.ptrConstOk`). -/
theorem ptrConstOkD_of_f3frD {fr : Bool} {q : VProg} (h : f3frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) : ptrConstOkD d = true := by
  simp only [f3frD?, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2.2.2 d hd

/-- The definitions of an F3 program pass `defOkD3`. -/
theorem defOkD3_of_f3frD {fr : Bool} {q : VProg} (h : f3frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) : defOkD3 fr (defNamesD q) d = true := by
  simp only [f3frD?, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 d hd

/-- **Every operand of an F3 instruction is a `ptr`, a local or an F2 atom** (`op_sim3`):
for an instruction `i` of a block of an F3 definition, every operand in `instrOpdsD i`
that is a typed atom of F3 is one of the three. -/
theorem instrOpd3_of_f3frD {fr : Bool} {q : VProg} (h : f3frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {b : block dtyp} (hb : b ∈ d.df_instrs.blks)
    {i : instr_id × instr dtyp} {md} (hi : (i, md) ∈ b.blk_code) {x : dtyp × exp dtyp}
    (hx : x ∈ instrOpdsD i.2) (ha : tatomD3 x = true) :
    ptrD x.1 = true ∨ isLocalD x.2 = true ∨ tatomD2 x = true := by
  have hp := ptrConstOkD_of_f3frD h hd
  simp only [ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
  exact opd3_cases ha ((hp b hb).1.2 (i, md) hi x hx)

/-- **The arguments of an F3 call are `ptr`s, locals or F2 atoms** (`argsOk3`). -/
theorem argsOk3_of_f3frD {fr : Bool} {q : VProg} (h : f3frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id}
    {fn : dtyp × exp dtyp} {args : List ((dtyp × exp dtyp) × List param_attr)} {anns obs md}
    (hi : ((id, INSTR_Call fn args anns obs), md) ∈ b.blk_code) :
    ∀ a ∈ args, ptrD a.1.1 = true ∨ isLocalD a.1.2 = true ∨ tatomD2 a.1 = true := by
  intro a hamem
  have hok := defOkD3_of_f3frD h hd
  simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at hok
  have hbk := hok.2 b hb
  simp only [blockOkD3, Bool.and_eq_true, List.all_eq_true] at hbk
  have hin := (hbk.1.2 _ hi).1
  have hat : tatomD3 a.1 = true := by
    simp only [instrOkD3] at hin
    unfold callOkD3 at hin
    split at hin
    · simp only [Bool.and_eq_true, List.all_eq_true] at hin
      rename_i heq; cases heq
      exact (hin.1.1.2 a hamem).1
    · simp at hin
  exact instrOpd3_of_f3frD h hd hb hi (List.mem_map.2 ⟨a, hamem, rfl⟩) hat

/-- **`phisArgvFree_of_argvUnused`** (`liveF3_jump`): under `argvUnusedD d`, no φ
operand of a block of `d` mentions `argv`: `blockMentionsD`'s first disjunct. -/
theorem phisArgvFree_of_argvUnused {d : VDef} {b : block dtyp}
    (h : argvUnusedD d = true) (hb : b ∈ d.df_instrs.blks) :
    ∀ y, argvOf d = some y → ∀ x fm t args md, ((x, Phi fm t args), md) ∈ b.blk_phis →
      ∀ bid e, (bid, e) ∈ args → mentionsD y e = false := by
  intro y hy x fm t args md hp bid e he
  have h0 := argvUnusedD_of h hy
  rw [List.any_eq_false] at h0
  have h1 : blockMentionsD y b = false := Bool.eq_false_iff.2 (h0 b hb)
  simp only [blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h1
  have := h1.1.1 _ hp
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at this
  exact this _ he

/-- `phisArgvFree_of_argvUnused` as `InstrF3.NotArgv`: no φ operand is `argv`'s local. -/
theorem phis_notArgv {d : VDef} {b : block dtyp} (h : argvUnusedD d = true)
    (hb : b ∈ d.df_instrs.blks) :
    ∀ y, argvOf d = some y → ∀ x fm t args md, ((x, Phi fm t args), md) ∈ b.blk_phis →
      ∀ bid e, (bid, e) ∈ args → e ≠ EXP_Ident (ID_Local y) :=
  fun y hy x fm t args md hp bid e he =>
    not_ident_of_mentionsD (phisArgvFree_of_argvUnused h hb y hy x fm t args md hp bid e he)

/-- Under `argvUnusedD d`, no terminator of `d`'s blocks mentions `argv`. -/
theorem termArgvFree_of_argvUnused {d : VDef} {b : block dtyp}
    (h : argvUnusedD d = true) (hb : b ∈ d.df_instrs.blks) :
    ∀ y, argvOf d = some y → termMentionsD y b.blk_term.1.2 = false := by
  intro y hy
  have h0 := argvUnusedD_of h hy
  rw [List.any_eq_false] at h0
  have h1 : blockMentionsD y b = false := Bool.eq_false_iff.2 (h0 b hb)
  simp only [blockMentionsD, Bool.or_eq_false_iff] at h1
  exact h1.2

/-- In an F3 program (`f3frD?`), `argvFree_of_argvUnused` for every definition. -/
theorem argvFree_of_f3frD {fr : Bool} {q : VProg} (hq : f3frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {b : block dtyp} {pre : code dtyp} (hb : b ∈ d.df_instrs.blks)
    (hpre : ∀ x ∈ pre, x ∈ b.blk_code) :
    ∀ y, argvOf d = some y → pre.all (fun p => !instrMentionsD y p.1.2) = true :=
  argvFree_of_argvUnused (argvUnusedD_of_f3frD hq hd) hb hpre

/-- In an F3 program (`f3frD?`), `phisArgvFree_of_argvUnused` for every definition. -/
theorem phisArgvFree_of_f3frD {fr : Bool} {q : VProg} (hq : f3frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {b : block dtyp} (hb : b ∈ d.df_instrs.blks) :
    ∀ y, argvOf d = some y → ∀ x fm t args md, ((x, Phi fm t args), md) ∈ b.blk_phis →
      ∀ bid e, (bid, e) ∈ args → mentionsD y e = false :=
  phisArgvFree_of_argvUnused (argvUnusedD_of_f3frD hq hd) hb

end D3

section L3

open LLVM2Lean.IR

mutual
/-- The register types of F3 on LLVM2Lean's side (the `TyRel` images of `tyD3`). -/
def tyL3 : Ty → Bool
  | .int _ => true
  | .ptr 0 => true
  | .vec _ (.int _) => true
  | .arr _ t => tyL3 t
  | .struct false ts => tyL3L ts
  | _ => false
def tyL3L : List Ty → Bool
  | [] => true
  | t :: ts => tyL3 t && tyL3L ts
end

/-- The integer widths memory may hold (`FragmentX.byteWidth`). -/
def byteWidthL (w : Nat) : Bool := [8, 16, 32, 64].contains w

mutual
/-- The memory types of F3 on LLVM2Lean's side (the `TyRel` images of `memTyD`; no zero-size part,
so `memTyL_storeSize_pos`). -/
def memTyL : Ty → Bool
  | .int w => byteWidthL w
  | .vec n (.int w) => n != 0 && byteWidthL w
  | .arr n t => n != 0 && memTyL t
  | .struct false ts => !ts.isEmpty && memTyLL ts
  | _ => false
def memTyLL : List Ty → Bool
  | [] => true
  | t :: ts => memTyL t && memTyLL ts
end

mutual
/-- A constant of F3: F2's at F3's register types, and `null`. -/
def constL3 : Const → Bool
  | .int _ _ => true
  | .null 0 => true
  | .undef t | .poison t | .zero t => tyL3 t
  | .vec t cs | .arr t cs => tyL3 t && constL3L cs
  | .struct false cs => constL3L cs
  | _ => false
def constL3L : List Const → Bool
  | [] => true
  | c :: cs => constL3 c && constL3L cs
end

/-- An operand of F3: a local or a constant of F3. -/
def opdL3 : Opd → Bool
  | .loc _ => true
  | .const c => constL3 c

/-- A direct call of F3: `callL2` with F3's register types, `tail` only without `alloca` (`ha`). -/
def callL3 (ha : Bool) (c : Call) : Bool :=
  (match c.callee with
   | .defined _ => true
   | _ => false)
  && c.args.all (fun a => tyL3 a.ty && opdL3 a.val && decide (a.attrs = {}))
  && decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone
  && decide (c.tail = .none ∨ (c.tail = .tail ∧ ha = false) ∨ c.tail = .notail)
  && !c.fty.varargs && c.fty.params.all tyL3
  && (tyL3 c.fty.ret || decide (c.fty.ret = .void))

/-- An instruction of F3 (`fr`: `freeze` allowed; `ha`: the function has an `alloca`). -/
def instL3 (fr ha : Bool) : Inst → Bool
  | .bin _ _ _ a b _ => opdL3 a && opdL3 b
  | .icmp _ _ t a b => intOrVecL t && opdL3 a && opdL3 b
  | .cast op _ s d a =>
      decide (op = .trunc ∨ op = .zext ∨ op = .sext) && intOrVecL s && intOrVecL d && opdL3 a
  | .select ct t c a b => condTyL2 ct && tyL3 t && opdL3 c && opdL3 a && opdL3 b
  | .freeze t a => fr && tyL2 t && opdL3 a
  | .extractValue t a _ => tyL3 t && opdL3 a
  | .insertValue t a et v _ => tyL3 t && opdL3 a && tyL3 et && opdL3 v
  | .extractElement t v _ i => vecIntL t && opdL3 v && opdL3 i
  | .insertElement t v x _ i => vecIntL t && opdL3 v && opdL3 x && opdL3 i
  | .shuffleVector t a b _ => vecIntL t && opdL3 a && opdL3 b
  | .call c => callL3 ha c
  | .alloca t _ count _ sd => memTyL t && opdL3 count && !sd
  | .load t p _ vol md atm sp =>
      memTyL t && opdL3 p && !vol && decide (md = {}) && atm.isNone && decide (sp = {})
  | .store t v p _ vol atm sp =>
      memTyL t && opdL3 v && opdL3 p && !vol && atm.isNone && decide (sp = {})
  | .gep _ t b is as => memTyL t && opdL3 b && is.all (fun (_, i) => opdL3 i) && as == 0
  | _ => false

def jumpL3 (j : Jump) : Bool := j.args.all opdL3

/-- A terminator of F3. -/
def termL3 : Term → Bool
  | .ret (some o) => opdL3 o
  | .ret none => true
  | .br j => jumpL3 j
  | .condBr c j1 j2 => opdL c && jumpL3 j1 && jumpL3 j2
  | .switch _ c jd cs => opdL c && jumpL3 jd && cs.all (fun (_, j) => jumpL3 j)
  | .unreachable => true
  | _ => false

def blockL3 (fr ha : Bool) (l : Nat) (b : Block) : Bool :=
  (l == 0 || b.params.all tyL3) && b.landing.isNone
  && b.insts.all (instL3 fr ha) && termL3 b.term

/-- An instruction is an `alloca`. -/
def isAllocaL : Inst → Bool
  | .alloca .. => true
  | _ => false

/-- The function has an `alloca` (`hasAllocaD`). -/
def hasAllocaL (fn : Func) : Bool :=
  fn.blocks.toList.any fun b => b.insts.any isAllocaL

/-! ### `argv` unused on LLVM2Lean's side (`argvUnusedL`, the twin of `argvUnusedD`)

An operand is a de Bruijn level (`Opd.loc`). In `@main` with two parameters, level `1` is `argv` in
every block: the entry block's scope starts with the parameters, and every other block's scope
starts with its immediate dominator's whole scope (`Func.wf`; `scope_argv` below). The operands are
LLVM2Lean's own lists: `Inst.opdTys` (every operand of every instruction, a call's arguments and an
indirect callee included), `Term.opdTys` (a terminator's operands) and `Term.jumps` (the φ-values
of its edges). `argvUnusedL_of_corr` transfers `argvUnusedD` to it through `Corr`. -/

/-- The operand `o` is the local of level `k`. -/
def opdIsLoc (k : Nat) : Opd → Bool
  | .loc l => l == k
  | .const _ => false

/-- The instruction reads the local of level `k` (one of its `Inst.opdTys`). -/
def instUsesLoc (k : Nat) (i : Inst) : Bool := i.opdTys.any (fun p => opdIsLoc k p.1)

/-- The terminator reads the local of level `k`: as an operand (`Term.opdTys`, whose types do not
matter here) or as the value of an edge's φ (`Term.jumps`). -/
def termUsesLoc (k : Nat) (t : Term) : Bool :=
  (t.opdTys .void).any (fun p => opdIsLoc k p.1) || t.jumps.any (fun j => j.args.any (opdIsLoc k))

/-- The block reads the local of level `k`. -/
def blockUsesLoc (k : Nat) (b : Block) : Bool := b.insts.any (instUsesLoc k) || termUsesLoc k b.term

/-- **`argv` unused** on LLVM2Lean's side (D-0020): `@main` with two parameters reads level `1`
(its `argv`) in none of its blocks. -/
def argvUnusedL (fn : Func) : Bool :=
  fn.name != "main" || fn.ty.params.length != 2 || !fn.blocks.toList.any (blockUsesLoc 1)

def funcL3 (fr : Bool) (fn : Func) : Bool :=
  inertAttrsL fn.attrs && fn.cc.isNone && fn.personality.isNone && fn.deadLabels == 0
  && decide (fn.retAttrs = {}) && fn.paramAttrs.all (decide <| · = {})
  && (fn.blocks.toList.zipIdx).all (fun (b, l) => blockL3 fr (hasAllocaL fn) l b)
  && argvUnusedL fn

/-- **The bodies of F3 on LLVM2Lean's side** (`bodyL2?` with F3's functions). -/
def bodyL3? (fr : Bool) (m : Module) : Bool :=
  m.globals.size == 0 && m.decls.size == 0 && m.kernels.isEmpty
  && m.mpLatches.isEmpty && m.mpOpen.isEmpty
  && m.funcs.all (funcL3 fr)

/-- An integer or a pointer (of address space 0). -/
def scalarTyL : Ty → Bool
  | .int _ => true
  | .ptr 0 => true
  | _ => false

/-- **The signatures of F3 on LLVM2Lean's side**: `@main` of type `mainSigL`, the others with
integer or pointer parameters (at default attributes, `funcL3`) and a result of an F2 register
type (`protoX 3`: no `ptr` in a result below F6) or `void`. -/
def sigL3? (m : Module) : Bool :=
  m.funcs.any (·.name == "main")
  && m.funcs.all (fun fn =>
      if fn.name == "main" then mainSigL fn.ty
      else !fn.ty.varargs && fn.ty.params.all scalarTyL
        && (tyL2 fn.ty.ret || decide (fn.ty.ret = .void)))

def bodyF3L (m : Module) : Prop := bodyL3? false m = true
def bodyF3frL (m : Module) : Prop := bodyL3? true m = true
def sigF3L (m : Module) : Prop := sigL3? m = true

/-- **`InF3L m`**: the module `m` is in F3. -/
def InF3L (m : Module) : Prop := bodyF3L m ∧ sigF3L m
def InF3frL (m : Module) : Prop := bodyF3frL m ∧ sigF3L m

instance (m : Module) : Decidable (InF3L m) :=
  inferInstanceAs (Decidable (bodyL3? false m = true ∧ sigL3? m = true))
instance (m : Module) : Decidable (InF3frL m) :=
  inferInstanceAs (Decidable (bodyL3? true m = true ∧ sigL3? m = true))

end L3

/-- **Lemma (c), F3**: lowering keeps a program of F3 in F3. -/
def LowerF3 : Prop := ∀ p : Equiv.Fragment.Prog, Equiv.Fragment.InF3 p → InF3D (lower p)

/-- **Lemma (c), F3 with `freeze`**. -/
def LowerF3fr : Prop := ∀ p : Equiv.Fragment.Prog, Equiv.Fragment.InF3fr p → InF3frD (lower p)

/-! ## F2 ⊆ F3 on the D side -/

section Mono
open Vellvm.Syntax.LLVMAst

mutual
theorem tyD3_of_tyD2 : (t : dtyp) → tyD2 t = true → tyD3 t = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [tyD2, tyD3]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [tyD2, tyD3]
    | _ => simp [tyD2] at h
  | .DTYPE_Array false _ t, h => by simp only [tyD2, tyD3] at h ⊢; exact tyD3_of_tyD2 t h
  | .DTYPE_Struct false ts, h => by simp only [tyD2, tyD3] at h ⊢; exact tyD3L_of_tyD2L ts h
  | .DTYPE_Struct true _, h => by simp [tyD2] at h
theorem tyD3L_of_tyD2L : (ts : List dtyp) → tyD2L ts = true → tyD3L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tyD2L, tyD3L, Bool.and_eq_true] at h ⊢
    exact ⟨tyD3_of_tyD2 t h.1, tyD3L_of_tyD2L ts h.2⟩
end

mutual
theorem atomD3_of_atomD2 : (e : exp dtyp) → atomD2 e = true → atomD3 e = true
  | EXP_Struct fs, h | EXP_Array fs, h | EXP_Vector fs, h | EXP_Cstring fs, h => by
    simp only [atomD2, atomD3] at h ⊢; exact atomD3L_of_atomD2L fs h
  | EXP_Zero_initializer, _ => rfl
  | EXP_Null, _ => rfl
  | e, h => by
    cases e <;> first
      | (simp_all [atomD2, atomD3]; done)
      | (simp only [atomD2, atomD3] at h ⊢; exact atomD3L_of_atomD2L _ h)
termination_by e => sizeOf e
theorem atomD3L_of_atomD2L : (fs : List (dtyp × exp dtyp)) → atomD2L fs = true → atomD3L fs = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [atomD2L, atomD3L, Bool.and_eq_true] at h ⊢
    exact ⟨⟨tyD3_of_tyD2 t h.1.1, atomD3_of_atomD2 e h.1.2⟩, atomD3L_of_atomD2L r h.2⟩
termination_by fs => sizeOf fs
end

theorem tatomD3_of_tatomD2 {x : dtyp × exp dtyp} (h : tatomD2 x = true) : tatomD3 x = true := by
  rcases x with ⟨t, e⟩
  simp only [tatomD2, tatomD3, Bool.and_eq_true] at h ⊢
  exact ⟨tyD3_of_tyD2 t h.1, atomD3_of_atomD2 e h.2⟩

theorem opOkD3_of_opOkD2 {fr} {e : exp dtyp} (h : opOkD2 fr e = true) : opOkD3 fr e = true := by
  unfold opOkD2 at h
  unfold opOkD3
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl h
  · right
    cases e <;> simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢ <;>
      first
      | (simp at h; done)
      | skip
    case OP_Conversion conv _ _ _ =>
      cases conv <;> try (simp at h; done)
      rename_i c
      cases c <;> simp_all [atomD3_of_atomD2]
    all_goals simp_all [atomD3_of_atomD2, tatomD3_of_tatomD2, tatomD2]

theorem instrOkD3_of_instrOkD2 {fr defs} {i : instr_id × instr dtyp}
    (h : instrOkD2 fr (some defs) i = true) : instrOkD3 fr defs false i = true := by
  rcases i with ⟨id, i⟩
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨ft, fe⟩
    cases fe <;> try (simp [instrOkD2, callOkD2] at h; done)
    rename_i x
    cases x <;> try (simp [instrOkD2, callOkD2] at h; done)
    simp only [instrOkD2, instrOkD3, callOkD2, callOkD3, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, fun a ha => ?_⟩, fun a ha => ?_⟩, ?_⟩
    · have := h.1.1.2 a ha
      rcases a with ⟨a, at'⟩
      simp only at this ⊢
      exact ⟨tatomD3_of_tatomD2 this.1, this.2⟩
    · have := h.1.2 a ha
      revert this
      cases a with
      | ANN_tail t => cases t <;> simp
      | _ => simp
    · have := h.2
      rcases ft with ⟨⟨⟩⟩ | _ | _ <;> cases id <;> simp_all [tyD3_of_tyD2]
  | INSTR_Op op => cases id <;> simp_all [instrOkD2, instrOkD3, opOkD3_of_opOkD2]
  | _ => cases id <;> simp_all [instrOkD2, instrOkD3]

theorem not_alloca_of_instrOkD2 {fr defs} {i : instr_id × instr dtyp}
    (h : instrOkD2 fr (some defs) i = true) : isAllocaD i.2 = false := by
  rcases i with ⟨id, i⟩
  cases i <;> cases id <;> simp_all [instrOkD2, isAllocaD]

theorem blockOkD3_of_blockOkD2 {fr defs} {b : block dtyp}
    (h : blockOkD2 fr defs b = true) : blockOkD3 fr defs false b = true := by
  rcases b with ⟨_, phis, code, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD2, blockOkD3, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · rcases x with ⟨⟨_, ⟨fm, t, args⟩⟩, md⟩
    have := hph _ hx
    simp only [phiOkD2, phiOkD3, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨⟨⟨this.1.1.1, tyD3_of_tyD2 _ this.1.1.2⟩, fun a ha => atomD3_of_atomD2 _ (this.1.2 a ha)⟩,
      this.2⟩
  · rcases x with ⟨i, md⟩
    have := hcode _ hx
    exact ⟨instrOkD3_of_instrOkD2 this.1, this.2⟩
  · refine ⟨?_, hterm.2⟩
    have := hterm.1
    cases t <;> simp_all [termOkD2, termOkD3, tatomD3_of_tatomD2]

theorem hasAllocaD_of_defOkD2 {fr defs} {d : VDef} (h : defOkD2 fr defs d = true) :
    hasAllocaD d = false := by
  simp only [defOkD2, Bool.and_eq_true, List.all_eq_true] at h
  unfold hasAllocaD
  rw [List.any_eq_false]
  intro b hb
  simp only [List.any_eq_true, not_exists, not_and]
  intro x hx
  have := h.2 b hb
  simp only [blockOkD2, Bool.and_eq_true, List.all_eq_true] at this
  have := not_alloca_of_instrOkD2 (this.1.2 x hx).1
  simp [this]

end Mono

/-- F2 ⊆ F3 on `mcfg dtyp`, for programs whose `@main` does not use `argv` (as
`FragmentXMono.InF2.inF3` takes `argvUnusedP`). -/
theorem inF3D_of_inF2D {q : VProg} (h : InF2D q) (hav : q.m_definitions.all argvUnusedD = true)
    (hpc : q.m_definitions.all ptrConstOkD = true) : InF3D q := by
  unfold InF2D f2frD? at h
  unfold InF3D f3frD?
  simp only [Bool.and_eq_true, List.all_eq_true] at h hav hpc ⊢
  obtain ⟨⟨⟨⟨hg, hn⟩, hnd⟩, hdefs⟩, hi⟩ := h
  refine ⟨⟨⟨⟨hg, hn⟩, hnd⟩, fun d hd => ?_⟩, hi, hav, hpc⟩
  have h2 := hdefs d hd
  have ha := hasAllocaD_of_defOkD2 h2
  simp only [defOkD2, defOkD3, ha, Bool.and_eq_true, List.all_eq_true] at h2 ⊢
  exact ⟨h2.1, fun b hb => blockOkD3_of_blockOkD2 (h2.2 b hb)⟩

/-! ## (b) for F3: the bodies

The chain of `Equiv.Corr.FragmentF2`'s `BodyProofsF2` at F3's definitions. The operations of F0
go through F0's lemmas (`expInst_ok`), lifted by `instL3_of_instL`; F2's aggregate and vector
cases are restated at F3's types and atoms; `getelementptr`, `alloca`, `load` and `store` are new.
The `tail` clause transfers through `hasAllocaL_le`: a function of the module has an `alloca` only
if its Vellvm definition has one (`InstRel` relates `alloca` to `alloca` only). -/

section BodyProofsF3

open Vellvm.Syntax.LLVMAst
open Equiv.Bridge (TyRel TyRelList)

mutual
theorem tyRel_tyL3 : ∀ {dt t}, TyRel dt t → tyD3 dt = true → tyL3 t = true
  | _, _, .int _, _ => by simp [tyL3]
  | _, _, .ptr, _ => by simp [tyL3]
  | _, _, .vec _ _ _ h, hd => by cases h <;> simp_all [tyD3, tyL3]
  | _, _, .arr _ _ _ h, hd => by
      simp only [tyD3, tyL3] at hd ⊢; exact tyRel_tyL3 h hd
  | _, _, .struct p _ _ h, hd => by
      cases p
      · simp only [tyD3, tyL3] at hd ⊢; exact tyRelL_tyL3L h hd
      · simp [tyD3] at hd
  | _, _, .byte _, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by
      simp [tyD3] at hd
theorem tyRelL_tyL3L : ∀ {dts ts}, TyRelList dts ts → tyD3L dts = true → tyL3L ts = true
  | _, _, .nil, _ => by simp [tyL3L]
  | _, _, .cons h hs, hd => by
      simp only [tyD3L, tyL3L, Bool.and_eq_true] at hd ⊢
      exact ⟨tyRel_tyL3 h hd.1, tyRelL_tyL3L hs hd.2⟩
end

mutual
theorem tyRel_memTyL : ∀ {dt t}, TyRel dt t → memTyD dt = true → memTyL t = true
  | _, _, .int _, hd => by simpa [memTyD, memTyL, byteWidthL, Equiv.FragX.byteWidth] using hd
  | _, _, .vec _ _ _ h, hd => by
      cases h <;> simp_all [memTyD, memTyL, byteWidthL, Equiv.FragX.byteWidth]
  | _, _, .arr _ _ _ h, hd => by
      simp only [memTyD, memTyL, Bool.and_eq_true] at hd ⊢; exact ⟨hd.1, tyRel_memTyL h hd.2⟩
  | _, _, .struct p _ _ h, hd => by
      cases p
      · simp only [memTyD, memTyL, Bool.and_eq_true] at hd ⊢
        refine ⟨?_, tyRelL_memTyLL h hd.2⟩
        cases h with
        | nil => simp at hd
        | cons _ _ => rfl
      · simp [memTyD] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by
      simp [memTyD] at hd
theorem tyRelL_memTyLL : ∀ {dts ts}, TyRelList dts ts → memTyDL dts = true → memTyLL ts = true
  | _, _, .nil, _ => by simp [memTyLL]
  | _, _, .cons h hs, hd => by
      simp only [memTyDL, memTyLL, Bool.and_eq_true] at hd ⊢
      exact ⟨tyRel_memTyL h hd.1, tyRelL_memTyLL hs hd.2⟩
end

section D44
open LLVM2Lean.IR

/-- **D-0044's clause on LLVM2Lean's side**: a memory type of F3 has a positive bit size. -/
theorem layoutFields_fst_ge (p : Bool) : ∀ (ts : List Ty) (off al : Nat),
    off ≤ (Ty.layoutFields p ts off al).1
  | [], _, _ => by simp [Ty.layoutFields]
  | t :: ts, off, al => by
    simp only [Ty.layoutFields]
    have := layoutFields_fst_ge p ts
      (LLVM2Lean.IR.alignTo off (if p then 1 else (Ty.layout t).align) + (Ty.layout t).allocSize)
      (max al (if p then 1 else (Ty.layout t).align))
    have := LLVM2Lean.IR.le_alignTo off (if p then 1 else (Ty.layout t).align)
    omega

theorem byteWidthL_pos {w : Nat} (h : byteWidthL w = true) : 0 < w := by
  simp only [byteWidthL, List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_eq_true,
    beq_iff_eq, Bool.or_false] at h
  omega

theorem memTyL_bits_pos : (t : Ty) → memTyL t = true → 0 < t.layout.bits
  | .int w, h => by
    simp only [memTyL] at h
    exact byteWidthL_pos h
  | .vec n (.int w), h => by
    simp only [memTyL, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Ty.layout]
    have : 0 < w := byteWidthL_pos h.2
    exact Nat.mul_pos (Nat.pos_of_ne_zero h.1) this
  | .arr n t, h => by
    simp only [memTyL, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have ht := memTyL_bits_pos t h.2
    simp only [Ty.layout, LLVM2Lean.IR.Layout.allocSize, LLVM2Lean.IR.Layout.storeSize]
    have := LLVM2Lean.IR.le_alignTo ((t.layout.bits + 7) / 8) t.layout.align
    have : 0 < (t.layout.bits + 7) / 8 := by omega
    have := Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.lt_of_lt_of_le this ‹_›)
    omega
  | .struct false (t :: ts), h => by
    simp only [memTyL, memTyLL, Bool.and_eq_true] at h
    have ht := memTyL_bits_pos t h.2.1
    simp only [Ty.layout, Ty.layoutFields]
    have h1 := layoutFields_fst_ge false ts
      (LLVM2Lean.IR.alignTo 0 (Ty.layout t).align + (Ty.layout t).allocSize)
      (max 1 (Ty.layout t).align)
    have h2 := LLVM2Lean.IR.le_alignTo ((t.layout.bits + 7) / 8) t.layout.align
    have h3 := LLVM2Lean.IR.le_alignTo
      (Ty.layoutFields false ts (LLVM2Lean.IR.alignTo 0 (Ty.layout t).align + (Ty.layout t).allocSize)
        (max 1 (Ty.layout t).align)).1
      (Ty.layoutFields false ts (LLVM2Lean.IR.alignTo 0 (Ty.layout t).align + (Ty.layout t).allocSize)
        (max 1 (Ty.layout t).align)).2
    simp only [LLVM2Lean.IR.Layout.allocSize, LLVM2Lean.IR.Layout.storeSize] at h1 h2 h3 ⊢
    simp only [ite_false, Bool.false_eq_true] at h1 h3 ⊢
    omega
  | .struct false [], h => by simp [memTyL] at h
  | .struct true _, h | .void, h | .byte _, h | .fp _, h | .ptr _, h => by simp [memTyL] at h
  | .vec _ .void, h | .vec _ (.byte _), h | .vec _ (.fp _), h | .vec _ (.ptr _), h
  | .vec _ (.vec _ _), h | .vec _ (.arr _ _), h | .vec _ (.struct _ _), h => by simp [memTyL] at h

/-- **D-0044**: a `load`/`store` of a memory type of F3 accesses at least one byte (LLVM2Lean's
`storeSize`), the side condition `hpos : 0 < t.storeSize` of `load_agree`/`store_agree`. -/
theorem memTyL_storeSize_pos {t : Ty} (h : memTyL t = true) : 0 < t.storeSize := by
  have := memTyL_bits_pos t h
  simp only [Ty.storeSize, LLVM2Lean.IR.Layout.storeSize]; omega

end D44

mutual
theorem memTyD_tyD3 : (t : dtyp) → memTyD t = true → tyD3 t = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [memTyD, tyD3]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [memTyD, tyD3]
    | _ => simp [memTyD] at h
  | .DTYPE_Array false _ t, h => by
    simp only [memTyD, tyD3, Bool.and_eq_true] at h ⊢; exact memTyD_tyD3 t h.2
  | .DTYPE_Struct false ts, h => by
    simp only [memTyD, tyD3, Bool.and_eq_true] at h ⊢; exact memTyDL_tyD3L ts h.2
  | .DTYPE_Struct true _, h => by simp [memTyD] at h
theorem memTyDL_tyD3L : (ts : List dtyp) → memTyDL ts = true → tyD3L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyDL, tyD3L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD_tyD3 t h.1, memTyDL_tyD3L ts h.2⟩
end

theorem intTyD_tyD3 {dt} (h : intTyD dt = true) : tyD3 dt = true :=
  tyD3_of_tyD2 _ (intTyD_tyD2 h)

theorem vecIntD_tyD3 {dt} (h : vecIntD dt = true) : tyD3 dt = true :=
  tyD3_of_tyD2 _ (vecIntD_tyD2 h)

theorem vecI1D_tyD3 {dt} (h : vecI1D dt = true) : tyD3 dt = true :=
  tyD3_of_tyD2 _ (vecI1D_tyD2 h)

theorem intTyL_tyL3 {t} (h : intTyL t = true) : tyL3 t = true := by
  cases t <;> simp_all [intTyL, tyL3]

mutual
theorem constL3_of_rel {m} : ∀ {dt e c}, ConstRel m dt e c → atomD3 e = true → tyD3 dt = true →
    constL3 c = true
  | _, _, _, .int, _, _ | _, _, _, .bool, _, _ | _, _, _, .null, _, _ => by simp [constL3]
  | _, _, _, .undef ht, _, hd | _, _, _, .poison ht, _, hd => by
      simpa [constL3] using tyRel_tyL3 ht hd
  | _, _, _, .zero ht hz, _, hd => by
      have := tyRel_tyL3 ht hd
      cases hz with
      | zero => simpa [constL3] using this
      | int => simp [constL3]
      | null as => cases as <;> simp_all [constL3, tyL3]
  | _, _, _, .struct _ hcs, ha, _ => by
      simp only [atomD3, constL3] at ha ⊢; exact constsL3_of_rel hcs ha
  | _, _, _, .packedStruct _ _, _, hd => by simp [tyD3] at hd
  | _, _, _, .array ht _ _ _ hcs, ha, hd | _, _, _, .cstring ht _ _ hcs, ha, hd => by
      simp only [atomD3, tyD3, constL3, Bool.and_eq_true] at ha hd ⊢
      exact ⟨tyRel_tyL3 ht hd, constsL3_of_rel hcs ha⟩
  | _, _, _, .vector (de := de) ht _ _ hcs, ha, hd => by
      have hde : tyD3 de = true := by
        cases ht <;> simp_all [tyD3]
      simp only [atomD3, constL3, Bool.and_eq_true] at ha ⊢
      exact ⟨tyRel_tyL3 ht hde, constsL3_of_rel hcs ha⟩
  | _, _, _, .fp _ _, ha, _ | _, _, _, .func _ _, ha, _
  | _, _, _, .global _ _, ha, _ | _, _, _, .decl _ _ _, ha, _ | _, _, _, .splat _ _ _ _, ha, _ => by
      simp [atomD3, atomD] at ha
theorem constsL3_of_rel {m} : ∀ {fs cs}, ConstsRel m fs cs → atomD3L fs = true → constL3L cs = true
  | _, _, .nil, _ => by simp [constL3L]
  | _, _, .cons h hs, ha => by
      simp only [atomD3L, constL3L, Bool.and_eq_true] at ha ⊢
      exact ⟨constL3_of_rel h ha.1.2 ha.1.1, constsL3_of_rel hs ha.2⟩
end

theorem opdL3_of_rel {m sc dt e o} (h : OpdRel m sc dt e o) (ha : atomD3 e = true)
    (ht : tyD3 dt = true) : opdL3 o = true := by
  cases h with
  | loc => rfl
  | const h => exact constL3_of_rel h ha ht

theorem opdL3_of_opdL {o} (h : opdL o = true) : opdL3 o = true := by
  unfold opdL at h; split at h <;> simp_all [opdL3, constL3, tyL3]

theorem instL3_of_instL {fr ha i} (h : instL fr false i = true) : instL3 fr ha i = true := by
  unfold instL at h
  split at h <;> simp_all [instL3, opdL3_of_opdL, intTyL_tyL3, intTyL_tyL2, intOrVecL, condTyL2]

theorem gepIdxs_ok3 {m sc idxs is} (h : GepIdxsRel m sc idxs is)
    (hok : idxs.all (fun (ti, i) => intTyD ti && atomD3 i) = true) :
    is.all (fun (_, i) => opdL3 i) = true := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨opdL3_of_rel ho hok.1.2 (intTyD_tyD3 hok.1.1), ih hok.2⟩

theorem expInst_ok3 {fr ha m sc e i} (h : ExpInstRel m sc e i) (hok : opOkD3 fr e = true) :
    instL3 fr ha i = true := by
  unfold opOkD3 at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · exact instL3_of_instL (expInst_ok (calls := false) h hok)
  cases h with
  | bin => simp [vecIntD] at hok
  | icmp ht h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD3 hok.1.1
    simp [instL3, intOrVecL, tyRel_vecIntL ht hok.1.1, opdL3_of_rel h1 hok.1.2 hd,
      opdL3_of_rel h2 hok.2 hd]
  | cast hc hs hd ha =>
    rename_i conv _ _ _ _ _ _ _ _
    simp only [instL3, Bool.and_eq_true, decide_eq_true_eq, intOrVecL, Bool.or_eq_true]
    rcases conv with _ | c | c <;> try simp at hok
    rcases c <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at hok <;>
      simp only [convTr, Option.some.injEq, Prod.mk.injEq] at hc <;>
      obtain ⟨rfl, rfl⟩ := hc <;>
      exact ⟨⟨⟨by simp, .inr (tyRel_vecIntL hs hok.1.1)⟩, .inr (tyRel_vecIntL hd hok.1.2)⟩,
        opdL3_of_rel ha hok.2 (vecIntD_tyD3 hok.1.1)⟩
  | select hc ht h0 h1 h2 =>
    rename_i dc _ _ _ _ _ _ _ _ _
    simp only [tatomD3, List.isEmpty_nil, Bool.and_eq_true, Bool.true_and] at hok
    simp only [instL3, Bool.and_eq_true]
    have hcd : tyD3 dc = true := by
      rcases Bool.or_eq_true_iff.1 hok.1.1.1 with h | h
      · exact intTyD_tyD3 (i1_int h)
      · exact vecI1D_tyD3 h
    exact ⟨⟨⟨⟨tyRel_condTyL2 hc hok.1.1.1, tyRel_tyL3 ht hok.1.2.1⟩, opdL3_of_rel h0 hok.1.1.2 hcd⟩,
      opdL3_of_rel h1 hok.1.2.2 hok.1.2.1⟩, opdL3_of_rel h2 hok.2.2 hok.1.2.1⟩
  | freeze ht ha =>
    simp only [Bool.and_eq_true] at hok
    simp [instL3, hok.1.1, tyRel_tyL2 ht hok.1.2, opdL3_of_rel ha hok.2 (tyD3_of_tyD2 _ hok.1.2)]
  | vbin h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD3 hok.1.1
    simp [instL3, opdL3_of_rel h1 hok.1.2 hd, opdL3_of_rel h2 hok.2 hd]
  | extractValue ht ha _ =>
    simp only [tatomD3, Bool.and_eq_true] at hok
    simp [instL3, tyRel_tyL3 ht hok.1, opdL3_of_rel ha hok.2 hok.1]
  | insertValue ht het ha hx _ =>
    simp only [tatomD3, Bool.and_eq_true] at hok
    simp [instL3, tyRel_tyL3 ht hok.1.1, tyRel_tyL3 het hok.2.1, opdL3_of_rel ha hok.1.2 hok.1.1,
      opdL3_of_rel hx hok.2.2 hok.2.1]
  | extractElement ht ha hi =>
    simp only [tatomD3, Bool.and_eq_true] at hok
    simp [instL3, tyRel_vecIntL ht hok.1.1.1, opdL3_of_rel ha hok.1.1.2.2 hok.1.1.2.1,
      opdL3_of_rel hi hok.2 (intTyD_tyD3 hok.1.2)]
  | insertElement ht hte ha hx hi =>
    simp only [tatomD3, Bool.and_eq_true] at hok
    simp [instL3, tyRel_vecIntL ht hok.1.1.1.1, opdL3_of_rel ha hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL3_of_rel hx hok.1.1.2.2 hok.1.1.2.1, opdL3_of_rel hi hok.2 (intTyD_tyD3 hok.1.2)]
  | shuffleVector ht h1 h2 _ =>
    simp only [tatomD3, Bool.and_eq_true] at hok
    simp [instL3, tyRel_vecIntL ht hok.1.1.1.1, opdL3_of_rel h1 hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL3_of_rel h2 hok.1.1.2.2 hok.1.1.2.1]
  | gep ht hb hidx =>
    simp only [Bool.and_eq_true] at hok
    simp only [instL3, Bool.and_eq_true, beq_self_eq_true, and_true]
    exact ⟨⟨tyRel_memTyL ht hok.1.1.1.1.1, opdL3_of_rel hb hok.1.1.1.2 rfl⟩, gepIdxs_ok3 hidx hok.1.2⟩
  | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp at hok
  | fptoi ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [fptoiTr]
  | itofp ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [itofpTr]

theorem args_ok3 {m sc cps args cs} (h : ArgsRel m sc cps args cs)
    (hok : args.all (fun (a, attrs) => tatomD3 a && attrs.isEmpty) = true) :
    cs.all (fun a => tyL3 a.ty && opdL3 a.val && decide (a.attrs = {})) = true ∧
    (cs.map (·.ty)).all tyL3 = true := by
  induction h with
  | nil => simp
  | cons hp ha ht ho _ ih =>
    simp only [List.all_cons, tatomD3, Bool.and_eq_true, List.isEmpty_iff] at hok
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true, decide_eq_true_eq]
    have := ih hok.2
    rw [hok.1.2] at hp
    exact ⟨⟨⟨⟨tyRel_tyL3 ht hok.1.1.1, opdL3_of_rel ho hok.1.1.2 hok.1.1.1⟩, hp.nil_eq.1⟩, this.1⟩,
      tyRel_tyL3 ht hok.1.1.1, this.2⟩

/-- `tail_ok` with F3's clause: `tail` only without `alloca` (`ha = false`). -/
theorem tail_ok3 {ha : Bool} {anns : List (annotation dtyp)}
    (h : anns.all (fun
          | ANN_tail Tail => !ha
          | ANN_tail Notail => true
          | _ => false) = true) :
    let k := tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns)
    k = .none ∨ (k = .tail ∧ ha = false) ∨ k = .notail := by
  induction anns with
  | nil => simp [Vellvm.Utils.ListUtil.find_option, tailTr]
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ih h.2
    have h1 := h.1
    simp only [Vellvm.Utils.ListUtil.find_option]
    rcases a <;> simp only [ann_tail] <;> try exact ih
    rename_i t
    rcases t <;> simp_all [tailTr]

theorem call_ok3 {m sc md dt f args anns obs c defs id haD haL} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hha : haL = true → haD = true) (h : CallRel m sc md dt f args anns obs c)
    (hok : callOkD3 defs haD id (.INSTR_Call (dt, f) args anns obs) = true) :
    callL3 haL c = true := by
  obtain ⟨s, rfl, _, hcallee, hty', hargs, _, _, hcc, hfa,
    hra, _, hmd, htail⟩ := h
  simp only [callOkD3, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hdc, _⟩, hargs'⟩, hanns⟩, hty⟩ := hok
  have hdef : ∃ fid, c.callee = .defined fid := by
    generalize c.callee = cl at hcallee
    cases hcallee with
    | defined => exact ⟨_, rfl⟩
    | external hd _ => exact absurd hd (by simp [hnd])
    | intrinsic hi =>
      -- P2.4f4-mem: a memory intrinsic is not a definition of F3 (`f3frD?`'s D-0046 clause), as in
      -- `call_ok2`
      exfalso
      have hin := List.all_eq_true.1 hni _ (List.elem_iff.1 hdc)
      unfold memIntr? at hi
      simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at hin
      split at hi <;> simp_all
  obtain ⟨fid, hcallee⟩ := hdef
  have hva : c.fty.varargs = false := by
    cases hv : c.fty.varargs
    · rfl
    · have := hty'; simp only [CallTyRel, hv, ite_true] at this
      obtain ⟨⟨d, hd⟩, _⟩ := this
      rw [hcallee] at hd; cases hd
  have hty'' := hty'
  simp only [CallTyRel, hva] at hty''
  obtain ⟨hret, hparams⟩ := hty''
  have ha := args_ok3 hargs hargs'
  have ht := tail_ok3 hanns
  have hra : c.retAttrs = {} := by
    have hnil : ann_ret_attributes anns = [] := by
      simp only [ann_ret_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [ann_ret_attribute]
    rw [hnil] at hra
    exact hra.nil_eq.1
  have hattrs : c.attrs = {} := by
    have hnil : ann_fun_attributes anns = [] := by
      simp only [ann_fun_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [ann_fun_attribute]
    rw [hnil] at hfa
    exact hfa.nil_call_eq
  rw [htail] at ht
  have ht' : c.tail = .none ∨ (c.tail = .tail ∧ haL = false) ∨ c.tail = .notail := by
    rcases ht with h | ⟨h, h'⟩ | h
    · exact .inl h
    · refine .inr (.inl ⟨h, ?_⟩)
      cases haL
      · rfl
      · rw [hha rfl] at h'; cases h'
    · exact .inr (.inr h)
  have hr : (tyL3 c.fty.ret || decide (c.fty.ret = .void)) = true := by
    split at hty
    · rw [(hret.unique .void)]; simp
    · cases hty
    · simp [tyRel_tyL3 hret hty]
    · cases hty
  simp only [callL3, hcallee, hcc, hattrs, hra, hmd, hva, hparams, ha.1, ha.2, hr,
    Option.isNone_none, Bool.not_false, Bool.and_true, Bool.true_and]
  simpa using ht'

/-- An `alloca` of F3 has no element count: its annotations are `align` only. -/
theorem numElems_none {anns : List (annotation dtyp)} (h : anns.all allocaAnnD = true) :
    Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
  induction anns with
  | nil => rfl
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases a <;> simp_all [allocaAnnD, Vellvm.Utils.ListUtil.find_option, ann_num_elements]

theorem inst_ok3 {fr defs haD haL m sc id ins md i} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hha : haL = true → haD = true) (h : InstRel m sc id ins md i)
    (hok : instrOkD3 fr defs haD (id, ins) = true) : instL3 fr haL i = true := by
  cases h with
  | op he => exact expInst_ok3 he (by simpa [instrOkD3] using hok)
  | call hc =>
    simp only [instrOkD3] at hok
    simp only [instL3]
    exact call_ok3 hnd hni hha hc hok
  | alloca ht _ hcount _ =>
    simp only [instrOkD3, Bool.and_eq_true] at hok
    rw [numElems_none hok.2] at hcount
    cases hcount
    simp [instL3, tyRel_memTyL ht hok.1, opdL3, constL3]
  | load ht _ hp _ _ =>
    simp only [instrOkD3, Bool.and_eq_true] at hok
    simp [instL3, tyRel_memTyL ht hok.1.1.1, opdL3_of_rel hp hok.1.2 rfl]
  | store ht _ hv hp _ =>
    simp only [instrOkD3, Bool.and_eq_true] at hok
    simp [instL3, tyRel_memTyL ht hok.1.1.1.1,
      opdL3_of_rel hv hok.1.1.1.2 (memTyD_tyD3 _ hok.1.1.1.1), opdL3_of_rel hp hok.1.2 rfl]

theorem code_ok3 {fr defs haD haL m sc code is} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hha : haL = true → haD = true) (h : CodeRel m sc code is)
    (hok : code.all (fun (i, md) => instrOkD3 fr defs haD i && mdPosOnly md) = true) :
    is.all (instL3 fr haL) = true := by
  induction h with
  | nil => rfl
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨inst_ok3 hnd hni hha hi hok.1.1, ih hok.2⟩

/-- The code of a block of the module has an `alloca` only if the Vellvm block's has one. -/
theorem alloca_of_code {m sc code is} (h : CodeRel m sc code is)
    (hi : is.any isAllocaL = true) : code.any (fun (i, _) => isAllocaD i.2) = true := by
  induction h with
  | nil => simp at hi
  | cons hr _ _ ih =>
    simp only [List.any_cons, Bool.or_eq_true] at hi ⊢
    rcases hi with hi | hi
    · left
      cases hr with
      | op he => cases he <;> simp [isAllocaL] at hi
      | call => simp [isAllocaL] at hi
      | alloca => rfl
      | load | store => simp [isAllocaL] at hi
    · exact .inr (ih hi)

/-- **`hasAllocaL fn ≤ hasAllocaD d`** for related blocks: `tail` transfers. -/
theorem hasAllocaL_le {m w d fn}
    (hblk : ∀ (l : Nat) (b : LLVM2Lean.IR.Block), fn.blocks[l]? = some b →
      ∃ bid vb, w.labels[l]? = some bid ∧ findBlock bid d.df_instrs.blks = some vb ∧
        BlockRel m d.df_instrs.blks w d.df_args fn.ty.ret l vb b)
    (h : hasAllocaL fn = true) : hasAllocaD d = true := by
  unfold hasAllocaL at h
  obtain ⟨b, hb, hi⟩ := List.any_eq_true.1 h
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hb
  rw [Array.getElem?_toList] at hl
  obtain ⟨bid, vb, _, hf, sc0, _, _, _, hcode, _⟩ := hblk l b hl
  exact List.any_eq_true.2 ⟨vb, List.mem_of_find?_eq_some hf, alloca_of_code hcode hi⟩

/-- The φ-nodes of a block of F3. -/
def PhisOk3 (bs : List VBlock) : Prop :=
  ∀ tgt b, findBlock tgt bs = some b → b.blk_phis.all (fun ((_, ph), _) => phiOkD3 ph) = true

theorem phiArgs_ok3 {m sc src phis os} (h : PhiArgsRel m sc src phis os)
    (hok : phis.all (fun ((_, ph), _) => phiOkD3 ph) = true) : os.all opdL3 = true := by
  induction h with
  | nil => rfl
  | cons ha ho _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD3] at hok ⊢
    refine ⟨opdL3_of_rel ho ?_ hok.1.1.2, ih hok.2⟩
    obtain ⟨⟨x, e'⟩, hx, rfl⟩ := List.mem_map.1 (assoc_mem ha)
    exact (List.all_eq_true.1 hok.1.2) _ hx

theorem jump_ok3 {m bs w sc src tgt j} (hp : PhisOk3 bs) (h : JumpRel m bs w sc src tgt j) :
    jumpL3 j = true := by
  obtain ⟨_, _, b, hb, ha⟩ := h
  exact phiArgs_ok3 ha (hp _ _ hb)

theorem cases_ok3 {m bs w sc src sz brs cs} (hp : PhisOk3 bs)
    (h : CasesRel m bs w sc src sz brs cs) : cs.all (fun (_, j) => jumpL3 j) = true := by
  induction h with
  | nil => rfl
  | cons hj _ ih => simp only [List.all_cons, Bool.and_eq_true]; exact ⟨jump_ok3 hp hj, ih⟩

theorem term_ok3 {m bs w sc src ret t t'} (hp : PhisOk3 bs) (h : TermRel m bs w sc src ret t t')
    (hok : termOkD3 t = true) : termL3 t' = true := by
  cases h with
  | ret ht ho =>
    simp only [termOkD3, tatomD3, Bool.and_eq_true] at hok
    exact opdL3_of_rel ho hok.2 hok.1
  | retVoid _ => rfl
  | condBr hc h1 h2 =>
    simp only [termOkD3, termOkD, Bool.and_eq_true] at hok
    simp only [termL3, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 rfl, jump_ok3 hp h1⟩, jump_ok3 hp h2⟩
  | br hj => exact jump_ok3 hp hj
  | switch hc hd hcs =>
    simp only [termOkD3, termOkD, intAtomD, Bool.and_eq_true] at hok
    simp only [termL3, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 hok.1, jump_ok3 hp hd⟩, cases_ok3 hp hcs⟩
  | unreachable => rfl

theorem phiParams_ok3 {phis ts} (h : PhiParamsRel phis ts)
    (hok : phis.all (fun ((_, ph), _) => phiOkD3 ph) = true) : ts.all tyL3 = true := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD3] at hok ⊢
    exact ⟨tyRel_tyL3 ht hok.1.1.2, ih hok.2⟩

theorem phis_of_blockOk3 {fr defs ha} {b : VBlock} (h : blockOkD3 fr defs ha b = true) :
    b.blk_phis.all (fun ((_, ph), _) => phiOkD3 ph) = true := by
  simp only [blockOkD3, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.1 x hx).1

theorem block_ok3 {fr defs haD haL m bs w args ret l vb b} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hha : haL = true → haD = true) (hp : PhisOk3 bs)
    (h : BlockRel m bs w args ret l vb b) (hok : blockOkD3 fr defs haD vb = true) :
    blockL3 fr haL l b = true := by
  obtain ⟨sc0, hhead, hland, _, hcode, _, hterm⟩ := h
  have hph := phis_of_blockOk3 hok
  simp only [blockOkD3, Bool.and_eq_true] at hok
  obtain ⟨⟨_, hc⟩, ht⟩ := hok
  simp only [blockL3, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hland, Option.isNone_none,
    and_true]
  refine ⟨⟨?_, code_ok3 hnd hni hha hcode hc⟩, term_ok3 hp hterm (by simpa using ht.1)⟩
  by_cases hl : l = 0
  · exact .inl hl
  · simp only [hl, ↓reduceIte] at hhead
    obtain ⟨_, _, _, _, _, hpp, _⟩ := hhead
    exact .inr (phiParams_ok3 hpp hph)

/-! #### Transfer of `argvUnusedD` to `argvUnusedL` (`argvUnusedL_of_corr`)

In `@main` with arguments `[argc, argv]`, every scope of `FuncRel` has `argv` at index `1`
(`scope_argv`), so an operand `.loc 1` is related only to `%argv` (`opd_noloc`). Instruction by
instruction (`inst_noloc`, on F3's instructions: `instrOkD3` excludes `fadd`'s contraction list and
an `alloca`'s count), terminator by terminator and edge by edge (`term_noloc`, through `PhiArgsRel`
and Vellvm's `assoc`), a use of level `1` is a mention of `argv`. -/

theorem getElem1_append {α} {sc t : List α} {x : α} (h : sc[1]? = some x) : (sc ++ t)[1]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem opd_noloc {m sc dt e o} {av : LocalId} (h : OpdRel m sc dt e o) (hs : sc[1]? = some (some av))
    (hm : mentionsD av e = false) : opdIsLoc 1 o = false := by
  cases h with
  | loc hx =>
    rename_i x lvl
    simp only [opdIsLoc, beq_eq_false_iff_ne]
    rintro rfl
    rw [hs] at hx; cases hx
    simp [mentionsD] at hm
  | const _ => rfl

theorem gepIdxs_noloc {m sc} {av : LocalId} : ∀ {idxs is}, GepIdxsRel m sc idxs is →
    sc[1]? = some (some av) → mentionsDL av idxs = false →
    (is.map fun (w, o) => (o, LLVM2Lean.IR.Ty.int w)).any (fun p => opdIsLoc 1 p.1) = false
  | _, _, .nil, _, _ => rfl
  | _, _, .cons ho hr, hs, hm => by
    simp only [mentionsDL, Bool.or_eq_false_iff] at hm
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff]
    exact ⟨opd_noloc ho hs hm.1, gepIdxs_noloc hr hs hm.2⟩

theorem args_noloc {m sc} {av : LocalId} : ∀ {cps args as}, ArgsRel m sc cps args as →
    sc[1]? = some (some av) → args.any (fun ((_, e), _) => mentionsD av e) = false →
    (as.map fun a => (a.val, a.ty)).any (fun p => opdIsLoc 1 p.1) = false
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons _ _ _ ho hr, hs, hm => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hm
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff]
    exact ⟨opd_noloc ho hs hm.1, args_noloc hr hs hm.2⟩

theorem count_none_of_allocaAnnD :
    ∀ {anns : List (annotation dtyp)}, anns.all allocaAnnD = true →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases a <;> simp_all [allocaAnnD, Vellvm.Utils.ListUtil.find_option, ann_num_elements,
      count_none_of_allocaAnnD h.2]

theorem inst_noloc {m sc id ins md i fr defs ha} {av : LocalId} (h : InstRel m sc id ins md i)
    (hs : sc[1]? = some (some av)) (hok : instrOkD3 fr defs ha (id, ins) = true)
    (hm : instrMentionsD av ins = false) : instUsesLoc 1 i = false := by
  cases h with
  | op he =>
    simp only [instrMentionsD] at hm
    have hx : ∀ {dt e o}, OpdRel m sc dt e o → mentionsD av e = false → opdIsLoc 1 o = false :=
      fun h hm => opd_noloc h hs hm
    cases he with
    | bin h1 h2 | vbin h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | icmp _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | shuffleVector _ h1 h2 _ =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2]
    | extractElement _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | insertValue _ _ h1 h2 _ =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | cast _ _ _ h1 | bitcastF _ _ _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | freeze _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | extractValue _ h1 _ =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | select _ _ h1 h2 h3 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | insertElement _ _ h1 h2 h3 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | gep _ h1 hi =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      have := gepIdxs_noloc hi hs hm.2
      simp only [List.any_map, Function.comp_def, List.any_eq_false] at this
      simp only [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, List.any_cons, List.any_map,
        Function.comp_def, hx h1 hm.1, Bool.false_or, List.any_eq_false]
      exact this
    | fneg _ _ h1 | fpext _ h1 | fptrunc _ _ h1 | fptoi _ _ h1 | itofp _ _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | fcmp _ _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | fbin => simp [instrOkD3, opOkD3, opOkD] at hok
  | call hc =>
    obtain ⟨s, rfl, -, hcal, -, hargs, -⟩ := hc
    simp only [instrMentionsD, Bool.or_eq_false_iff] at hm
    have hA := args_noloc hargs hs hm.2
    simp only [List.any_map, Function.comp_def] at hA
    simp only [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]
    split
    · rename_i p he; rw [he] at hcal; cases hcal
    · simpa [Function.comp_def] using hA
  | alloca _ _ hcnt _ =>
    simp only [instrOkD3, Bool.and_eq_true] at hok
    rw [count_none_of_allocaAnnD hok.2] at hcnt
    cases hcnt
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opdIsLoc]
  | load _ _ ho =>
    simp only [instrMentionsD] at hm
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opd_noloc ho hs hm]
  | store _ _ hv hp =>
    simp only [instrMentionsD, Bool.or_eq_false_iff] at hm
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opd_noloc hv hs hm.1, opd_noloc hp hs hm.2]

theorem code_noloc {m fr defs ha} {av : LocalId} : ∀ {sc code is}, CodeRel m sc code is →
    sc[1]? = some (some av) →
    code.all (fun (i, md) => instrOkD3 fr defs ha i && mdPosOnly md) = true →
    code.any (fun ((_, i), _) => instrMentionsD av i) = false → is.any (instUsesLoc 1) = false
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .cons hi _ hr, hs, hok, hm => by
    simp only [List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_false_iff] at hok hm ⊢
    exact ⟨inst_noloc hi hs hok.1.1 hm.1, code_noloc hr (getElem1_append hs) hok.2 hm.2⟩

theorem phiArgs_noloc {m sc src} {av : LocalId} : ∀ {phis os}, PhiArgsRel m sc src phis os →
    sc[1]? = some (some av) →
    phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => mentionsD av e)) = false →
    os.any (opdIsLoc 1) = false
  | _, _, .nil, _, _ => rfl
  | _, _, .cons ha ho _ hr, hs, hm => by
    simp only [List.any_cons, Bool.or_eq_false_iff, List.any_eq_false] at hm ⊢
    refine ⟨opd_noloc ho hs ?_, by simpa using phiArgs_noloc hr hs (by simpa using hm.2)⟩
    obtain ⟨⟨b, e⟩, hmem, rfl⟩ := List.mem_map.1 (assoc_mem ha)
    simpa using hm.1 _ hmem

theorem jump_noloc {m bs w sc src tgt j} {av : LocalId} (h : JumpRel m bs w sc src tgt j)
    (hs : sc[1]? = some (some av))
    (hB : ∀ vb ∈ bs, blockMentionsD av vb = false) : j.args.any (opdIsLoc 1) = false := by
  obtain ⟨-, -, b, hf, hp⟩ := h
  have := hB b (List.mem_of_find?_eq_some hf)
  simp only [blockMentionsD, Bool.or_eq_false_iff] at this
  exact phiArgs_noloc hp hs this.1.1

theorem cases_noloc {m bs w sc src sz} {av : LocalId} : ∀ {brs cs}, CasesRel m bs w sc src sz brs cs →
    sc[1]? = some (some av) → (∀ vb ∈ bs, blockMentionsD av vb = false) →
    (cs.map (·.2)).any (fun j => j.args.any (opdIsLoc 1)) = false
  | _, _, .nil, _, _ => rfl
  | _, _, .cons hj hr, hs, hB => by
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff]
    exact ⟨jump_noloc hj hs hB, cases_noloc hr hs hB⟩

theorem term_noloc {m bs w sc src ret t t'} {av : LocalId} (h : TermRel m bs w sc src ret t t')
    (hs : sc[1]? = some (some av)) (hB : ∀ vb ∈ bs, blockMentionsD av vb = false)
    (hm : termMentionsD av t = false) : termUsesLoc 1 t' = false := by
  cases h with
  | ret _ ho =>
    simp only [termMentionsD] at hm
    simp [termUsesLoc, LLVM2Lean.IR.Term.opdTys, LLVM2Lean.IR.Term.jumps, opd_noloc ho hs hm]
  | retVoid _ => simp [termUsesLoc, LLVM2Lean.IR.Term.opdTys, LLVM2Lean.IR.Term.jumps]
  | condBr ho h1 h2 =>
    simp only [termMentionsD] at hm
    simp [termUsesLoc, LLVM2Lean.IR.Term.opdTys, LLVM2Lean.IR.Term.jumps, opd_noloc ho hs hm,
      jump_noloc h1 hs hB, jump_noloc h2 hs hB]
  | br hj =>
    simp [termUsesLoc, LLVM2Lean.IR.Term.opdTys, LLVM2Lean.IR.Term.jumps, jump_noloc hj hs hB]
  | switch ho hj hc =>
    simp only [termMentionsD] at hm
    have := cases_noloc hc hs hB
    simp only [List.any_map, Function.comp_def] at this
    simp only [termUsesLoc, LLVM2Lean.IR.Term.opdTys, LLVM2Lean.IR.Term.jumps, List.any_cons,
      List.any_nil, List.any_map, Function.comp_def, opd_noloc ho hs hm, jump_noloc hj hs hB, this,
      Bool.or_false]
  | unreachable => simp [termUsesLoc, LLVM2Lean.IR.Term.opdTys, LLVM2Lean.IR.Term.jumps]

/-- The entry scope `sc0` of a block of `@main(argc, argv)` has `argv` at index `1`, if every
earlier block's scope has. -/
theorem sc0_argv {m w d fn l b vb} {a0 av : LocalId} (hR : FuncRel m w d fn)
    (hW : LLVM2Lean.IR.Func.wf m fn = .ok ()) (hargs : d.df_args = [a0, av])
    (ih : ∀ p < l, ∀ sc, w.scopes[p]? = some sc → sc[1]? = some (some av))
    (hb : fn.blocks[l]? = some b) (hB : BlockRel m d.df_instrs.blks w d.df_args fn.ty.ret l vb b) :
    ∃ sc0, sc0[1]? = some (some av) ∧ CodeRel m sc0 vb.blk_code b.insts ∧
      w.scopes[l]? = some (sc0 ++ codeSlots vb.blk_code) ∧
      TermRel m d.df_instrs.blks w (sc0 ++ codeSlots vb.blk_code) vb.blk_id fn.ty.ret
        vb.blk_term.1.2 b.term := by
  obtain ⟨sc0, hif, -, -, hC, hsc, hT⟩ := hB
  refine ⟨sc0, ?_, hC, hsc, hT⟩
  split at hif
  · obtain ⟨-, -, -, -, rfl⟩ := hif; simp [hargs]
  · obtain ⟨p, dsc, hp, hpl, hd, -, rfl⟩ := hif
    rw [(Equiv.Whole.Scope.take_inherit hR hW hb hp hd).2]
    exact getElem1_append (ih p hpl dsc hd)

/-- **Every scope of `@main(argc, argv)` has `argv` at index `1`.** -/
theorem scope_argv {m w d fn} {a0 av : LocalId} (hR : FuncRel m w d fn)
    (hW : LLVM2Lean.IR.Func.wf m fn = .ok ()) (hargs : d.df_args = [a0, av]) (l : Nat) :
    ∀ sc, w.scopes[l]? = some sc → sc[1]? = some (some av) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro sc hs
  obtain ⟨b, hb⟩ := Equiv.Whole.Scope.block_of_scope hR hs
  obtain ⟨vb, -, hB⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  obtain ⟨sc0, h1, -, hsc, -⟩ := sc0_argv hR hW hargs ih hb hB
  rw [hs] at hsc; cases hsc
  exact getElem1_append h1

/-- **`argvUnusedL` from `argvUnusedD` through `FuncRel`**, for a function of F3 (`defOkD3`). -/
theorem argvUnusedL_of_corr {m w d fn fr defs} (hR : FuncRel m w d fn)
    (hW : LLVM2Lean.IR.Func.wf m fn = .ok ()) (hok : defOkD3 fr defs d = true)
    (hav : argvUnusedD d = true) : argvUnusedL fn = true := by
  unfold argvUnusedL
  by_cases hn : fn.name = "main"
  · by_cases hl : fn.ty.params.length = 2
    · simp only [hn, hl, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', List.any_eq_false]
      have hlen := hR.len; rw [hl] at hlen
      obtain ⟨a0, av, hargs⟩ : ∃ a0 av, d.df_args = [a0, av] := by
        match h : d.df_args, hlen with
        | [a0, av], _ => exact ⟨a0, av, rfl⟩
      have hmain : Equiv.Fragment.isMain d.df_prototype.dc_name = true := by
        rw [hR.name, hn]; exact name_main_iff.2 rfl
      have hargv : argvOf d = some av := by simp [argvOf, hmain, hargs]
      have h0 := argvUnusedD_of hav hargv
      rw [List.any_eq_false] at h0
      have hBs : ∀ vb ∈ d.df_instrs.blks, blockMentionsD av vb = false :=
        fun vb hvb => Bool.eq_false_iff.2 (h0 vb hvb)
      simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at hok
      intro b hb
      obtain ⟨l, hlb⟩ := List.getElem?_of_mem hb
      rw [Array.getElem?_toList] at hlb
      obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hlb
      have hvb := List.mem_of_find?_eq_some hf
      obtain ⟨sc0, h1, hC, -, hT⟩ :=
        sc0_argv hR hW hargs (fun p _ => scope_argv hR hW hargs p) hlb hB
      have hbo := hok.2 vb hvb
      simp only [blockOkD3, Bool.and_eq_true] at hbo
      have hvm := hBs vb hvb
      simp only [blockMentionsD, Bool.or_eq_false_iff] at hvm
      simp only [blockUsesLoc, Bool.or_eq_true, not_or, Bool.not_eq_true]
      exact ⟨code_noloc hC h1 hbo.1.2 hvm.1.2,
        term_noloc hT (getElem1_append h1) hBs hvm.2⟩
    · simp [hl]
  · simp [hn]

theorem func_ok3 {fr defs m w d fn} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (h : FuncRel m w d fn)
    (hW : LLVM2Lean.IR.Func.wf m fn = .ok ()) (hok : defOkD3 fr defs d = true)
    (hav : argvUnusedD d = true) : funcL3 fr fn = true := by
  have hargv := argvUnusedL_of_corr h hW hok hav
  obtain ⟨_, _, _, hra, hpa, hat, _, hcc, hpers, hdead, _, _, _, _, _, _, hblk⟩ := h
  have hha : hasAllocaL fn = true → hasAllocaD d = true := hasAllocaL_le hblk
  simp only [defOkD3, Bool.and_eq_true] at hok
  have hat : inertAttrsL fn.attrs = true := hat.inert hok.1.1.2
  have hpa := hpa.all_empty hok.1.1.1.2
  have hra : fn.retAttrs = {} := by
    rw [List.isEmpty_iff.1 hok.1.1.1.1] at hra; exact hra.nil_eq
  simp only [List.all_eq_true] at hok
  have hbs := hok.2
  have hp : PhisOk3 d.df_instrs.blks := fun tgt b hb =>
    phis_of_blockOk3 (hbs b (List.mem_of_find?_eq_some hb))
  simp only [funcL3, Bool.and_eq_true, decide_eq_true_eq, hat, hcc, hpers, hdead, hra,
    Option.isNone_none, beq_self_eq_true, List.all_eq_true, true_and, hargv, and_true]
  refine ⟨?_, ?_⟩
  · simpa [List.all_eq_true] using hpa
  · rintro ⟨b, l⟩ hx
    rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hx
    obtain ⟨bid, vb, _, hf, hbr⟩ := hblk l b hx
    exact block_ok3 hnd hni hha hp hbr (hbs vb (List.mem_of_find?_eq_some hf))

theorem body_of_corr3 {fr : Bool} {defs : List LocalId} {q m}
    (hc : Corr q m) (hdefs : ∀ d ∈ q.m_definitions, defOkD3 fr defs d = true)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hav : ∀ d ∈ q.m_definitions, argvUnusedD d = true)
    (hqg : q.m_globals = []) (hqd : q.m_declarations = []) : bodyL3? fr m = true := by
  obtain ⟨ws, hcw⟩ := hc
  have hchk := hcw.check
  obtain ⟨_, _, hg, _, _, hd, _, _, hk, hf, hloop⟩ := hcw
  rw [hqg] at hg; rw [hqd] at hd
  have hg : m.globals.size = 0 := by
    cases hg' : m.globals.toList with
    | nil => simpa using hg'
    | cons => rw [hg'] at hg; cases hg
  have hd : m.decls.size = 0 := by
    cases hd' : m.decls.toList with
    | nil => simpa using hd'
    | cons => rw [hd'] at hd; cases hd
  obtain ⟨_, hmem⟩ := forall3_mem hf
  have hlat : m.mpLatches = [] := by
    match hl : m.mpLatches with
    | [] => rfl
    | (k, l) :: _ =>
      exfalso
      obtain ⟨d, w, bid, vb, hd, _, _, hfb, hpos⟩ := hloop.1 k l (by simp [hl])
      have hok := hdefs d (List.mem_of_getElem? hd)
      simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at hok
      have hb := hok.2 vb (List.mem_of_find?_eq_some hfb)
      simp only [blockOkD3, Bool.and_eq_true] at hb
      rw [hb.2.2] at hpos; cases hpos
  have hopen : m.mpOpen = [] := by
    match ho : m.mpOpen with
    | [] => rfl
    | (k, h) :: _ =>
      exfalso
      obtain ⟨l, hl⟩ := hloop.2 k h (by simp [ho])
      rw [hlat] at hl; cases hl
  simp only [bodyL3?, Bool.and_eq_true, beq_iff_eq, hg, hd, hk, hlat, hopen,
    List.isEmpty_nil, Array.all_eq_true', and_true, true_and]
  intro fn hfn
  obtain ⟨d, w, hdm, hr⟩ := hmem fn (Array.mem_toList_iff.2 hfn)
  obtain ⟨k, hk⟩ := List.getElem?_of_mem (Array.mem_toList_iff.2 hfn)
  rw [Array.getElem?_toList] at hk
  have hW := LLVM2Lean.IR.Module.wf_func ((LLVM2Lean.IR.Module.check_iff m).1 hchk) hk
  exact func_ok3 hd hni hr hW (hdefs d hdm) (hav d hdm)

theorem body_of_f3 {fr q m} (hc : Corr q m) (hq : f3frD? fr q = true) : bodyL3? fr m = true := by
  simp only [f3frD?, Bool.and_eq_true, List.all_eq_true] at hq
  exact body_of_corr3 hc hq.1.2 (List.all_eq_true.2 hq.2.1) hq.2.2.1 (by simpa using hq.1.1.1.1.1) (by simpa using hq.1.1.1.1.2)

end BodyProofsF3


/-! ### Lemma-level instance and mutations of the F3 body clauses

The memory instructions the elaborator builds for `%p = alloca i32, align 4`,
`store i32 7, ptr %p, align 4`, `%v = load i32, ptr %p, align 4` and
`%q = getelementptr i32, ptr %p, i64 1` pass `instL3` (the `InstRel.alloca` image of an `alloca`
without a count is `i32 1`, `inst_ok3`). Mutations: a `ptr` load (no `ptr` in memory below F6), a
volatile load, an `i1` store (not a byte width) and a `tail` call in a function with an `alloca`
(D-0021) are rejected. -/

section BodyExamplesF3
open LLVM2Lean.IR

example : instL3 false true (.alloca (.int 32) 32 (.const (.int 32 1)) 4 false) = true := by decide
example : instL3 false true (.store (.int 32) (.const (.int 32 7)) (.loc 0) 4 false none {}) = true := by
  decide
example : instL3 false true (.load (.int 32) (.loc 0) 4 false {} none {}) = true := by decide
example : instL3 false true (.gep {} (.int 32) (.loc 0) [(64, .const (.int 64 1))] 0) = true := by
  decide
example : instL3 false true (.load (.ptr 0) (.loc 0) 8 false {} none {}) = false := by decide
example : instL3 false true (.load (.int 32) (.loc 0) 4 true {} none {}) = false := by decide
example : instL3 false true (.store (.int 1) (.const (.int 1 1)) (.loc 0) 1 false none {}) = false := by
  decide
example : callL3 true { callee := .defined 0, fty := ⟨[], .void, false⟩, args := [], tail := .tail } =
    false := by decide
example : callL3 false { callee := .defined 0, fty := ⟨[], .void, false⟩, args := [], tail := .tail } =
    true := by decide

end BodyExamplesF3

/-- **(b)**, F3: on the `Corr` image of a program of F3, the module's bodies are in F3
(`body_of_f3`, section `BodyProofsF3`). -/
theorem bodyF3L_of_corr {q m} (hc : Corr q m) (hq : InF3D q) : bodyF3L m :=
  body_of_f3 hc hq

theorem bodyF3frL_of_corr {q m} (hc : Corr q m) (hq : InF3frD q) : bodyF3frL m :=
  body_of_f3 hc hq

section Sig
open Vellvm.Syntax.LLVMAst Equiv.Bridge
open Vellvm.Syntax.TypToDtyp (typ_to_dtyp)
open Equiv.Fragment (defs defNames isMain mainProtoOk)

/-- **`scalarParamsD p`**: every definition of `p` other than `@main` has integer or pointer
parameters only. `sigL3?` asks this of LLVM2Lean's non-main functions (`entryOKr`/`ArgsOKr` pass
only integers and pointers), while `InF3` (`protoX 3`) also admits aggregate and vector
parameters; `equiv_F3` takes it as a premise (F2's `intParamsD`). Decidable, a
check on the syntax. -/
def scalarParamsD (p : Equiv.Fragment.Prog) : Bool :=
  (defs p).all fun d => isMain d.df_prototype.dc_name ||
    match d.df_prototype.dc_type with
    | TYPE_Function _ ps _ => ps.all fun t => Equiv.Fragment.intTy t || Equiv.FragX.ptrTy t
    | _ => true

theorem defX3_proto {p fr env} {d : definition typ (block typ × List (block typ))}
    (h : Equiv.FragX.defX 3 p fr env d = true) :
    (isMain d.df_prototype.dc_name = true → mainProtoOk d.df_prototype.dc_type = true) ∧
    (isMain d.df_prototype.dc_name = false → Equiv.FragX.protoX 3 d.df_prototype.dc_type ≠ none) := by
  unfold Equiv.FragX.defX at h
  simp only at h
  split at h
  · cases h
  · next rt hrt =>
    constructor
    · intro hm
      simp only [hm, ↓reduceIte] at hrt
      cases hc : mainProtoOk d.df_prototype.dc_type
      · simp [hc] at hrt
      · rfl
    · intro hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hrt
      rw [hrt]; simp

mutual
/-- A register type of F3 without `ptr` is one of F2. -/
theorem tyOk2_of_tyOk3 : (t : typ) → Equiv.FragX.tyOk 3 t = true → Equiv.FragX.hasPtr t = false →
    Equiv.FragX.tyOk 2 t = true
  | TYPE_I _, _, _ => rfl
  | TYPE_Vector _ t, h, _ => by
    cases t <;> simp_all [Equiv.FragX.tyOk]
  | TYPE_Array _ t, h, hp => by
    simp only [Equiv.FragX.tyOk, Equiv.FragX.hasPtr, Bool.and_eq_true] at h hp ⊢
    exact ⟨by decide, tyOk2_of_tyOk3 t h.2 hp⟩
  | TYPE_Struct ts, h, hp => by
    simp only [Equiv.FragX.tyOk, Equiv.FragX.hasPtr, Bool.and_eq_true] at h hp ⊢
    exact ⟨by decide, tyOkL2_of_tyOkL3 ts h.2 hp⟩
  | TYPE_Pointer _, _, hp => by simp [Equiv.FragX.hasPtr] at hp
  | TYPE_FP f, h, _ => by cases f <;> simp_all [Equiv.FragX.tyOk]
  | TYPE_B _, h, _ | TYPE_Iptr, h, _ | TYPE_Void, h, _ | TYPE_Label, h, _ | TYPE_Token, h, _
  | TYPE_Metadata, h, _ | TYPE_X86_mmx, h, _ | TYPE_Function _ _ _, h, _
  | TYPE_Packed_struct _, h, _ | TYPE_Opaque, h, _ | TYPE_Identified _, h, _ => by
    simp_all [Equiv.FragX.tyOk]
theorem tyOkL2_of_tyOkL3 : (ts : List typ) → Equiv.FragX.tyOkL 3 ts = true →
    Equiv.FragX.hasPtrL ts = false → Equiv.FragX.tyOkL 2 ts = true
  | [], _, _ => rfl
  | t :: ts, h, hp => by
    simp only [Equiv.FragX.tyOkL, Equiv.FragX.hasPtrL, Bool.and_eq_true, Bool.or_eq_false_iff] at h hp ⊢
    exact ⟨tyOk2_of_tyOk3 t h.1 hp.1, tyOkL2_of_tyOkL3 ts h.2 hp.2⟩
end

/-- Integer or pointer parameters give LLVM2Lean integer or pointer parameters. -/
theorem scalarParams_of : {env : List (ident × typ)} → {ps : List typ} →
    {us : List LLVM2Lean.IR.Ty} →
    ps.all (fun t => Equiv.Fragment.intTy t || Equiv.FragX.ptrTy t) = true →
    TyRelList (ps.map (typ_to_dtyp env)) us → us.all scalarTyL = true
  | _, [], _, _, h => by cases h; rfl
  | env, t :: ps, _, hi, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hi
    cases h with
    | cons h1 h2 =>
      obtain ⟨ht, hps⟩ := hi
      cases t <;> simp [Equiv.Fragment.intTy, Equiv.FragX.ptrTy] at ht
      · rw [typ_to_dtyp_I] at h1
        rw [h1.unique (.int _)]
        simp only [List.all_cons, scalarTyL, Bool.true_and]
        exact scalarParams_of hps h2
      · rw [typ_to_dtyp_Pointer] at h1
        rw [h1.unique .ptr]
        simp only [List.all_cons, scalarTyL, Bool.true_and]
        exact scalarParams_of hps h2

theorem otherSig3_of {env : List (ident × typ)} {t : typ} {ty : LLVM2Lean.IR.FnTy}
    (hm : Equiv.FragX.protoX 3 t ≠ none)
    (hi : ∀ r ps va, t = TYPE_Function r ps va →
      ps.all (fun t => Equiv.Fragment.intTy t || Equiv.FragX.ptrTy t) = true)
    (hr : ∃ r ps va, t = TYPE_Function r ps va ∧ va = ty.varargs ∧
      TyRel (typ_to_dtyp env r) ty.ret ∧
      TyRelList (ps.map (typ_to_dtyp env)) ty.params) :
    (!ty.varargs && ty.params.all scalarTyL && (tyL2 ty.ret || decide (ty.ret = .void))) = true := by
  obtain ⟨r, ps, va, rfl, hva, hr, hps⟩ := hr
  have hsc := scalarParams_of (hi r ps va rfl) hps
  rcases ty with ⟨params, ret, varargs⟩
  dsimp only at hva hr hps hsc ⊢
  subst hva
  rw [hsc]
  unfold Equiv.FragX.protoX at hm
  split at hm
  · rename_i heq
    injection heq with h1 h2 h3; subst h1 h2 h3
    split at hm
    · split at hm
      · rw [typ_to_dtyp_Void] at hr; rw [hr.unique .void]; simp [tyL2]
      · split at hm
        · rename_i hok
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
          have hnp : Equiv.FragX.hasPtr r = false := by
            rcases hok.2 with h6 | h6
            · exact absurd h6 (by decide)
            · exact h6
          simp [tyL2_of_tyOk env r (tyOk2_of_tyOk3 r hok.1 hnp) hr]
        · exact absurd rfl hm
    · exact absurd rfl hm
  · exact absurd rfl hm

theorem sig3_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {fr : Bool}
    (hp : Equiv.FragX.fxfr? 3 fr p = true) (hs : scalarParamsD p = true) (h : ProtoRel p m) :
    sigL3? m = true := by
  unfold Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨dm, hdm, hdmn⟩ := hmain
  obtain ⟨hlen, hz⟩ := h
  have hlen' : (defs p).length = m.funcs.toList.length := by simpa using hlen
  unfold sigL3?
  have hname : ∀ {d fn}, (d, fn) ∈ (defs p).zip m.funcs.toList →
      (isMain d.df_prototype.dc_name = true ↔ fn.name = "main") := by
    intro d fn hm
    rw [(hz _ hm).1]; exact name_main_iff
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨fn, hfn⟩ := mem_zip_left hlen' hdm
    have hm : isMain dm.df_prototype.dc_name = true := by
      rw [hdmn]; unfold isMain; simp
    rw [Array.any_eq_true']
    exact ⟨fn, Array.mem_toList_iff.1 (List.of_mem_zip hfn).2, by simpa using (hname hfn).1 hm⟩
  · rw [Array.all_eq_true']
    intro fn hfn
    obtain ⟨d, hdz⟩ := mem_zip_right hlen' (Array.mem_toList_iff.2 hfn)
    have hd := (List.of_mem_zip hdz).1
    have hp := hz _ hdz
    obtain ⟨hmain, hother⟩ := defX3_proto (hdefs d hd)
    by_cases hn : fn.name = "main"
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      exact mainSig_of (hmain ((hname hdz).2 hn)) hp.2
    · have hn' : (fn.name == "main") = false := by simpa using hn
      have hm' : isMain d.df_prototype.dc_name = false := by
        cases h : isMain d.df_prototype.dc_name
        · rfl
        · exact absurd ((hname hdz).1 h) hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      refine otherSig3_of (hother hm') ?_ hp.2
      intro r ps va hty
      have := List.all_eq_true.1 hs d hd
      rw [hm', hty] at this
      simpa using this

end Sig

/-! ## Lemma (c) for F3: proofs

`lower` maps a definition of `defX 3` to one of `defOkD3`, following `LowerF2`: types, atoms and
operations go through `typ_to_dtyp`; `alloca`/`load`/`store` are left alone by `resolve_instr`, and
their `align` annotations by `tfmap`; calls are F2's with the `tail` clause carried over, since
`hasAllocaD` of the lowered definition is `hasAllocaDef` of the source (`hasAlloca_lower`). -/

section LowerF3Proof
namespace LowerF3
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA CalleesBare)
open Equiv.Corr.LowerF2 (SigsIn anns_of_callX bare_of_defX)

theorem tyOk3_cases {t : typ} (h : tyOk 3 t = true) :
    (∃ sz, t = TYPE_I sz) ∨ (∃ n sz, t = TYPE_Vector n (TYPE_I sz)) ∨
    (∃ n u, t = TYPE_Array n u ∧ tyOk 3 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ tyOkL 3 ts = true) ∨ (∃ u, t = TYPE_Pointer u) := by
  unfold tyOk at h
  split at h <;> simp_all
  exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

theorem memTyOk3_cases {t : typ} (h : memTyOk 3 t = true) :
    (∃ sz, t = TYPE_I sz ∧ byteWidth sz = true) ∨
    (∃ n sz, t = TYPE_Vector n (TYPE_I sz) ∧ n.toNat ≠ 0 ∧ byteWidth sz = true) ∨
    (∃ n u, t = TYPE_Array n u ∧ n.toNat ≠ 0 ∧ memTyOk 3 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ ts ≠ [] ∧ memTyOkL 3 ts = true) := by
  unfold memTyOk at h
  split at h <;> simp_all
  · exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
theorem tyD3_ft : (t : typ) → tyOk 3 t = true → tyD3 (τ t) = true
  | t, h => by
    rcases tyOk3_cases h with ⟨sz, rfl⟩ | ⟨n, sz, rfl⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩ | ⟨u, rfl⟩
    · rw [typ_to_dtyp_I]; rfl
    · rw [typ_to_dtyp_VecI]; rfl
    · subst he; rw [typ_to_dtyp_Array]; simp only [tyD3]; exact tyD3_ft u hu
    · subst he; rw [typ_to_dtyp_Struct]; simp only [tyD3]; exact tyD3L_ft ts hts
    · rw [typ_to_dtyp_Pointer]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem tyD3L_ft : (ts : List typ) → tyOkL 3 ts = true → tyD3L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, tyD3L, Bool.and_eq_true]
    exact ⟨tyD3_ft t h.1, tyD3L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

mutual
theorem memTyD_ft : (t : typ) → memTyOk 3 t = true → memTyD (τ t) = true
  | t, h => by
    rcases memTyOk3_cases h with ⟨sz, rfl, hb⟩ | ⟨n, sz, rfl, hn, hb⟩ | ⟨n, u, he, hn, hu⟩ |
      ⟨ts, he, hne, hts⟩
    · rw [typ_to_dtyp_I]; exact hb
    · rw [typ_to_dtyp_VecI]; simp [memTyD, hn, hb]
    · subst he; rw [typ_to_dtyp_Array]; simp only [memTyD, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hn, memTyD_ft u hu⟩
    · subst he; rw [typ_to_dtyp_Struct]
      simp only [memTyD, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
        List.map_eq_nil_iff]
      exact ⟨hne, memTyDL_ft ts hts⟩
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memTyDL_ft : (ts : List typ) → memTyOkL 3 ts = true → memTyDL (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, memTyDL, Bool.and_eq_true]
    exact ⟨memTyD_ft t h.1, memTyDL_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

mutual
/-- `memDt` is `typ_to_dtyp` on F3's memory types. -/
theorem memDt_eq : (t : typ) → memTyOk 3 t = true → τ t = memDt t
  | t, h => by
    rcases memTyOk3_cases h with ⟨sz, rfl, -⟩ | ⟨n, sz, rfl, -, -⟩ | ⟨n, u, he, -, hu⟩ |
      ⟨ts, he, -, hts⟩
    · rw [typ_to_dtyp_I]; rfl
    · rw [typ_to_dtyp_VecI]; rfl
    · subst he; rw [typ_to_dtyp_Array, memDt_eq u hu]; rfl
    · subst he; rw [typ_to_dtyp_Struct, memDtL_eq ts hts]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memDtL_eq : (ts : List typ) → memTyOkL 3 ts = true → ts.map τ = memDtL ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    rw [List.map_cons, memDt_eq t h.1, memDtL_eq ts h.2]; rfl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

theorem gepSize_ft (t : typ) (hm : memTyOk 3 t = true) (h : gepSizeOk t = true) :
    gepSizeD (τ t) = true := by
  rw [memDt_eq env t hm]; exact h

theorem ptrD_ft (t : typ) (h : ptrTy t = true) : ptrD (τ t) = true := by
  cases t <;> simp [ptrTy] at h
  rw [typ_to_dtyp_Pointer]; rfl

mutual
theorem atomD3_ft : (e : exp typ) → atomX 3 [] e = true → atomD3 (ft_exp (τ) e) = true
  | EXP_Struct fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD3, tfmap_TFunctor_list]; exact atomD3L_ft fs h.2
  | EXP_Array fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD3, tfmap_TFunctor_list]; exact atomD3L_ft fs h.2
  | EXP_Vector fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD3, tfmap_TFunctor_list]; exact atomD3L_ft fs h.2
  | EXP_Cstring fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD3, tfmap_TFunctor_list]; exact atomD3L_ft fs h.2
  | EXP_Zero_initializer, _ => by rw [ft_exp]; rfl
  | EXP_Null, _ => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Local _), _ => by rw [ft_exp]; rfl
  | EXP_Integer _, _ => by rw [ft_exp]; rfl
  | EXP_Bool _, _ => by rw [ft_exp]; rfl
  | EXP_Undef, _ => by rw [ft_exp]; rfl
  | EXP_Poison, _ => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Global _), h => by simp [atomX] at h
  | EXP_Float (FS_decimal _), h => by simp [atomX] at h
  | EXP_Float (FS_hex t _), h => by cases t <;> simp [atomX, atom] at h
  | e, h => by
    cases e <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl) | skip
    all_goals first
      | (rename_i id; cases id <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl))
      | (rename_i fs; simp only [atomX, Bool.and_eq_true] at h
         rw [ft_exp]; simp only [atomD3, tfmap_TFunctor_list]; exact atomD3L_ft fs h.2)
      | (rename_i f; rcases f with _ | ⟨t, _⟩ <;> try cases t
         all_goals (simp [atomX, atom] at h; done))
termination_by e => sizeOf e
theorem atomD3L_ft : (fs : List (typ × exp typ)) → atomXL 3 [] fs = true →
    atomD3L (fs.map (ft_exp.ftexp (τ))) = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [atomXL, Bool.and_eq_true] at h
    simp only [List.map_cons, ft_exp.ftexp, atomD3L, Bool.and_eq_true]
    exact ⟨⟨tyD3_ft env t h.1.1, atomD3_ft e h.1.2⟩, atomD3L_ft r h.2⟩
termination_by fs => sizeOf fs
end

mutual
/-- A register type of F3 with no pointer part (`frzNoPtr`, the fr fragments' `freeze` types)
is one of F2. -/
theorem tyOk2_of_frz : (t : typ) → tyOk 3 t = true → frzNoPtr t = true → tyOk 2 t = true
  | t, h, hf => by
    rcases tyOk3_cases h with ⟨sz, rfl⟩ | ⟨n, sz, rfl⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩ | ⟨u, rfl⟩
    · rfl
    · rfl
    · subst he; simp only [frzNoPtr] at hf; simp only [tyOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, tyOk2_of_frz u hu hf⟩
    · subst he; simp only [frzNoPtr] at hf; simp only [tyOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, tyOkL2_of_frz ts hts hf⟩
    · simp [frzNoPtr] at hf
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem tyOkL2_of_frz : (ts : List typ) → tyOkL 3 ts = true → frzNoPtr.frzNoPtrL ts = true →
    tyOkL 2 ts = true
  | [], _, _ => rfl
  | t :: ts, h, hf => by
    simp only [tyOkL, frzNoPtr.frzNoPtrL, Bool.and_eq_true] at h hf ⊢
    exact ⟨tyOk2_of_frz t h.1 hf.1, tyOkL2_of_frz ts h.2 hf.2⟩
termination_by ts => sizeOf ts
end

theorem tatom3_ft (x : typ × exp typ) (h : tatom 3 [] x = true) :
    tatomD3 (τ x.1, ft_exp (τ) x.2) = true := by
  rcases x with ⟨t, e⟩
  simp only [tatom, Bool.and_eq_true] at h
  simp only [tatomD3, Bool.and_eq_true]
  exact ⟨tyD3_ft env t h.1, atomD3_ft env e h.2⟩

theorem opOkD3_of_opOkD {fr} {e : exp dtyp} (h : opOkD fr e = true) : opOkD3 fr e = true := by
  simp [opOkD3, h]

theorem opF2_3_ft (fr) (e : exp typ) (h : opF2 3 fr [] e = true) :
    opOkD3 fr (ft_exp (τ) e) = true := by
  unfold opOkD3
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_IBinop _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, atomD3_ft env _ h.1.2⟩, atomD3_ft env _ h.2⟩
  | OP_ICmp _ _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, atomD3_ft env _ h.1.2⟩, atomD3_ft env _ h.2⟩
  | OP_Conversion conv t a t' =>
    cases conv with
    | CONV_Pure c =>
      cases c <;> simp only [opF2, Bool.and_eq_true] at h <;> try (simp at h; done)
      all_goals (rw [ft_exp]; simp only [Bool.and_eq_true]
                 exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, LowerF2.vecInt_ft env _ h.1.2⟩,
                   atomD3_ft env _ h.2⟩)
    | _ => simp [opF2] at h
  | OP_Select fm c x y =>
    rcases c with ⟨tc, c⟩
    simp only [opF2, Bool.and_eq_true, Bool.or_eq_true] at h; rw [ft_exp]
    simp only [ft_exp.ftexp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨h.1.1.1.1, ?_⟩, atomD3_ft env _ h.1.1.2⟩, tatom3_ft env _ h.1.2⟩, tatom3_ft env _ h.2⟩
    rcases h.1.1.1.2 with h1 | h1
    · left; exact Lower.i1Ty_ft env _ h1
    · right; exact LowerF2.vecI1_ft env _ h1
  | OP_ExtractValue v _ =>
    simp only [opF2] at h; rw [ft_exp]; simp only [ft_exp.ftexp]; exact tatom3_ft env _ h
  | OP_InsertValue v x _ =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨tatom3_ft env _ h.1, tatom3_ft env _ h.2⟩
  | OP_ExtractElement v i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1, tatom3_ft env _ h.1.1.2⟩, Lower.intTy_ft env _ h.1.2⟩,
      atomD3_ft env _ h.2⟩
  | OP_InsertElement v x i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1.1, tatom3_ft env _ h.1.1.1.2⟩, tatom3_ft env _ h.1.1.2⟩,
      Lower.intTy_ft env _ h.1.2⟩, atomD3_ft env _ h.2⟩
  | OP_ShuffleVector v w m =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1.1, tatom3_ft env _ h.1.1.1.2⟩, tatom3_ft env _ h.1.1.2⟩,
      LowerF2.vecInt_ft env _ h.1.2⟩, atomD3_ft env _ h.2⟩
  | OP_Freeze x =>
    simp only [opF2, tatom, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨h.1.1, LowerF2.tyD2_ft env _ (tyOk2_of_frz _ h.1.2.1 h.2)⟩, atomD3_ft env _ h.1.2.2⟩
  | _ => simp [opF2] at h

theorem opF3_ft (fr) (e : exp typ) (h : opF3 3 [] e = true) :
    opOkD3 fr (ft_exp (τ) e) = true := by
  unfold opOkD3
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_GetElementPtr fl t p idxs =>
    rcases p with ⟨pt, p⟩
    simp only [opF3, Bool.and_eq_true, List.all_eq_true] at h
    rw [ft_exp]
    simp only [ft_exp.ftexp, tfmap_TFunctor_list, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨⟨⟨⟨⟨memTyD_ft env t h.1.1.1.1.1, ptrD_ft env pt h.1.1.1.1.2⟩, atomD3_ft env p h.1.1.1.2⟩,
      by simpa using h.1.1.2⟩, ?_⟩, gepSize_ft env t h.1.1.1.1.1 h.2⟩
    rintro _ ⟨⟨ti, i⟩, hm, rfl⟩
    have := h.1.2 _ hm
    simp only [Bool.and_eq_true] at this
    simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨Lower.intTy_ft env _ this.1, atomD3_ft env _ this.2⟩
  | _ => simp [opF3] at h

theorem opX3_ft (fr) (e : exp typ) (h : opX 3 fr [] e = true) :
    opOkD3 fr (ft_exp (τ) e) = true := by
  simp only [opX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨h5, -⟩) | ⟨h6, -⟩
  · exact opOkD3_of_opOkD (Lower.opOk_ft env fr e h)
  · exact opF2_3_ft env fr e h
  · exact opF3_ft env fr e h
  · exact absurd h5 (by decide)
  · exact absurd h6 (by decide)

theorem anns_ha_ft (ha : Bool) (anns : List (annotation typ))
    (h : anns.all (fun | ANN_tail Tail => !ha | ANN_tail Notail => true | _ => false) = true) :
    (tfmap (T := fun T => List (annotation T)) (τ) anns).all
      (fun | ANN_tail Tail => !ha | ANN_tail Notail => true | _ => false) = true := by
  induction anns with
  | nil => rfl
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ih h.2
    simp only [tfmap, List.map_cons, List.all_cons] at this ⊢
    rw [this]; have h1 := h.1; cases a <;> simp_all
    rename_i t; cases t <;> simp_all

theorem callX3_ft (G : GR) (C : CA) (hC : CalleesBare C) (envX : Equiv.FragX.Env)
    (hgl : envX.gl = []) (defs : List function_id) (hs : SigsIn envX.sigs defs) (ha : Bool)
    (id : instr_id) (i : instr typ) (h : callX 3 envX ha id i = true) :
    callOkD3 defs ha id (tfmap (T := instr) (τ) (resolve_instr G C i)) = true := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, e⟩
    cases e <;> try (simp [callX] at h; done)
    rename_i idt; cases idt <;> try (simp [callX] at h; done)
    rename_i f
    simp only [callX, hgl, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hf, -⟩, hobs⟩, hargs⟩, hanns⟩, hty⟩, -⟩, -⟩ := h
    rw [Lower.resolve_call G C hC _ _ _ _ (anns_of_callX ha anns hanns)]
    have hfs : (envX.sigs.find? (fun d => d.1 == f)).isSome := by
      revert hf; cases envX.sigs.find? (fun d => d.1 == f) <;> simp
    have hg : ft_exp (τ) (EXP_Ident (ID_Global f)) = EXP_Ident (ID_Global f) := by
      rw [ft_exp]; rfl
    simp only [tfmap, hg, callOkD3, Bool.and_eq_true]
    refine ⟨⟨⟨⟨hs f hfs, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using hobs
    · simp only [List.all_map, List.all_eq_true] at hargs ⊢
      rintro ⟨a, at'⟩ hm
      have := hargs _ hm; simp only [Bool.and_eq_true] at this
      simp only [Function.comp, Bool.and_eq_true]
      exact ⟨tatom3_ft env a this.1, this.2⟩
    · exact anns_ha_ft env ha anns hanns
    · by_cases hv : t = TYPE_Void
      · subst hv; rw [Lower.typ_Void]; cases id <;> simp_all
      · cases id with
        | IVoid _ => revert hty; split <;> simp_all
        | IId _ =>
          have ht : tyOk 3 t = true := by revert hty; split <;> simp_all
          have := tyD3_ft env t ht
          revert this; generalize τ t = dt; intro this
          split <;> simp_all [tyD3]
  | _ => simp [callX] at h

theorem alignOk_ft (a : annotation typ) (h : alignOk a = true) :
    alignOkD (tfmap (T := annotation) (τ) a) = true := by
  cases a <;> simp_all [alignOk, alignOkD, tfmap]

theorem accessAnnOk_ft (anns : List (annotation typ)) (h : accessAnnOk anns = true) :
    accessAnnOkD (tfmap (T := fun T => List (annotation T)) (τ) anns) = true := by
  simp only [accessAnnOk, accessAnnOkD, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h ⊢
  simp only [tfmap, ne_eq, List.map_eq_nil_iff, List.mem_map]
  refine ⟨h.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact alignOk_ft env a (h.2 a ha)

theorem allocaAnn_ft (a : annotation typ) (h : Equiv.FragX.allocaAlignOk a = true) :
    allocaAnnD (tfmap (T := annotation) (τ) a) = true := by
  cases a <;> simp_all [Equiv.FragX.allocaAlignOk, allocaAnnD, tfmap]

theorem instrX3_ft (G : GR) (C : CA) (hC : CalleesBare C) (fr) (envX : Equiv.FragX.Env)
    (hgl : envX.gl = []) (defs : List function_id) (hs : SigsIn envX.sigs defs) (ha : Bool)
    (x : instr_id × instr typ) (h : instrX 3 fr envX ha x = true) :
    instrOkD3 fr defs ha (endo x.1, tfmap (T := instr) (τ) (resolve_instr G C x.2)) = true := by
  rcases x with ⟨id, i⟩
  simp only [Lower.endo_iid]
  simp only [instrX, hgl, Bool.or_eq_true, Bool.and_eq_true] at h
  cases i with
  | INSTR_Comment s => simp [resolve_instr, tfmap, instrOkD3]
  | INSTR_Op op =>
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      simp only [resolve_instr, tfmap, instrOkD3]
      rcases h with (h | h) | ⟨-, h⟩
      · exact opOkD3_of_opOkD (Lower.opOk_ft env fr op (by simpa [instrOk] using h))
      · exact opX3_ft env fr op h
      · simp [instrF3] at h
  | INSTR_Call fn args anns obs =>
    rcases h with (h | h) | ⟨-, h⟩
    · simp [instrOk] at h
    · have := callX3_ft env G C hC envX hgl defs hs ha id (INSTR_Call fn args anns obs)
        (by cases id <;> exact h)
      revert this
      cases resolve_instr G C (INSTR_Call fn args anns obs) <;> simp [tfmap, instrOkD3, callOkD3]
    · cases id <;> simp [instrF3] at h
  | INSTR_Alloca t anns =>
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true, List.all_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD3, Bool.and_eq_true, List.all_eq_true,
          List.mem_map]
        refine ⟨memTyD_ft env t h.1, ?_⟩
        rintro _ ⟨a, ha', rfl⟩
        exact allocaAnn_ft env a (h.2 a ha')
  | INSTR_Load t p anns =>
    rcases p with ⟨pt, p⟩
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD3, Bool.and_eq_true]
        exact ⟨⟨⟨memTyD_ft env t h.1.1.1, ptrD_ft env pt h.1.1.2⟩, atomD3_ft env p h.1.2⟩,
          accessAnnOk_ft env anns h.2⟩
  | INSTR_Store v p anns =>
    rcases v with ⟨t, v⟩
    rcases p with ⟨pt, p⟩
    cases id with
    | IId _ => simp [instrOk, instrF3] at h
    | IVoid _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD3, Bool.and_eq_true]
        exact ⟨⟨⟨⟨memTyD_ft env t h.1.1.1.1, atomD3_ft env v h.1.1.1.2⟩, ptrD_ft env pt h.1.1.2⟩,
          atomD3_ft env p h.1.2⟩, accessAnnOk_ft env anns h.2⟩
  | _ => rcases h with (h | h) | ⟨-, h⟩ <;> cases id <;> simp [instrOk, instrF3] at h

theorem tatomD3_of_intAtomD {x : dtyp × exp dtyp} (h : intAtomD x = true) : tatomD3 x = true :=
  tatomD3_of_tatomD2 (tatomD2_of_intAtomD h)

theorem termX3_ft (G : GR) (C : CA) (rt : Option typ) (t : terminator typ)
    (h : termX 3 [] rt t = true) :
    termOkD3 (tfmap (T := terminator) (τ) (resolve_terminator G C t)) = true := by
  simp only [termX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := Lower.term_ok env G C (rt.map fun _ => ()) true (fun _ => rfl) t h
    revert this
    cases t <;> simp only [resolve_terminator, tfmap, termOkD, termOkD3] <;> try exact id
    · exact tatomD3_of_intAtomD
    all_goals simp
  · cases t <;> simp at h
    simp only [resolve_terminator, tfmap, termOkD3]
    exact tatom3_ft env _ h.2

theorem phiX3_ft (ph : phi typ) (h : phiX 3 [] ph = true) :
    phiOkD3 (tfmap (T := phi) (τ) ph) = true := by
  simp only [phiX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := Lower.phi_ok env ph h
    rcases ph with ⟨fm, t, args⟩
    simp only [tfmap, phiOkD, phiOkD3, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨⟨this.1.1, tyD3_of_tyD2 _ (tyD2_of_intTyD this.1.2)⟩,
      fun a ha => atomD3_of_atomD2 _ (atomD2_of_atomD (this.2 a ha))⟩
  · rcases ph with ⟨fm, t, args⟩
    simp only [List.all_eq_true] at h
    simp only [tfmap, phiOkD3, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨⟨h.1.1, tyD3_ft env _ h.1.2⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact atomD3_ft env _ (h.2 x hx)

theorem blockX3_ft (D : MD) (G : GR) (C : CA) (hC : CalleesBare C) (fr) (envX : Equiv.FragX.Env)
    (hgl : envX.gl = []) (defs : List function_id) (hs : SigsIn envX.sigs defs) (ha : Bool)
    (rt : Option typ) (fn : function_id) (b : block typ) (h : blockX 3 fr envX ha rt b = true) :
    blockOkD3 fr defs ha
      (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))) = true := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  simp only [blockX, hgl, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hp, hcode⟩, ht, htmd⟩ := h
  have hann : annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩)
      = resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩ := by
    cases t <;> simp [termX, termOk] at ht <;> rfl
  rw [hann]
  simp only [resolve_block, tfmap, blockOkD3, Bool.and_eq_true, List.all_eq_true, List.map_map,
    List.mem_map]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨⟨pid, ph⟩, md⟩, hm, rfl⟩
    have := hp _ hm
    simp only [Function.comp]
    exact ⟨phiX3_ft env ph this.1, Lower.md_ok env D md this.2⟩
  · rintro _ ⟨⟨⟨iid, i⟩, md⟩, hm, rfl⟩
    have := hcode _ hm
    simp only [Function.comp]
    exact ⟨instrX3_ft env G C hC fr envX hgl defs hs ha (iid, i) this.1, Lower.md_ok env D md this.2⟩
  · exact termX3_ft env G C rt t ht
  · exact Lower.md_ok env D tmd htmd

theorem isAlloca_ft (G : GR) (C : CA) (i : instr typ) :
    isAllocaD (tfmap (T := instr) (τ) (resolve_instr G C i)) =
      (match i with | INSTR_Alloca .. => true | _ => false) := by
  cases i with
  | INSTR_Call fn args anns obs =>
    simp only [resolve_instr]; rfl
  | _ => simp [resolve_instr, tfmap, isAllocaD]

theorem code_alloca_ft (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ) :
    (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))).blk_code.any
        (fun x => isAllocaD x.1.2) =
      b.blk_code.any (fun | ((_, INSTR_Alloca ..), _) => true | _ => false) := by
  have hc : (annotate_indirectbr fn (resolve_block D G C b)).blk_code =
      (resolve_block D G C b).blk_code := by
    unfold annotate_indirectbr; split <;> rfl
  have : (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))).blk_code =
      tfmap (T := code) (τ) (annotate_indirectbr fn (resolve_block D G C b)).blk_code := rfl
  rw [this, hc]
  rcases b with ⟨bid, phis, code, term, cm⟩
  simp only [resolve_block, tfmap, List.map_map, List.any_map]
  congr 1
  funext x
  rcases x with ⟨⟨iid, i⟩, md⟩
  simp only [Function.comp, isAlloca_ft]
  cases i <;> rfl

theorem hasAlloca_lower (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) :
    hasAllocaD (Lower.lowerDef env D G C d) = hasAllocaDef d := by
  rcases d with ⟨dc, args, b0, bs⟩
  have hb : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_instrs.blks =
      (b0 :: bs).map fun b => tfmap (T := block) (τ)
        (annotate_indirectbr (expand_declaration G dc).dc_name (resolve_block D G C b)) := by
    simp [Lower.lowerDef, resolve_definition, cfg_of_definition, tfmap]
  unfold hasAllocaD hasAllocaDef
  rw [hb, List.any_map]
  simp only [blocksOf, Function.comp_def]
  simp only [code_alloca_ft]
  rfl

mutual
/-- `lower` keeps the locals an expression mentions (`endo` is the identity on them). -/
theorem mentions_ft (x : local_id) (e : exp typ) :
    mentionsD x (ft_exp (τ) e) = Equiv.FragX.mentions x e := by
    cases e with
    | EXP_Ident id => simp only [ft_exp]; cases id <;> simp [mentionsD, Equiv.FragX.mentions, endo]
    | EXP_Struct fs | EXP_Packed_struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs =>
      simp only [ft_exp]; simp only [mentionsD, Equiv.FragX.mentions, tfmap]
      exact mentionsL_ft x fs
    | OP_IBinop _ _ a b | OP_ICmp _ _ _ a b | OP_FBinop _ _ _ a b | OP_FCmp _ _ _ a b =>
      simp only [ft_exp]; simp only [mentionsD, Equiv.FragX.mentions]
      rw [mentions_ft x a, mentions_ft x b]
    | OP_Fneg _ a | OP_Freeze a | OP_ExtractValue a _ | EXP_Splat a =>
      rcases a with ⟨t, a⟩
      simp only [ft_exp]; simp only [ft_exp.ftexp, mentionsD, Equiv.FragX.mentions]
      exact mentions_ft x a
    | OP_Conversion _ _ a _ =>
      simp only [ft_exp]; simp only [mentionsD, Equiv.FragX.mentions]
      exact mentions_ft x a
    | OP_GetElementPtr _ _ p idxs =>
      rcases p with ⟨t, p⟩
      simp only [ft_exp]; simp only [ft_exp.ftexp, mentionsD, Equiv.FragX.mentions, tfmap]
      rw [mentions_ft x p, mentionsL_ft x idxs]
    | OP_ExtractElement a b | OP_InsertValue a b _ =>
      rcases a with ⟨_, a⟩; rcases b with ⟨_, b⟩
      simp only [ft_exp]; simp only [ft_exp.ftexp, mentionsD, Equiv.FragX.mentions]
      rw [mentions_ft x a, mentions_ft x b]
    | OP_InsertElement a b c | OP_ShuffleVector a b c | OP_Select _ a b c =>
      rcases a with ⟨_, a⟩; rcases b with ⟨_, b⟩; rcases c with ⟨_, c⟩
      simp only [ft_exp]; simp only [ft_exp.ftexp, mentionsD, Equiv.FragX.mentions]
      rw [mentions_ft x a, mentions_ft x b, mentions_ft x c]
    | _ => simp [ft_exp, mentionsD, Equiv.FragX.mentions]
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf; try omega)
theorem mentionsL_ft (x : local_id) : (l : List (typ × exp typ)) →
    mentionsDL x (l.map (ft_exp.ftexp (τ))) = Equiv.FragX.mentionsL x l
  | [] => by simp [mentionsDL, Equiv.FragX.mentionsL]
  | (t, e) :: r => by
    simp only [List.map_cons, ft_exp.ftexp, mentionsDL, Equiv.FragX.mentionsL]
    rw [mentions_ft x e, mentionsL_ft x r]
  termination_by l => sizeOf l
  decreasing_by all_goals (simp_wf; try omega)
end

/-- Appending attributes keeps the arguments. -/
theorem merge_arg_attrs_fst {T} (args : List (texp T × List param_attr)) (attrss : List (List param_attr)) :
    (merge_arg_attrs args attrss).map Prod.fst = args.map Prod.fst := by
  induction args generalizing attrss with
  | nil => cases attrss <;> rfl
  | cons a r ih => cases attrss <;> simp [merge_arg_attrs, ih]

theorem merge_callee_attrs_fst {T} (C : Vellvm.Syntax.RawIdMaps.rmap (List param_attr × List (List param_attr)))
    (fn : texp T) (args anns) : (merge_callee_attrs C fn args anns).1.map Prod.fst = args.map Prod.fst := by
  unfold merge_callee_attrs
  split
  · split
    · exact merge_arg_attrs_fst _ _
    · rfl
  · rfl

/-- `resolve_block` changes only a call's attributes and annotations, and `annotate_indirectbr`
only an `indirectbr`'s function: neither changes the locals a block mentions. -/
theorem blockMentions_ft (x : local_id) (D : MD) (G : GR) (C : CA) (fn : function_id)
    (b : block typ) :
    blockMentionsD x (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))) =
      Equiv.FragX.blockMentions x b := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  have hb : annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), md), cm⟩) =
      ⟨bid, phis.map (fun ((id, p), md) => ((id, p), resolve_metadata_list D md)),
        code.map (fun ((id, i), md) => ((id, resolve_instr G C i), resolve_metadata_list D md)),
        ((tid, match resolve_terminator G C t with
          | TERM_IndirectBr v brs _ => TERM_IndirectBr v brs (some fn) | t' => t'),
          resolve_metadata_list D md), cm⟩ := by
    cases t <;> simp [annotate_indirectbr, resolve_block, resolve_terminator] <;> split <;> rfl
  rw [hb]
  simp only [blockMentionsD, Equiv.FragX.blockMentions, tfmap, List.any_map]
  congr 1
  · congr 1
    · congr 1; funext ⟨⟨id, ⟨fm, ty, args⟩⟩, md⟩
      simp only [Function.comp, List.any_map]
      congr 1; funext ⟨_, e⟩; exact mentions_ft env x e
    · congr 1; funext ⟨⟨id, i⟩, md⟩
      simp only [Function.comp]
      cases i <;> simp [resolve_instr, instrMentionsD, Equiv.FragX.instrMentions,
        mentions_ft, List.any_map, Function.comp_def]
      rename_i f args anns obs
      have := congrArg (List.any · (fun y : texp typ => Equiv.FragX.mentions x y.2)) (merge_callee_attrs_fst C f args anns)
      simp only [List.any_map, Function.comp_def] at this
      rw [this]
  · cases t <;> simp [resolve_terminator, termMentionsD, Equiv.FragX.termMentions,
      mentions_ft]

/-- `lower` maps `FragmentX.argvUnused` to `argvUnusedD`. -/
theorem argvUnusedD_lower (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) :
    argvUnusedD (Lower.lowerDef env D G C d) = Equiv.FragX.argvUnused d := by
  rcases d with ⟨dc, args, b0, bs⟩
  have hb : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_instrs.blks =
      (b0 :: bs).map fun b => tfmap (T := block) (τ)
        (annotate_indirectbr (expand_declaration G dc).dc_name (resolve_block D G C b)) := by
    simp [Lower.lowerDef, resolve_definition, cfg_of_definition, tfmap]
  have hn : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_prototype.dc_name =
      dc.dc_name := by
    simp [Lower.lowerDef, resolve_definition, expand_declaration, tfmap, endo]
  have ha : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_args = args := by
    simp [Lower.lowerDef, resolve_definition, tfmap, endo]
  unfold argvUnusedD Equiv.FragX.argvUnused
  rw [hn, ha]
  congr 1
  match args with
  | [_, a] =>
    simp only
    rw [hb, List.any_map]
    simp only [Function.comp_def, blockMentions_ft, Equiv.FragX.blocksOf]
  | [] | [_] | _ :: _ :: _ :: _ => rfl
/-! #### `lower` keeps `ptrConstOk` (`ptrConstOkD_lower`) -/

theorem typ_to_dtyp_FP (fp) : τ (TYPE_FP fp) = .DTYPE_Base (.DTYPE_FP fp) := by
  rw [typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
theorem typ_to_dtyp_VecFP (n fp) :
    τ (TYPE_Vector n (TYPE_FP fp)) = .DTYPE_Array true n (.DTYPE_Base (.DTYPE_FP fp)) := by
  rw [typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option,
    Vellvm.Syntax.DynamicTypes.vector_dtyp_base_dec]
theorem typ_to_dtyp_Packed (ts) :
    τ (TYPE_Packed_struct ts) = .DTYPE_Struct true (ts.map τ) := by
  rw [typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option, map_In_eq_map]

mutual
theorem ptrFreeD_ft : (t : typ) → ptrFreeTy t = true → ptrFreeD (τ t) = true
  | TYPE_I _, _ => by rw [typ_to_dtyp_I]; rfl
  | TYPE_FP _, _ => by rw [typ_to_dtyp_FP]; rfl
  | TYPE_Vector _ (TYPE_I _), _ => by rw [typ_to_dtyp_VecI]; rfl
  | TYPE_Vector _ (TYPE_FP _), _ => by rw [typ_to_dtyp_VecFP]; rfl
  | TYPE_Array _ t, h => by
    rw [typ_to_dtyp_Array]; simp only [ptrFreeTy, ptrFreeD] at h ⊢; exact ptrFreeD_ft t h
  | TYPE_Struct ts, h => by
    rw [typ_to_dtyp_Struct]; simp only [ptrFreeTy, ptrFreeD] at h ⊢; exact ptrFreeDL_ft ts h
  | TYPE_Packed_struct ts, h => by
    rw [typ_to_dtyp_Packed]; simp only [ptrFreeTy, ptrFreeD] at h ⊢; exact ptrFreeDL_ft ts h
  | TYPE_Vector _ TYPE_Void, h | TYPE_Vector _ (TYPE_B _), h | TYPE_Vector _ TYPE_Iptr, h
  | TYPE_Vector _ (TYPE_Pointer _), h | TYPE_Vector _ (TYPE_Function ..), h
  | TYPE_Vector _ TYPE_Label, h | TYPE_Vector _ TYPE_Token, h | TYPE_Vector _ TYPE_Metadata, h
  | TYPE_Vector _ TYPE_X86_mmx, h | TYPE_Vector _ (TYPE_Array ..), h
  | TYPE_Vector _ (TYPE_Struct _), h | TYPE_Vector _ (TYPE_Packed_struct _), h
  | TYPE_Vector _ (TYPE_Vector ..), h | TYPE_Vector _ TYPE_Opaque, h
  | TYPE_Vector _ (TYPE_Identified _), h
  | TYPE_B _, h | TYPE_Iptr, h | TYPE_Pointer _, h | TYPE_Void, h | TYPE_Function .., h
  | TYPE_Label, h | TYPE_Token, h | TYPE_Metadata, h | TYPE_X86_mmx, h | TYPE_Opaque, h
  | TYPE_Identified _, h => by simp [ptrFreeTy] at h
termination_by t => sizeOf t
theorem ptrFreeDL_ft : (ts : List typ) → ptrFreeTy.ptrFreeTyL ts = true → ptrFreeDL (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [ptrFreeTy.ptrFreeTyL, Bool.and_eq_true] at h
    simp only [List.map_cons, ptrFreeDL, Bool.and_eq_true]
    exact ⟨ptrFreeD_ft t h.1, ptrFreeDL_ft ts h.2⟩
termination_by ts => sizeOf ts
end

mutual
theorem noPtrLeafD_ft : (e : exp typ) → noPtrLeaf e = true → noPtrLeafD (ft_exp (τ) e) = true
  | EXP_Struct fs, h | EXP_Packed_struct fs, h | EXP_Array fs, h | EXP_Vector fs, h
  | EXP_Cstring fs, h => by
    simp only [ft_exp]; simp only [noPtrLeaf, noPtrLeafD, tfmap] at h ⊢; exact noPtrLeafDL_ft fs h
  | EXP_Null, h => by simp [noPtrLeaf] at h
  | EXP_Ident (ID_Global _), h => by simp [noPtrLeaf] at h
  | EXP_Ident (ID_Local _), _ => by simp only [ft_exp]; rfl
  | e, h => by
    cases e <;> try (simp_all [ft_exp, noPtrLeafD, noPtrLeaf]; done)
    all_goals first
      | (simp only [ft_exp]; simp only [noPtrLeaf, noPtrLeafD, tfmap] at h ⊢
         exact noPtrLeafDL_ft _ h)
      | (rename_i id; cases id
         · simp [noPtrLeaf] at h
         · simp only [ft_exp]; rfl)
termination_by e => sizeOf e
theorem noPtrLeafDL_ft : (fs : List (typ × exp typ)) → noPtrLeafL fs = true →
    noPtrLeafDL (fs.map (ft_exp.ftexp (τ))) = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [noPtrLeafL, Bool.and_eq_true] at h
    simp only [List.map_cons, ft_exp.ftexp, noPtrLeafDL, Bool.and_eq_true]
    exact ⟨⟨ptrFreeD_ft env t h.1.1, noPtrLeafD_ft e h.1.2⟩, noPtrLeafDL_ft r h.2⟩
termination_by fs => sizeOf fs
end

theorem opdPtrOkD_ft' (t : typ) (e : exp typ) (h : opdPtrOk (t, e) = true) :
    opdPtrOkD (τ t, ft_exp (τ) e) = true := by
  simp only [opdPtrOk, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true]
  rcases h with (h | h) | ⟨ht, he⟩
  · exact .inl (.inl (ptrD_ft env t h))
  · refine .inl (.inr ?_)
    cases e <;> simp [isLocal] at h
    rename_i id; cases id <;> simp_all [ft_exp, isLocalD, endo]
  · exact .inr ⟨ptrFreeD_ft env t ht, noPtrLeafD_ft env e he⟩

theorem opdPtrOkD_ft (x : typ × exp typ) (h : opdPtrOk x = true) :
    opdPtrOkD (ft_exp.ftexp (τ) x) = true := by
  rcases x with ⟨t, e⟩; simp only [ft_exp.ftexp]; exact opdPtrOkD_ft' env t e h

theorem opOpds_ft (e : exp typ) : opOpdsD (ft_exp (τ) e) = (opOpds e).map (ft_exp.ftexp (τ)) := by
  cases e <;> simp [ft_exp, opOpdsD, opOpds, ft_exp.ftexp, tfmap]

theorem all_opds_ft {l : List (typ × exp typ)} (h : l.all opdPtrOk = true) :
    (l.map (ft_exp.ftexp (τ))).all opdPtrOkD = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp] at h ⊢
  exact fun x hx => opdPtrOkD_ft env x (h x hx)

/-- `lower` keeps `FragmentX.ptrConstOk` (`ptrConstOkD`). -/
theorem ptrConstOkD_lower (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) (h : ptrConstOk d = true) :
    ptrConstOkD (Lower.lowerDef env D G C d) = true := by
  rcases d with ⟨dc, args, b0, bs⟩
  have hb : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_instrs.blks =
      (b0 :: bs).map fun b => tfmap (T := block) (τ)
        (annotate_indirectbr (expand_declaration G dc).dc_name (resolve_block D G C b)) := by
    simp [Lower.lowerDef, resolve_definition, cfg_of_definition, tfmap]
  unfold ptrConstOkD; unfold ptrConstOk at h
  rw [hb, List.all_map, List.all_eq_true]
  simp only [Equiv.FragX.blocksOf, List.all_eq_true] at h
  intro b hbm
  have hb := h b hbm
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  have hann : ∀ fn, annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩)
      = ⟨bid, phis.map (fun ((id, p), md) => ((id, p), resolve_metadata_list D md)),
        code.map (fun ((id, i), md) => ((id, resolve_instr G C i), resolve_metadata_list D md)),
        ((tid, match resolve_terminator G C t with
          | TERM_IndirectBr v brs _ => TERM_IndirectBr v brs (some fn) | t' => t'),
          resolve_metadata_list D tmd), cm⟩ := by
    intro fn; cases t <;> simp [annotate_indirectbr, resolve_block, resolve_terminator] <;> split <;> rfl
  simp only [Function.comp_apply, hann]
  simp only [Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨⟨hp, hc⟩, ht⟩ := hb
  simp only [tfmap, Bool.and_eq_true, List.all_eq_true, List.map_map, List.mem_map]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨⟨⟨pid, ⟨fm, ty, pargs⟩⟩, md⟩, hm, rfl⟩
    have := hp _ hm
    simp only [List.all_eq_true] at this
    simp only [Function.comp, List.mem_map]
    rintro _ ⟨⟨l, e⟩, he, rfl⟩
    exact opdPtrOkD_ft' env ty e (this _ he)
  · rintro _ ⟨⟨⟨iid, i⟩, md⟩, hm, rfl⟩
    have := hc _ hm
    simp only [Function.comp]
    cases i with
    | INSTR_Op e =>
      simp only [resolve_instr, tfmap, instrOpdsD, instrOpds] at this ⊢
      rw [opOpds_ft]; exact List.all_eq_true.1 (all_opds_ft env (List.all_eq_true.2 this))
    | INSTR_Call f cargs anns obs =>
      simp only [resolve_instr, tfmap, instrOpdsD, instrOpds] at this ⊢
      have hm := merge_callee_attrs_fst C f cargs anns
      have h2 := all_opds_ft env (List.all_eq_true.2 this)
      rw [List.all_eq_true] at h2
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨⟨a, at'⟩, ha, rfl⟩ := hx
      apply h2
      rw [← hm, List.map_map]
      exact List.mem_map.2 ⟨_, ha, by simp [ft_exp.ftexp]⟩
    | INSTR_Load ty p anns =>
      simp only [resolve_instr, tfmap, instrOpdsD, instrOpds] at this ⊢
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact opdPtrOkD_ft' env p.1 p.2 (this p (by simp))
    | INSTR_Store v p anns =>
      simp only [resolve_instr, tfmap, instrOpdsD, instrOpds] at this ⊢
      intro x hx; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact opdPtrOkD_ft' env v.1 v.2 (this v (by simp))
      · exact opdPtrOkD_ft' env p.1 p.2 (this p (by simp))
    | _ => simp [resolve_instr, tfmap, instrOpdsD]
  · cases t <;> simp only [resolve_terminator, tfmap, termOpdsD, termOpds, List.all_eq_true] at ht ⊢
    all_goals first
      | (intro x hx; simp only [List.mem_singleton] at hx; subst hx
         exact opdPtrOkD_ft' env _ _ (ht _ (by simp)))
      | simp [termOpdsD]

theorem x3Ok_of_defX3 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 3 p fr envX d = true) : x3Ok d = true := by
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1.2.2
theorem argvUnused_of_defX3 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 3 p fr envX d = true) : argvUnused d = true := by
  have := x3Ok_of_defX3 h
  simp only [x3Ok, Bool.and_eq_true] at this; exact this.1
theorem ptrConstOk_of_defX3 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 3 p fr envX d = true) : ptrConstOk d = true := by
  have := x3Ok_of_defX3 h
  simp only [x3Ok, Bool.and_eq_true] at this; exact this.2

theorem def_ok3 (D : MD) (G : GR) (C : CA) (hC : CalleesBare C) (p : Prog)
    (hG : Lower.GroupsInert p G) (fr) (envX : Equiv.FragX.Env) (hgl : envX.gl = [])
    (defs : List function_id) (hs : SigsIn envX.sigs defs)
    (d : definition typ (block typ × List (block typ))) (h : defX 3 p fr envX d = true) :
    defOkD3 fr defs (Lower.lowerDef env D G C d) = true := by
  unfold defOkD3
  rw [hasAlloca_lower env D G C d]
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  rename_i rt hrt
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hpa1, hpa2⟩, hat⟩, han⟩, hbs⟩, -⟩, -⟩ := h
  generalize hasAllocaDef d = ha at hbs ⊢
  rcases d with ⟨dc, args, b0, bs⟩
  simp only [blocksOf, List.mem_cons] at hbs
  simp only [Lower.lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap,
    Bool.and_eq_true, List.all_eq_true, List.map_map, List.mem_map, List.mem_cons,
    Lower.endo_pa, Lower.endo_fa]
  refine ⟨⟨⟨⟨hpa1, hpa2⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [List.all_eq_true] using Lower.expand_inert p G hG _ (List.all_eq_true.2 hat)
  · rintro _ ⟨a, ha, rfl⟩; exact Lower.ann_ok env a (han a ha)
  · rintro _ ⟨b, hb, rfl⟩
    rcases hb with rfl | hb
    · exact blockX3_ft env D G C hC fr envX hgl defs hs _ rt _ _ (hbs _ (.inl rfl))
    · obtain ⟨b', hb', rfl⟩ := hb
      exact blockX3_ft env D G C hC fr envX hgl defs hs _ rt _ _ (hbs b' (.inr hb'))

end Env

theorem tleOk_of_fx3 {fr} {p : Prog} (hp : fxfr? 3 fr p = true) : p.all tleOk = true := by
  unfold fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  rw [List.all_eq_true]
  intro e he
  have := hp.1.1.1.1.1 e he
  unfold tleX at this
  simpa using this

theorem lower_f3fr (fr : Bool) (p : Prog) (h : fxfr? 3 fr p = true) :
    f3frD? fr (lower p) = true := by
  have hp := tleOk_of_fx3 h
  unfold fxfr? at h
  simp only [Equiv.FragX.tleOk_decls hp, Equiv.FragX.tleOk_globals hp, List.map_nil,
    List.append_nil, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, hnd⟩, hd⟩, hni⟩, -⟩ := h
  have hC := Lower.callees_of p hp (fun d hd' => bare_of_defX (hd d hd'))
  simp only [f3frD?, Bool.and_eq_true, Lower.lower_globals p hp, Lower.lower_decls p hp,
    Lower.defNamesD_lower]
  refine ⟨⟨⟨⟨⟨rfl, rfl⟩, hmain⟩, hnd⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [Lower.lower_defs, List.all_map, List.all_eq_true]
    intro d hd'
    have hs : SigsIn (defSigs p) (defNamesD (lower p)) := Lower.calls_rel p
    rw [Lower.defNamesD_lower] at hs
    exact def_ok3 _ _ _ _ hC p (Lower.groups_inert p) fr _ rfl _ hs d (hd d hd')
  · exact List.all_eq_true.2 hni
  · rw [Lower.lower_defs, List.all_map, List.all_eq_true]
    intro d hd'
    simp only [Function.comp_apply, argvUnusedD_lower]
    exact argvUnused_of_defX3 (hd d hd')
  · rw [Lower.lower_defs, List.all_map, List.all_eq_true]
    intro d hd'
    exact ptrConstOkD_lower _ _ _ _ d (ptrConstOk_of_defX3 (hd d hd'))

end LowerF3
end LowerF3Proof

theorem lower_F3 : LowerF3 := fun p h => LowerF3.lower_f3fr false p h

theorem lower_F3fr : LowerF3fr := fun p h => LowerF3.lower_f3fr true p h

/-- **(b')**, F3: the prototypes of a program of F3 make the module's signatures F3's. -/
theorem sigF3L_of_protoRel {p m} (hp : Equiv.Fragment.InF3 p) (hs : scalarParamsD p = true)
    (h : ProtoRel p m) : sigF3L m :=
  sig3_of hp hs h

theorem sigF3L_of_protoRel_fr {p m} (hp : Equiv.Fragment.InF3fr p) (hs : scalarParamsD p = true)
    (h : ProtoRel p m) : sigF3L m :=
  sig3_of hp hs h

/-- With (c) (`lower_F3`), the module of a `CorrP` pair in F3 is in F3. -/
theorem inF3L_of_corrP {p m} (hd : InF3D (lower p)) (hp : Equiv.Fragment.InF3 p)
    (hs : scalarParamsD p = true) (h : CorrP p m) : InF3L m :=
  ⟨bodyF3L_of_corr h.1 hd, sigF3L_of_protoRel hp hs h.2⟩

theorem inF3frL_of_corrP {p m} (hd : InF3frD (lower p)) (hp : Equiv.Fragment.InF3fr p)
    (hs : scalarParamsD p = true) (h : CorrP p m) : InF3frL m :=
  ⟨bodyF3frL_of_corr h.1 hd, sigF3L_of_protoRel_fr hp hs h.2⟩

end Equiv.Corr
