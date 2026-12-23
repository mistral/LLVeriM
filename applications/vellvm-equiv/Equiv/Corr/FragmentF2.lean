import Equiv.Corr.Fragment
import Equiv.Corr.Lower
import Equiv.FragmentXMono

/-!
# F2 on both sides: `InF2D`, `InF2L`

F2 (`Equiv.FragmentX.fxfr? 2`, section 2.5) is F1 with aggregates and integer vectors in every
register position, aggregate and vector literals, and the operations `extractvalue`,
`insertvalue`, `extractelement`, `insertelement`, `shufflevector`, plus the vector forms of F0's
`ibinop`, `icmp`, `trunc`/`zext`/`sext` and `select`. As for F0/F1 (`Equiv.Corr.Fragment`), the
fragment is restated on the two sides the proofs run on:

* `InF2D q` on Vellvm's `mcfg dtyp` (the image of `lower`), mirroring `f1frD?`, with D-0046's
  `is_intrinsic` clause (the same clause `fxfr?` has, `Equiv.FragmentX`);
* `InF2L m` on LLVM2Lean's `IR.Module` (the `Corr` image), mirroring `bodyL?`/`sigL?`.

The statements below are lemma (c) `lower_F2`, and the transfer of
the fragment to the `Corr` image (`inF2L_of_corrP`). `lower_F2(fr)`, `inF2D_of_inF1D` and
`sigF2L_of_protoRel(_fr)` are proved, and `bodyF2L_of_corr(_fr)` too.
`sigL2?` asks for F2 register types (`tyL2`) as the parameters of non-main
functions, the images of `InF2`'s `tyOk 2` (`params2_of`), so the signature transfer needs no
premise beyond `InF2` and `ProtoRel`.
-/

namespace Equiv.Corr

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

section D

open Vellvm.Syntax.LLVMAst
open Vellvm.Syntax.DynamicTypes (dtyp)

mutual
/-- The register types of F2 on `dtyp` (`FragmentX.tyOk 2` after `typ_to_dtyp`): `iN`, integer
vectors, arrays and (unpacked) structs of them. -/
def tyD2 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I _) => true
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)) => true
  | .DTYPE_Array false _ t => tyD2 t
  | .DTYPE_Struct false ts => tyD2L ts
  | _ => false
def tyD2L : List dtyp → Bool
  | [] => true
  | t :: ts => tyD2 t && tyD2L ts
end

/-- `<n x iN>` (`FragmentX.vecIntTy`). -/
def vecIntD : dtyp → Bool
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)) => true
  | _ => false

/-- `<n x i1>` (`FragmentX.vecI1Ty`). -/
def vecI1D : dtyp → Bool
  | .DTYPE_Array true _ t => i1TyD t
  | _ => false

/-- `iN` or `<n x iN>`. -/
def intOrVecD (t : dtyp) : Bool := intTyD t || vecIntD t

mutual
/-- The atoms of F2 (`FragmentX.atomX 2`): F0's atoms, struct, array, vector and `c"…"` literals
of typed atoms, and `zeroinitializer`. -/
def atomD2 : exp dtyp → Bool
  | EXP_Struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs => atomD2L fs
  | EXP_Zero_initializer => true
  | e => atomD e
def atomD2L : List (dtyp × exp dtyp) → Bool
  | [] => true
  | (t, e) :: r => tyD2 t && atomD2 e && atomD2L r
end

/-- A typed atom of F2 (`FragmentX.tatom 2`). -/
def tatomD2 : dtyp × exp dtyp → Bool
  | (t, e) => tyD2 t && atomD2 e

/-- The operations of F2 (`FragmentX.opX 2` = `opOk` or `opF2`). -/
def opOkD2 (fr : Bool) (e : exp dtyp) : Bool :=
  opOkD fr e ||
  match e with
  | OP_IBinop _ t a b => vecIntD t && atomD2 a && atomD2 b
  | OP_ICmp _ _ t a b => vecIntD t && atomD2 a && atomD2 b
  | OP_Conversion (CONV_Pure (Trunc _ _)) t a t'
  | OP_Conversion (CONV_Pure (Zext _)) t a t'
  | OP_Conversion (CONV_Pure Sext) t a t' => vecIntD t && vecIntD t' && atomD2 a
  | OP_Select fm (tc, c) x y =>
      fm.isEmpty && (i1TyD tc || vecI1D tc) && atomD2 c && tatomD2 x && tatomD2 y
  | OP_ExtractValue v _ => tatomD2 v
  | OP_InsertValue v x _ => tatomD2 v && tatomD2 x
  | OP_ExtractElement v i => vecIntD v.1 && tatomD2 v && intTyD i.1 && atomD2 i.2
  | OP_InsertElement v x i => vecIntD v.1 && tatomD2 v && tatomD2 x && intTyD i.1 && atomD2 i.2
  | OP_ShuffleVector v w m =>
      vecIntD v.1 && tatomD2 v && tatomD2 w && vecIntD m.1 && atomD2 m.2
  | OP_Freeze x => fr && tatomD2 x
  | _ => false

/-- A direct call of F2: `callOkD` with arguments and result of F2's register types. -/
def callOkD2 (defs : List function_id) (id : instr_id) : instr dtyp → Bool
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs =>
      defs.contains f
      && obs.isEmpty
      && args.all (fun (a, attrs) => tatomD2 a && attrs.isEmpty)
      && anns.all (fun
          | ANN_tail Tail | ANN_tail Notail => true
          | _ => false)
      && (match t, id with
          | .DTYPE_Base .DTYPE_Void, IVoid _ => true
          | .DTYPE_Base .DTYPE_Void, IId _ => false
          | t, IId _ => tyD2 t
          | _, _ => false)
  | _ => false

/-- An instruction of F2 (`calls`: `some defs` for F2's direct calls of `defs`, `none` for a
call-free prefix, as `instrOkD`'s). -/
def instrOkD2 (fr : Bool) (calls : Option (List function_id)) : instr_id × instr dtyp → Bool
  | (_, INSTR_Comment _) => true
  | (IId _, INSTR_Op op) => opOkD2 fr op
  | (id, i@(INSTR_Call ..)) => match calls with
      | some defs => callOkD2 defs id i
      | none => false
  | _ => false

/-- A terminator of F2: F1's, or a `ret` of a typed atom of F2. -/
def termOkD2 : terminator dtyp → Bool
  | TERM_Ret v => tatomD2 v
  | t => termOkD true t

/-- A φ-node of F2: of any register type of F2, with F2's atoms. -/
def phiOkD2 : phi dtyp → Bool
  | Phi fm t args => fm.isEmpty && tyD2 t && args.all (fun (_, e) => atomD2 e)

def blockOkD2 (fr : Bool) (defs : List function_id) (b : block dtyp) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiOkD2 ph && mdPosOnly md)
  && b.blk_code.all (fun (i, md) => instrOkD2 fr (some defs) i && mdPosOnly md)
  && (let ((_, t), md) := b.blk_term; termOkD2 t && mdPosOnly md)

/-- `defOkD` with F2's blocks. -/
def defOkD2 (fr : Bool) (defs : List function_id) (d : VDef) : Bool :=
  let dc := d.df_prototype
  dc.dc_param_attrs.1.isEmpty && dc.dc_param_attrs.2.all List.isEmpty
  && dc.dc_attrs.all Equiv.Fragment.inertFnAttr && dc.dc_annotations.all defAnnOkD
  && d.df_instrs.blks.all (blockOkD2 fr defs)

/-- F2 on `mcfg dtyp`, with `freeze` or not (`fr`): `f1frD?` with F2's definitions, including
D-0046's `is_intrinsic` clause. -/
def f2frD? (fr : Bool) (q : VProg) : Bool :=
  q.m_globals.isEmpty && q.m_declarations.isEmpty
  && (defNamesD q).contains (Name (string% "main")) && (defNamesD q).Nodup
  && q.m_definitions.all (defOkD2 fr (defNamesD q))
  && (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)

/-- **`InF2D q`**: the lowered program `q` is in F2. -/
def InF2D (q : VProg) : Prop := f2frD? false q = true
def InF2frD (q : VProg) : Prop := f2frD? true q = true

instance (q : VProg) : Decidable (InF2D q) := inferInstanceAs (Decidable (_ = true))
instance (q : VProg) : Decidable (InF2frD q) := inferInstanceAs (Decidable (_ = true))

/-- In F2/F2fr every definition has inert function attributes only (`defOkD2`). -/
theorem f2frD?_inert {fr : Bool} {q : VProg} (h : f2frD? fr q = true) :
    ∀ d ∈ q.m_definitions, d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  unfold f2frD? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 d hd
  simp only [defOkD2, Bool.and_eq_true] at this
  exact this.1.1.2

end D

section L

open LLVM2Lean.IR

/-- An integer vector type `<n x iN>`. -/
def vecIntL : Ty → Bool
  | .vec _ (.int _) => true
  | _ => false

/-- `iN` or `<n x iN>`. -/
def intOrVecL (t : Ty) : Bool := intTyL t || vecIntL t

/-- `i1` or `<n x i1>`. -/
def condTyL2 : Ty → Bool
  | .int 1 => true
  | .vec _ (.int 1) => true
  | _ => false

mutual
/-- The register types of F2 on LLVM2Lean's side (the `TyRel` images of `tyD2`). -/
def tyL2 : Ty → Bool
  | .int _ => true
  | .vec _ (.int _) => true
  | .arr _ t => tyL2 t
  | .struct false ts => tyL2L ts
  | _ => false
def tyL2L : List Ty → Bool
  | [] => true
  | t :: ts => tyL2 t && tyL2L ts
end

mutual
/-- A constant of F2: an integer literal, `undef`/`poison`/`zeroinitializer` of a register type
of F2, and vector, array and struct literals of such constants. -/
def constL2 : Const → Bool
  | .int _ _ => true
  | .undef t | .poison t | .zero t => tyL2 t
  | .vec t cs | .arr t cs => tyL2 t && constL2L cs
  | .struct false cs => constL2L cs
  | _ => false
def constL2L : List Const → Bool
  | [] => true
  | c :: cs => constL2 c && constL2L cs
end

/-- An operand of F2: a local or a constant of F2. -/
def opdL2 : Opd → Bool
  | .loc _ => true
  | .const c => constL2 c

/-- A direct call of F2: `callL` with F2's register types. -/
def callL2 (c : Call) : Bool :=
  (match c.callee with
   | .defined _ => true
   | _ => false)
  && c.args.all (fun a => tyL2 a.ty && opdL2 a.val && decide (a.attrs = {}))
  && decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone
  && decide (c.tail = .none ∨ c.tail = .tail ∨ c.tail = .notail)
  && !c.fty.varargs && c.fty.params.all tyL2
  && (tyL2 c.fty.ret || decide (c.fty.ret = .void))

/-- An instruction of F2 (`fr`: `freeze` allowed). -/
def instL2 (fr : Bool) : Inst → Bool
  | .bin _ _ _ a b _ => opdL2 a && opdL2 b
  | .icmp _ _ t a b => intOrVecL t && opdL2 a && opdL2 b
  | .cast op _ s d a =>
      decide (op = .trunc ∨ op = .zext ∨ op = .sext) && intOrVecL s && intOrVecL d && opdL2 a
  | .select ct t c a b => condTyL2 ct && tyL2 t && opdL2 c && opdL2 a && opdL2 b
  | .freeze t a => fr && tyL2 t && opdL2 a
  | .extractValue t a _ => tyL2 t && opdL2 a
  | .insertValue t a et v _ => tyL2 t && opdL2 a && tyL2 et && opdL2 v
  | .extractElement t v _ i => vecIntL t && opdL2 v && opdL2 i
  | .insertElement t v x _ i => vecIntL t && opdL2 v && opdL2 x && opdL2 i
  | .shuffleVector t a b _ => vecIntL t && opdL2 a && opdL2 b
  | .call c => callL2 c
  | _ => false

def jumpL2 (j : Jump) : Bool := j.args.all opdL2

/-- A terminator of F2. -/
def termL2 : Term → Bool
  | .ret (some o) => opdL2 o
  | .ret none => true
  | .br j => jumpL2 j
  | .condBr c j1 j2 => opdL c && jumpL2 j1 && jumpL2 j2
  | .switch _ c jd cs => opdL c && jumpL2 jd && cs.all (fun (_, j) => jumpL2 j)
  | .unreachable => true
  | _ => false

def blockL2 (fr : Bool) (l : Nat) (b : Block) : Bool :=
  (l == 0 || b.params.all tyL2) && b.landing.isNone
  && b.insts.all (instL2 fr) && termL2 b.term

def funcL2 (fr : Bool) (fn : Func) : Bool :=
  inertAttrsL fn.attrs && fn.cc.isNone && fn.personality.isNone && fn.deadLabels == 0
  && decide (fn.retAttrs = {}) && fn.paramAttrs.all (decide <| · = {})
  && (fn.blocks.toList.zipIdx).all (fun (b, l) => blockL2 fr l b)

/-- **The bodies of F2 on LLVM2Lean's side** (`bodyL? fr true` with F2's functions). -/
def bodyL2? (fr : Bool) (m : Module) : Bool :=
  m.globals.size == 0 && m.decls.size == 0 && m.kernels.isEmpty
  && m.mpLatches.isEmpty && m.mpOpen.isEmpty
  && m.funcs.all (funcL2 fr)

/-- **The signatures of F2 on LLVM2Lean's side**: `@main` of type `mainSigL`, the others with
parameters and a result of F2 register types (`tyL2`) or `void`. By-value aggregate and vector
parameters carry no pointer, so with no parameter attribute (`funcL2`) their entry is quiet
(`Equiv.Sim.L.entryOKa`, which the call glue takes; LLVM2Lean's own `entryOK` passes integers only).
-/
def sigL2? (m : Module) : Bool :=
  m.funcs.any (·.name == "main")
  && m.funcs.all (fun fn =>
      if fn.name == "main" then mainSigL fn.ty
      else !fn.ty.varargs && fn.ty.params.all tyL2
        && (tyL2 fn.ty.ret || decide (fn.ty.ret = .void)))

def bodyF2L (m : Module) : Prop := bodyL2? false m = true
def bodyF2frL (m : Module) : Prop := bodyL2? true m = true
def sigF2L (m : Module) : Prop := sigL2? m = true

/-- **`InF2L m`**: the module `m` is in F2. -/
def InF2L (m : Module) : Prop := bodyF2L m ∧ sigF2L m
def InF2frL (m : Module) : Prop := bodyF2frL m ∧ sigF2L m

instance (m : Module) : Decidable (InF2L m) :=
  inferInstanceAs (Decidable (bodyL2? false m = true ∧ sigL2? m = true))
instance (m : Module) : Decidable (InF2frL m) :=
  inferInstanceAs (Decidable (bodyL2? true m = true ∧ sigL2? m = true))

end L

/-! ## (b) for F2: the bodies

The chain of `Equiv.Corr.Fragment`'s `BodyProofs` (`expInst_ok` … `body_of_corr`) at F2's
definitions: a Vellvm body of F2 related by `Corr` is a body of F2 on LLVM2Lean's side. F0's
operations go through F0's lemmas (`expInst_ok`, `opdL_of_rel`), lifted by `instL2_of_instL`;
the aggregate and vector cases are new. -/

section BodyProofsF2

open Vellvm.Syntax.LLVMAst
open Vellvm.Syntax.DynamicTypes (dtyp)
open Equiv.Bridge (TyRel TyRelList)

mutual
theorem tyRel_tyL2 : ∀ {dt t}, TyRel dt t → tyD2 dt = true → tyL2 t = true
  | _, _, .int _, _ => by simp [tyL2]
  | _, _, .vec _ _ _ h, hd => by cases h <;> simp_all [tyD2, tyL2]
  | _, _, .arr _ _ _ h, hd => by
      simp only [tyD2, tyL2] at hd ⊢; exact tyRel_tyL2 h hd
  | _, _, .struct p _ _ h, hd => by
      cases p
      · simp only [tyD2, tyL2] at hd ⊢; exact tyRelL_tyL2L h hd
      · simp [tyD2] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by
      simp [tyD2] at hd
theorem tyRelL_tyL2L : ∀ {dts ts}, TyRelList dts ts → tyD2L dts = true → tyL2L ts = true
  | _, _, .nil, _ => by simp [tyL2L]
  | _, _, .cons h hs, hd => by
      simp only [tyD2L, tyL2L, Bool.and_eq_true] at hd ⊢
      exact ⟨tyRel_tyL2 h hd.1, tyRelL_tyL2L hs hd.2⟩
end

theorem intTyD_tyD2 {dt} (h : intTyD dt = true) : tyD2 dt = true := by
  unfold intTyD at h; split at h <;> simp_all [tyD2]

theorem vecIntD_tyD2 {dt} (h : vecIntD dt = true) : tyD2 dt = true := by
  unfold vecIntD at h; split at h <;> simp_all [tyD2]

theorem vecI1D_tyD2 {dt} (h : vecI1D dt = true) : tyD2 dt = true := by
  unfold vecI1D at h; split at h
  · unfold i1TyD at h; split at h <;> simp_all [tyD2]
  · simp at h

theorem tyRel_vecIntL {dt t} (h : TyRel dt t) (hv : vecIntD dt = true) : vecIntL t = true := by
  cases h with
  | vec _ _ _ h => cases h <;> simp_all [vecIntD, vecIntL]
  | _ => simp_all [vecIntD]

theorem tyRel_condTyL2 {dt t} (h : TyRel dt t) (hv : (i1TyD dt || vecI1D dt) = true) :
    condTyL2 t = true := by
  simp only [Bool.or_eq_true] at hv
  rcases hv with hv | hv
  · rw [tyRel_i1 h hv]; rfl
  · cases h with
    | vec _ _ _ h => have := tyRel_i1 h (by simpa [vecI1D] using hv); subst this; rfl
    | _ => simp_all [vecI1D]

theorem intTyL_tyL2 {t} (h : intTyL t = true) : tyL2 t = true := by
  cases t <;> simp_all [intTyL, tyL2]

theorem atomD_atomD2 {e} (h : atomD e = true) : atomD2 e = true := by
  unfold atomD at h; split at h <;> simp_all [atomD2, atomD]

mutual
theorem constL2_of_rel {m} : ∀ {dt e c}, ConstRel m dt e c → atomD2 e = true → tyD2 dt = true →
    constL2 c = true
  | _, _, _, .int, _, _ | _, _, _, .bool, _, _ => by simp [constL2]
  | _, _, _, .undef ht, _, hd | _, _, _, .poison ht, _, hd => by
      simpa [constL2] using tyRel_tyL2 ht hd
  | _, _, _, .zero ht hz, _, hd => by
      have := tyRel_tyL2 ht hd
      cases hz <;> simp_all [constL2, tyL2]
  | _, _, _, .struct _ hcs, ha, _ => by
      simp only [atomD2, constL2] at ha ⊢; exact constsL2_of_rel hcs ha
  | _, _, _, .packedStruct _ _, _, hd => by simp [tyD2] at hd
  | _, _, _, .array ht _ _ _ hcs, ha, hd | _, _, _, .cstring ht _ _ hcs, ha, hd => by
      simp only [atomD2, tyD2, constL2, Bool.and_eq_true] at ha hd ⊢
      exact ⟨tyRel_tyL2 ht hd, constsL2_of_rel hcs ha⟩
  | _, _, _, .vector (de := de) ht _ _ hcs, ha, hd => by
      have hde : tyD2 de = true := by
        cases ht <;> simp_all [tyD2]
      simp only [atomD2, constL2, Bool.and_eq_true] at ha ⊢
      exact ⟨tyRel_tyL2 ht hde, constsL2_of_rel hcs ha⟩
  | _, _, _, .null, ha, _ | _, _, _, .fp _ _, ha, _ | _, _, _, .func _ _, ha, _
  | _, _, _, .global _ _, ha, _ | _, _, _, .decl _ _ _, ha, _ | _, _, _, .splat _ _ _ _, ha, _ => by
      simp [atomD2, atomD] at ha
theorem constsL2_of_rel {m} : ∀ {fs cs}, ConstsRel m fs cs → atomD2L fs = true → constL2L cs = true
  | _, _, .nil, _ => by simp [constL2L]
  | _, _, .cons h hs, ha => by
      simp only [atomD2L, constL2L, Bool.and_eq_true] at ha ⊢
      exact ⟨constL2_of_rel h ha.1.2 ha.1.1, constsL2_of_rel hs ha.2⟩
end

theorem opdL2_of_rel {m sc dt e o} (h : OpdRel m sc dt e o) (ha : atomD2 e = true)
    (ht : tyD2 dt = true) : opdL2 o = true := by
  cases h with
  | loc => rfl
  | const h => exact constL2_of_rel h ha ht

theorem opdL2_of_opdL {o} (h : opdL o = true) : opdL2 o = true := by
  unfold opdL at h; split at h <;> simp_all [opdL2, constL2, tyL2]

theorem instL2_of_instL {fr i} (h : instL fr false i = true) : instL2 fr i = true := by
  unfold instL at h
  split at h <;> simp_all [instL2, opdL2_of_opdL, intTyL_tyL2, intOrVecL, condTyL2]

theorem expInst_ok2 {fr m sc e i} (h : ExpInstRel m sc e i) (hok : opOkD2 fr e = true) :
    instL2 fr i = true := by
  unfold opOkD2 at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · exact instL2_of_instL (expInst_ok (calls := false) h hok)
  cases h with
  | bin => simp [vecIntD] at hok
  | icmp ht h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD2 hok.1.1
    simp [instL2, intOrVecL, tyRel_vecIntL ht hok.1.1, opdL2_of_rel h1 hok.1.2 hd,
      opdL2_of_rel h2 hok.2 hd]
  | cast hc hs hd ha =>
    rename_i conv _ _ _ _ _ _ _ _
    simp only [instL2, Bool.and_eq_true, decide_eq_true_eq, intOrVecL, Bool.or_eq_true]
    rcases conv with _ | c | c <;> try simp at hok
    rcases c <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at hok <;>
      simp only [convTr, Option.some.injEq, Prod.mk.injEq] at hc <;>
      obtain ⟨rfl, rfl⟩ := hc <;>
      exact ⟨⟨⟨by simp, .inr (tyRel_vecIntL hs hok.1.1)⟩, .inr (tyRel_vecIntL hd hok.1.2)⟩,
        opdL2_of_rel ha hok.2 (vecIntD_tyD2 hok.1.1)⟩
  | select hc ht h0 h1 h2 =>
    rename_i dc _ _ _ _ _ _ _ _ _
    simp only [tatomD2, List.isEmpty_nil, Bool.and_eq_true, Bool.true_and] at hok
    simp only [instL2, Bool.and_eq_true]
    have hcd : tyD2 dc = true := by
      rcases Bool.or_eq_true_iff.1 hok.1.1.1 with h | h
      · exact intTyD_tyD2 (i1_int h)
      · exact vecI1D_tyD2 h
    exact ⟨⟨⟨⟨tyRel_condTyL2 hc hok.1.1.1, tyRel_tyL2 ht hok.1.2.1⟩, opdL2_of_rel h0 hok.1.1.2 hcd⟩,
      opdL2_of_rel h1 hok.1.2.2 hok.1.2.1⟩, opdL2_of_rel h2 hok.2.2 hok.1.2.1⟩
  | freeze ht ha =>
    simp only [tatomD2, Bool.and_eq_true] at hok
    simp [instL2, hok.1, tyRel_tyL2 ht hok.2.1, opdL2_of_rel ha hok.2.2 hok.2.1]
  | vbin h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD2 hok.1.1
    simp [instL2, opdL2_of_rel h1 hok.1.2 hd, opdL2_of_rel h2 hok.2 hd]
  | extractValue ht ha _ =>
    simp only [tatomD2, Bool.and_eq_true] at hok
    simp [instL2, tyRel_tyL2 ht hok.1, opdL2_of_rel ha hok.2 hok.1]
  | insertValue ht het ha hx _ =>
    simp only [tatomD2, Bool.and_eq_true] at hok
    simp [instL2, tyRel_tyL2 ht hok.1.1, tyRel_tyL2 het hok.2.1, opdL2_of_rel ha hok.1.2 hok.1.1,
      opdL2_of_rel hx hok.2.2 hok.2.1]
  | extractElement ht ha hi =>
    simp only [tatomD2, Bool.and_eq_true] at hok
    simp [instL2, tyRel_vecIntL ht hok.1.1.1, opdL2_of_rel ha hok.1.1.2.2 hok.1.1.2.1,
      opdL2_of_rel hi hok.2 (intTyD_tyD2 hok.1.2)]
  | insertElement ht hte ha hx hi =>
    simp only [tatomD2, Bool.and_eq_true] at hok
    simp [instL2, tyRel_vecIntL ht hok.1.1.1.1, opdL2_of_rel ha hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL2_of_rel hx hok.1.1.2.2 hok.1.1.2.1, opdL2_of_rel hi hok.2 (intTyD_tyD2 hok.1.2)]
  | shuffleVector ht h1 h2 _ =>
    simp only [tatomD2, Bool.and_eq_true] at hok
    simp [instL2, tyRel_vecIntL ht hok.1.1.1.1, opdL2_of_rel h1 hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL2_of_rel h2 hok.1.1.2.2 hok.1.1.2.1]
  | gep | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp at hok
  | fptoi ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [fptoiTr]
  | itofp ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [itofpTr]

theorem args_ok2 {m sc cps args cs} (h : ArgsRel m sc cps args cs)
    (hok : args.all (fun (a, attrs) => tatomD2 a && attrs.isEmpty) = true) :
    cs.all (fun a => tyL2 a.ty && opdL2 a.val && decide (a.attrs = {})) = true ∧
    (cs.map (·.ty)).all tyL2 = true := by
  induction h with
  | nil => simp
  | cons hp ha ht ho _ ih =>
    simp only [List.all_cons, tatomD2, Bool.and_eq_true, List.isEmpty_iff] at hok
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true, decide_eq_true_eq]
    have := ih hok.2
    rw [hok.1.2] at hp
    exact ⟨⟨⟨⟨tyRel_tyL2 ht hok.1.1.1, opdL2_of_rel ho hok.1.1.2 hok.1.1.1⟩, hp.nil_eq.1⟩, this.1⟩,
      tyRel_tyL2 ht hok.1.1.1, this.2⟩

/-- P2.4f4-mem: the callee of a call of F2 (`callOkD2`: arguments of `tyD2` types, no pointer) at a
well-formed call (`Inst.shapeOk`, which checks an intrinsic's signature) is not a memory intrinsic,
whose first parameter is a pointer (`memIntr_sig_ptr`). -/
theorem callee_not_memIntr2 {m sc md dt f args anns obs c defs id}
    (h : CallRel m sc md dt f args anns obs c)
    (hok : callOkD2 defs id (.INSTR_Call (dt, f) args anns obs) = true)
    (hw : LLVM2Lean.IR.Inst.shapeOk m (.call c) = .ok ()) :
    ∀ i, c.callee ≠ .intrinsic i := by
  intro i hci
  obtain ⟨s, rfl, _, hcallee, hty', hargs, -⟩ := h
  rw [hci] at hcallee
  cases hcallee with
  | intrinsic hi =>
  have hsig : LLVM2Lean.IR.Intrinsic.sigOk i c.fty = true := by
    cases hn : LLVM2Lean.IR.Intrinsic.sigOk i c.fty
    · simp [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hci, hn, bind, Except.bind,
        FVM.FrontendKit.req] at hw
    · rfl
  obtain ⟨rest, hp⟩ := memIntr_sig_ptr hi hsig
  have hva : c.fty.varargs = false := by
    simp only [LLVM2Lean.IR.Intrinsic.sigOk, Bool.and_eq_true, Bool.not_eq_true'] at hsig
    exact hsig.1
  simp only [CallTyRel, hva, Bool.false_eq_true, ↓reduceIte] at hty'
  simp only [callOkD2, Bool.and_eq_true] at hok
  have ha := (args_ok2 hargs hok.1.1.2).2
  rw [← hty'.2, hp] at ha
  simp [tyL2] at ha

theorem call_ok2 {m sc md dt f args anns obs c defs id} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (h : CallRel m sc md dt f args anns obs c)
    (hok : callOkD2 defs id (.INSTR_Call (dt, f) args anns obs) = true) : callL2 c = true := by
  obtain ⟨s, rfl, _, hcallee, hty', hargs, _, _, hcc, hfa,
    hra, _, hmd, htail⟩ := h
  simp only [callOkD2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hdc, _⟩, hargs'⟩, hanns⟩, hty⟩ := hok
  have hdef : ∃ fid, c.callee = .defined fid := by
    generalize c.callee = cl at hcallee
    cases hcallee with
    | defined => exact ⟨_, rfl⟩
    | external hd _ => exact absurd hd (by simp [hnd])
    | intrinsic hi =>
      -- P2.4f4-mem: a memory intrinsic is not a definition of F2 (`f2frD?`: no definition is named
      -- like an intrinsic, D-0046)
      exfalso
      have hin := List.all_eq_true.1 hni _ (List.elem_iff.1 hdc)
      unfold memIntr? at hi
      simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at hin
      split at hi <;> simp_all
  obtain ⟨fid, hcallee⟩ := hdef
  have hva : c.fty.varargs = false := by
    cases hv : c.fty.varargs
    · rfl
    · have := hty'; simp only [CallTyRel, hv, if_true] at this
      obtain ⟨⟨d, hd⟩, _⟩ := this
      rw [hcallee] at hd; cases hd
  have hty'' := hty'
  simp only [CallTyRel, hva] at hty''
  obtain ⟨hret, hparams⟩ := hty''
  have ha := args_ok2 hargs hargs'
  have ht := tail_ok hanns
  have hra : c.retAttrs = {} := by
    have hnil : Vellvm.Syntax.LLVMAst.ann_ret_attributes anns = [] := by
      simp only [Vellvm.Syntax.LLVMAst.ann_ret_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [Vellvm.Syntax.LLVMAst.ann_ret_attribute]
    rw [hnil] at hra
    exact hra.nil_eq.1
  have hattrs : c.attrs = {} := by
    have hnil : Vellvm.Syntax.LLVMAst.ann_fun_attributes anns = [] := by
      simp only [Vellvm.Syntax.LLVMAst.ann_fun_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [Vellvm.Syntax.LLVMAst.ann_fun_attribute]
    rw [hnil] at hfa
    exact hfa.nil_call_eq
  rw [htail] at ht
  have hr : (tyL2 c.fty.ret || decide (c.fty.ret = .void)) = true := by
    split at hty
    · rw [(hret.unique .void)]; simp [tyL2]
    · cases hty
    · simp [tyRel_tyL2 hret hty]
    · cases hty
  simp only [callL2, hcallee, hcc, hattrs, hra, hmd, hva, hparams, ha.1, ha.2, hr,
    Option.isNone_none, Bool.not_false, Bool.and_true, Bool.true_and]
  simpa using ht

theorem inst_ok2 {fr defs m sc id ins md i} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (h : InstRel m sc id ins md i)
    (hok : instrOkD2 fr (some defs) (id, ins) = true) : instL2 fr i = true := by
  cases h with
  | op he => exact expInst_ok2 he (by simpa [instrOkD2] using hok)
  | call hc =>
    simp only [instrOkD2] at hok
    simp only [instL2]
    exact call_ok2 hnd hni hc hok
  | alloca | load | store => simp [instrOkD2] at hok

theorem code_ok2 {fr defs m sc code is} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (h : CodeRel m sc code is)
    (hok : code.all (fun (i, md) => instrOkD2 fr (some defs) i && mdPosOnly md) = true) :
    is.all (instL2 fr) = true := by
  induction h with
  | nil => rfl
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨inst_ok2 hnd hni hi hok.1.1, ih hok.2⟩

/-- The φ-nodes of a block of F2. -/
def PhisOk2 (bs : List VBlock) : Prop :=
  ∀ tgt b, findBlock tgt bs = some b → b.blk_phis.all (fun ((_, ph), _) => phiOkD2 ph) = true

theorem phiArgs_ok2 {m sc src phis os} (h : PhiArgsRel m sc src phis os)
    (hok : phis.all (fun ((_, ph), _) => phiOkD2 ph) = true) : os.all opdL2 = true := by
  induction h with
  | nil => rfl
  | cons ha ho _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD2] at hok ⊢
    refine ⟨opdL2_of_rel ho ?_ hok.1.1.2, ih hok.2⟩
    obtain ⟨⟨x, e'⟩, hx, rfl⟩ := List.mem_map.1 (assoc_mem ha)
    exact (List.all_eq_true.1 hok.1.2) _ hx

theorem jump_ok2 {m bs w sc src tgt j} (hp : PhisOk2 bs) (h : JumpRel m bs w sc src tgt j) :
    jumpL2 j = true := by
  obtain ⟨_, _, b, hb, ha⟩ := h
  exact phiArgs_ok2 ha (hp _ _ hb)

theorem cases_ok2 {m bs w sc src sz brs cs} (hp : PhisOk2 bs)
    (h : CasesRel m bs w sc src sz brs cs) : cs.all (fun (_, j) => jumpL2 j) = true := by
  induction h with
  | nil => rfl
  | cons hj _ ih => simp only [List.all_cons, Bool.and_eq_true]; exact ⟨jump_ok2 hp hj, ih⟩

theorem term_ok2 {m bs w sc src ret t t'} (hp : PhisOk2 bs) (h : TermRel m bs w sc src ret t t')
    (hok : termOkD2 t = true) : termL2 t' = true := by
  cases h with
  | ret ht ho =>
    simp only [termOkD2, tatomD2, Bool.and_eq_true] at hok
    exact opdL2_of_rel ho hok.2 hok.1
  | retVoid _ => rfl
  | condBr hc h1 h2 =>
    simp only [termOkD2, termOkD, Bool.and_eq_true] at hok
    simp only [termL2, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 rfl, jump_ok2 hp h1⟩, jump_ok2 hp h2⟩
  | br hj => exact jump_ok2 hp hj
  | switch hc hd hcs =>
    simp only [termOkD2, termOkD, intAtomD, Bool.and_eq_true] at hok
    simp only [termL2, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 hok.1, jump_ok2 hp hd⟩, cases_ok2 hp hcs⟩
  | unreachable => rfl

theorem phiParams_ok2 {phis ts} (h : PhiParamsRel phis ts)
    (hok : phis.all (fun ((_, ph), _) => phiOkD2 ph) = true) : ts.all tyL2 = true := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD2] at hok ⊢
    exact ⟨tyRel_tyL2 ht hok.1.1.2, ih hok.2⟩

theorem phis_of_blockOk2 {fr defs} {b : VBlock} (h : blockOkD2 fr defs b = true) :
    b.blk_phis.all (fun ((_, ph), _) => phiOkD2 ph) = true := by
  simp only [blockOkD2, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.1 x hx).1

theorem block_ok2 {fr defs m bs w args ret l vb b} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (hp : PhisOk2 bs)
    (h : BlockRel m bs w args ret l vb b) (hok : blockOkD2 fr defs vb = true) :
    blockL2 fr l b = true := by
  obtain ⟨sc0, hhead, hland, _, hcode, _, hterm⟩ := h
  have hph := phis_of_blockOk2 hok
  simp only [blockOkD2, Bool.and_eq_true] at hok
  obtain ⟨⟨_, hc⟩, ht⟩ := hok
  simp only [blockL2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hland, Option.isNone_none,
    and_true]
  refine ⟨⟨?_, code_ok2 hnd hni hcode hc⟩, term_ok2 hp hterm (by simpa using ht.1)⟩
  by_cases hl : l = 0
  · exact .inl hl
  · simp only [hl, ↓reduceIte] at hhead
    obtain ⟨_, _, _, _, _, hpp, _⟩ := hhead
    exact .inr (phiParams_ok2 hpp hph)

theorem func_ok2 {fr defs m w d fn} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (h : FuncRel m w d fn)
    (hok : defOkD2 fr defs d = true) : funcL2 fr fn = true := by
  obtain ⟨_, _, _, hra, hpa, hat, _, hcc, hpers, hdead, _, _, _, _, _, _, hblk⟩ := h
  simp only [defOkD2, Bool.and_eq_true] at hok
  have hat : inertAttrsL fn.attrs = true := hat.inert hok.1.1.2
  have hpa := hpa.all_empty hok.1.1.1.2
  have hra : fn.retAttrs = {} := by
    rw [List.isEmpty_iff.1 hok.1.1.1.1] at hra; exact hra.nil_eq
  simp only [List.all_eq_true] at hok
  have hbs := hok.2
  have hp : PhisOk2 d.df_instrs.blks := fun tgt b hb =>
    phis_of_blockOk2 (hbs b (List.mem_of_find?_eq_some hb))
  simp only [funcL2, Bool.and_eq_true, decide_eq_true_eq, hat, hcc, hpers, hdead, hra,
    Option.isNone_none, beq_self_eq_true, List.all_eq_true, true_and]
  refine ⟨?_, ?_⟩
  · simpa [List.all_eq_true] using hpa
  · rintro ⟨b, l⟩ hx
    rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hx
    obtain ⟨bid, vb, _, hf, hbr⟩ := hblk l b hx
    exact block_ok2 hnd hni hp hbr (hbs vb (List.mem_of_find?_eq_some hf))

theorem body_of_corr2 {fr : Bool} {defs : List LocalId} {q m}
    (hc : Corr q m) (hdefs : ∀ d ∈ q.m_definitions, defOkD2 fr defs d = true)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hqg : q.m_globals = []) (hqd : q.m_declarations = []) : bodyL2? fr m = true := by
  obtain ⟨ws, _, _, hg, _, _, hd, _, _, hk, hf, hloop⟩ := hc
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
      simp only [defOkD2, Bool.and_eq_true, List.all_eq_true] at hok
      have hb := hok.2 vb (List.mem_of_find?_eq_some hfb)
      simp only [blockOkD2, Bool.and_eq_true] at hb
      rw [hb.2.2] at hpos; cases hpos
  have hopen : m.mpOpen = [] := by
    match ho : m.mpOpen with
    | [] => rfl
    | (k, h) :: _ =>
      exfalso
      obtain ⟨l, hl⟩ := hloop.2 k h (by simp [ho])
      rw [hlat] at hl; cases hl
  simp only [bodyL2?, Bool.and_eq_true, beq_iff_eq, hg, hd, hk, hlat, hopen,
    List.isEmpty_nil, Array.all_eq_true', and_true, true_and]
  intro fn hfn
  obtain ⟨d, w, hdm, hr⟩ := hmem fn (Array.mem_toList_iff.2 hfn)
  exact func_ok2 hd hni hr (hdefs d hdm)

theorem body_of_f2 {fr q m} (hc : Corr q m) (hq : f2frD? fr q = true) : bodyL2? fr m = true := by
  simp only [f2frD?, Bool.and_eq_true, List.all_eq_true] at hq
  exact body_of_corr2 hc hq.1.2 (List.all_eq_true.2 hq.2) (by simpa using hq.1.1.1.1.1) (by simpa using hq.1.1.1.1.2)

end BodyProofsF2

/-! ## Statements -/

open Equiv.Fragment (InF1 InF2 InF2fr)

/-- **Lemma (c), F2**: lowering keeps a program of F2 in F2. -/
def LowerF2 : Prop := ∀ p : Equiv.Fragment.Prog, InF2 p → InF2D (lower p)

/-- **Lemma (c), F2 with `freeze`**. -/
def LowerF2fr : Prop := ∀ p : Equiv.Fragment.Prog, InF2fr p → InF2frD (lower p)

/-! ## F1 ⊆ F2 on the D side -/

section Mono
open Vellvm.Syntax.LLVMAst
open Vellvm.Syntax.DynamicTypes (dtyp)

theorem atomD2_of_atomD {a : exp dtyp} (ha : atomD a = true) : atomD2 a = true := by
  cases a <;> simp_all [atomD2, atomD]

theorem tatomD2_of_intAtomD {x : dtyp × exp dtyp} (h : intAtomD x = true) : tatomD2 x = true := by
  rcases x with ⟨t, e⟩
  simp only [intAtomD, tatomD2, Bool.and_eq_true] at h ⊢
  refine ⟨?_, atomD2_of_atomD h.2⟩
  cases t <;> simp_all [intTyD]
  rename_i b; cases b <;> simp_all [tyD2]

theorem tyD2_of_intTyD {t : dtyp} (h : intTyD t = true) : tyD2 t = true := by
  cases t <;> simp_all [intTyD]
  rename_i b; cases b <;> simp_all [tyD2]

theorem opOkD2_of_opOkD {fr} {e : exp dtyp} (h : opOkD fr e = true) : opOkD2 fr e = true := by
  simp [opOkD2, h]

theorem instrOkD2_of_instrOkD {fr defs} {i : instr_id × instr dtyp}
    (h : instrOkD fr (some defs) i = true) : instrOkD2 fr (some defs) i = true := by
  rcases i with ⟨id, i⟩
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨ft, fe⟩
    cases fe <;> try (simp [instrOkD, callOkD] at h; done)
    rename_i x
    cases x <;> try (simp [instrOkD, callOkD] at h; done)
    simp only [instrOkD, instrOkD2, callOkD, callOkD2, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, fun a ha => ?_⟩, h.1.2⟩, ?_⟩
    · have := h.1.1.2 a ha
      rcases a with ⟨a, at'⟩
      simp only at this ⊢
      exact ⟨tatomD2_of_intAtomD this.1, this.2⟩
    · have := h.2
      rcases ft with ⟨⟨⟩⟩ | _ <;> cases id <;> simp_all [tyD2]
  | INSTR_Op op => cases id <;> simp_all [instrOkD, instrOkD2, opOkD2_of_opOkD]
  | _ => cases id <;> simp_all [instrOkD, instrOkD2]

theorem blockOkD2_of_blockOkD {fr defs} {b : block dtyp}
    (h : blockOkD fr (some defs) b = true) : blockOkD2 fr defs b = true := by
  rcases b with ⟨_, phis, code, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD, blockOkD2, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · rcases x with ⟨⟨_, ⟨fm, t, args⟩⟩, md⟩
    have := hph _ hx
    simp only [phiOkD, phiOkD2, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨⟨⟨this.1.1.1, tyD2_of_intTyD this.1.1.2⟩, fun a ha => atomD2_of_atomD (this.1.2 a ha)⟩, this.2⟩
  · rcases x with ⟨i, md⟩
    have := hcode _ hx
    exact ⟨instrOkD2_of_instrOkD this.1, this.2⟩
  · refine ⟨?_, hterm.2⟩
    have := hterm.1
    cases t <;> simp_all [termOkD, termOkD2, tatomD2_of_intAtomD]

end Mono

/-- F1 ⊆ F2 on `mcfg dtyp`. -/
theorem inF2D_of_inF1D {q : VProg} (h : InF1D q) : InF2D q := by
  unfold InF1D f1frD? at h
  unfold InF2D f2frD?
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hg, hn⟩, hnd⟩, hdefs⟩, hi⟩ := h
  refine ⟨⟨⟨⟨hg, hn⟩, hnd⟩, fun d hd => ?_⟩, hi⟩
  have := hdefs d hd
  simp only [defOkD, defOkD2, Bool.and_eq_true, List.all_eq_true] at this ⊢
  exact ⟨this.1, fun b hb => blockOkD2_of_blockOkD (this.2 b hb)⟩

/-- **(b)**, F2: on the `Corr` image of a program of F2, the module's bodies are in F2. -/
theorem bodyF2L_of_corr {q m} (hc : Corr q m) (hq : InF2D q) : bodyF2L m :=
  body_of_f2 hc hq

theorem bodyF2frL_of_corr {q m} (hc : Corr q m) (hq : InF2frD q) : bodyF2frL m :=
  body_of_f2 hc hq

section Sig

/-! ### (b'): the signatures (`sigF2L_of_protoRel`)

`typ_to_dtyp` on F2's register types (`tyOk 2`) and `TyRel` give `tyL2`; with `defX 2`'s prototype
clauses (`mainProtoOk`, `protoX 2`) every signature is `sigL2?`'s (as `sig_of` for F0/F1). -/

open Vellvm.Syntax.LLVMAst Equiv.Bridge
open Vellvm.Syntax.TypToDtyp (typ_to_dtyp)
open Equiv.Fragment (defs defNames isMain mainProtoOk)

theorem typ_to_dtyp_Array (env : List (ident × typ)) (n t) :
    typ_to_dtyp env (TYPE_Array n t) = .DTYPE_Array false n (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
theorem typ_to_dtyp_Struct (env : List (ident × typ)) (ts) :
    typ_to_dtyp env (TYPE_Struct ts) = .DTYPE_Struct false (ts.map (typ_to_dtyp env)) := by
  rw [typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option, map_In_eq_map]
theorem typ_to_dtyp_VecI (env : List (ident × typ)) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option, Vellvm.Syntax.DynamicTypes.vector_dtyp_base_dec]

theorem tyOk2_cases {t : typ} (h : Equiv.FragX.tyOk 2 t = true) :
    (∃ sz, t = TYPE_I sz) ∨ (∃ n sz, t = TYPE_Vector n (TYPE_I sz)) ∨
    (∃ n u, t = TYPE_Array n u ∧ Equiv.FragX.tyOk 2 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ Equiv.FragX.tyOkL 2 ts = true) := by
  unfold Equiv.FragX.tyOk at h
  split at h <;> simp_all
  exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

mutual
theorem tyL2_of_tyOk (env : List (ident × typ)) (t : typ) {t'} (ho : Equiv.FragX.tyOk 2 t = true)
    (h : TyRel (typ_to_dtyp env t) t') : tyL2 t' = true := by
  rcases tyOk2_cases ho with ⟨sz, rfl⟩ | ⟨n, sz, rfl⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩
  · rw [typ_to_dtyp_I] at h; rw [h.unique (.int _)]; rfl
  · rw [typ_to_dtyp_VecI] at h; rw [h.unique (.vec _ _ _ (.int _))]; rfl
  · rw [he, typ_to_dtyp_Array] at h
    cases h with
    | arr _ _ u' hu' => simp only [tyL2]; exact tyL2_of_tyOk env u hu hu'
  · rw [he, typ_to_dtyp_Struct] at h
    cases h with
    | struct _ _ us hus => simp only [tyL2]; exact tyL2L_of_tyOkL env ts hts hus
termination_by sizeOf t
decreasing_by all_goals (subst he; simp; try omega)
theorem tyL2L_of_tyOkL (env : List (ident × typ)) (ts : List typ) {us} (ho : Equiv.FragX.tyOkL 2 ts = true)
    (h : TyRelList (ts.map (typ_to_dtyp env)) us) : tyL2L us = true := by
  match ts, ho, h with
  | [], _, h => cases h; rfl
  | t :: ts, ho, h =>
    simp only [Equiv.FragX.tyOkL, Bool.and_eq_true] at ho
    cases h with
    | cons h1 h2 => simp only [tyL2L, Bool.and_eq_true]; exact ⟨tyL2_of_tyOk env t ho.1 h1, tyL2L_of_tyOkL env ts ho.2 h2⟩
termination_by sizeOf ts
decreasing_by all_goals simp_wf; omega
end


theorem defX2_proto {p fr env} {d : definition typ (block typ × List (block typ))}
    (h : Equiv.FragX.defX 2 p fr env d = true) :
    (isMain d.df_prototype.dc_name = true → mainProtoOk d.df_prototype.dc_type = true) ∧
    (isMain d.df_prototype.dc_name = false → Equiv.FragX.protoX 2 d.df_prototype.dc_type ≠ none) := by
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

theorem tyL2L_all : {ts : List LLVM2Lean.IR.Ty} → tyL2L ts = true → ts.all tyL2 = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tyL2L, Bool.and_eq_true] at h
    simp only [List.all_cons, h.1, tyL2L_all h.2, Bool.and_self]

/-- F2 parameters: the parameter types of an F2 prototype (`tyOkL 2`) give LLVM2Lean parameters
of `tyL2` (by-value integers, integer vectors, arrays and unpacked structs). -/
theorem params2_of : {env : List (ident × typ)} → {ps : List typ} → {us : List LLVM2Lean.IR.Ty} →
    Equiv.FragX.tyOkL 2 ps = true → TyRelList (ps.map (typ_to_dtyp env)) us →
    us.all tyL2 = true
  | _, [], _, _, h => by cases h; rfl
  | env, t :: ps, _, hi, h => by
    simp only [Equiv.FragX.tyOkL, Bool.and_eq_true] at hi
    cases h with
    | cons h1 h2 =>
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨tyL2_of_tyOk env t hi.1 h1, params2_of hi.2 h2⟩

theorem otherSig2_of {env : List (ident × typ)} {t : typ} {ty : LLVM2Lean.IR.FnTy}
    (hm : Equiv.FragX.protoX 2 t ≠ none)
    (hr : ∃ r ps va, t = TYPE_Function r ps va ∧ va = ty.varargs ∧
      TyRel (typ_to_dtyp env r) ty.ret ∧
      TyRelList (ps.map (typ_to_dtyp env)) ty.params) :
    (!ty.varargs && ty.params.all tyL2 && (tyL2 ty.ret || decide (ty.ret = .void))) = true := by
  obtain ⟨r, ps, va, rfl, hva, hr, hps⟩ := hr
  have hint : ty.params.all tyL2 = true := by
    unfold Equiv.FragX.protoX at hm
    split at hm
    · rename_i heq
      injection heq with h1 h2 h3; subst h1 h2 h3
      split at hm
      · rename_i hok; exact params2_of hok hps
      · exact absurd rfl hm
    · exact absurd rfl hm
  rcases ty with ⟨params, ret, varargs⟩
  dsimp only at hva hr hps hint ⊢
  subst hva
  rw [hint]
  unfold Equiv.FragX.protoX at hm
  split at hm
  · rename_i heq
    injection heq with h1 h2 h3; subst h1 h2 h3
    split at hm
    · split at hm
      · rw [typ_to_dtyp_Void] at hr; rw [hr.unique .void]; simp [tyL2]
      · split at hm
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          simp [tyL2_of_tyOk env r hok.1 hr]
        · exact absurd rfl hm
    · exact absurd rfl hm
  · exact absurd rfl hm

theorem sig2_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {fr : Bool}
    (hp : Equiv.FragX.fxfr? 2 fr p = true) (h : ProtoRel p m) :
    sigL2? m = true := by
  unfold Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨dm, hdm, hdmn⟩ := hmain
  obtain ⟨hlen, hz⟩ := h
  have hlen' : (defs p).length = m.funcs.toList.length := by simpa using hlen
  unfold sigL2?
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
    obtain ⟨hmain, hother⟩ := defX2_proto (hdefs d hd)
    by_cases hn : fn.name = "main"
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      exact mainSig_of (hmain ((hname hdz).2 hn)) hp.2
    · have hn' : (fn.name == "main") = false := by simpa using hn
      have hm' : isMain d.df_prototype.dc_name = false := by
        cases h : isMain d.df_prototype.dc_name
        · rfl
        · exact absurd ((hname hdz).1 h) hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      exact otherSig2_of (hother hm') hp.2

end Sig

/-! ## Lemma (c) for F2: proofs

`lower` maps a definition of `defX 2` to one of `defOkD2`, following `Lower.def_ok`: types, atoms
and F2's operations go through `typ_to_dtyp`, calls are F1's (`SigsIn`), and the module level is
F1's (`tleX 2 = tleOk`). -/

section LowerF2Proof
namespace LowerF2
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA CalleesBare)

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
theorem tyD2_ft : (t : typ) → tyOk 2 t = true → tyD2 (τ t) = true
  | t, h => by
    rcases tyOk2_cases h with ⟨sz, rfl⟩ | ⟨n, sz, rfl⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩
    · rw [typ_to_dtyp_I]; rfl
    · rw [typ_to_dtyp_VecI]; rfl
    · subst he; rw [typ_to_dtyp_Array]; simp only [tyD2]; exact tyD2_ft u hu
    · subst he; rw [typ_to_dtyp_Struct]; simp only [tyD2]; exact tyD2L_ft ts hts
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem tyD2L_ft : (ts : List typ) → tyOkL 2 ts = true → tyD2L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, tyD2L, Bool.and_eq_true]
    exact ⟨tyD2_ft t h.1, tyD2L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

theorem vecInt_ft (t : typ) (h : vecIntTy t = true) : vecIntD (τ t) = true := by
  unfold vecIntTy at h; split at h
  · rw [typ_to_dtyp_VecI]; rfl
  · cases h

theorem vecI1_ft (t : typ) (h : vecI1Ty t = true) : vecI1D (τ t) = true := by
  unfold vecI1Ty at h; split at h
  · rename_i n u
    cases u <;> simp [i1Ty] at h
    subst h; rw [typ_to_dtyp_VecI]; rfl
  · cases h

mutual
theorem atomD2_ft : (e : exp typ) → atomX 2 [] e = true → atomD2 (ft_exp (τ) e) = true
  | EXP_Struct fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD2, tfmap_TFunctor_list]; exact atomD2L_ft fs h.2
  | EXP_Array fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD2, tfmap_TFunctor_list]; exact atomD2L_ft fs h.2
  | EXP_Vector fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD2, tfmap_TFunctor_list]; exact atomD2L_ft fs h.2
  | EXP_Cstring fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD2, tfmap_TFunctor_list]; exact atomD2L_ft fs h.2
  | EXP_Zero_initializer, _ => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Local _), _ => by rw [ft_exp]; rfl
  | EXP_Integer _, _ => by rw [ft_exp]; rfl
  | EXP_Bool _, _ => by rw [ft_exp]; rfl
  | EXP_Undef, _ => by rw [ft_exp]; rfl
  | EXP_Poison, _ => by rw [ft_exp]; rfl
  | EXP_Null, h => by simp [atomX] at h
  | EXP_Ident (ID_Global _), h => by simp [atomX] at h
  | EXP_Float (FS_decimal _), h => by simp [atomX] at h
  | EXP_Float (FS_hex t _), h => by cases t <;> simp [atomX, atom] at h
  | e, h => by
    cases e <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl) | skip
    all_goals first
      | (rename_i id; cases id <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl))
      | (rename_i fs; simp only [atomX, Bool.and_eq_true] at h
         rw [ft_exp]; simp only [atomD2, tfmap_TFunctor_list]; exact atomD2L_ft fs h.2)
      | (rename_i f; rcases f with _ | ⟨t, _⟩ <;> try cases t
         all_goals (simp [atomX, atom] at h; done))
termination_by e => sizeOf e
theorem atomD2L_ft : (fs : List (typ × exp typ)) → atomXL 2 [] fs = true →
    atomD2L (fs.map (ft_exp.ftexp (τ))) = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [atomXL, Bool.and_eq_true] at h
    simp only [List.map_cons, ft_exp.ftexp, atomD2L, Bool.and_eq_true]
    exact ⟨⟨tyD2_ft env t h.1.1, atomD2_ft e h.1.2⟩, atomD2L_ft r h.2⟩
termination_by fs => sizeOf fs
end

theorem tatom2_ft (x : typ × exp typ) (h : tatom 2 [] x = true) :
    tatomD2 (τ x.1, ft_exp (τ) x.2) = true := by
  rcases x with ⟨t, e⟩
  simp only [tatom, Bool.and_eq_true] at h
  simp only [tatomD2, Bool.and_eq_true]
  exact ⟨tyD2_ft env t h.1, atomD2_ft env e h.2⟩

theorem opF2_ft (fr) (e : exp typ) (h : opF2 2 fr [] e = true) :
    opOkD2 fr (ft_exp (τ) e) = true := by
  unfold opOkD2
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_IBinop _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨vecInt_ft env _ h.1.1, atomD2_ft env _ h.1.2⟩, atomD2_ft env _ h.2⟩
  | OP_ICmp _ _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨vecInt_ft env _ h.1.1, atomD2_ft env _ h.1.2⟩, atomD2_ft env _ h.2⟩
  | OP_Conversion conv t a t' =>
    cases conv with
    | CONV_Pure c =>
      cases c <;> simp only [opF2, Bool.and_eq_true] at h <;> try (simp at h; done)
      all_goals (rw [ft_exp]; simp only [Bool.and_eq_true]
                 exact ⟨⟨vecInt_ft env _ h.1.1, vecInt_ft env _ h.1.2⟩, atomD2_ft env _ h.2⟩)
    | _ => simp [opF2] at h
  | OP_Select fm c x y =>
    rcases c with ⟨tc, c⟩
    simp only [opF2, Bool.and_eq_true, Bool.or_eq_true] at h; rw [ft_exp]
    simp only [ft_exp.ftexp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨h.1.1.1.1, ?_⟩, atomD2_ft env _ h.1.1.2⟩, tatom2_ft env _ h.1.2⟩, tatom2_ft env _ h.2⟩
    rcases h.1.1.1.2 with h1 | h1
    · left; exact Lower.i1Ty_ft env _ h1
    · right; exact vecI1_ft env _ h1
  | OP_ExtractValue v _ =>
    simp only [opF2] at h; rw [ft_exp]; simp only [ft_exp.ftexp]; exact tatom2_ft env _ h
  | OP_InsertValue v x _ =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨tatom2_ft env _ h.1, tatom2_ft env _ h.2⟩
  | OP_ExtractElement v i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨vecInt_ft env _ h.1.1.1, tatom2_ft env _ h.1.1.2⟩, Lower.intTy_ft env _ h.1.2⟩,
      atomD2_ft env _ h.2⟩
  | OP_InsertElement v x i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨vecInt_ft env _ h.1.1.1.1, tatom2_ft env _ h.1.1.1.2⟩, tatom2_ft env _ h.1.1.2⟩,
      Lower.intTy_ft env _ h.1.2⟩, atomD2_ft env _ h.2⟩
  | OP_ShuffleVector v w m =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨vecInt_ft env _ h.1.1.1.1, tatom2_ft env _ h.1.1.1.2⟩, tatom2_ft env _ h.1.1.2⟩,
      vecInt_ft env _ h.1.2⟩, atomD2_ft env _ h.2⟩
  | OP_Freeze x =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨h.1.1, tatom2_ft env _ h.1.2⟩
  | _ => simp [opF2] at h

/-- The callees of F2 (`env.sigs`) are among the lowered definitions' names. -/
def SigsIn (sigs : List (function_id × typ)) (defs : List function_id) : Prop :=
  ∀ f, (sigs.find? (fun d => d.1 == f)).isSome → defs.contains f = true

theorem anns_of_callX (ha : Bool) (anns : List (annotation typ))
    (h : anns.all (fun | ANN_tail Tail => !ha | ANN_tail Notail => true | _ => false) = true) :
    anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
  induction anns with
  | nil => rfl
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih h.2⟩
    have := h.1
    cases a <;> simp_all
    rename_i t; cases t <;> simp_all

theorem callX_ft (G : GR) (C : CA) (hC : CalleesBare C) (envX : Equiv.FragX.Env)
    (hgl : envX.gl = []) (defs : List function_id) (hs : SigsIn envX.sigs defs) (ha : Bool)
    (id : instr_id) (i : instr typ) (h : callX 2 envX ha id i = true) :
    callOkD2 defs id (tfmap (T := instr) (τ) (resolve_instr G C i)) = true := by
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
    simp only [tfmap, hg, callOkD2, Bool.and_eq_true]
    refine ⟨⟨⟨⟨hs f hfs, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using hobs
    · simp only [List.all_map, List.all_eq_true] at hargs ⊢
      rintro ⟨a, at'⟩ hm
      have := hargs _ hm; simp only [Bool.and_eq_true] at this
      simp only [Function.comp, Bool.and_eq_true]
      exact ⟨tatom2_ft env a this.1, this.2⟩
    · exact Lower.anns_tail env anns (anns_of_callX ha anns hanns)
    · by_cases hv : t = TYPE_Void
      · subst hv; rw [Lower.typ_Void]; cases id <;> simp_all
      · cases id with
        | IVoid _ => revert hty; split <;> simp_all
        | IId _ =>
          have ht : tyOk 2 t = true := by revert hty; split <;> simp_all
          have := tyD2_ft env t ht
          revert this; generalize τ t = dt; intro this
          split <;> simp_all [tyD2]
  | _ => simp [callX] at h

theorem instrX_ft (G : GR) (C : CA) (hC : CalleesBare C) (fr) (envX : Equiv.FragX.Env)
    (hgl : envX.gl = []) (defs : List function_id) (hs : SigsIn envX.sigs defs) (ha : Bool)
    (x : instr_id × instr typ) (h : instrX 2 fr envX ha x = true) :
    instrOkD2 fr (some defs) (endo x.1, tfmap (T := instr) (τ) (resolve_instr G C x.2)) = true := by
  rcases x with ⟨id, i⟩
  simp only [Lower.endo_iid]
  simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at h
  replace h : instrOk fr none (id, i) = true ∨ (match (id, i) with
      | (IId _, INSTR_Op op) => opX 2 fr envX.gl op
      | (id, c@(INSTR_Call ..)) => callX 2 envX ha id c
      | _ => false) = true := by
    rcases h with (h | h) | ⟨h3, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd h3 (by decide)
  cases i with
  | INSTR_Comment s => simp [resolve_instr, tfmap, instrOkD2]
  | INSTR_Op op =>
    cases id with
    | IVoid _ => simp [instrOk] at h
    | IId _ =>
      simp only [resolve_instr, tfmap, instrOkD2]
      rcases h with h | h
      · exact opOkD2_of_opOkD (Lower.opOk_ft env fr op (by simpa [instrOk] using h))
      · simp only [opX, hgl] at h
        simp at h
        rcases h with h | h
        · exact opOkD2_of_opOkD (Lower.opOk_ft env fr op h)
        · exact opF2_ft env fr op h
  | INSTR_Call fn args anns obs =>
    rcases h with h | h
    · simp [instrOk] at h
    have := callX_ft env G C hC envX hgl defs hs ha id (INSTR_Call fn args anns obs)
      (by cases id <;> exact h)
    revert this
    cases resolve_instr G C (INSTR_Call fn args anns obs) <;> simp [tfmap, instrOkD2, callOkD2]
  | _ => rcases h with h | h <;> cases id <;> simp [instrOk] at h

theorem termX_ft (G : GR) (C : CA) (rt : Option typ) (t : terminator typ)
    (h : termX 2 [] rt t = true) :
    termOkD2 (tfmap (T := terminator) (τ) (resolve_terminator G C t)) = true := by
  simp only [termX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := Lower.term_ok env G C (rt.map fun _ => ()) true (fun _ => rfl) t h
    revert this
    cases t <;> simp only [resolve_terminator, tfmap, termOkD, termOkD2] <;> try exact id
    · exact tatomD2_of_intAtomD
    all_goals simp
  · cases t <;> simp at h
    simp only [resolve_terminator, tfmap, termOkD2]
    exact tatom2_ft env _ h.2

theorem phiX_ft (ph : phi typ) (h : phiX 2 [] ph = true) :
    phiOkD2 (tfmap (T := phi) (τ) ph) = true := by
  simp only [phiX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := Lower.phi_ok env ph h
    rcases ph with ⟨fm, t, args⟩
    simp only [tfmap, phiOkD, phiOkD2, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨⟨this.1.1, tyD2_of_intTyD this.1.2⟩, fun a ha => atomD2_of_atomD (this.2 a ha)⟩
  · rcases ph with ⟨fm, t, args⟩
    simp only [List.all_eq_true] at h
    simp only [tfmap, phiOkD2, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨⟨h.1.1, tyD2_ft env _ h.1.2⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact atomD2_ft env _ (h.2 x hx)

theorem blockX_ft (D : MD) (G : GR) (C : CA) (hC : CalleesBare C) (fr) (envX : Equiv.FragX.Env)
    (hgl : envX.gl = []) (defs : List function_id) (hs : SigsIn envX.sigs defs) (ha : Bool)
    (rt : Option typ) (fn : function_id) (b : block typ) (h : blockX 2 fr envX ha rt b = true) :
    blockOkD2 fr defs
      (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))) = true := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  simp only [blockX, hgl, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hp, hcode⟩, ht, htmd⟩ := h
  have hann : annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩)
      = resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩ := by
    cases t <;> simp [termX, termOk] at ht <;> rfl
  rw [hann]
  simp only [resolve_block, tfmap, blockOkD2, Bool.and_eq_true, List.all_eq_true, List.map_map,
    List.mem_map]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨⟨pid, ph⟩, md⟩, hm, rfl⟩
    have := hp _ hm
    simp only [Function.comp]
    exact ⟨phiX_ft env ph this.1, Lower.md_ok env D md this.2⟩
  · rintro _ ⟨⟨⟨iid, i⟩, md⟩, hm, rfl⟩
    have := hcode _ hm
    simp only [Function.comp]
    exact ⟨instrX_ft env G C hC fr envX hgl defs hs ha (iid, i) this.1, Lower.md_ok env D md this.2⟩
  · exact termX_ft env G C rt t ht
  · exact Lower.md_ok env D tmd htmd

theorem def_ok2 (D : MD) (G : GR) (C : CA) (hC : CalleesBare C) (p : Prog)
    (hG : Lower.GroupsInert p G) (fr) (envX : Equiv.FragX.Env) (hgl : envX.gl = [])
    (defs : List function_id) (hs : SigsIn envX.sigs defs)
    (d : definition typ (block typ × List (block typ))) (h : defX 2 p fr envX d = true) :
    defOkD2 fr defs (Lower.lowerDef env D G C d) = true := by
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  rename_i rt hrt
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hpa1, hpa2⟩, hat⟩, han⟩, hbs⟩, -⟩, -⟩ := h
  rcases d with ⟨dc, args, b0, bs⟩
  simp only [blocksOf, List.mem_cons] at hbs
  simp only [Lower.lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap,
    defOkD2, Bool.and_eq_true, List.all_eq_true, List.map_map, List.mem_map, List.mem_cons,
    Lower.endo_pa, Lower.endo_fa]
  refine ⟨⟨⟨⟨hpa1, hpa2⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [List.all_eq_true] using Lower.expand_inert p G hG _ (List.all_eq_true.2 hat)
  · rintro _ ⟨a, ha, rfl⟩; exact Lower.ann_ok env a (han a ha)
  · rintro _ ⟨b, hb, rfl⟩
    rcases hb with rfl | hb
    · exact blockX_ft env D G C hC fr envX hgl defs hs _ rt _ _ (hbs _ (.inl rfl))
    · obtain ⟨b', hb', rfl⟩ := hb
      exact blockX_ft env D G C hC fr envX hgl defs hs _ rt _ _ (hbs b' (.inr hb'))

end Env
theorem tleOk_of_fx2 {fr} {p : Prog} (hp : fxfr? 2 fr p = true) : p.all tleOk = true := by
  unfold fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  rw [List.all_eq_true]
  intro e he
  have := hp.1.1.1.1.1 e he
  unfold tleX at this
  simpa using this

theorem bare_of_defX {k p fr env} {d : definition typ (block typ × List (block typ))}
    (h : defX k p fr env d = true) : Lower.BareP d.df_prototype.dc_param_attrs := by
  unfold defX at h
  simp only at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true] at h
    exact ⟨List.isEmpty_iff.1 h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩

theorem lower_f2fr (fr : Bool) (p : Prog) (h : fxfr? 2 fr p = true) :
    f2frD? fr (lower p) = true := by
  have hp := tleOk_of_fx2 h
  unfold fxfr? at h
  simp only [Equiv.FragX.tleOk_decls hp, Equiv.FragX.tleOk_globals hp, List.map_nil,
    List.append_nil, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, hnd⟩, hd⟩, hni⟩, -⟩ := h
  have hC := Lower.callees_of p hp (fun d hd' => bare_of_defX (hd d hd'))
  simp only [f2frD?, Bool.and_eq_true, Lower.lower_globals p hp, Lower.lower_decls p hp,
    Lower.defNamesD_lower]
  refine ⟨⟨⟨⟨⟨rfl, rfl⟩, hmain⟩, hnd⟩, ?_⟩, ?_⟩
  · rw [Lower.lower_defs, List.all_map, List.all_eq_true]
    intro d hd'
    have hs : SigsIn (defSigs p) (defNamesD (lower p)) := Lower.calls_rel p
    rw [Lower.defNamesD_lower] at hs
    exact def_ok2 _ _ _ _ hC p (Lower.groups_inert p) fr _ rfl _ hs d (hd d hd')
  · exact List.all_eq_true.2 hni

end LowerF2
end LowerF2Proof

theorem lower_F2 : LowerF2 := fun p h => LowerF2.lower_f2fr false p h

theorem lower_F2fr : LowerF2fr := fun p h => LowerF2.lower_f2fr true p h


/-- **(b')**, F2: the prototypes of a program of F2 make the module's signatures F2's. -/
theorem sigF2L_of_protoRel {p m} (hp : InF2 p) (h : ProtoRel p m) :
    sigF2L m :=
  sig2_of hp h

theorem sigF2L_of_protoRel_fr {p m} (hp : InF2fr p)
    (h : ProtoRel p m) : sigF2L m :=
  sig2_of hp h

/-- With (c) (`lower_F2`), the module of a `CorrP` pair in F2 is in F2. -/
theorem inF2L_of_corrP {p m} (hd : InF2D (lower p)) (hp : InF2 p)
    (h : CorrP p m) :
    InF2L m :=
  ⟨bodyF2L_of_corr h.1 hd, sigF2L_of_protoRel hp h.2⟩

theorem inF2frL_of_corrP {p m} (hd : InF2frD (lower p)) (hp : InF2fr p)
    (h : CorrP p m) :
    InF2frL m :=
  ⟨bodyF2frL_of_corr h.1 hd, sigF2L_of_protoRel_fr hp h.2⟩

end Equiv.Corr

/-! ## P2.4f4-decltype: the declarations of F4 are pinned -/

namespace Equiv.Corr

open Vellvm.Syntax.LLVMAst
open Vellvm.Syntax.DynamicTypes (dtyp)

/-- A kept declaration (`keptDecls`) named as one of F4's library declarations
(`FragmentX.libDecls`) is a pinned library function (`pinnedFn?`): the `llvm.*` names of
`libDecls` are Vellvm intrinsics, which `keptDecls` drops. -/
theorem pinned_of_libDecls {ds : List (declaration dtyp)} {vd : declaration dtyp}
    (hk : vd ∈ keptDecls ds) (hl : (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true) :
    ∃ s f, vd.dc_name = .Name (string.ofString s) ∧ pinnedFn? s = some f := by
  unfold keptDecls at hk
  have hk := (List.mem_filter.1 hk).2
  revert hk
  obtain ⟨n, a, b, c, d⟩ := vd
  simp only [Equiv.FragX.libDecls, Equiv.FragX.nm, List.map_cons, List.map_nil,
    List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only []
  all_goals first
    | (intro _; exact ⟨_, .malloc, rfl, by decide +kernel⟩)
    | (intro _; exact ⟨_, .free, rfl, by decide +kernel⟩)
    | (intro _; exact ⟨_, .puts, rfl, by decide +kernel⟩)
    | (intro _; exact ⟨_, .putchar, rfl, by decide +kernel⟩)
    | (intro h; exfalso; revert h; decide +kernel)

/-- **The declarations of a related module whose program's declarations are F4's library
declarations are not variadic** (`DeclsNoVarargs`): with `Corr p m`, every LLVM2Lean declaration
is related to a kept Vellvm one (`CorrWith.decl_at`), whose name is pinned (`pinned_of_libDecls`),
so its type is the C prototype (`DeclRel.ty_eq`), which is not variadic.
No LLVM2Lean declaration is an `llvm.mem*` one: `CorrWith.decls` relates `m.decls` entry by entry
to `keptDecls`, which drops Vellvm's intrinsics, so such a declaration would break `Corr`. -/
theorem decls_noVarargs_of_libDecls {p m} (h : Corr p m)
    (hl : ∀ vd ∈ p.m_declarations, (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true) :
    ∀ (d : Nat) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.ty.varargs = false := by
  intro d dc hd
  obtain ⟨ws, hw⟩ := h
  obtain ⟨vd, hk, hr⟩ := hw.decl_at hd
  have hmem : vd ∈ p.m_declarations := (List.mem_filter.1 hk).1
  obtain ⟨s, f, hn, hf⟩ := pinned_of_libDecls hk (hl vd hmem)
  have hs : s = dc.name := by
    have := hr.1; rw [hn] at this; injection this with h; exact ofString_inj h
  subst hs
  exact (Corr.decl_varargs ⟨ws, hw⟩ hd hf)

/-- A pinned name is one of the four C library names. -/
theorem pinnedFn?_name {s : String} {f : LLVM2Lean.IR.Libc.Fn} (h : pinnedFn? s = some f) :
    s = "malloc" ∨ s = "free" ∨ s = "puts" ∨ s = "putchar" := by
  unfold pinnedFn? at h
  rcases Option.filter_eq_some_iff.1 h with ⟨h1, h2⟩
  revert h1 h2
  unfold LLVM2Lean.IR.Libc.Fn.ofName?
  split <;> intro h1 h2 <;> simp only [Option.some.injEq] at h1 <;> subst_vars <;> simp_all
  -- The fallback (LLVM2Lean, `IR/Syntax/Builtin.lean`): a start built-in
  -- (`StartFn.ofName?`, the start link's `__llvm2lean.argc`/`argv`/`envp`), else a libm function.
  all_goals (rcases h2 with ((rfl | rfl) | rfl) | rfl <;> simp_all)

/-- The pinned set is exactly F4's library (non-intrinsic) declarations: a name is pinned iff it
names a `libDecls` entry that is not a memory intrinsic. -/
theorem pinnedFn?_isSome_iff (s : String) :
    (pinnedFn? s).isSome = true ↔
      Equiv.FragX.nm s ∈ (Equiv.FragX.libDecls.filter (!Equiv.FragX.memIntrinsic ·.1)).map (·.1) := by
  have hl : (Equiv.FragX.libDecls.filter (!Equiv.FragX.memIntrinsic ·.1)).map (·.1) =
      [Equiv.FragX.nm "malloc", Equiv.FragX.nm "free", Equiv.FragX.nm "puts",
        Equiv.FragX.nm "putchar"] := by decide +kernel
  rw [hl]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h
    rcases pinnedFn?_name hf with rfl | rfl | rfl | rfl <;> simp
  · intro h
    simp only [Equiv.FragX.nm, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> (injection h with h; rw [ofString_inj h]; decide)

end Equiv.Corr
