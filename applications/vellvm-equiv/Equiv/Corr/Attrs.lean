import Vellvm.Syntax.LLVMAst
import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.IR.Target
import LLVM2Lean.Frontend.Elab.Attrs

/-!
# Parameter and return attributes in `Corr`

`PAttrRel t l a`: the Vellvm attribute list `l` of a value of LLVM2Lean type `t` (a parameter, a
call argument or a return value) is the LLVM2Lean record `a : IR.ParamAttrs`. That record is what
LLVM2Lean's elaborator makes of the same attributes. `pAttr?` reads one Vellvm attribute as
`Elab.applyParamAttr` (`LLVM2Lean/Frontend/Elab/Attrs.lean:412-488`) reads the matching raw
attribute, and the list is folded from `{}` as in `Elab.elabParamAttrs` (`:502-508`). Every
attribute is related to its own field with its argument. None is dropped as inert: an attribute
that `pAttr?` does not read makes the list unrelated.

**What `PAttrRel` does not say.** Corr relating a pair says that both front ends read the same
attributes. It does not say that the two semantics agree on what an attribute means. Several do not,
and the recorded differences are:
- D-0013 and D-0031: `initializes`.
- D-0014: `byval`, which is not related here at all.
- D-0015: `range` on vectors.
- D-0016: `noundef`.
- D-0017 and D-0022: `noalias`.
- D-0023 and D-0025: `nofree` and `returned`.
- D-0024: `dereferenceable_or_null`.
- D-0029: `readonly` and `readnone`.
- D-0030: `captures`.
- D-0032: `nofreeobj`.

A simulation stated from `Corr` must take these as hypotheses or exclude them.

**Not related** (the list has no counterpart):
- `byval`, `sret`, `byref`, `preallocated`, `inalloca`, `elementtype`, `swifterror`. The elaborator
  rejects some of them (`byref`, `inalloca`, `preallocated`, `elementtype`) and gives `byval` and
  `sret` an ABI type identity that Vellvm does not have.
- `immarg`, which the elaborator drops (`paramAttrsDropped`).
- `allocalign` and `allocptr`, which it rejects at a definition (`guarantee`).
- `captures(…, ret: …)`, whose two channels the elaborator merges (`elabCaptures`).

**One attribute per kind.** LLVM2Lean's parser keeps one attribute per kind, the last written
(`Raw.Attr`, `Frontend/Raw.lean:209-216`), while Vellvm keeps the list as written. A list with two
attributes of one kind (`nocapture` counts as `captures`, as in `Raw.Attr.kind`) is therefore not
related (`paKindsNodup`). With distinct kinds the fields are independent, so the order of the list
does not matter.

**Address spaces.** The elaborator refuses the pointer attributes of a pointer outside address space
0 (`spaceZeroAttrs`). `PAttrRel` requires the same.
-/

namespace Equiv.Corr

open Vellvm.Syntax.LLVMAst (param_attr typ)

/-- The kind of a Vellvm parameter attribute, as `Raw.Attr.kind` names it
(`LLVM2Lean/Frontend/Raw.lean:258-270`): `nocapture` is `captures`. -/
def paKind : param_attr → String
  | .PARAMATTR_Zeroext => "zeroext"
  | .PARAMATTR_Signext => "signext"
  | .PARAMATTR_Inreg => "inreg"
  | .PARAMATTR_Byval _ => "byval"
  | .PARAMATTR_Byref _ => "byref"
  | .PARAMATTR_Preallocated _ => "preallocated"
  | .PARAMATTR_Inalloca _ => "inalloca"
  | .PARAMATTR_Sret _ => "sret"
  | .PARAMATTR_Elementtype _ => "elementtype"
  | .PARAMATTR_Align _ => "align"
  | .PARAMATTR_Noalias => "noalias"
  | .PARAMATTR_Nocapture => "captures"
  | .PARAMATTR_Nofree => "nofree"
  | .PARAMATTR_Nest => "nest"
  | .PARAMATTR_Returned => "returned"
  | .PARAMATTR_Nonnull => "nonnull"
  | .PARAMATTR_Dereferenceable _ => "dereferenceable"
  | .PARAMATTR_Dereferenceable_or_null _ => "dereferenceable_or_null"
  | .PARAMATTR_Swiftself => "swiftself"
  | .PARAMATTR_Swiftasync => "swiftasync"
  | .PARAMATTR_Swifterror => "swifterror"
  | .PARAMATTR_Immarg => "immarg"
  | .PARAMATTR_Noundef => "noundef"
  | .PARAMATTR_Nofpclass _ => "nofpclass"
  | .PARAMATTR_Nofreeobj => "nofreeobj"
  | .PARAMATTR_Alignstack _ => "alignstack"
  | .PARAMATTR_Allocalign => "allocalign"
  | .PARAMATTR_Allocptr => "allocptr"
  | .PARAMATTR_Readnone => "readnone"
  | .PARAMATTR_Readonly => "readonly"
  | .PARAMATTR_Writeonly => "writeonly"
  | .PARAMATTR_Writable => "writable"
  | .PARAMATTR_Dead_on_unwind => "dead_on_unwind"
  | .PARAMATTR_Dead_on_return _ => "dead_on_return"
  | .PARAMATTR_Range .. => "range"
  | .PARAMATTR_Initializes _ => "initializes"
  | .PARAMATTR_Captures _ => "captures"

/-- The integer an attribute's literal denotes (`denote_int_syntax`), as a Lean `Int`. -/
def paInt (x : Vellvm.Syntax.LLVMAst.int_syntax) : Int := (Z.of_num_int x).toInt

/-- A non-negative literal as a `Nat` (alignments and byte counts); `none` if it is negative. -/
def paNat (x : Vellvm.Syntax.LLVMAst.int_syntax) : Option Nat :=
  let k := paInt x
  if 0 ≤ k then some k.toNat else none

/-- A positive literal as a `Nat`: the byte count of `dereferenceable`, `dereferenceable_or_null`
and `dead_on_return(n)`. A zero count is left unrelated: LLVM2Lean's `deref := 0` is the absence
of the attribute, while Vellvm still reads `dereferenceable(0)` as nonnull and noundef
(`attr_is_nonnull`/`attr_is_noundef`), so relating it would drop an attribute. LLParser rejects a
zero count anyway (`parseBytesArg`). -/
def paPos (x : Vellvm.Syntax.LLVMAst.int_syntax) : Option Nat :=
  (paNat x).filter (0 < ·)

/-- A capture component, as Vellvm's parser writes it (`llvm_parser.mly`, `capture_component`), as
LLVM2Lean's (`Raw.CaptureComp`). -/
def captureComp? (s : string) : Option LLVM2Lean.Frontend.Raw.CaptureComp :=
  if s = string% "address" then some .address
  else if s = string% "address_is_null" then some .address_is_null
  else if s = string% "provenance" then some .provenance
  else if s = string% "read_provenance" then some .read_provenance
  else none

/-- The scalar width of an integer or integer-vector type (the check of `range`'s type). -/
def intWidth? : LLVM2Lean.IR.Ty → Option Nat
  | .int w | .vec _ (.int w) => some w
  | _ => none

/-- The format of a floating-point or floating-point-vector type with arithmetic (the check of
`nofpclass`'s type, `Elab.noFPClassFormat`). -/
def fpFormat? : LLVM2Lean.IR.Ty → Option LLVM2Lean.IR.FTy
  | .fp f | .vec _ (.fp f) => if f.arith then some f else none
  | _ => none

/-- LangRef `initializes`, as the elaborator checks it: non-empty, ascending, neither overlapping
nor adjacent ranges. -/
def initializesOk (rs : List (Int × Int)) : Bool :=
  !rs.isEmpty && rs.all (fun (lo, hi) => lo < hi) &&
    (rs.zip (rs.drop 1)).all fun (p, q) => p.2 < q.1

/-- An ABI attribute (`zeroext`, `signext`, `inreg`, `nest`, `swiftself`, `swiftasync`), read as
`Elab.abiAttr` with its type check `Elab.abiAttrTypeOk`. -/
def abiPAttr? (t : LLVM2Lean.IR.Ty) (a : LLVM2Lean.IR.ParamAttrs) (n : String) :
    Option LLVM2Lean.IR.ParamAttrs :=
  match LLVM2Lean.Frontend.Elab.abiAttr a.abi n with
  | some abi => if LLVM2Lean.Frontend.Elab.abiAttrTypeOk n t then some { a with abi } else none
  | none => none

/-- **One attribute**, as `Elab.applyParamAttr` reads it, for a value of type `t`. `none`: the
attribute is not related. -/
def pAttr? (t : LLVM2Lean.IR.Ty) (a : LLVM2Lean.IR.ParamAttrs) :
    param_attr → Option LLVM2Lean.IR.ParamAttrs
  | .PARAMATTR_Noundef => some { a with noundef := true }
  | .PARAMATTR_Nonnull => some { a with nonnull := true }
  | .PARAMATTR_Writable => some { a with writable := true }
  | .PARAMATTR_Noalias => some { a with noalias := true }
  | .PARAMATTR_Readonly => some { a with readonly := true }
  | .PARAMATTR_Writeonly => some { a with writeonly := true }
  | .PARAMATTR_Readnone => some { a with readnone := true }
  | .PARAMATTR_Nofree => some { a with nofree := true }
  | .PARAMATTR_Nofreeobj => some { a with nofreeobj := true }
  | .PARAMATTR_Returned => some { a with returned := true }
  | .PARAMATTR_Dead_on_unwind => some { a with deadOnUnwind := true }
  | .PARAMATTR_Dead_on_return none => some { a with deadOnReturn := true, deadOnReturnBytes := none }
  | .PARAMATTR_Dead_on_return (some n) =>
    (paPos n).map fun k => { a with deadOnReturn := true, deadOnReturnBytes := some k }
  | .PARAMATTR_Nocapture => some { a with captures := .none }
  | .PARAMATTR_Zeroext => abiPAttr? t a "zeroext"
  | .PARAMATTR_Signext => abiPAttr? t a "signext"
  | .PARAMATTR_Inreg => abiPAttr? t a "inreg"
  | .PARAMATTR_Nest => abiPAttr? t a "nest"
  | .PARAMATTR_Swiftself => abiPAttr? t a "swiftself"
  | .PARAMATTR_Swiftasync => abiPAttr? t a "swiftasync"
  | .PARAMATTR_Align n => (paNat n).map fun k => { a with align := some k }
  | .PARAMATTR_Dereferenceable n => (paPos n).map fun k => { a with deref := k }
  | .PARAMATTR_Dereferenceable_or_null n => (paPos n).map fun k => { a with derefOrNull := k }
  | .PARAMATTR_Alignstack n => (paNat n).map fun k => { a with abi := { a.abi with alignstack := some k } }
  | .PARAMATTR_Captures (o, r) =>
    if r.isEmpty then
      (o.mapM captureComp?).map fun cs => { a with captures := LLVM2Lean.Frontend.Elab.captureJoin cs }
    else none
  | .PARAMATTR_Range (.TYPE_I sz) lo hi =>
    let w := sz.toNat
    if intWidth? t = some w then
      let l := LLVM2Lean.Frontend.Elab.unsignedRep w (paInt lo)
      let h := LLVM2Lean.Frontend.Elab.unsignedRep w (paInt hi)
      if l = h then
        if l = 0 then some { a with range := none, rangeEmpty := true } else none
      else some { a with range := some (l, h), rangeEmpty := false }
    else none
  | .PARAMATTR_Initializes rs =>
    let rs := rs.map fun (lo, hi) => (paInt lo, paInt hi)
    if initializesOk rs then some { a with initializes := rs } else none
  | .PARAMATTR_Nofpclass mask =>
    match fpFormat? t with
    | some f =>
      if 0 < mask.toInt ∧ mask.toInt ≤ 1023 then
        some { a with nofpclass := some (f, BitVec.ofNat 10 mask.toInt.toNat) }
      else none
    | none => none
  | _ => none

/-- The kinds of a list are distinct (one attribute per kind, as LLVM2Lean's parser keeps them). -/
def paKindsNodup (l : List param_attr) : Bool := decide (l.map paKind).Nodup

/-- The address-space condition of `Elab.elabParamAttrs`: a pointer of a space other than 0 has
none of `spaceZeroAttrs`. -/
def paSpaceOk (t : LLVM2Lean.IR.Ty) (a : LLVM2Lean.IR.ParamAttrs) : Bool :=
  !(t.ptrSpace != 0 && LLVM2Lean.Frontend.Elab.spaceZeroAttrs a)

/-- **The checker of `PAttrRel`.** -/
def pAttrs? (t : LLVM2Lean.IR.Ty) (l : List param_attr) (a : LLVM2Lean.IR.ParamAttrs) : Bool :=
  paKindsNodup l && decide (l.foldlM (pAttr? t) {} = some a) && paSpaceOk t a

/-- **Attributes of one value.** `PAttrRel t l a`: the Vellvm list `l`, on a value of LLVM2Lean
type `t`, is the record `a`. It holds when the kinds are distinct, the elaborator's fold of `l` is
`a`, and the address-space condition holds. -/
def PAttrRel (t : LLVM2Lean.IR.Ty) (l : List param_attr) (a : LLVM2Lean.IR.ParamAttrs) : Prop :=
  pAttrs? t l a = true

instance (t l a) : Decidable (PAttrRel t l a) := inferInstanceAs (Decidable (_ = true))

/-- No attribute is the empty record. -/
theorem PAttrRel.nil (t : LLVM2Lean.IR.Ty) : PAttrRel t [] {} := by
  simp [PAttrRel, pAttrs?, paKindsNodup, paSpaceOk, LLVM2Lean.Frontend.Elab.spaceZeroAttrs]

/-- An empty Vellvm list is related only to the empty record. -/
theorem PAttrRel.nil_eq {t : LLVM2Lean.IR.Ty} {a : LLVM2Lean.IR.ParamAttrs} (h : PAttrRel t [] a) :
    a = {} := by
  simp only [PAttrRel, pAttrs?, Bool.and_eq_true, List.foldlM_nil, Option.pure_def] at h
  exact (Option.some.inj (of_decide_eq_true h.1.2)).symm

/-- **A merged list.** Vellvm's `resolve_module_refs` appends the callee's attributes to each
argument's and to the call's return attributes (`merge_callee_attrs`,
`Vellvm/Syntax/ModuleRefs.lean:100-122`). LLVM2Lean keeps the call site's (`site`) and the callee's
(`callee`) apart. `PSplitRel t l site callee`: `l` is a list related to `site` followed by a list
related to `callee`. -/
def PSplitRel (t : LLVM2Lean.IR.Ty) (l : List param_attr) (site callee : LLVM2Lean.IR.ParamAttrs) :
    Prop :=
  ∃ s c, l = s ++ c ∧ PAttrRel t s site ∧ PAttrRel t c callee

/-- An empty Vellvm list splits only into two empty records. -/
theorem PSplitRel.nil_eq {t : LLVM2Lean.IR.Ty} {site callee : LLVM2Lean.IR.ParamAttrs}
    (h : PSplitRel t [] site callee) : site = {} ∧ callee = {} := by
  obtain ⟨s, c, hl, h1, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl.symm
  exact ⟨h1.nil_eq, h2.nil_eq⟩

/-- The checker of `PSplitRel`: every split point. -/
def pSplit? (t : LLVM2Lean.IR.Ty) (l : List param_attr) (site callee : LLVM2Lean.IR.ParamAttrs) :
    Bool :=
  (List.range (l.length + 1)).any fun k => pAttrs? t (l.take k) site && pAttrs? t (l.drop k) callee

theorem pSplit?_sound {t l site callee} (h : pSplit? t l site callee = true) :
    PSplitRel t l site callee := by
  simp only [pSplit?, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨k, -, h1, h2⟩ := h
  exact ⟨_, _, (List.take_append_drop k l).symm, h1, h2⟩

theorem pSplit?_complete {t l site callee} (h : PSplitRel t l site callee) :
    pSplit? t l site callee = true := by
  obtain ⟨s, c, rfl, h1, h2⟩ := h
  unfold pSplit?
  rw [List.any_eq_true]
  refine ⟨s.length, List.mem_range.2 (by simp; omega), ?_⟩
  rw [List.take_left, List.drop_left]
  exact Bool.and_eq_true_iff.2 ⟨h1, h2⟩

/-- **The parameter attributes of a function or a declaration.** For each parameter `i` of type
`ts[i]`, Vellvm's list `ls[i]` is LLVM2Lean's record `as[i]` (a missing entry is no attribute on
either side), and neither side has more entries than parameters. -/
def ParamsAttrRel (ts : List LLVM2Lean.IR.Ty) (ls : List (List param_attr))
    (as : List LLVM2Lean.IR.ParamAttrs) : Prop :=
  (∀ (i : Nat) (t : LLVM2Lean.IR.Ty), ts[i]? = some t → PAttrRel t (ls.getD i []) (as.getD i {})) ∧
  ls.length ≤ ts.length ∧ as.length ≤ ts.length

/-- The checker of `ParamsAttrRel`. -/
def paramsAttrs? (ts : List LLVM2Lean.IR.Ty) (ls : List (List param_attr))
    (as : List LLVM2Lean.IR.ParamAttrs) : Bool :=
  ts.zipIdx.all (fun (t, i) => pAttrs? t (ls.getD i []) (as.getD i {})) &&
  decide (ls.length ≤ ts.length) && decide (as.length ≤ ts.length)

theorem paramsAttrs?_iff {ts ls as} : paramsAttrs? ts ls as = true ↔ ParamsAttrRel ts ls as := by
  simp only [paramsAttrs?, ParamsAttrRel, PAttrRel, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i t hi
    exact h (t, i) (List.mem_zipIdx_iff_getElem?.2 hi)
  · rintro h ⟨t, i⟩ hm
    exact h i t (List.mem_zipIdx_iff_getElem?.1 hm)

/-- No Vellvm attribute on any parameter: no LLVM2Lean attribute either. -/
theorem ParamsAttrRel.all_empty {ts ls as} (h : ParamsAttrRel ts ls as)
    (hl : ls.all List.isEmpty = true) : as.all (· = {}) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hit : i < ts.length := Nat.lt_of_lt_of_le hi h.2.2
  have hr := h.1 i ts[i] (List.getElem?_eq_getElem hit)
  have hli : ls.getD i [] = [] := by
    rw [List.getD_eq_getElem?_getD]
    cases hx : ls[i]? with
    | none => rfl
    | some x =>
      simp only [List.all_eq_true] at hl
      simpa using hl x (List.mem_of_getElem? hx)
  rw [hli, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hr
  exact PAttrRel.nil_eq hr

end Equiv.Corr
