import Equiv.Corr.FragmentF3

/-!
# The call-site condition of a memory intrinsic

`memIntrCallOk` is the explicit Boolean side condition under which the call-site simulation of
`llvm.memset`/`llvm.memcpy`/`llvm.memmove` (`Equiv.Sim.MemIntrSite`) holds, on Vellvm's lowered
instruction (`instr_id × instr dtyp`, the form `InF3D` and `CodeSim3` see):

* the callee is a global name `@s` that `memIntr?` maps to an LLVM2Lean intrinsic;
* the call returns `void` into an `IVoid` id, has no operand bundle, and exactly four arguments;
* the last argument (`isvolatile`) is the literal `i1 false` or `i1 0` (the same literals as
  `FragmentX.libArgsOk`'s `falseLit`). The site lemmas fix LLVM2Lean's value of it at
  `.int 1 (.val 0)` (`memsetExec_run`, `copyExec_run`) through their `hev` premise; relating it to
  this literal is the operand relation's job at the dispatch, not this condition's;
* every argument attribute is `immarg` (`memIntrAttrOk`, which Vellvm merges in from the
  declaration and which has no run-time meaning on either side): in particular no `noalias`, which
  would set LLVM2Lean's `tagged` and leave `St.accessFree`, and no `initializes(...)`;
* the call's annotations are `notail` markers only (`memIntrAnnOk`; none at all is admitted, and
  Corr relates it to `TailKind.none`; a `tail` memory intrinsic hides the caller's frame in
  LLVM2Lean, `beginCall`): in particular no `memory(...)` function attribute, which would push a restricted
  activation and leave `St.accessFree`, and no return attribute.

Vellvm's side needs the same: `VRun_intr_to_event` and `VRun_call_post` take empty argument,
function and return attributes, and argument attributes that `apply_attrs` leaves alone
(`immarg`, `Sim.VIntr.apply_attrs_immarg`). The rule admits (`immarg`, `i1 0`); `tail` stays out.

`memIntrCallOk_parts` unpacks it into the site lemmas' premises `hpa`, `hfa`, `hra` and the tail
kind `.none ∨ .notail`; `hmd` (no `!range`) is not part of it.

`memIntrCallsOkD q` asks it of every call of a memory intrinsic in the lowered program `q`. It is
**not** derived from F4's deciders: the implication
(`InF4L … → memIntrCallsOkD`) is not available. The call-site lemma takes
`memIntrCallOk` as a premise under this name, and the corpus pairs discharge it by `decide`.
-/

namespace Equiv.Corr
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst

/-- A call annotation the call-site lemma admits: `notail` only. A `tail`/`musttail` memory
intrinsic runs in LLVM2Lean with the caller's stack hidden (`beginCall`'s `hideFrame`,
`LangRef c46feed:14193-14200`), which Vellvm does not model: a separate case, not this lemma's. -/
def memIntrAnnOk : annotation dtyp → Bool
  | ANN_tail Notail => true
  | _ => false

/-- The only argument attribute admitted on a memory-intrinsic call: `immarg`, which Vellvm merges
in from the declaration (`libDecls`' `isvolatile`) and which neither side gives a run-time meaning:
Vellvm's `apply_attrs` is the identity on it (`Sim.VIntr.apply_attrs_immarg`), and LLVM2Lean's
`ParamAttrs` has no field for it. Same as `FragmentF4.immargD` (kept apart so that both can be imported). -/
def memIntrAttrOk : param_attr → Bool
  | PARAMATTR_Immarg => true
  | _ => false

/-- The literal `false` on `exp dtyp`: `EXP_Bool false` or `EXP_Integer 0` (`FragmentX.falseLit`;
`FragmentF4.falseLitD`). -/
def memIntrFalseLit : exp dtyp → Bool
  | EXP_Bool b => !b
  | EXP_Integer x => Equiv.FragX.litInt x == 0
  | _ => false

/-- The `isvolatile` argument is the literal `i1 false` (or `i1 0`), with `immarg` attributes only. -/
def volFalseArg : (dtyp × exp dtyp) × List param_attr → Bool
  | ((.DTYPE_Base (.DTYPE_I .xH), e), as) => memIntrFalseLit e && as.all memIntrAttrOk
  | _ => false

/-- **The call-site condition of a memory intrinsic** (module docstring). -/
def memIntrCallOk : instr_id × instr dtyp → Bool
  | (IVoid _, INSTR_Call (.DTYPE_Base .DTYPE_Void, EXP_Ident (ID_Global (Name s))) args anns obs) =>
      (memIntr? s).isSome && obs.isEmpty && args.length == 4
      && (args.getLast?.map volFalseArg).getD false
      && args.all (fun (_, attrs) => attrs.all memIntrAttrOk)
      && anns.all memIntrAnnOk
  | _ => false

/-- The instruction is a call of a memory intrinsic (`memIntr?`), whatever its shape. -/
def isMemIntrCall : instr dtyp → Bool
  | INSTR_Call (_, EXP_Ident (ID_Global (Name s))) _ _ _ => (memIntr? s).isSome
  | _ => false

/-- **Every call of a memory intrinsic** in the lowered program `q` satisfies `memIntrCallOk`. -/
def memIntrCallsOkD (q : VProg) : Bool :=
  q.m_definitions.all fun d => d.df_instrs.blks.all fun b =>
    b.blk_code.all fun (i, _) => !isMemIntrCall i.2 || memIntrCallOk i

/-! ### What `memIntrCallOk` gives the call-site lemma

The site lemmas (`Sim.MemIntrSite`) take `memIntrCallOk`'s pieces unpacked: `hpa` (argument
attributes), `hfa`/`hra` (no function or return attribute), and on LLVM2Lean's side the tail kind
`tk = .none ∨ tk = .notail`, which Corr's `tailTr (find_option ann_tail anns) = c.tail` gives from
`anns.all memIntrAnnOk` (`memIntrAnnOk_tailTr`). The metadata premise `hmd` and the volatile
argument's LLVM2Lean value are not part of `memIntrCallOk`: they come from the instruction's own
relation (`CallRel`) and its operands. -/

theorem memIntrAnnOk_fun {anns : List (annotation dtyp)} (h : anns.all memIntrAnnOk = true) :
    ann_fun_attributes anns = [] := by
  induction anns with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, hs⟩ := h
    match a, ha with
    | ANN_tail Notail, _ => simpa [ann_fun_attributes, ann_fun_attribute] using ih hs

theorem memIntrAnnOk_ret {anns : List (annotation dtyp)} (h : anns.all memIntrAnnOk = true) :
    (ann_ret_attributes anns).isEmpty = true := by
  induction anns with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, hs⟩ := h
    match a, ha with
    | ANN_tail Notail, _ => simpa [ann_ret_attributes, ann_ret_attribute] using ih hs

/-- The tail kind Corr relates to a call whose annotations pass `memIntrAnnOk` is `.none` (no
annotation) or `.notail`. -/
theorem memIntrAnnOk_tailTr {anns : List (annotation dtyp)} (h : anns.all memIntrAnnOk = true) :
    tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) = .none ∨
      tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) = .notail := by
  cases anns with
  | nil => exact .inl rfl
  | cons a as =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    match a, h.1 with
    | ANN_tail Notail, _ => exact .inr rfl

/-- **`memIntrCallOk` unpacked** into the call-site lemma's premises. -/
theorem memIntrCallOk_parts {n : int_ast} {dt : dtyp} {fn : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)}
    (h : memIntrCallOk (IVoid n, INSTR_Call (dt, fn) args anns obs) = true) :
    args.all (fun p => p.2.all memIntrAttrOk) = true ∧ ann_fun_attributes anns = [] ∧
      (ann_ret_attributes anns).isEmpty = true ∧
      (tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) = .none ∨
        tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) = .notail) := by
  unfold memIntrCallOk at h
  split at h
  · rename_i hm
    simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at hm
    obtain ⟨-, ⟨-, -⟩, rfl, rfl, -⟩ := hm
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, hpa⟩, han⟩ := h
    exact ⟨hpa, memIntrAnnOk_fun han, memIntrAnnOk_ret han, memIntrAnnOk_tailTr han⟩
  · cases h

/-- An `immarg`-only list relates to a record only when it is empty: `pAttr?` drops `immarg`
(the same as `Sim.HeapDeclF4.pAttrRel_immarg` for `immargD`). -/
theorem PAttrRel.immarg_eq {t : LLVM2Lean.IR.Ty} {l : List param_attr} {a : LLVM2Lean.IR.ParamAttrs}
    (h : PAttrRel t l a) (hl : l.all memIntrAttrOk = true) : a = {} := by
  cases l with
  | nil => exact PAttrRel.nil_eq h
  | cons x l =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    cases x <;> simp [memIntrAttrOk] at hl
    simp [PAttrRel, pAttrs?, pAttr?] at h

/-- An `immarg`-only list splits only into two empty records (`PSplitRel.nil_eq` for a call whose
declaration carries `immarg`, which `merge_callee_attrs` copies to the call). -/
theorem PSplitRel.immarg_eq {t : LLVM2Lean.IR.Ty} {l : List param_attr}
    {site callee : LLVM2Lean.IR.ParamAttrs} (h : PSplitRel t l site callee)
    (hl : l.all memIntrAttrOk = true) : site = {} ∧ callee = {} := by
  obtain ⟨s, c, rfl, h1, h2⟩ := h
  simp only [List.all_append, Bool.and_eq_true] at hl
  exact ⟨h1.immarg_eq hl.1, h2.immarg_eq hl.2⟩

end Equiv.Corr
