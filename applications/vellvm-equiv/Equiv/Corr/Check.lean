import Equiv.Corr.Defs

/-!
# The checker `corr?` of `Corr`

`corr? p m : Except String Unit` infers a witness for each function (`inferWit`: the Vellvm block id
of each label, from the entry and the terminators' targets, and the scopes, from the immediate
dominators), then checks every clause of `CorrWith` with that witness (`corrWith?`). An error names
the function, the label and the clause that failed.

The leaves (`opd?`, `expInst?`, `code?`, `term?`, …) are Boolean functions by structural recursion;
the kernel evaluates them on module literals (`decide +kernel`). Soundness is in
`Equiv/Corr/Sound.lean`; the inference needs none: whatever witness it
produces, `corrWith?` validates it.
-/

namespace Equiv.Corr

open Equiv.Bridge (tyRel?)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

/-! ## Operands and instructions -/

/-- The checker of `ZeroConst`. -/
def zeroConst? (t : LLVM2Lean.IR.Ty) : LLVM2Lean.IR.Const → Bool
  | .zero t' => decide (t' = t)
  | .int w k => decide (t = .int w) && decide (k = 0)
  | .null as => decide (t = .ptr as)
  | _ => false

mutual
/-- The checker of `ConstRel`. -/
def const? (m : LLVM2Lean.IR.Module) (dt : dtyp) : VExp → LLVM2Lean.IR.Const → Bool
  | .EXP_Integer x, .int w k =>
    match dt with
    | .DTYPE_Base (.DTYPE_I sz) => decide (w = sz.toNat) && decide (k = litBV w x)
    | _ => false
  | .EXP_Bool b, .int w k =>
    decide (dt = .DTYPE_Base (.DTYPE_I .xH)) && decide (w = 1) &&
      decide (k = if b then 1 else 0)
  | .EXP_Undef, .undef t => tyRel? dt t
  | .EXP_Poison, .poison t => tyRel? dt t
  | .EXP_Zero_initializer, c =>
    match Equiv.Bridge.toTy? dt with
    | some t => zeroConst? t c
    | none => false
  | .EXP_Null, .null as => decide (dt = .DTYPE_Base .DTYPE_Pointer) && decide (as = 0)
  | .EXP_Float fs, .cast .bitcast fl (.int w) (.fp f) (.int w' k) =>
    match dt with
    | .DTYPE_Base (.DTYPE_FP v) =>
      decide (fpArith? v = some f) && decide (fl = {}) && decide (w = f.width) &&
        decide (w' = f.width) && decide (fpLit? v fs = some k.toNat)
    | _ => false
  | .EXP_Ident (.ID_Global (.Name s)), .func f =>
    decide (dt = .DTYPE_Base .DTYPE_Pointer) &&
      match m.funcs[f]? with
      | some fn => decide (string.ofString fn.name = s)
      | none => false
  | .EXP_Ident (.ID_Global (.Name s)), .global g as =>
    decide (dt = .DTYPE_Base .DTYPE_Pointer) && decide (as = 0) &&
      match m.globals[g]? with
      | some gl => decide (string.ofString gl.name = s)
      | none => false
  | .EXP_Ident (.ID_Global (.Name s)), .extern d =>
    decide (dt = .DTYPE_Base .DTYPE_Pointer) &&
      (Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s).isNone &&
      match m.decls[d]? with
      | some dc => decide (string.ofString dc.name = s)
      | none => false
  | .EXP_Struct fs, .struct false cs =>
    decide (dt = .DTYPE_Struct false (fs.map Prod.fst)) && consts? m fs cs
  | .EXP_Packed_struct fs, .struct true cs =>
    decide (dt = .DTYPE_Struct true (fs.map Prod.fst)) && consts? m fs cs
  | .EXP_Array es, .arr t cs =>
    match dt with
    | .DTYPE_Array false n de =>
      tyRel? de t && es.all (fun x => decide (x.1 = de)) && !es.isEmpty &&
        decide (n.toNat = es.length) && consts? m es cs
    | _ => false
  | .EXP_Cstring es, .arr t cs =>
    match dt with
    | .DTYPE_Array false n de =>
      tyRel? de t && es.all (fun x => decide (x.1 = de)) && decide (n.toNat = es.length) &&
        consts? m es cs
    | _ => false
  | .EXP_Vector es, .vec t cs =>
    match dt with
    | .DTYPE_Array true n de =>
      tyRel? de t && es.all (fun x => decide (x.1 = de)) && decide (n.toNat = es.length) &&
        consts? m es cs
    | _ => false
  | .EXP_Splat (de, e), .vec t cs =>
    match dt with
    | .DTYPE_Array true n de' =>
      decide (de' = de) && tyRel? de t && decide (n.toNat = cs.length) && !cs.isEmpty &&
        cs.all (fun c => const? m de e c)
    | _ => false
  | _, _ => false

/-- The checker of `ConstsRel`. -/
def consts? (m : LLVM2Lean.IR.Module) : List (dtyp × VExp) → List LLVM2Lean.IR.Const → Bool
  | [], [] => true
  | (dt, e) :: es, c :: cs => const? m dt e c && consts? m es cs
  | _, _ => false
end

/-- The checker of `OpdRel`. -/
def opd? (m : LLVM2Lean.IR.Module) (sc : Scope) (dt : dtyp) : VExp → LLVM2Lean.IR.Opd → Bool
  | .EXP_Ident (.ID_Local x), .loc lvl => decide (sc[lvl]? = some (some x))
  | e, .const c => const? m dt e c
  | _, _ => false

/-- The checker of `MaskLane`. -/
def maskLane? : dtyp × VExp → Option Nat → Bool
  | (dt, .EXP_Integer x), some k =>
    decide (dt = .DTYPE_Base (.DTYPE_I 32)) && decide (litInt x = (k : Int)) && decide (k < 2 ^ 32)
  | (dt, .EXP_Undef), none => decide (dt = .DTYPE_Base (.DTYPE_I 32))
  | (dt, .EXP_Poison), none => decide (dt = .DTYPE_Base (.DTYPE_I 32))
  | _, _ => false

/-- The checker of `MaskLanes`. -/
def maskLanes? : List (dtyp × VExp) → List (Option Nat) → Bool
  | [], [] => true
  | x :: xs, k :: ks => maskLane? x k && maskLanes? xs ks
  | _, _ => false

/-- The checker of `MaskRel`. -/
def mask? (dt : dtyp) (e : VExp) (mask : List (Option Nat)) : Bool :=
  match dt with
  | .DTYPE_Array true n de =>
    decide (de = .DTYPE_Base (.DTYPE_I 32)) &&
    match e with
    | .EXP_Vector es => decide (n.toNat = es.length) && maskLanes? es mask
    | .EXP_Zero_initializer => decide (mask = List.replicate n.toNat (some 0))
    | .EXP_Undef | .EXP_Poison => decide (mask = List.replicate n.toNat none)
    | .EXP_Splat x =>
      match mask with
      | k :: _ => maskLane? x k && decide (mask = List.replicate n.toNat k)
      | [] => false
    | _ => false
  | _ => false

/-- The checker of `GepIdxsRel`. -/
def gepIdxs? (m : LLVM2Lean.IR.Module) (sc : Scope) :
    List (dtyp × VExp) → List (Nat × LLVM2Lean.IR.Opd) → Bool
  | [], [] => true
  | (dt, e) :: es, (w, o) :: os =>
    match dt with
    | .DTYPE_Base (.DTYPE_I sz) => decide (w = sz.toNat) && opd? m sc dt e o && gepIdxs? m sc es os
    | _ => false
  | _, _ => false

/-- The checker of `ExpInstRel`'s floating-point constructors (F5), but `bitcastF`. -/
def fexpInst? (m : LLVM2Lean.IR.Module) (sc : Scope) : VExp → LLVM2Lean.IR.Inst → Bool
  | .OP_FBinop fop fm dt e1 e2, .fbin op fl f a b cs =>
    match dt with
    | .DTYPE_Base (.DTYPE_FP v) =>
      decide (fbinopTr fop = some op) && decide (fpArith? v = some f) && fmfOk fm &&
        decide (fl = fmfTr fm) && (fm.contains .Contract || cs.isEmpty) &&
        opd? m sc dt e1 a && opd? m sc dt e2 b
    | _ => false
  | .OP_Fneg fm (dt, e), .fneg fl f a =>
    match dt with
    | .DTYPE_Base (.DTYPE_FP v) =>
      decide (fpArith? v = some f) && fmfOk fm && decide (fl = fmfTr fm) && opd? m sc dt e a
    | _ => false
  | .OP_FCmp c fm dt e1 e2, .fcmp pred fl f a b =>
    match dt with
    | .DTYPE_Base (.DTYPE_FP v) =>
      decide (pred = fcmpTr c) && decide (fpArith? v = some f) && fcmpFmfOk fm &&
        decide (fl = fcmpFmfTr fm) && opd? m sc dt e1 a && opd? m sc dt e2 b
    | _ => false
  | .OP_Conversion (.CONV_Pure c) dfrom e dto, .fcast op fl nneg src dst a =>
    match c with
    | .Fpext fs =>
      decide (dfrom = .DTYPE_Base (.DTYPE_FP .FP_float)) &&
        decide (dto = .DTYPE_Base (.DTYPE_FP .FP_double)) && fmfOk fs && decide (op = .fpext) &&
        decide (fl = fmfTr fs) && decide (nneg = false) && decide (src = .fp .float) &&
        decide (dst = .fp .double) && opd? m sc dfrom e a
    | .Fptrunc fs =>
      decide (dfrom = .DTYPE_Base (.DTYPE_FP .FP_double)) &&
        decide (dto = .DTYPE_Base (.DTYPE_FP .FP_float)) && fmfOk fs &&
        !fs.contains .Contract && decide (op = .fptrunc) && decide (fl = fmfTr fs) &&
        decide (nneg = false) && decide (src = .fp .double) && decide (dst = .fp .float) &&
        opd? m sc dfrom e a
    | c =>
      match dfrom, dto with
      | .DTYPE_Base (.DTYPE_FP v), .DTYPE_Base (.DTYPE_I sz) =>
        decide (fptoiTr c = some op) && decide ((fpArith? v).map .fp = some src) &&
          decide (fl = {}) && decide (nneg = false) && decide (dst = .int sz.toNat) &&
          opd? m sc dfrom e a
      | .DTYPE_Base (.DTYPE_I sz), .DTYPE_Base (.DTYPE_FP v) =>
        decide (itofpTr c = some (op, nneg)) && decide ((fpArith? v).map .fp = some dst) &&
          decide (fl = {}) && decide (src = .int sz.toNat) && opd? m sc dfrom e a
      | _, _ => false
  | _, _ => false

/-- The checker of `ExpInstRel`. -/
def expInst? (m : LLVM2Lean.IR.Module) (sc : Scope) : VExp → LLVM2Lean.IR.Inst → Bool
  | .OP_IBinop iop dt e1 e2, .bin op fl w a b lanes =>
    match dt with
    | .DTYPE_Base (.DTYPE_I sz) =>
      decide (op = (ibinopTr iop).1) && decide (fl = (ibinopTr iop).2) && decide (w = sz.toNat) &&
        decide (lanes = none) && opd? m sc dt e1 a && opd? m sc dt e2 b
    | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) =>
      decide (op = (ibinopTr iop).1) && decide (fl = (ibinopTr iop).2) && decide (w = sz.toNat) &&
        decide (lanes = some n.toNat) && opd? m sc dt e1 a && opd? m sc dt e2 b
    | _ => false
  | .OP_ICmp ss cmp dt e1 e2, .icmp pred ss' t a b =>
    decide (pred = icmpTr cmp) && decide (ss' = ss) && tyRel? dt t &&
      opd? m sc dt e1 a && opd? m sc dt e2 b
  | .OP_Conversion conv dfrom e dto, .cast op fl src dst a =>
    (decide (convTr conv = some (op, fl)) && tyRel? dfrom src && tyRel? dto dst && opd? m sc dfrom e a) ||
      (decide (conv = .CONV_Bitcast) && fpBitcast dfrom dto && decide (op = .bitcast) &&
        decide (fl = {}) && tyRel? dfrom src && tyRel? dto dst && opd? m sc dfrom e a)
  | .OP_Select fm (dc, c) (dt1, e1) (dt2, e2), .select ct t c' a b =>
    decide (fm = []) && decide (dt2 = dt1) && tyRel? dc ct && tyRel? dt1 t &&
      opd? m sc dc c c' && opd? m sc dt1 e1 a && opd? m sc dt1 e2 b
  | .OP_Freeze (dt, e), .freeze t a => tyRel? dt t && opd? m sc dt e a
  | .OP_ExtractValue (dt, e) idxs, .extractValue t a is =>
    tyRel? dt t && opd? m sc dt e a && decide (idxs.map litInt = is.map Int.ofNat)
  | .OP_InsertValue (dt, e) (det, v) idxs, .insertValue t a et x is =>
    tyRel? dt t && tyRel? det et && opd? m sc dt e a && opd? m sc det v x &&
      decide (idxs.map litInt = is.map Int.ofNat)
  | .OP_ExtractElement (dt, v) (di, i), .extractElement t a iw ix =>
    match di with
    | .DTYPE_Base (.DTYPE_I isz) =>
      decide (iw = isz.toNat) && tyRel? dt t && opd? m sc dt v a && opd? m sc di i ix
    | _ => false
  | .OP_InsertElement (dt, v) (dte, e) (di, i), .insertElement t a x iw ix =>
    match di, t with
    | .DTYPE_Base (.DTYPE_I isz), .vec _ et =>
      decide (iw = isz.toNat) && tyRel? dt t && tyRel? dte et && opd? m sc dt v a &&
        opd? m sc dte e x && opd? m sc di i ix
    | _, _ => false
  | .OP_ShuffleVector (dt1, e1) (dt2, e2) (dm, em), .shuffleVector t a b mask =>
    decide (dt2 = dt1) && tyRel? dt1 t && opd? m sc dt1 e1 a && opd? m sc dt1 e2 b &&
      mask? dm em mask
  | .OP_GetElementPtr fl dt (dp, e) idxs, .gep fl' t b is as =>
    decide (fl' = gepTr fl) && decide (dp = .DTYPE_Base .DTYPE_Pointer) && decide (as = 0) &&
      tyRel? dt t && opd? m sc dp e b && gepIdxs? m sc idxs is
  | e, i => fexpInst? m sc e i

/-- The checker of `ArgsRel`. -/
def args? (m : LLVM2Lean.IR.Module) (sc : Scope) (cps : List LLVM2Lean.IR.ParamAttrs) :
    List ((dtyp × VExp) × List Vellvm.Syntax.LLVMAst.param_attr) → List LLVM2Lean.IR.Arg → Bool
  | [], [] => true
  | ((dt, e), pas) :: rest, a :: as =>
    pSplit? a.ty pas a.attrs (cps.headD {}) && !a.attrs.noalias && tyRel? dt a.ty &&
      opd? m sc dt e a.val && args? m sc cps.tail rest as
  | _, _ => false

/-- The checker of `CalleeRel`. -/
def callee? (m : LLVM2Lean.IR.Module) (s : string) : LLVM2Lean.IR.Callee → Bool
  | .defined f =>
    match m.funcs[f]? with
    | some fn => decide (string.ofString fn.name = s)
    | none => false
  | .external d =>
    match m.decls[d]? with
    | some dc => decide (string.ofString dc.name = s)
    | none => false
  | .intrinsic i => decide (memIntr? s = some i)
  | _ => false

/-- The checker of `CallTyRel`. -/
def callTy? (dt : dtyp) (c : LLVM2Lean.IR.Call) : Bool :=
  if c.fty.varargs then
    (match c.callee with
     | .external _ => true
     | _ => false) && decide (dt = .DTYPE_Base .DTYPE_Pointer) &&
      decide (c.fty.params.length ≤ c.args.length) &&
      decide ((c.args.take c.fty.params.length).map (·.ty) = c.fty.params)
  else tyRel? dt c.fty.ret && decide (c.fty.params = c.args.map (·.ty))

/-- The checker of `CallRel`. -/
def call? (m : LLVM2Lean.IR.Module) (sc : Scope) (md : VMd) (dt : dtyp) (f : VExp)
    (args : List ((dtyp × VExp) × List Vellvm.Syntax.LLVMAst.param_attr))
    (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp))
    (obs : List (Vellvm.Syntax.LLVMAst.operand_bundle dtyp)) (c : LLVM2Lean.IR.Call) : Bool :=
  match f with
  | .EXP_Ident (.ID_Global (.Name s)) =>
    callNameOk s c.callee &&
    callee? m s c.callee &&
    callTy? dt c &&
    args? m sc (calleeAttrs m c.callee).1 args c.args && obs.isEmpty &&
    decide (Vellvm.Syntax.LLVMAst.anns_cconv anns = .CC_Ccc) && decide (c.cc = none) &&
    fnAttrs? (callSite c) false (Vellvm.Syntax.LLVMAst.ann_fun_attributes anns) c.attrs &&
    pSplit? c.fty.ret (Vellvm.Syntax.LLVMAst.ann_ret_attributes anns) c.retAttrs
      (calleeAttrs m c.callee).2 &&
    (Vellvm.Syntax.LLVMAst.metadata_range md).isNone && decide (c.md = {}) &&
    decide (tailTr (Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_tail anns) = c.tail)
  | _ => false

/-- The checker of `AlignRel`. -/
def align? (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)) (dflts : List Nat) (a : Nat) : Bool :=
  match Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align anns with
  | some x => decide (litInt x = (a : Int))
  | none => dflts.contains a

/-- The checker of `CountRel`. -/
def count? (m : LLVM2Lean.IR.Module) (sc : Scope) :
    Option (dtyp × VExp) → Nat → LLVM2Lean.IR.Opd → Bool
  | none, cw, o =>
    decide (cw = 32) &&
      match o with
      | .const (.int w k) => decide (w = 32) && decide (k = 1#w)
      | _ => false
  | some (dt, e), cw, o =>
    match dt with
    | .DTYPE_Base (.DTYPE_I sz) => decide (cw = sz.toNat) && opd? m sc dt e o
    | _ => false

/-- The checker of `InstRel`. -/
def inst? (m : LLVM2Lean.IR.Module) (sc : Scope) :
    Vellvm.Syntax.LLVMAst.instr_id → VInstr → VMd → LLVM2Lean.IR.Inst → Bool
  | .IId _, .INSTR_Op e, _, i => expInst? m sc e i
  | _, .INSTR_Call (dt, f) args anns obs, md, .call c => call? m sc md dt f args anns obs c
  | .IId _, .INSTR_Alloca dt anns, _, .alloca t cw count a dead =>
    tyRel? dt t && allocaAnnsOk anns &&
      count? m sc (Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_num_elements anns) cw
        count &&
      align? anns [t.prefAlign] a && !dead
  | .IId _, .INSTR_Load dt (dp, e) anns, md, .load t p a vol vmd ao sp =>
    decide (dp = .DTYPE_Base .DTYPE_Pointer) && tyRel? dt t && accAnnsOk anns && opd? m sc dp e p &&
      align? anns (accDefaults t) a && loadMdNone md && !vol && decide (vmd = {}) && ao.isNone &&
      decide (sp = {})
  | .IVoid _, .INSTR_Store (dt, v) (dp, e) anns, _, .store t vo p a vol ao sp =>
    decide (dp = .DTYPE_Base .DTYPE_Pointer) && tyRel? dt t && accAnnsOk anns && opd? m sc dt v vo &&
      opd? m sc dp e p && align? anns (accDefaults t) a && !vol && ao.isNone && decide (sp = {})
  | _, _, _, _ => false

/-- The checker of `CodeRel`. -/
def code? (m : LLVM2Lean.IR.Module) (sc : Scope) : VCode → List LLVM2Lean.IR.Inst → Bool
  | [], [] => true
  | ((id, ins), md) :: rest, i :: is => inst? m sc id ins md i && noAliasMd md &&
    code? m (sc ++ [slotOf id]) rest is
  | _, _ => false

/-! ## Control flow -/

/-- The checker of `PhiArgsRel`. -/
def phiArgs? (m : LLVM2Lean.IR.Module) (sc : Scope) (src : BlockId) :
    VPhis → List LLVM2Lean.IR.Opd → Bool
  | [], [] => true
  | ((_, .Phi _ dt ins), _) :: rest, o :: os =>
    (match Vellvm.Utils.Assoc.assoc src ins with
     | some e => opd? m sc dt e o
     | none => false) &&
    ins.all (fun (s, e') => !decide (s = src) || opd? m sc dt e' o) && phiArgs? m sc src rest os
  | _, _ => false

/-- The checker of `JumpRel`. -/
def jump? (m : LLVM2Lean.IR.Module) (bs : List VBlock) (w : FnWit) (sc : Scope) (src tgt : BlockId)
    (j : LLVM2Lean.IR.Jump) : Bool :=
  decide (0 < j.target) && decide (w.labels[j.target]? = some tgt) &&
    match findBlock tgt bs with
    | some b => phiArgs? m sc src b.blk_phis j.args
    | none => false

/-- The checker of `CasesRel`, at a width `w` that the caller has checked to be `sz.toNat`. -/
def cases? (m : LLVM2Lean.IR.Module) (bs : List VBlock) (wt : FnWit) (sc : Scope) (src : BlockId)
    (sz : positive) (w : Nat) :
    List (Vellvm.Syntax.LLVMAst.tint_literal × BlockId) → List (BitVec w × LLVM2Lean.IR.Jump) → Bool
  | [], [] => true
  | (.TInt_Literal sz' x, tgt) :: rest, (k, j) :: cs =>
    decide (sz' = sz) && decide (k = litBV w x) && jump? m bs wt sc src tgt j &&
      cases? m bs wt sc src sz w rest cs
  | _, _ => false

/-- The checker of `TermRel`. -/
def term? (m : LLVM2Lean.IR.Module) (bs : List VBlock) (w : FnWit) (sc : Scope) (src : BlockId)
    (ret : LLVM2Lean.IR.Ty) : VTerm → LLVM2Lean.IR.Term → Bool
  | .TERM_Ret (dt, e), .ret (some o) => tyRel? dt ret && opd? m sc dt e o
  | .TERM_Ret_void, .ret none => decide (ret = .void)
  | .TERM_Br (dt, e) b1 b2, .condBr c j1 j2 =>
    decide (dt = .DTYPE_Base (.DTYPE_I .xH)) && opd? m sc dt e c &&
      jump? m bs w sc src b1 j1 && jump? m bs w sc src b2 j2
  | .TERM_Br_1 b, .br j => jump? m bs w sc src b j
  | .TERM_Switch (dt, e) dflt brs, .switch wd c jd cs =>
    match dt with
    | .DTYPE_Base (.DTYPE_I sz) =>
      decide (wd = sz.toNat) && opd? m sc dt e c && jump? m bs w sc src dflt jd &&
        cases? m bs w sc src sz wd brs cs
    | _ => false
  | .TERM_Unreachable, .unreachable => true
  | _, _ => false

/-! ## Blocks, functions, modules -/

/-- The checker of `PhiParamsRel`. -/
def phiParams? : VPhis → List LLVM2Lean.IR.Ty → Bool
  | [], [] => true
  | ((_, .Phi fm dt _), _) :: rest, t :: ts => fm.isEmpty && tyRel? dt t && phiParams? rest ts
  | _, _ => false

/-- A failed clause, with its message. -/
def check (b : Bool) (msg : String) : Except String Unit :=
  if b then .ok () else .error msg

/-- The scope of the first instruction of the block at label `l` (`BlockRel`'s `sc0`), checking the
clauses about the block's head. -/
def head? (w : FnWit) (args : List LocalId) (l : Nat) (vb : VBlock) (b : LLVM2Lean.IR.Block) :
    Except String Scope :=
  if l = 0 then do
    check (decide (b.idom = none) && decide (b.inherit = 0)) "the entry block has a dominator"
    check vb.blk_phis.isEmpty "the entry block has φ-nodes"
    check (decide (b.params.length = args.length)) "the entry block's parameters are not the arguments"
    pure (args.map some)
  else
    match b.idom with
    | none => .error "a block other than the entry has no dominator"
    | some d => do
      check (decide (d < l)) "the immediate dominator does not precede the block"
      match w.scopes[d]? with
      | none => .error "no scope for the immediate dominator"
      | some dsc => do
        check (phiParams? vb.blk_phis b.params) "the parameters are not the φ-nodes"
        pure (dsc.take b.inherit ++ (phiIds vb.blk_phis).map some)

/-- The checker of `BlockRel`. -/
def block? (m : LLVM2Lean.IR.Module) (bs : List VBlock) (w : FnWit) (args : List LocalId)
    (ret : LLVM2Lean.IR.Ty) (l : Nat) (vb : VBlock) (b : LLVM2Lean.IR.Block) : Except String Unit := do
  let sc0 ← head? w args l vb b
  check (decide (b.landing = none)) "a landing pad"
  check (noAliasMd vb.blk_term.2) "alias metadata on the terminator"
  check (code? m sc0 vb.blk_code b.insts) "the instructions differ"
  check (decide (w.scopes[l]? = some (sc0 ++ codeSlots vb.blk_code))) "the witness's scope is wrong"
  check (term? m bs w (sc0 ++ codeSlots vb.blk_code) vb.blk_id ret vb.blk_term.1.2 b.term)
    "the terminators differ"

/-- `block?` on the blocks `bks` from label `l` on. -/
def blocks? (m : LLVM2Lean.IR.Module) (d : VDef) (w : FnWit) (ret : LLVM2Lean.IR.Ty) :
    Nat → List LLVM2Lean.IR.Block → Except String Unit
  | _, [] => .ok ()
  | l, b :: bks => do
    match w.labels[l]? with
    | none => .error s!"label {l}: no Vellvm block id"
    | some bid =>
      match findBlock bid d.df_instrs.blks with
      | none => .error s!"label {l}: no Vellvm block {repr bid}"
      | some vb =>
        match block? m d.df_instrs.blks w d.df_args ret l vb b with
        | .error e => .error s!"label {l} (Vellvm block {repr bid}): {e}"
        | .ok () => blocks? m d w ret (l + 1) bks

/-- The checker of `FuncRel`, with the witness `w`. -/
def func? (m : LLVM2Lean.IR.Module) (w : FnWit) (d : VDef) (fn : LLVM2Lean.IR.Func) :
    Except String Unit := do
  check (decide (d.df_prototype.dc_name = .Name (string.ofString fn.name))) "the names differ"
  check (decide (d.df_args.length = fn.ty.params.length) && decide (fn.ty.varargs = false))
    "the arities differ"
  check (pAttrs? fn.ty.ret d.df_prototype.dc_param_attrs.1 fn.retAttrs)
    "return attributes not related"
  check (paramsAttrs? fn.ty.params d.df_prototype.dc_param_attrs.2 fn.paramAttrs)
    "parameter attributes not related"
  check (defAttrs? d.df_prototype.dc_attrs fn.attrs) "function attributes not related"
  check (decide (Vellvm.Syntax.LLVMAst.anns_cconv d.df_prototype.dc_annotations = .CC_Ccc) &&
      decide (fn.cc = none)) "calling convention (not in this version)"
  check (decide (fn.personality = none) && decide (fn.deadLabels = 0))
    "personality or address-taken dead blocks (not in this version)"
  check (decide (w.labels.length = fn.blocks.size) && decide (w.scopes.length = fn.blocks.size))
    "the witness has the wrong size"
  check (decide (w.labels[0]? = some d.df_instrs.init)) "the entry block is not label 0"
  check (decide w.labels.Nodup) "two labels for one Vellvm block"
  check (decide (d.df_args ++ d.df_instrs.blks.flatMap blockDefs).Nodup) "not in SSA form"
  check (decide (PhisWf d.df_instrs.blks)) "a φ-node's entries are not the block's predecessors"
  blocks? m d w fn.ty.ret 0 fn.blocks.toList

/-- The checker of `Forall3 (fun d fn w => FuncRel m w d fn)`. -/
def funcs? (m : LLVM2Lean.IR.Module) : List VDef → List LLVM2Lean.IR.Func → List FnWit →
    Except String Unit
  | [], [], [] => .ok ()
  | d :: ds, fn :: fns, w :: ws =>
    match func? m w d fn with
    | .error e => .error s!"function @{fn.name}: {e}"
    | .ok () => funcs? m ds fns ws
  | _, _, _ => .error "not as many definitions on both sides"

/-- The checker of `LoopRel`. -/
def loop? (ws : List FnWit) (p : VProg) (m : LLVM2Lean.IR.Module) : Bool :=
  m.mpLatches.all (fun (k, l) =>
    match p.m_definitions[k]?, ws[k]? with
    | some d, some w =>
      match w.labels[l]? with
      | some bid =>
        match findBlock bid d.df_instrs.blks with
        | some vb => !mdPosOnly vb.blk_term.2
        | none => false
      | none => false
    | _, _ => false) &&
  m.mpOpen.all (fun (k, _) => m.mpLatches.any (fun (k', _) => k' == k))

/-- The checker of `GlobalRel`. -/
def global? (m : LLVM2Lean.IR.Module) (g : Vellvm.Syntax.LLVMAst.global dtyp)
    (gl : LLVM2Lean.IR.Global) : Bool :=
  decide (g.g_ident = .Name (string.ofString gl.name)) &&
  tyRel? g.g_typ gl.ty && decide (gl.isConst = g.g_constant) &&
  !g.g_alias && !g.g_externally_initialized &&
  (match g.g_exp, gl.init with
   | some e, some c => const? m g.g_typ e c
   | _, _ => false) &&
  g.g_annotations.all gAnnOk &&
  (match Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations with
   | some x =>
     match gl.align with
     | some a => decide (litInt x = (a : Int))
     | none => false
   | none => gl.align.isNone) &&
  decide (gl.unnamedAddr =
    (Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_unnamed_addr g.g_annotations).isSome) &&
  decide (gl.space = 0) && decide (gl.kind = .plain) && !gl.inSection && !gl.odr

/-- The checker of `Forall2 (GlobalRel m)`. -/
def globals? (m : LLVM2Lean.IR.Module) :
    List (Vellvm.Syntax.LLVMAst.global dtyp) → List LLVM2Lean.IR.Global → Except String Unit
  | [], [] => .ok ()
  | g :: gs, gl :: gls =>
    if global? m g gl then globals? m gs gls else .error s!"global @{gl.name}: not related"
  | _, _ => .error "not as many global variables on both sides"

/-- The checker of `DeclRel`. -/
def decl? (vd : Vellvm.Syntax.LLVMAst.declaration dtyp) (dc : LLVM2Lean.IR.Decl) : Bool :=
  decide (vd.dc_name = .Name (string.ofString dc.name)) &&
  pAttrs? dc.ty.ret vd.dc_param_attrs.1 dc.retAttrs &&
  paramsAttrs? dc.ty.params vd.dc_param_attrs.2 dc.paramAttrs &&
  fnAttrs? .env true vd.dc_attrs dc.attrs &&
  decide (Vellvm.Syntax.LLVMAst.anns_cconv vd.dc_annotations = .CC_Ccc) && dc.cc.isNone &&
  heapDeclOk dc

/-- The checker of `Forall2 DeclRel`. -/
def decls? : List (Vellvm.Syntax.LLVMAst.declaration dtyp) → List LLVM2Lean.IR.Decl →
    Except String Unit
  | [], [] => .ok ()
  | vd :: vds, dc :: dcs =>
    if decl? vd dc then decls? vds dcs else .error s!"declaration @{dc.name}: not related"
  | _, _ => .error "not as many declarations on both sides"

/-- The checker of `CorrWith`. -/
def corrWith? (ws : List FnWit) (p : VProg) (m : LLVM2Lean.IR.Module) : Except String Unit := do
  check m.check "LLVM2Lean's Module.wf rejects the module"
  check (decide (m.target = .x86)) "the target is not x86-64"
  globals? m p.m_globals m.globals.toList
  check (decide (m.localGlobals = localGlobalIds p.m_globals) &&
    decide (m.localFns = localFnIds p.m_definitions)) "the local (private/internal) symbols differ"
  decls? (keptDecls p.m_declarations) m.decls.toList
  check (decide (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
    m.funcs.toList.map (·.name)).Nodup) "two symbols with one name"
  check (decide (m.unnamedFns = unnamedFnIds p.m_definitions)) "the unnamed_addr definitions differ"
  check (decide (m.kernels = [])) "GPU kernels"
  funcs? m p.m_definitions m.funcs.toList ws
  check (loop? ws p m) "!llvm.loop on a terminator Vellvm sees without metadata"

/-! ## Inferring the witness -/

/-- Record that label `l` is the Vellvm block `bid`, unless it is already known. -/
def setLabel (labels : Array (Option BlockId)) (l : Nat) (bid : BlockId) : Array (Option BlockId) :=
  match labels[l]? with
  | some none => labels.set! l (some bid)
  | _ => labels

/-- The labels of the targets of a terminator, paired with the Vellvm targets. -/
def termTargets : VTerm → LLVM2Lean.IR.Term → List (Nat × BlockId)
  | .TERM_Br _ b1 b2, .condBr _ j1 j2 => [(j1.target, b1), (j2.target, b2)]
  | .TERM_Br_1 b, .br j => [(j.target, b)]
  | .TERM_Switch _ dflt brs, .switch _ _ jd cs =>
    (jd.target, dflt) :: (brs.zip cs).map (fun ((_, b), (_, j)) => (j.target, b))
  | _, _ => []

/-- Infer a function's witness, label by label: the entry is `init`; the Vellvm block of a label is
read off the terminator of an earlier block that jumps to it (the elaborator numbers blocks in
reverse post-order, so a label's parent in the depth-first tree comes first); the scope of a label
follows from its immediate dominator's, which comes first too. -/
def inferWit (d : VDef) (fn : LLVM2Lean.IR.Func) : Except String FnWit := do
  let n := fn.blocks.size
  let init : Array (Option BlockId) × Array Scope :=
    ((Array.replicate n none).set! 0 (some d.df_instrs.init), Array.replicate n [])
  let (labels, scopes) ← (List.range n).foldlM (init := init) fun (labels, scopes) l => do
    let some b := fn.blocks[l]? | .error s!"label {l}: no block"
    let some (some bid) := labels[l]? | .error s!"label {l}: no edge reaches it from an earlier label"
    let some vb := findBlock bid d.df_instrs.blks | .error s!"label {l}: no Vellvm block {repr bid}"
    let sc0 ← head? ⟨[], scopes.toList⟩ d.df_args l vb b
    let labels := (termTargets vb.blk_term.1.2 b.term).foldl (fun ls (t, bid) => setLabel ls t bid)
      labels
    pure (labels, scopes.set! l (sc0 ++ codeSlots vb.blk_code))
  pure { labels := labels.toList.filterMap id, scopes := scopes.toList }

/-- The witnesses of all definitions, in order. -/
def inferWits (p : VProg) (m : LLVM2Lean.IR.Module) : Except String (List FnWit) :=
  (p.m_definitions.zip m.funcs.toList).mapM fun (d, fn) =>
    match inferWit d fn with
    | .error e => .error s!"function @{fn.name}: {e}"
    | .ok w => .ok w

/-- **The checker of `Corr`.** -/
def corr? (p : VProg) (m : LLVM2Lean.IR.Module) : Except String Unit := do
  let ws ← inferWits p m
  corrWith? ws p m

end Equiv.Corr

namespace Equiv.Corr

/-! ## A necessary condition, to refute `Corr`

The witness of a function fixes the scope of the entry block (the arguments), so `Corr` forces the
entry blocks' instructions to be related, whatever the witness: `entryCode?` checks that, and
`Corr.entryCode` (`Equiv/Corr/Sound.lean`) derives it from `Corr`. A pair it rejects is not in `Corr`:
this is how the mutation tests (`Equiv/Corr/Examples.lean`) refute `Corr`, not just `corr?`. -/

/-- The entry blocks' instructions are related, definition by definition. -/
def entryCode? (p : VProg) (m : LLVM2Lean.IR.Module) : Bool :=
  (p.m_definitions.zip m.funcs.toList).all fun (d, fn) =>
    match findBlock d.df_instrs.init d.df_instrs.blks, fn.blocks[0]? with
    | some vb, some b => code? m (d.df_args.map some) vb.blk_code b.insts
    | _, _ => true

end Equiv.Corr

namespace Equiv.Corr

/-! ## A second necessary condition: the entry block's edges

A jump's target label depends on the witness, but the Vellvm target block, and so the φ-nodes the
jump feeds, does not: `JumpRel` makes the jump carry, in the source scope, the incoming values of the
Vellvm target's φ-nodes. `entryTerm?` checks the entry block's terminator that way (witness-free;
the `switch` cases are not checked, only the scrutinee and the default edge), and `Corr.entryTerm`
(`Equiv/Corr/Sound.lean`) derives it from `Corr`. It refutes `Corr` on φ mutants. -/

open Equiv.Bridge (tyRel?)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

/-- The arguments of a jump to the Vellvm block `tgt` are the incoming values of its φ-nodes. -/
def jumpArgs? (m : LLVM2Lean.IR.Module) (bs : List VBlock) (sc : Scope) (src tgt : BlockId)
    (j : LLVM2Lean.IR.Jump) : Bool :=
  match findBlock tgt bs with
  | some b => phiArgs? m sc src b.blk_phis j.args
  | none => false

/-- `term?` without the labels of the jumps (and without the `switch` cases). -/
def termArgs? (m : LLVM2Lean.IR.Module) (bs : List VBlock) (sc : Scope) (src : BlockId)
    (ret : LLVM2Lean.IR.Ty) : VTerm → LLVM2Lean.IR.Term → Bool
  | .TERM_Ret (dt, e), .ret (some o) => tyRel? dt ret && opd? m sc dt e o
  | .TERM_Ret_void, .ret none => decide (ret = .void)
  | .TERM_Br (dt, e) b1 b2, .condBr c j1 j2 =>
    decide (dt = .DTYPE_Base (.DTYPE_I .xH)) && opd? m sc dt e c &&
      jumpArgs? m bs sc src b1 j1 && jumpArgs? m bs sc src b2 j2
  | .TERM_Br_1 b, .br j => jumpArgs? m bs sc src b j
  | .TERM_Switch (dt, e) dflt _, .switch wd c jd _ =>
    match dt with
    | .DTYPE_Base (.DTYPE_I sz) =>
      decide (wd = sz.toNat) && opd? m sc dt e c && jumpArgs? m bs sc src dflt jd
    | _ => false
  | .TERM_Unreachable, .unreachable => true
  | _, _ => false

/-- The entry blocks' terminators are related, up to the labels of their jumps. -/
def entryTerm? (p : VProg) (m : LLVM2Lean.IR.Module) : Bool :=
  (p.m_definitions.zip m.funcs.toList).all fun (d, fn) =>
    match findBlock d.df_instrs.init d.df_instrs.blks, fn.blocks[0]? with
    | some vb, some b =>
      termArgs? m d.df_instrs.blks (d.df_args.map some ++ codeSlots vb.blk_code) vb.blk_id fn.ty.ret
        vb.blk_term.1.2 b.term
    | _, _ => true

end Equiv.Corr
