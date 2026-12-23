import LLVM2Lean.Frontend.Parser.Attributes

/-!
# Instructions and terminators (`LLParser::parseInstruction` and its callees)

One function per opcode family, each following the grammar comment of its `LLParser`
counterpart. Every flag LLVM 23 accepts is recorded: `nuw`/`nsw` (either order), `exact`,
`disjoint`, `samesign`, `nneg`, `trunc nuw/nsw`, GEP `inbounds`/`nusw`/`nuw`, fast-math flags,
`volatile`, atomic orderings and sync scopes. Trailing metadata attachments (`, !tbaa !5`) are
parsed by the block parser, which sees them after the comma the operand parsers leave untouched
(`atCommaMd`).
-/

namespace LLVM2Lean.Frontend.Parser

open Raw
open LLVM2Lean.IR (IBinOp IFlags ICmpPred CastFlags)

def ibinOp? : String → Option IBinOp
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "udiv" => some .udiv
  | "sdiv" => some .sdiv | "urem" => some .urem | "srem" => some .srem | "shl" => some .shl
  | "lshr" => some .lshr | "ashr" => some .ashr | "and" => some .and | "or" => some .or
  | "xor" => some .xor | _ => none

def fbinOp? : String → Option FBinOp
  | "fadd" => some .fadd | "fsub" => some .fsub | "fmul" => some .fmul | "fdiv" => some .fdiv
  | "frem" => some .frem | _ => none

def icmpPred? : String → Option ICmpPred
  | "eq" => some .eq | "ne" => some .ne | "ugt" => some .ugt | "uge" => some .uge
  | "ult" => some .ult | "ule" => some .ule | "sgt" => some .sgt | "sge" => some .sge
  | "slt" => some .slt | "sle" => some .sle | _ => none

def fcmpPred? : String → Option FCmpPred
  | "false" => some .ffalse | "oeq" => some .oeq | "ogt" => some .ogt | "oge" => some .oge
  | "olt" => some .olt | "ole" => some .ole | "one" => some .one | "ord" => some .ord
  | "ueq" => some .ueq | "ugt" => some .ugt | "uge" => some .uge | "ult" => some .ult
  | "ule" => some .ule | "une" => some .une | "uno" => some .uno | "true" => some .ftrue
  | _ => none

def ordering? : String → Option AtomicOrdering
  | "unordered" => some .unordered | "monotonic" => some .monotonic
  | "acquire" => some .acquire | "release" => some .release | "acq_rel" => some .acq_rel
  | "seq_cst" => some .seq_cst | _ => none

def rmwOp? : String → Option RMWOp
  | "xchg" => some .xchg | "add" => some .add | "sub" => some .sub | "and" => some .and
  | "nand" => some .nand | "or" => some .or | "xor" => some .xor | "max" => some .max
  | "min" => some .min | "umax" => some .umax | "umin" => some .umin
  | "uinc_wrap" => some .uinc_wrap | "udec_wrap" => some .udec_wrap
  | "usub_cond" => some .usub_cond | "usub_sat" => some .usub_sat | "fadd" => some .fadd
  | "fsub" => some .fsub | "fmax" => some .fmax | "fmin" => some .fmin
  | "fmaximum" => some .fmaximum | "fminimum" => some .fminimum
  | "fmaximumnum" => some .fmaximumnum | "fminimumnum" => some .fminimumnum | _ => none

/-- Fast-math flags (`LLParser::EatFastMathFlagsIfPresent`). -/
partial def parseFastMath (f : FastMath := {}) : P FastMath := do
  match ← peek with
  | .kw "fast" => bump; parseFastMath { f with fast := true }
  | .kw "nnan" => bump; parseFastMath { f with nnan := true }
  | .kw "ninf" => bump; parseFastMath { f with ninf := true }
  | .kw "nsz" => bump; parseFastMath { f with nsz := true }
  | .kw "arcp" => bump; parseFastMath { f with arcp := true }
  | .kw "contract" => bump; parseFastMath { f with contract := true }
  | .kw "afn" => bump; parseFastMath { f with afn := true }
  | .kw "reassoc" => bump; parseFastMath { f with reassoc := true }
  | _ => return f

/-- `label %bb`. -/
def parseLabelRef : P Name := do
  expectKw "label"
  parseLocalName

/-- An optional `, align N` (stopping before `, !md`). -/
def parseOptCommaAlign : P (Option Nat) := do
  if (← peek) == .sym ',' && (← peekN 1) == .kw "align" then
    bump; bump
    return some (← parseAlignValue)
  return none

/-- `syncscope("…")?` -/
def parseScope : P (Option String) := do
  if ← eatKw "syncscope" then
    expectSym '('
    let s ← parseStr
    expectSym ')'
    return some s
  return none

def parseOrdering : P AtomicOrdering := do
  match ← peek with
  | .kw k =>
    match ordering? k with
    | some o => bump; return o
    | none => expected "an atomic ordering"
  | _ => expected "an atomic ordering"

def parseAtomic : P Atomic := do
  let scope ← parseScope
  return { scope, ordering := ← parseOrdering }

/-- `, i32 0, i32 1` index lists of `extractvalue`/`insertvalue`. -/
def parseIndexList : P (List Nat) := do
  unless (← peek) == .sym ',' && !(← atCommaMd) do expected "',' and an index"
  bump
  sepBy1Comma parseNat

/-- Call arguments `(ty attrs val, …)`; `...` may end a `musttail` argument list. -/
partial def parseArgs (isMustTail : Bool) : P (List Arg × Bool) := do
  expectSym '('
  let rec go (acc : Array Arg) : P (List Arg × Bool) := do
    if (← peek) == .sym ')' then
      -- `LLParser::parseParameterList` (`LLParser.cpp:3363-3365`): a `musttail` call in a variadic
      -- function forwards its `...`.
      if isMustTail && (← get).inVarArgsFn then
        fail "expected '...' at end of argument list for musttail call in varargs function"
      bump; return (acc.toList, false)
    if !acc.isEmpty then expectSym ','
    if (← peek) == .dots then
      -- `LLParser::parseParameterList`: only a `musttail` call in a variadic function.
      if !isMustTail then fail "unexpected ellipsis in argument list for non-musttail call"
      if !(← get).inVarArgsFn then
        fail "unexpected ellipsis in argument list for musttail call in non-varargs function"
      bump; expectSym ')'; return (acc.toList, true)
    let line ← curLine
    let ty ← parseType
    if ty matches .label then failAt line "invalid type for function argument"
    if ty matches .metadata then
      go (acc.push { ty, val := .md (← parseMetadata) })
    else
      let attrs ← parseParamAttrs .param
      go (acc.push { ty, attrs, val := ← parseValue })
  go #[]

/-- Operand bundles `[ "tag"(ty v, …), … ]`. -/
def parseBundles : P (List Bundle) := do
  unless ← eatSym '[' do return []
  let bs ← sepByComma false do
    let tag ← parseStr
    expectSym '('
    return { tag, inputs := ← listUntil ')' parseTValue }
  expectSym ']'
  return bs

/-- Calling conventions (`LLParser::parseOptionalCallingConv`). -/
def callConvs : List String :=
  ["ccc", "fastcc", "coldcc", "cfguard_checkcc", "x86_stdcallcc", "x86_fastcallcc",
   "x86_regcallcc", "x86_thiscallcc", "x86_vectorcallcc", "arm_apcscc", "arm_aapcscc",
   "arm_aapcs_vfpcc", "aarch64_vector_pcs", "aarch64_sve_vector_pcs",
   "aarch64_sme_preservemost_from_x0", "aarch64_sme_preservemost_from_x1",
   "aarch64_sme_preservemost_from_x2", "msp430_intrcc", "avr_intrcc", "avr_signalcc",
   "ptx_kernel", "ptx_device", "spir_kernel", "spir_func", "intel_ocl_bicc", "x86_64_sysvcc",
   "win64cc", "anyregcc", "preserve_mostcc", "preserve_allcc", "preserve_nonecc", "ghccc",
   "swiftcc", "swifttailcc", "x86_intrcc", "hhvmcc", "hhvm_ccc", "cxx_fast_tlscc", "amdgpu_vs",
   "amdgpu_gfx", "amdgpu_ls", "amdgpu_hs", "amdgpu_es", "amdgpu_gs", "amdgpu_ps", "amdgpu_cs",
   "amdgpu_cs_chain", "amdgpu_cs_chain_preserve", "amdgpu_kernel", "amdgpu_gfx_whole_wave",
   "tailcc", "m68k_rtdcc", "graalcc", "riscv_vector_cc", "cheriot_compartmentcallcc",
   "cheriot_compartmentcalleecc", "cheriot_librarycallcc"]

def parseCallConv : P (Option CallConv) := do
  match ← peek with
  | .kw "cc" => do
    bump
    let n ← parseNat
    -- `LLParser::parseUInt32`.
    if n ≥ 2 ^ 32 then fail "expected 32-bit integer (too large)"
    return some (.num n)
  | .kw "riscv_vls_cc" => fail "riscv_vls_cc is not supported"
  | .kw s => if callConvs.contains s then bump; return some (.named s) else return none
  | _ => return none

/-- The shared tail of `call`, `invoke` and `callbr`: `cc retattrs (addrspace)? ty callee(args)
fnattrs bundles`. -/
def parseCallBody (isMustTail : Bool := false) : P Call := do
  let cc ← parseCallConv
  let retAttrs ← parseParamAttrs .ret
  let addrSpace ← parseOptAddrSpace
  let ty ← parseRetType
  let callee ← parseValue
  let (args, varArgDots) ← parseArgs isMustTail
  let fnAttrs ← parseFnAttrs
  let bundles ← parseBundles
  return { cc, retAttrs, addrSpace, ty, callee, args, varArgDots, fnAttrs, bundles }

/-- `ty a, b` for binary operations and comparisons. -/
def parseTyPair : P (Ty × Value × Value) := do
  let ty ← parseType
  let a ← parseValue
  expectSym ','
  return (ty, a, ← parseValue)

/-- `ty v to ty'`. -/
def parseCastTail : P (TValue × Ty) := do
  let v ← parseTValue
  expectKw "to"
  return (v, ← parseType)

/-- `alloca` (`LLParser::parseAlloc`). -/
def parseAlloca : P Inst := do
  let inalloca ← eatKw "inalloca"
  let swifterror ← eatKw "swifterror"
  let ty ← parseType
  let mut count := none
  let mut align := none
  let mut addrSpace := none
  if (← peek) == .sym ',' && !(← atCommaMd) && (← peekN 1) != .kw "align" &&
      (← peekN 1) != .kw "addrspace" then
    bump
    count := some (← parseTValue)
  if (← peek) == .sym ',' && (← peekN 1) == .kw "align" then
    bump; bump
    align := some (← parseAlignValue)
  if (← peek) == .sym ',' && (← peekN 1) == .kw "addrspace" then
    bump
    addrSpace ← parseOptAddrSpace
  return .alloca inalloca swifterror ty count align addrSpace

/-- `load` (`LLParser::parseLoad`). -/
def parseLoad : P Inst := do
  let line ← curLine
  let isAtomic ← eatKw "atomic"
  let volatile ← eatKw "volatile"
  -- `load atomic [volatile] [elementwise]` (`LangRef c46feed:12364`).
  let elementwise ← if isAtomic then eatKw "elementwise" else pure false
  let ty ← parseType
  expectSym ','
  let ptr ← parseTValue
  let atomic ← if isAtomic then pure (some { ← parseAtomic with elementwise }) else pure none
  let align ← parseOptCommaAlign
  if isAtomic && align.isNone then failAt line "atomic load must have explicit non-zero alignment"
  if atomic.any (·.ordering matches .release | .acq_rel) then
    failAt line "atomic load cannot use Release ordering"
  -- "The ordering of an `elementwise` instruction may not be `seq_cst`" (`LangRef c46feed:4320-4321`).
  if elementwise && atomic.any (·.ordering matches .seq_cst) then
    failAt line "load atomic elementwise cannot be sequentially consistent"
  return .load volatile ty ptr atomic align

/-- `store` (`LLParser::parseStore`). -/
def parseStore : P Inst := do
  let line ← curLine
  let isAtomic ← eatKw "atomic"
  let volatile ← eatKw "volatile"
  -- `store atomic [volatile] [elementwise]` (`LangRef c46feed:12504`).
  let elementwise ← if isAtomic then eatKw "elementwise" else pure false
  let v ← parseTValue
  expectSym ','
  let ptr ← parseTValue
  let atomic ← if isAtomic then pure (some { ← parseAtomic with elementwise }) else pure none
  let align ← parseOptCommaAlign
  if isAtomic && align.isNone then failAt line "atomic store must have explicit non-zero alignment"
  if atomic.any (·.ordering matches .acquire | .acq_rel) then
    failAt line "atomic store cannot use Acquire ordering"
  if elementwise && atomic.any (·.ordering matches .seq_cst) then
    failAt line "store atomic elementwise cannot be sequentially consistent"
  return .store volatile v ptr atomic align

/-- `getelementptr` (`LLParser::parseGetElementPtr`). -/
def parseGep : P Inst := do
  let flags ← parseGepFlags
  let ty ← parseType
  expectSym ','
  let base ← parseTValue
  let idx ← if (← peek) == .sym ',' && !(← atCommaMd) then bump; sepBy1Comma parseTValue
    else pure []
  return .gep flags ty base idx

/-- `phi` incoming list `[ v, %bb ], …` (`LLParser::parsePHI`). -/
def parsePhi (fmf : FastMath) : P Inst := do
  let ty ← parseType
  -- A phi without incoming values is legal syntax (`LLParser::parsePHI`).
  unless ← isSym '[' do return .phi fmf ty []
  let inc ← sepBy1Comma do
    expectSym '['
    let v ← parseValue
    expectSym ','
    let b ← parseLocalName
    expectSym ']'
    return (v, b)
  return .phi fmf ty inc

/-- `landingpad` (`LLParser::parseLandingPad`). -/
partial def parseLandingPad : P Inst := do
  let ty ← parseType
  let cleanup ← eatKw "cleanup"
  let rec go (acc : Array Clause) : P (List Clause) := do
    if ← eatKw "catch" then go (acc.push (.catch (← parseTValue)))
    else if ← eatKw "filter" then go (acc.push (.filter (← parseTValue)))
    else return acc.toList
  let clauses ← go #[]
  if !cleanup && clauses.isEmpty then fail "landingpad requires 'cleanup' or a clause"
  return .landingpad ty cleanup clauses

/-- The result of parsing one statement's opcode. -/
inductive Op where
  | inst (i : Inst)
  | term (t : Term)

/-- Parse an instruction or terminator after its opcode word (`LLParser::parseInstruction`). -/
partial def parseOp (opc : String) : P Op := do
  let inst (i : Inst) : P Op := pure (.inst i)
  match opc with
  -- Terminators.
  | "ret" =>
    let ty ← parseRetType
    if ty matches .void then return .term (.ret none)
    return .term (.ret (some ⟨ty, ← parseValue⟩))
  | "br" =>
    let t ← parseTValue
    match t with
    | ⟨.label, .local n⟩ => return .term (.br n)
    | ⟨.int 1, c⟩ =>
      expectSym ','
      let a ← parseLabelRef
      expectSym ','
      return .term (.condBr c a (← parseLabelRef))
    | _ => fail "br expects 'label %bb' or 'i1 %cond, label %t, label %f'"
  | "switch" =>
    let c ← parseTValue
    expectSym ','
    let d ← parseLabelRef
    expectSym '['
    let rec go (acc : Array (TValue × Name)) : P (List (TValue × Name)) := do
      if ← eatSym ']' then return acc.toList
      let v ← parseTValue
      expectSym ','
      go (acc.push (v, ← parseLabelRef))
    return .term (.switch c d (← go #[]))
  | "indirectbr" =>
    let a ← parseTValue
    expectSym ','
    expectSym '['
    return .term (.indirectBr a (← listUntil ']' parseLabelRef))
  | "invoke" =>
    let c ← parseCallBody
    expectKw "to"
    let n ← parseLabelRef
    expectKw "unwind"
    return .term (.invoke c n (← parseLabelRef))
  | "callbr" =>
    let c ← parseCallBody
    expectKw "to"
    let d ← parseLabelRef
    expectSym '['
    return .term (.callBr c d (← listUntil ']' parseLabelRef))
  | "resume" => return .term (.resume (← parseTValue))
  | "unreachable" => return .term .unreachable
  | "cleanupret" | "catchret" | "catchswitch" | "catchpad" | "cleanuppad" =>
    failPrev s!"'{opc}' (Windows exception handling) is not supported"
  -- Integer arithmetic.
  | "add" | "sub" | "mul" | "shl" =>
    let flags ← parseWrapFlags
    let (ty, a, b) ← parseTyPair
    inst (.bin (ibinOp? opc).get! flags ty a b)
  | "sdiv" | "udiv" | "lshr" | "ashr" =>
    let exact ← eatKw "exact"
    let (ty, a, b) ← parseTyPair
    inst (.bin (ibinOp? opc).get! { exact } ty a b)
  | "urem" | "srem" | "and" | "xor" =>
    let (ty, a, b) ← parseTyPair
    inst (.bin (ibinOp? opc).get! {} ty a b)
  | "or" =>
    let disjoint ← eatKw "disjoint"
    let (ty, a, b) ← parseTyPair
    inst (.bin .or { disjoint } ty a b)
  | "fadd" | "fsub" | "fmul" | "fdiv" | "frem" =>
    let fmf ← parseFastMath
    let (ty, a, b) ← parseTyPair
    inst (.fbin (fbinOp? opc).get! fmf ty a b)
  | "fneg" =>
    let fmf ← parseFastMath
    inst (.fneg fmf (← parseTValue))
  | "icmp" =>
    let sameSign ← eatKw "samesign"
    let p ← match ← next with
      | .kw k => match icmpPred? k with
        | some p => pure p
        | none => failPrev s!"expected icmp predicate (e.g. 'eq'), found '{k}'"
      | t => failPrev s!"expected icmp predicate (e.g. 'eq'), found {t.describe}"
    let (ty, a, b) ← parseTyPair
    inst (.icmp sameSign p ty a b)
  | "fcmp" =>
    let fmf ← parseFastMath
    let p ← match ← next with
      | .kw k => match fcmpPred? k with
        | some p => pure p
        | none => failPrev s!"expected fcmp predicate (e.g. 'oeq'), found '{k}'"
      | t => failPrev s!"expected fcmp predicate (e.g. 'oeq'), found {t.describe}"
    let (ty, a, b) ← parseTyPair
    inst (.fcmp fmf p ty a b)
  -- Conversions.
  | "trunc" =>
    let (nuw, nsw) ← parseNuwNsw
    let (v, t) ← parseCastTail
    inst (.cast .trunc { nuw, nsw } {} v t)
  | "zext" =>
    let nneg ← eatKw "nneg"
    let (v, t) ← parseCastTail
    inst (.cast .zext { nneg } {} v t)
  | "uitofp" =>
    let fmf ← parseFastMath
    let nneg ← eatKw "nneg"
    let (v, t) ← parseCastTail
    inst (.cast .uitofp { nneg } fmf v t)
  | "fptrunc" | "fpext" | "sitofp" =>
    let fmf ← parseFastMath
    let (v, t) ← parseCastTail
    inst (.cast (castOp? opc).get! {} fmf v t)
  | "addrspacecast" =>
    -- `addrspacecast [nonnull]` (`LangRef c46feed:13731-13732`).
    let nonnull ← eatKw "nonnull"
    let (v, t) ← parseCastTail
    inst (.cast .addrspacecast { nonnull } {} v t)
  | "sext" | "bitcast" | "fptoui" | "fptosi" | "inttoptr" | "ptrtoaddr" | "ptrtoint" =>
    let (v, t) ← parseCastTail
    inst (.cast (castOp? opc).get! {} {} v t)
  -- Other.
  | "select" =>
    let fmf ← parseFastMath
    let c ← parseTValue
    expectSym ','
    let a ← parseTValue
    expectSym ','
    inst (.select fmf c a (← parseTValue))
  | "va_arg" =>
    let l ← parseTValue
    expectSym ','
    inst (.vaArg l (← parseType))
  | "extractelement" =>
    let v ← parseTValue
    expectSym ','
    inst (.extractelement v (← parseTValue))
  | "insertelement" | "shufflevector" =>
    let a ← parseTValue
    expectSym ','
    let b ← parseTValue
    expectSym ','
    let c ← parseTValue
    inst (if opc == "insertelement" then .insertelement a b c else .shufflevector a b c)
  | "bitextract" =>
    let t ← parseType
    expectSym ','
    let src ← parseTValue
    expectSym ','
    inst (.bitextract t src (← parseTValue))
  | "bitinsert" =>
    let b ← parseTValue
    expectSym ','
    let v ← parseTValue
    expectSym ','
    inst (.bitinsert b v (← parseTValue))
  | "phi" => inst (← parsePhi (← parseFastMath))
  | "landingpad" => inst (← parseLandingPad)
  | "freeze" => inst (.freeze (← parseTValue))
  | "call" => inst (.call .none (← parseFastMath) (← parseCallBody))
  | "tail" | "musttail" | "notail" =>
    expectKw "call"
    let k : TailKind := match opc with
      | "tail" => .tail | "musttail" => .musttail | _ => .notail
    inst (.call k (← parseFastMath) (← parseCallBody (isMustTail := k == .musttail)))
  -- Memory.
  | "alloca" => inst (← parseAlloca)
  | "load" => inst (← parseLoad)
  | "store" => inst (← parseStore)
  | "cmpxchg" =>
    let line ← prevLine
    let weak ← eatKw "weak"
    let volatile ← eatKw "volatile"
    let p ← parseTValue
    expectSym ','
    let c ← parseTValue
    expectSym ','
    let n ← parseTValue
    let scope ← parseScope
    let s ← parseOrdering
    let f ← parseOrdering
    -- `AtomicCmpXchgInst::isValidSuccessOrdering` / `isValidFailureOrdering`.
    if s matches .unordered then failAt line "invalid cmpxchg success ordering"
    if f matches .unordered | .release | .acq_rel then
      failAt line "invalid cmpxchg failure ordering"
    inst (.cmpxchg weak volatile p c n scope s f (← parseOptCommaAlign))
  | "atomicrmw" =>
    let line ← prevLine
    let volatile ← eatKw "volatile"
    let elementwise ← eatKw "elementwise"
    let op ← match ← next with
      | .kw k => match rmwOp? k with
        | some o => pure o
        | none => failPrev s!"expected binary operation in atomicrmw, found '{k}'"
      | t => failPrev s!"expected binary operation in atomicrmw, found {t.describe}"
    let p ← parseTValue
    expectSym ','
    let v ← parseTValue
    let a ← parseAtomic
    if a.ordering matches .unordered then fail "atomicrmw cannot be unordered"
    -- "The ordering of an `elementwise` instruction may not be `seq_cst`"
    -- (`LangRef c46feed:4320-4321`); `llvm-as` 23.1.5 says the message below.
    if elementwise && a.ordering matches .seq_cst then
      failAt line "atomicrmw elementwise cannot be sequentially consistent"
    inst (.atomicrmw volatile elementwise op p v a (← parseOptCommaAlign))
  | "fence" =>
    let a ← parseAtomic
    if a.ordering matches .unordered then failPrev "fence cannot be unordered"
    if a.ordering matches .monotonic then failPrev "fence cannot be monotonic"
    inst (.fence a)
  | "getelementptr" => inst (← parseGep)
  | "extractvalue" =>
    let v ← parseTValue
    inst (.extractvalue v (← parseIndexList))
  | "insertvalue" =>
    let a ← parseTValue
    expectSym ','
    let v ← parseTValue
    inst (.insertvalue a v (← parseIndexList))
  | _ => failPrev s!"expected instruction opcode, found '{opc}'"

end LLVM2Lean.Frontend.Parser
