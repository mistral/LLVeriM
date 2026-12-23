import LLVM2Lean.Frontend.Raw

/-!
# The `.ll` printer

`print : Raw.Module → String` prints every parsed flag, attribute, metadata attachment and debug
record, so that `print (parse f)` is accepted by `llvm-as` and normalises (`opt -S`) to the same
module as `f` (checked by `LLVM2Lean/Tests/Frontend/roundtrip.sh`; docs: reading a module, "Checking
the parser by round trip").

Spellings follow `llvm/lib/IR/AsmWriter.cpp` at `llvmorg-23.1.3`: names are quoted when they
contain characters outside `[-a-zA-Z$._0-9]` or start with a digit (`printLLVMNameWithoutPrefix`,
`AsmWriter.cpp:462`), and strings escape `\`, `"` and non-printable bytes as `\XX`
(`printEscapedString`, which AsmWriter calls, defined in
`llvm/lib/Support/StringExtras.cpp:49-58`). Attribute groups are printed inline at each use (the
parser resolved them), which `llvm-as` accepts and `opt -S` regroups.
-/

namespace LLVM2Lean.Frontend.Raw
open LLVM2Lean.IR (FTy IBinOp IFlags ICmpPred CastFlags GepFlags)

def hexDigit (n : Nat) : Char := "0123456789ABCDEF".toList[n % 16]!

/-- `printEscapedString`: bytes as written, except `\`, `"` and non-printable ASCII. -/
def escapeBytes (b : ByteArray) : String := Id.run do
  let mut out := ""
  for c in b.data do
    if c == '\\'.toUInt8 then out := out ++ "\\\\"
    else if 0x20 ≤ c && c ≤ 0x7E && c != '"'.toUInt8 then out := out.push (Char.ofNat c.toNat)
    else out := (out.push '\\').push (hexDigit (c.toNat / 16)) |>.push (hexDigit (c.toNat % 16))
  return out

def quoted (s : String) : String := "\"" ++ escapeBytes s.toUTF8 ++ "\""

/-- `printLLVMNameWithoutPrefix`. -/
def nameText (s : String) : String :=
  let ok (c : Char) := c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '$'
  let needsQuotes := s.isEmpty || (s.front.isDigit) || !(s.all fun c => c.toNat < 128 && ok c)
  if needsQuotes then quoted s else s

def Name.text : Name → String
  | .named s => nameText s
  | .num n => toString n

def lname (n : Name) : String := "%" ++ n.text
def gname (n : Name) : String := "@" ++ n.text

/-- Metadata names (`!foo`), escaped as by `printMetadataIdentifier`: a first character that is
not a letter or `-$._`, and any later character that is not alphanumeric or `-$._`, is `\XX`. -/
def mdName (s : String) : String := Id.run do
  let mut out := ""
  let mut first := true
  for c in s.toUTF8.data do
    let ch := Char.ofNat c.toNat
    let ok := c < 128 && (ch.isAlpha || (!first && ch.isDigit) || ch == '-' || ch == '$' ||
      ch == '.' || ch == '_')
    first := false
    if ok then out := out.push ch
    else out := (out.push '\\').push (hexDigit (c.toNat / 16)) |>.push (hexDigit (c.toNat % 16))
  return out

def commaSep (xs : List String) : String := ", ".intercalate xs

def ftyText : FTy → String
  | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"
  | .x86_fp80 => "x86_fp80" | .fp128 => "fp128"

partial def Ty.text : Ty → String
  | .void => "void"
  | .int w => s!"i{w}"
  | .byte w => s!"b{w}"
  | .fp f => ftyText f
  | .ptr 0 => "ptr"
  | .ptr a => s!"ptr addrspace({a})"
  | .vec false n t => s!"<{n} x {t.text}>"
  | .vec true n t => s!"<vscale x {n} x {t.text}>"
  | .arr n t => s!"[{n} x {t.text}]"
  | .struct false [] => "{}"
  | .struct false fs => "{ " ++ commaSep (fs.map Ty.text) ++ " }"
  | .struct true [] => "<{}>"
  | .struct true fs => "<{ " ++ commaSep (fs.map Ty.text) ++ " }>"
  | .named n => lname n
  | .fn r ps va => r.text ++ " (" ++ commaSep (ps.map Ty.text ++ if va then ["..."] else []) ++ ")"
  | .label => "label"
  | .metadata => "metadata"
  | .token => "token"
  | .x86_amx => "x86_amx"
  | .ppc_fp128 => "ppc_fp128"

def CastOp.text : CastOp → String
  | .trunc => "trunc" | .zext => "zext" | .sext => "sext" | .fptrunc => "fptrunc"
  | .fpext => "fpext" | .fptoui => "fptoui" | .fptosi => "fptosi" | .uitofp => "uitofp"
  | .sitofp => "sitofp" | .ptrtoint => "ptrtoint" | .ptrtoaddr => "ptrtoaddr"
  | .inttoptr => "inttoptr" | .bitcast => "bitcast" | .addrspacecast => "addrspacecast"

def ibinOpText : IBinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .udiv => "udiv" | .sdiv => "sdiv"
  | .urem => "urem" | .srem => "srem" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"
  | .and => "and" | .or => "or" | .xor => "xor"

/-- A list of words, each followed by a space. -/
def words (ws : List (Bool × String)) : String :=
  String.join (ws.filterMap fun (b, w) => if b then some (w ++ " ") else none)

def iflagsText (f : IFlags) : String :=
  words [(f.nuw, "nuw"), (f.nsw, "nsw"), (f.exact, "exact"), (f.disjoint, "disjoint")]

def gepFlagsText (f : GepFlags) : String :=
  words [(f.inbounds, "inbounds"), (f.nusw, "nusw"), (f.nuw, "nuw")]

def FastMath.text (f : FastMath) : String :=
  words [(f.fast, "fast"), (f.nnan, "nnan"), (f.ninf, "ninf"), (f.nsz, "nsz"), (f.arcp, "arcp"),
    (f.contract, "contract"), (f.afn, "afn"), (f.reassoc, "reassoc")]

def icmpPredText : ICmpPred → String
  | .eq => "eq" | .ne => "ne" | .ugt => "ugt" | .uge => "uge" | .ult => "ult" | .ule => "ule"
  | .sgt => "sgt" | .sge => "sge" | .slt => "slt" | .sle => "sle"

def FCmpPred.text : FCmpPred → String
  | .ffalse => "false" | .oeq => "oeq" | .ogt => "ogt" | .oge => "oge" | .olt => "olt"
  | .ole => "ole" | .one => "one" | .ord => "ord" | .ueq => "ueq" | .ugt => "ugt"
  | .uge => "uge" | .ult => "ult" | .ule => "ule" | .une => "une" | .uno => "uno"
  | .ftrue => "true"

mutual

partial def Value.text : Value → String
  | .local n => lname n
  | .global n => gname n
  | .int v => toString v
  | .float s => s
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .none => "none"
  | .undef => "undef"
  | .poison => "poison"
  | .zeroinitializer => "zeroinitializer"
  | .struct false [] => "{}"
  | .struct false es => "{ " ++ commaSep (es.map TValue.text) ++ " }"
  | .struct true [] => "<{}>"
  | .struct true es => "<{ " ++ commaSep (es.map TValue.text) ++ " }>"
  | .array es => "[" ++ commaSep (es.map TValue.text) ++ "]"
  | .vector es => "<" ++ commaSep (es.map TValue.text) ++ ">"
  | .cstring b => "c\"" ++ escapeBytes ⟨b⟩ ++ "\""
  | .blockAddress f b => s!"blockaddress({gname f}, {lname b})"
  | .dsoLocalEquivalent f => "dso_local_equivalent " ++ gname f
  | .noCfi f => "no_cfi " ++ gname f
  | .inlineAsm se as id uw asm cons =>
    "asm " ++ words [(se, "sideeffect"), (as, "alignstack"), (id, "inteldialect"),
      (uw, "unwind")] ++ quoted asm ++ ", " ++ quoted cons
  | .splat v => s!"splat ({v.text})"
  | .cast op v t => s!"{op.text} ({v.text} to {t.text})"
  | .bin op f a b => s!"{ibinOpText op} {iflagsText f}({a.text}, {b.text})"
  | .gep f r t b is =>
    let rng := match r with | some (lo, hi) => s!"inrange({lo}, {hi}) " | none => ""
    s!"getelementptr {gepFlagsText f}{rng}(" ++ commaSep (t.text :: b.text :: is.map TValue.text) ++ ")"
  | .extractelement v i => s!"extractelement ({v.text}, {i.text})"
  | .insertelement v e i => s!"insertelement ({v.text}, {e.text}, {i.text})"
  | .shufflevector a b m => s!"shufflevector ({a.text}, {b.text}, {m.text})"
  | .md m => m.text

partial def TValue.text (v : TValue) : String :=
  v.ty.text ++ " " ++ v.val.text

partial def Md.text : Md → String
  | .ref n => s!"!{n}"
  | .str b => "!\"" ++ escapeBytes ⟨b⟩ ++ "\""
  | .tuple d es => (if d then "distinct " else "") ++ "!{" ++ commaSep (es.map Md.text) ++ "}"
  | .node d k fs =>
    (if d then "distinct " else "") ++ "!" ++ mdName k ++ "(" ++ commaSep (fs.map MdField.text)
      ++ ")"
  | .value v => v.text
  | .null => "null"

partial def MdField.text (f : MdField) : String :=
  (match f.name with | some n => n ++ ": " | none => "") ++ f.val.text

partial def MdFieldVal.text : MdFieldVal → String
  | .md m => m.text
  | .int v => toString v
  | .str b => "\"" ++ escapeBytes ⟨b⟩ ++ "\""
  | .list es => "{" ++ commaSep (es.map Md.text) ++ "}"
  | .ident ps => " | ".intercalate ps

end

def ModRef.text : ModRef → String
  | .none => "none" | .read => "read" | .write => "write" | .readwrite => "readwrite"

def MemLoc.text : MemLoc → String
  | .argmem => "argmem" | .inaccessiblemem => "inaccessiblemem" | .errnomem => "errnomem"
  | .target_mem => "target_mem" | .target_mem0 => "target_mem0" | .target_mem1 => "target_mem1"

def CaptureComp.text : CaptureComp → String
  | .none => "none" | .address => "address" | .address_is_null => "address_is_null"
  | .provenance => "provenance" | .read_provenance => "read_provenance"

def Attr.text : Attr → String
  | .enum n => n
  | .align n => s!"align {n}"
  | .alignStack n => s!"alignstack({n})"
  | .bytes n k => s!"{n}({k})"
  | .type n t => s!"{n}({t.text})"
  | .range t lo hi => s!"range({t.text} {lo}, {hi})"
  | .initializes rs => "initializes(" ++ commaSep (rs.map fun (a, b) => s!"({a}, {b})") ++ ")"
  | .captures o r =>
    let other := o.map CaptureComp.text
    let ret := match r with
      | some cs => ["ret: " ++ commaSep (cs.map CaptureComp.text)]
      | none => []
    "captures(" ++ commaSep (other ++ ret) ++ ")"
  | .memory d ls =>
    let dflt := match d with | some k => [k.text] | none => []
    "memory(" ++ commaSep (dflt ++ ls.map fun (l, k) => l.text ++ ": " ++ k.text) ++ ")"
  | .noFPClass ts m =>
    match m with
    | some n => s!"nofpclass({n})"
    | none => "nofpclass(" ++ " ".intercalate ts ++ ")"
  | .allocSize a b => match b with
    | some b => s!"allocsize({a}, {b})"
    | none => s!"allocsize({a})"
  | .allocKind k => "allockind(" ++ quoted k ++ ")"
  | .uwtable k => match k with | some k => s!"uwtable({k})" | none => "uwtable"
  | .vscaleRange a b => match b with
    | some b => s!"vscale_range({a}, {b})"
    | none => s!"vscale_range({a})"
  | .denormalFPEnv s => s!"denormal_fpenv({s})"
  | .str k v => quoted k ++ match v with | some v => "=" ++ quoted v | none => ""

/-- Attributes, each followed by a space. -/
def attrsText (as : List Attr) : String := String.join (as.map (·.text ++ " "))

/-- Attributes, each preceded by a space. -/
def attrsSuffix (as : List Attr) : String := String.join (as.map (" " ++ ·.text))

def CallConv.text : CallConv → String
  | .named s => s
  | .num n => s!"cc {n}"

def optCC (cc : Option CallConv) : String :=
  match cc with | some c => c.text ++ " " | none => ""

def optAddrSpace (a : Option Nat) : String :=
  match a with | some n => s!"addrspace({n}) " | none => ""

def Arg.text (a : Arg) : String :=
  a.ty.text ++ " " ++ attrsText a.attrs ++ a.val.text

def Bundle.text (b : Bundle) : String :=
  quoted b.tag ++ "(" ++ commaSep (b.inputs.map TValue.text) ++ ")"

def Call.text (c : Call) : String :=
  let args := c.args.map Arg.text ++ if c.varArgDots then ["..."] else []
  let bundles := if c.bundles.isEmpty then "" else
    " [ " ++ commaSep (c.bundles.map Bundle.text) ++ " ]"
  optCC c.cc ++ attrsText c.retAttrs ++ optAddrSpace c.addrSpace ++ c.ty.text ++ " " ++
    c.callee.text ++ "(" ++ commaSep args ++ ")" ++ attrsSuffix c.fnAttrs ++ bundles

def AtomicOrdering.text : AtomicOrdering → String
  | .unordered => "unordered" | .monotonic => "monotonic" | .acquire => "acquire"
  | .release => "release" | .acq_rel => "acq_rel" | .seq_cst => "seq_cst"

def scopeText (s : Option String) : String :=
  match s with | some s => "syncscope(" ++ quoted s ++ ") " | none => ""

def Atomic.text (a : Atomic) : String := scopeText a.scope ++ a.ordering.text

def RMWOp.text : RMWOp → String
  | .xchg => "xchg" | .add => "add" | .sub => "sub" | .and => "and" | .nand => "nand"
  | .or => "or" | .xor => "xor" | .max => "max" | .min => "min" | .umax => "umax"
  | .umin => "umin" | .uinc_wrap => "uinc_wrap" | .udec_wrap => "udec_wrap"
  | .usub_cond => "usub_cond" | .usub_sat => "usub_sat" | .fadd => "fadd" | .fsub => "fsub"
  | .fmax => "fmax" | .fmin => "fmin" | .fmaximum => "fmaximum" | .fminimum => "fminimum"
  | .fmaximumnum => "fmaximumnum" | .fminimumnum => "fminimumnum"

def optAlign (a : Option Nat) : String :=
  match a with | some n => s!", align {n}" | none => ""

def atomicPre (a : Option Atomic) : String := if a.isSome then "atomic " else ""

/-- `elementwise ` of a `load atomic` or `store atomic`, printed after `volatile`. -/
def elementwiseText (a : Option Atomic) : String :=
  if a.any (·.elementwise) then "elementwise " else ""

def atomicPost (a : Option Atomic) : String :=
  match a with | some a => " " ++ a.text | none => ""

def TailKind.text : TailKind → String
  | .none => "" | .tail => "tail " | .musttail => "musttail " | .notail => "notail "

def castFlagsText (f : CastFlags) : String :=
  words [(f.nuw, "nuw"), (f.nsw, "nsw"), (f.nneg, "nneg"), (f.nonnull, "nonnull")]

def Clause.text : Clause → String
  | .catch v => "catch " ++ v.text
  | .filter v => "filter " ++ v.text

def Inst.text : Inst → String
  | .bin op f t a b => s!"{ibinOpText op} {iflagsText f}{t.text} {a.text}, {b.text}"
  | .fbin op m t a b =>
    let o := match op with
      | .fadd => "fadd" | .fsub => "fsub" | .fmul => "fmul" | .fdiv => "fdiv" | .frem => "frem"
    s!"{o} {m.text}{t.text} {a.text}, {b.text}"
  | .fneg m a => s!"fneg {m.text}{a.text}"
  | .icmp ss p t a b =>
    s!"icmp {if ss then "samesign " else ""}{icmpPredText p} {t.text} {a.text}, {b.text}"
  | .fcmp m p t a b => s!"fcmp {m.text}{p.text} {t.text} {a.text}, {b.text}"
  | .cast op f m v t =>
    -- `uitofp` takes its fast-math flags before `nneg` (`LLParser.cpp`, `kw_uitofp`).
    s!"{op.text} {m.text}{castFlagsText f}{v.text} to {t.text}"
  | .select m c a b => s!"select {m.text}{c.text}, {a.text}, {b.text}"
  | .phi m t inc =>
    s!"phi {m.text}{t.text} " ++ commaSep (inc.map fun (v, b) => s!"[ {v.text}, {lname b} ]")
  | .freeze v => "freeze " ++ v.text
  | .alloca ia se t n a as =>
    "alloca " ++ words [(ia, "inalloca"), (se, "swifterror")] ++ t.text ++
      (match n with | some n => ", " ++ n.text | none => "") ++ optAlign a ++
      (match as with | some n => s!", addrspace({n})" | none => "")
  | .load vol t p ato a =>
    s!"load {atomicPre ato}{if vol then "volatile " else ""}{elementwiseText ato}{t.text}, {p.text}" ++
      atomicPost ato ++ optAlign a
  | .store vol v p ato a =>
    s!"store {atomicPre ato}{if vol then "volatile " else ""}{elementwiseText ato}{v.text}, {p.text}" ++
      atomicPost ato ++ optAlign a
  | .cmpxchg w vol p c n sc s f a =>
    "cmpxchg " ++ words [(w, "weak"), (vol, "volatile")] ++ s!"{p.text}, {c.text}, {n.text} " ++
      scopeText sc ++ s!"{s.text} {f.text}{optAlign a}"
  | .atomicrmw vol ew op p v ato a =>
    "atomicrmw " ++ words [(vol, "volatile"), (ew, "elementwise")] ++
      s!"{op.text} {p.text}, {v.text} {ato.text}{optAlign a}"
  | .fence ato => "fence " ++ ato.text
  | .gep f t b is => s!"getelementptr {gepFlagsText f}" ++ commaSep (t.text :: b.text :: is.map TValue.text)
  | .extractvalue a is => "extractvalue " ++ commaSep (a.text :: is.map toString)
  | .insertvalue a v is => "insertvalue " ++ commaSep (a.text :: v.text :: is.map toString)
  | .extractelement v i => s!"extractelement {v.text}, {i.text}"
  | .insertelement v e i => s!"insertelement {v.text}, {e.text}, {i.text}"
  | .shufflevector a b m => s!"shufflevector {a.text}, {b.text}, {m.text}"
  | .bitextract t s o => s!"bitextract {t.text}, {s.text}, {o.text}"
  | .bitinsert b v o => s!"bitinsert {b.text}, {v.text}, {o.text}"
  | .vaArg l t => s!"va_arg {l.text}, {t.text}"
  | .call k m c => k.text ++ "call " ++ m.text ++ c.text
  | .landingpad t cl cs =>
    "landingpad " ++ t.text ++ (if cl then " cleanup" else "") ++
      String.join (cs.map (" " ++ ·.text))

def labelRef (n : Name) : String := "label " ++ lname n

def Term.text : Term → String
  | .ret none => "ret void"
  | .ret (some v) => "ret " ++ v.text
  | .br t => "br " ++ labelRef t
  | .condBr c t f => s!"br i1 {c.text}, {labelRef t}, {labelRef f}"
  | .switch c d cs =>
    s!"switch {c.text}, {labelRef d} [" ++
      String.join (cs.map fun (v, l) => s!"\n    {v.text}, {labelRef l}") ++ "\n  ]"
  | .indirectBr a ds => s!"indirectbr {a.text}, [" ++ commaSep (ds.map labelRef) ++ "]"
  | .invoke c n u => s!"invoke {c.text}\n          to {labelRef n} unwind {labelRef u}"
  | .callBr c d is =>
    s!"callbr {c.text}\n          to {labelRef d} [" ++ commaSep (is.map labelRef) ++ "]"
  | .resume v => "resume " ++ v.text
  | .unreachable => "unreachable"

def mdAttachments (md : List (String × Md)) : String :=
  String.join (md.map fun (k, m) => ", !" ++ mdName k ++ " " ++ m.text)

def DbgRecord.text (d : DbgRecord) : String :=
  "#" ++ d.kind ++ "(" ++ commaSep (d.args.map Md.text) ++ ")"

def Stmt.text {α : Type} (s : Stmt α) (op : α → String) : String :=
  String.join (s.dbg.map fun d => "    " ++ d.text ++ "\n") ++ "  " ++
    (match s.result with | some r => lname r ++ " = " | none => "") ++ op s.op ++
    mdAttachments s.md ++ "\n"

def Block.text (b : Block) : String :=
  b.label.text ++ ":\n" ++ String.join (b.insts.map (·.text Inst.text)) ++ b.term.text Term.text

def Linkage.text : Linkage → String
  | .private => "private" | .internal => "internal"
  | .available_externally => "available_externally" | .linkonce => "linkonce"
  | .linkonce_odr => "linkonce_odr" | .weak => "weak" | .weak_odr => "weak_odr"
  | .appending => "appending" | .common => "common" | .extern_weak => "extern_weak"
  | .external => "external"

def Symbol.text (s : Symbol) : String :=
  let opt {α} (o : Option α) (f : α → String) : String :=
    match o with | some x => f x ++ " " | none => ""
  opt s.linkage Linkage.text ++
  opt s.dsoLocal (fun b => if b then "dso_local" else "dso_preemptable") ++
  opt s.visibility (fun | .default => "default" | .hidden => "hidden"
                        | .protected => "protected") ++
  opt s.dllStorage (fun | .dllimport => "dllimport" | .dllexport => "dllexport") ++
  opt s.threadLocal (fun
    | .generalDynamic => "thread_local" | .localdynamic => "thread_local(localdynamic)"
    | .initialexec => "thread_local(initialexec)" | .localexec => "thread_local(localexec)") ++
  opt s.unnamedAddr (fun | .unnamed_addr => "unnamed_addr"
                         | .local_unnamed_addr => "local_unnamed_addr")

def comdatText (c : ComdatRef) : String :=
  match c with
  | .self => "comdat"
  | .named s => "comdat($" ++ nameText s ++ ")"

def GlobalVar.text (g : GlobalVar) : String :=
  let props : List String :=
    (match g.section with | some s => ["section " ++ quoted s] | none => []) ++
    (match g.partition with | some s => ["partition " ++ quoted s] | none => []) ++
    (match g.comdat with | some c => [comdatText c] | none => []) ++
    (match g.align with | some n => [s!"align {n}"] | none => []) ++
    (match g.codeModel with | some s => ["code_model " ++ quoted s] | none => []) ++
    g.md.map (fun (k, m) => "!" ++ mdName k ++ " " ++ m.text) ++ g.sanitizer
  gname g.name ++ " = " ++ g.sym.text ++ optAddrSpace g.addrSpace ++
    (if g.externallyInitialized then "externally_initialized " else "") ++
    (if g.isConstant then "constant " else "global ") ++ g.ty.text ++
    (match g.init with | some v => " " ++ v.text | none => "") ++
    String.join (props.map (", " ++ ·)) ++ attrsSuffix g.attrs ++ "\n"

def Alias.text (a : Alias) : String :=
  gname a.name ++ " = " ++ a.sym.text ++ (if a.ifunc then "ifunc " else "alias ") ++ a.ty.text ++
    ", " ++ (match a.aliaseeTy with | some t => t.text ++ " " | none => "") ++ a.aliasee.text ++
    (match a.partition with | some s => ", partition " ++ quoted s | none => "") ++
    String.join (a.md.map fun (k, m) => ", !" ++ mdName k ++ " " ++ m.text) ++ "\n"

def Param.text (p : Param) : String :=
  p.ty.text ++ attrsSuffix p.attrs ++ match p.name with | some n => " " ++ lname n | none => ""

def Function.text (f : Function) : String :=
  let params := f.params.map Param.text ++ if f.varArgs then ["..."] else []
  let opt {α} (o : Option α) (g : α → String) : String :=
    match o with | some x => " " ++ g x | none => ""
  let sym := { f.sym with unnamedAddr := none }
  let header :=
    sym.text ++ optCC f.cc ++ attrsText f.retAttrs ++ f.retTy.text ++ " " ++ gname f.name ++
      "(" ++ commaSep params ++ ")" ++
      opt f.sym.unnamedAddr (fun | .unnamed_addr => "unnamed_addr"
                                 | .local_unnamed_addr => "local_unnamed_addr") ++
      opt f.addrSpace (s!"addrspace({·})") ++ attrsSuffix f.fnAttrs ++
      opt f.section (("section " ++ quoted ·)) ++ opt f.partition (("partition " ++ quoted ·)) ++
      opt f.comdat comdatText ++ opt f.align (s!"align {·}") ++
      opt f.prefAlign (s!"prefalign({·})") ++ opt f.gc (("gc " ++ quoted ·)) ++
      opt f.pre (("prefix " ++ TValue.text ·)) ++ opt f.prologue (("prologue " ++ TValue.text ·)) ++
      opt f.personality (("personality " ++ TValue.text ·))
  let md := String.join (f.md.map fun (k, m) => "!" ++ mdName k ++ " " ++ m.text ++ " ")
  match f.body with
  | none => "declare " ++ md ++ header ++ "\n"
  | some bs => "define " ++ header ++ " " ++ md ++ "{\n" ++ "\n".intercalate (bs.map Block.text)
      ++ "}\n"

def ComdatKind.text : ComdatKind → String
  | .any => "any" | .exactmatch => "exactmatch" | .largest => "largest"
  | .nodeduplicate => "nodeduplicate" | .samesize => "samesize"

/-- The number of an unnamed global value (`@0`), `none` for a named one. -/
def Name.num? : Name → Option Nat
  | .num n => some n
  | .named _ => none

/-- **Merge texts by kind, numbered ones in increasing order**: at each step, the first list
whose next text is ready, that is named, or numbered below every number still to come in the
other lists. Each list keeps its order. -/
def mergeNumbered : Nat → List (List (Option Nat × String)) → List String
  | 0, ls => ls.flatten.map (·.2)
  | fuel + 1, ls =>
    let firstNum (l : List (Option Nat × String)) : Option Nat := l.findSome? (·.1)
    let ready (i : Nat) : Bool := match ls[i]? with
      | some ((none, _) :: _) => true
      | some ((some n, _) :: _) =>
        ls.zipIdx.all fun (l, j) => j == i || (firstNum l).all (n < ·)
      | _ => false
    let rest := ls.flatten.map (·.2)
    match (List.range ls.length).find? ready with
    | some i => match ls[i]? with
      | some ((_, t) :: l) => t :: mergeNumbered fuel (ls.set i l)
      | _ => rest
    | none => rest

/-- The texts of the global values: globals, aliases, functions. Each kind is printed in its
order, which the parser keeps (`Module` groups the kinds), so any interleaving re-parses to the
same module; but `LLParser` requires unnamed global values, of every kind, to be numbered in
increasing order ("expected to be numbered '@N' or greater"), so a numbered one comes after
every smaller-numbered one (`mergeNumbered`). Without numbered values across kinds: the globals,
then the aliases, then the functions. -/
def Module.globalValuesText (m : Module) : List String :=
  let gs := m.globals.map fun g => (g.name.num?, g.text)
  let as := m.aliases.map fun a => (a.name.num?, a.text)
  let fs := m.functions.map fun f => (f.name.num?, "\n" ++ f.text)
  mergeNumbered (gs.length + as.length + fs.length) [gs, as, fs]

/-- Print a module. -/
def Module.text (m : Module) : String :=
  let opt (o : Option String) (k : String) : String :=
    match o with | some s => k ++ " = " ++ quoted s ++ "\n" | none => ""
  opt m.sourceFilename "source_filename" ++ opt m.dataLayout "target datalayout" ++
    opt m.triple "target triple" ++
    String.join (m.asm.map fun s => "module asm " ++ quoted s ++ "\n") ++ "\n" ++
    String.join (m.types.map fun (n, d) => lname n ++ " = type " ++
      (match d with | .opaque => "opaque" | .ty t => t.text) ++ "\n") ++
    String.join (m.comdats.map fun (c, k) => "$" ++ nameText c ++ " = comdat " ++ k.text ++ "\n")
    ++ String.join m.globalValuesText ++ "\n" ++
    String.join (m.namedMd.map fun (n, es) =>
      "!" ++ mdName n ++ " = !{" ++ commaSep (es.map Md.text) ++ "}\n") ++
    String.join (m.mdNodes.map fun (i, n) => s!"!{i} = " ++ n.text ++ "\n")

end LLVM2Lean.Frontend.Raw

namespace LLVM2Lean.Frontend

/-- Print a raw module as `.ll` text. -/
def print (m : Raw.Module) : String := Raw.Module.text m

end LLVM2Lean.Frontend
