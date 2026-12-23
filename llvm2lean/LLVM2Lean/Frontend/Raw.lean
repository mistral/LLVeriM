import LLVM2Lean.IR.Basic
import LLVM2Lean.IR.Ops

/-!
# The raw AST: LLVM textual IR as written (docs: reading a module, "From text to a module")

The output of `Frontend.Parser.parseModule` and the input of `Frontend.Printer`. It is faithful to
the `.ll` syntax of LLVM 23 rather than to the semantics: names are strings (`%x`, `@f`, `%1`),
phis are instructions, named types are references, and every flag, calling convention and operand
bundle of the source survives, with the attributes and metadata attachments LLVM keeps (one
attribute per kind, one attachment per kind on an instruction), so that the printer can reproduce
the module and an `llvm-as`/`opt -S` round trip can check the parser (docs: reading a module,
"Checking the parser by round trip").

Policy is mostly not decided here: constructs the elaborator refuses (`callbr`, inline assembly,
fast-math flags such as `reassoc`, …) are parsed into data so that the elaborator can refuse them,
with a message naming the construct. The parser refuses only constructs it does not parse
(`uselistorder` directives, Windows exception handling, target extension types, `ptrauth`
constants, `riscv_vls_cc`, module summaries). What the parser does decide is purely syntactic:

* implicit numbering is made explicit: unnamed parameters, unnamed blocks (the entry block) and
  unnamed non-`void` instructions receive the number LLVM gives them (`LLParser.cpp:4057-4120`,
  `NumberedValues.h`), so every value and block in the AST has a `Name`;
* attribute group references `#N` are replaced by the group's attributes;
* legacy typed pointers `T*` become `ptr`.

Integer and cast flags reuse the shared vocabularies of `IR.Ops` (`IFlags`, `CastFlags`,
`GepFlags`, `ICmpPred`, `IBinOp`) so that elaboration is a renaming. Floating-point literals keep
their spelling: the semantics treats floats as bits (docs: floating point, "Values are their bits")
and the elaborator converts.
-/

namespace LLVM2Lean.Frontend.Raw

open LLVM2Lean.IR (FTy IBinOp IFlags ICmpPred CastFlags GepFlags)

/-- An identifier without its sigil: named (`%x`, `@"a b"`, decoded) or numbered (`%1`, `@0`).
`%"1"` is the *named* value `"1"`, distinct from the numbered `%1`, as in LLVM. -/
inductive Name where
  | named (s : String)
  | num (n : Nat)
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

/-- A name for error messages (`x`, `"a b"`, `3`), without its sigil. -/
def Name.describe : Name → String
  | .named s => if s.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-' || c == '$')
                  && !s.isEmpty then s else "\"" ++ s ++ "\""
  | .num n => toString n

/-- Types as written. `named` is a reference to a `%T = type …` definition; `fn` only occurs as
the explicit callee type of a call (`call i32 (ptr, ...) @printf(…)`) or in a type definition. -/
inductive Ty where
  | void
  | int (w : Nat)
  /-- The byte type `bN` (`LangRef c46feed:4745-4782`). -/
  | byte (w : Nat)
  | fp (f : FTy)
  | ptr (addrSpace : Nat)
  | vec (scalable : Bool) (n : Nat) (elt : Ty)
  | arr (n : Nat) (elt : Ty)
  | struct (packed : Bool) (fields : List Ty)
  | named (n : Name)
  | fn (ret : Ty) (params : List Ty) (varArgs : Bool)
  | label
  | metadata
  | token
  | x86_amx
  /-- PowerPC's double-double (parsed so that the front end can reject it). -/
  | ppc_fp128
  deriving Repr, BEq, Inhabited

/-- All LLVM conversions; `IR.CastOp` and `IR.FCastOp` are the subsets the semantics supports. -/
inductive CastOp where
  | trunc | zext | sext | fptrunc | fpext | fptoui | fptosi | uitofp | sitofp
  | ptrtoint | ptrtoaddr | inttoptr | bitcast | addrspacecast
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Floating-point binary operations, as parsed; the elaborator maps them onto `IR.FBinOp`. -/
inductive FBinOp where
  | fadd | fsub | fmul | fdiv | frem
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `fcmp` predicates. -/
inductive FCmpPred where
  | ffalse | oeq | ogt | oge | olt | ole | one | ord | ueq | ugt | uge | ult | ule | une | uno
  | ftrue
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Fast-math flags, kept as data (`LLParser.h` `EatFastMathFlagsIfPresent`). -/
structure FastMath where
  fast : Bool := false
  nnan : Bool := false
  ninf : Bool := false
  nsz : Bool := false
  arcp : Bool := false
  contract : Bool := false
  afn : Bool := false
  reassoc : Bool := false
  deriving Repr, BEq, Inhabited, DecidableEq

mutual

/-- Operands and constants (`LLParser::parseValID`). Constants are values too: LLVM accepts any
constant, including constant expressions, wherever an operand is expected. -/
inductive Value where
  | «local» (n : Name)
  | global (n : Name)
  /-- An integer literal, as the value written (`-1`, `42`, `u0xFF` = 255, `s0xF` = -1; see
  `Lexer.hexIntValue`). Its width comes from the surrounding type, and LLVM truncates the written
  value to that width (`APSInt::extOrTrunc`, `LLParser.cpp:6866`): `i8 300` is `i8 44`,
  `i8 255` is `i8 -1`. The elaborator must reduce modulo `2^w`, not reject. -/
  | int (v : Int)
  /-- A floating-point literal, by its spelling (`1.500000e+00`, `0x3FF8000000000000`). -/
  | float (spelling : String)
  | bool (b : Bool)
  | null
  | none
  | undef
  | poison
  | zeroinitializer
  | struct (packed : Bool) (elts : List TValue)
  | array (elts : List TValue)
  | vector (elts : List TValue)
  /-- `c"…"`, as bytes. -/
  | cstring (bytes : Array UInt8)
  | blockAddress (fn : Name) (block : Name)
  | dsoLocalEquivalent (fn : Name)
  | noCfi (fn : Name)
  | inlineAsm (sideEffect alignStack intelDialect unwind : Bool) (asm constraints : String)
  | splat (v : TValue)
  | cast (op : CastOp) (v : TValue) (to : Ty)
  /-- A binary constant expression; LLVM 23 keeps only `add`, `sub` and `xor`. -/
  | bin (op : IBinOp) (flags : IFlags) (a b : TValue)
  | gep (flags : GepFlags) (inRange : Option (Int × Int)) (srcTy : Ty) (base : TValue)
      (indices : List TValue)
  | extractelement (vec idx : TValue)
  | insertelement (vec elt idx : TValue)
  | shufflevector (a b mask : TValue)
  /-- A metadata operand (`metadata !5`, `metadata i32 %x`), e.g. of `llvm.dbg.*` calls. -/
  | md (m : Md)
  deriving Repr, BEq

/-- A typed operand `ty val`. -/
structure TValue where
  ty : Ty
  val : Value
  deriving Repr, BEq

/-- Metadata (`LLParser::parseMetadata`). Kept as an uninterpreted tree: the semantics reads the
payloads it needs (`!range`, `!align`, …, see `Frontend.Metadata`) and nothing is dropped. -/
inductive Md where
  /-- `!42`, a reference to a numbered node. -/
  | ref (id : Nat)
  /-- `!"…"`, as bytes: metadata strings (file names, …) need not be UTF-8. -/
  | str (bytes : Array UInt8)
  /-- `!{…}` (`distinct !{…}` when `distinct`). -/
  | tuple (distinct : Bool) (elts : List Md)
  /-- A specialized node `!DILocation(line: 3, scope: !4)`, fields as written. -/
  | node (distinct : Bool) (kind : String) (fields : List MdField)
  /-- A value used as metadata: `i32 7`, `ptr %x`. -/
  | value (v : TValue)
  /-- `null` inside a tuple or a field. -/
  | null
  deriving Repr, BEq

/-- One field of a specialized node: `name: value` or positional (`DIExpression` operands). -/
structure MdField where
  name : Option String
  val : MdFieldVal
  deriving Repr, BEq

/-- Field values of specialized nodes. -/
inductive MdFieldVal where
  | md (m : Md)
  | int (v : Int)
  | str (bytes : Array UInt8)
  /-- A list of nodes, `{!1, !2}` (e.g. `operands:` of `!GenericDINode`). -/
  | list (elts : List Md)
  /-- A keyword (`DW_TAG_member`, `true`, `FullDebug`) or a `|`-separated flag set
  (`DIFlagPrototyped | DIFlagAllCallsDescribed`). -/
  | ident (parts : List String)
  deriving Repr, BEq

end

instance : Inhabited Value := ⟨.null⟩
instance : Inhabited TValue := ⟨⟨.ptr 0, .null⟩⟩
instance : Inhabited Md := ⟨.null⟩
instance : Inhabited MdFieldVal := ⟨.md .null⟩
instance : Inhabited MdField := ⟨⟨none, default⟩⟩

/-! ## Attributes -/

/-- Access kinds of `memory(…)`. -/
inductive ModRef where
  | none | read | write | readwrite
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Location kinds of `memory(…)` in LLVM 23 (`LLParser.cpp:2670-2690`). -/
inductive MemLoc where
  | argmem | inaccessiblemem | errnomem | target_mem | target_mem0 | target_mem1
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Components of `captures(…)` (`LLParser::parseCapturesAttr`). -/
inductive CaptureComp where
  | none | address | address_is_null | provenance | read_provenance
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Attributes of functions, parameters and return values. Lists are *resolved* by the parser as
LLVM's `AttrBuilder` resolves them: at most one attribute per kind (the last written wins; an
attribute group `#N` is merged on top of the inline attributes, so its attributes win), legacy
memory keywords on functions folded into one `memory(…)`, `nocapture` stored as `captures(none)`
(see `Parser.addAttr`). `align` on a function is moved to `Function.align`. Which attribute is legal
at which position is checked by the parser against LLVM's table (`Attributes.td`); what each
means is the semantics' business (docs: attributes and operand bundles, "Where attributes are
checked"). -/
inductive Attr where
  /-- An attribute without argument: `noundef`, `nonnull`, `nounwind`, `readonly`, … -/
  | enum (name : String)
  /-- `align N` (also `align(N)` and `align=N` in groups). -/
  | align (n : Nat)
  /-- `alignstack(N)`. -/
  | alignStack (n : Nat)
  /-- `dereferenceable(N)`, `dereferenceable_or_null(N)`, `dead_on_return(N)`. -/
  | bytes (name : String) (n : Nat)
  /-- `byval(T)`, `sret(T)`, `byref(T)`, `inalloca(T)`, `preallocated(T)`, `elementtype(T)`. -/
  | type (name : String) (t : Ty)
  /-- `range(iN lo, hi)`: the half-open, possibly wrapping interval `[lo, hi)` of `iN` values.
  The bounds are as written and fit `N` bits (checked by the parser); `range(iN 0, 0)` is the
  *empty* set (`ConstantRange(0, 0)`: every value violates it, so the value is poison), and
  `lo = hi ≠ 0` is rejected by the parser, as by LLVM. -/
  | range (ty : Ty) (lo hi : Int)
  /-- `initializes((lo, hi), …)`. -/
  | initializes (ranges : List (Int × Int))
  /-- `captures(c, …)` and `captures(c, …, ret: c, …)`. -/
  | captures (other : List CaptureComp) (ret : Option (List CaptureComp))
  /-- `memory(k, loc: k, …)`: the default access kind if written, then per-location kinds. -/
  | memory (default : Option ModRef) (locs : List (MemLoc × ModRef))
  /-- `nofpclass(nan inf …)` or `nofpclass(N)`. -/
  | noFPClass (tests : List String) (mask : Option Nat)
  /-- `allocsize(n[, m])`. -/
  | allocSize (elemSize : Nat) (numElems : Option Nat)
  /-- `allockind("alloc,zeroed")`. -/
  | allocKind (kinds : String)
  /-- `uwtable`, `uwtable(sync)`, `uwtable(async)`. -/
  | uwtable (kind : Option String)
  /-- `vscale_range(n[, m])`. -/
  | vscaleRange (lo : Nat) (hi : Option Nat)
  /-- `denormal_fpenv(…)`, kept as the text between the parentheses. -/
  | denormalFPEnv (spec : String)
  /-- A string attribute `"key"` or `"key"="value"`. -/
  | str (key : String) (val : Option String)
  deriving Repr, BEq, Inhabited

/-- The kind of an attribute, as LLVM's `Attribute::AttrKind` names it: attributes of one kind
replace each other. `nocapture` is `captures(none)` and `dead_on_return` with or without bytes is
one kind; a string attribute's kind starts with `"`, so it never equals another kind. -/
def Attr.kind : Attr → String
  | .enum "nocapture" => "captures"
  | .enum n => n
  | .align _ => "align"
  | .alignStack _ => "alignstack"
  | .bytes n _ => n
  | .type n _ => n
  | .range .. => "range"
  | .initializes _ => "initializes"
  | .captures .. => "captures"
  | .memory .. => "memory"
  | .noFPClass .. => "nofpclass"
  | .allocSize .. => "allocsize"
  | .allocKind _ => "allockind"
  | .uwtable _ => "uwtable"
  | .vscaleRange .. => "vscale_range"
  | .denormalFPEnv _ => "denormal_fpenv"
  | .str k _ => "\"" ++ k

/-- Calling conventions: a keyword (`fastcc`, `ccc`, …) or `cc N`. -/
inductive CallConv where
  | named (s : String)
  | num (n : Nat)
  deriving Repr, BEq, Inhabited, DecidableEq

/-! ## Instructions -/

/-- A call argument: `ty attrs val`. -/
structure Arg where
  ty : Ty
  attrs : List Attr := []
  val : Value
  deriving Repr, BEq, Inhabited

/-- An operand bundle `"tag"(ty v, …)`. -/
structure Bundle where
  tag : String
  inputs : List TValue
  deriving Repr, BEq, Inhabited

/-- The call part shared by `call`, `invoke` and `callbr`. `ty` is the type as written: the
return type, or the whole function type for variadic and indirect calls that spell it. -/
structure Call where
  cc : Option CallConv := none
  retAttrs : List Attr := []
  addrSpace : Option Nat := none
  ty : Ty
  callee : Value
  args : List Arg
  /-- The `...` that ends the argument list of a `musttail` call in a variadic function. -/
  varArgDots : Bool := false
  fnAttrs : List Attr := []
  bundles : List Bundle := []
  deriving Repr, BEq, Inhabited

inductive TailKind where
  | none | tail | musttail | notail
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Atomic orderings. -/
inductive AtomicOrdering where
  | unordered | monotonic | acquire | release | acq_rel | seq_cst
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `syncscope("…")? ordering` of an atomic access. `elementwise` is the keyword of a `load atomic`
or `store atomic` (`LangRef c46feed:12364`, `:12504`); `atomicrmw` keeps its own flag, and a `fence`
never has it. -/
structure Atomic where
  scope : Option String := none
  ordering : AtomicOrdering
  elementwise : Bool := false
  deriving Repr, BEq, Inhabited

/-- `atomicrmw` operations. -/
inductive RMWOp where
  | xchg | add | sub | and | nand | or | xor | max | min | umax | umin | uinc_wrap | udec_wrap
  | usub_cond | usub_sat | fadd | fsub | fmax | fmin | fmaximum | fminimum | fmaximumnum
  | fminimumnum
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `landingpad` clauses. -/
inductive Clause where
  | «catch» (v : TValue)
  | filter (v : TValue)
  deriving Repr, BEq, Inhabited

/-- Non-terminator instructions. Operand types are kept where the syntax writes them.

An `align : Option Nat` of `alloca`, `load`, `store`, `cmpxchg` or `atomicrmw` is the alignment
written; `none` means the *ABI alignment of the type* (`load`/`store`: `getABITypeAlign`;
`alloca`: `getPrefTypeAlign`; atomics: the store size), not 1 (`LLParser::parseLoad`, …). -/
inductive Inst where
  | bin (op : IBinOp) (flags : IFlags) (ty : Ty) (a b : Value)
  | fbin (op : FBinOp) (fmf : FastMath) (ty : Ty) (a b : Value)
  | fneg (fmf : FastMath) (a : TValue)
  | icmp (sameSign : Bool) (pred : ICmpPred) (ty : Ty) (a b : Value)
  | fcmp (fmf : FastMath) (pred : FCmpPred) (ty : Ty) (a b : Value)
  | cast (op : CastOp) (flags : CastFlags) (fmf : FastMath) (v : TValue) (to : Ty)
  | select (fmf : FastMath) (c a b : TValue)
  | phi (fmf : FastMath) (ty : Ty) (incoming : List (Value × Name))
  | freeze (v : TValue)
  | alloca (inalloca swifterror : Bool) (ty : Ty) (count : Option TValue) (align : Option Nat)
      (addrSpace : Option Nat)
  | load (volatile : Bool) (ty : Ty) (ptr : TValue) (atomic : Option Atomic) (align : Option Nat)
  | store (volatile : Bool) (v ptr : TValue) (atomic : Option Atomic) (align : Option Nat)
  | cmpxchg (weak volatile : Bool) (ptr cmp new : TValue) (scope : Option String)
      (success failure : AtomicOrdering) (align : Option Nat)
  | atomicrmw (volatile elementwise : Bool) (op : RMWOp) (ptr v : TValue) (atomic : Atomic)
      (align : Option Nat)
  | fence (atomic : Atomic)
  | gep (flags : GepFlags) (srcTy : Ty) (base : TValue) (indices : List TValue)
  | extractvalue (agg : TValue) (indices : List Nat)
  | insertvalue (agg v : TValue) (indices : List Nat)
  | extractelement (vec idx : TValue)
  | insertelement (vec elt idx : TValue)
  | shufflevector (a b mask : TValue)
  /-- `bitextract ty, src, off` (`LangRef c46feed:11944-11990`). -/
  | bitextract (ty : Ty) (src off : TValue)
  /-- `bitinsert base, v, off` (`LangRef c46feed:11992-12037`). -/
  | bitinsert (base v off : TValue)
  | vaArg (list : TValue) (ty : Ty)
  | call (kind : TailKind) (fmf : FastMath) (c : Call)
  | landingpad (ty : Ty) (cleanup : Bool) (clauses : List Clause)
  deriving Repr, BEq, Inhabited

/-- Terminators. -/
inductive Term where
  | ret (v : Option TValue)
  | br (target : Name)
  | condBr (cond : Value) (t f : Name)
  | switch (cond : TValue) (dflt : Name) (cases : List (TValue × Name))
  | indirectBr (addr : TValue) (dests : List Name)
  | invoke (c : Call) (normal unwind : Name)
  | callBr (c : Call) (dflt : Name) (indirect : List Name)
  | resume (v : TValue)
  | unreachable
  deriving Repr, BEq, Inhabited

/-- A debug record `#dbg_value(…)`, `#dbg_declare(…)`, …: the record kind and its metadata
operands. Records carry no semantics; they are kept so that the round trip is exact. -/
structure DbgRecord where
  kind : String
  args : List Md
  deriving Repr, BEq, Inhabited

/-- An instruction or terminator with its result name, metadata attachments (`!tbaa !5`, …) and
the debug records written before it. The parser keeps *one attachment per kind*, the last written
(`Instruction::setMetadata` replaces: `load …, !range !0, !range !1` has `!range !1`), in
first-written order. Globals and functions keep every attachment, repeated kinds included, as
LLVM does (`GlobalObject::addMetadata`). -/
structure Stmt (α : Type) where
  result : Option Name := none
  op : α
  md : List (String × Md) := []
  dbg : List DbgRecord := []
  deriving Repr, BEq, Inhabited

/-- A basic block. Phis are ordinary leading instructions; turning them into block parameters is
the elaborator's job (docs: reading a module, "Phis as block parameters"). -/
structure Block where
  label : Name
  insts : List (Stmt Inst)
  term : Stmt Term
  deriving Repr, BEq, Inhabited

/-! ## Top-level entities -/

inductive Linkage where
  | «private» | internal | available_externally | linkonce | linkonce_odr | weak | weak_odr
  | appending | common | extern_weak | external
  deriving Repr, BEq, Inhabited, DecidableEq

inductive Visibility where
  | default | hidden | «protected»
  deriving Repr, BEq, Inhabited, DecidableEq

inductive DLLStorage where
  | dllimport | dllexport
  deriving Repr, BEq, Inhabited, DecidableEq

inductive UnnamedAddr where
  | unnamed_addr | local_unnamed_addr
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `thread_local` and its optional model. -/
inductive ThreadLocal where
  | generalDynamic | localdynamic | initialexec | localexec
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Linkage and the other symbol properties shared by globals, aliases and functions. -/
structure Symbol where
  linkage : Option Linkage := none
  /-- `some true` for `dso_local`, `some false` for `dso_preemptable`. -/
  dsoLocal : Option Bool := none
  visibility : Option Visibility := none
  dllStorage : Option DLLStorage := none
  threadLocal : Option ThreadLocal := none
  unnamedAddr : Option UnnamedAddr := none
  deriving Repr, BEq, Inhabited

/-- `comdat` (the symbol's own comdat) or `comdat($name)`. -/
inductive ComdatRef where
  | self
  | named (s : String)
  deriving Repr, BEq, Inhabited

/-- A global variable. `init = none` exactly for declarations (`external global`). -/
structure GlobalVar where
  name : Name
  sym : Symbol := {}
  addrSpace : Option Nat := none
  externallyInitialized : Bool := false
  isConstant : Bool
  ty : Ty
  init : Option Value := none
  «section» : Option String := none
  partition : Option String := none
  comdat : Option ComdatRef := none
  align : Option Nat := none
  codeModel : Option String := none
  /-- `no_sanitize_address`, `sanitize_memtag`, … -/
  sanitizer : List String := []
  md : List (String × Md) := []
  attrs : List Attr := []
  deriving Repr, BEq, Inhabited

/-- An alias `@a = alias T, ptr @g` or an ifunc `@i = ifunc T, ptr @resolver`. -/
structure Alias where
  name : Name
  sym : Symbol := {}
  ifunc : Bool := false
  ty : Ty
  /-- The aliasee's type when written: LLVM omits it before a constant expression
  (`alias i8, getelementptr (…)`) and writes it otherwise (`alias i32, ptr @g`). -/
  aliaseeTy : Option Ty
  aliasee : Value
  partition : Option String := none
  md : List (String × Md) := []
  deriving Repr, BEq, Inhabited

/-- A formal parameter. Names are always present in definitions after parsing (unnamed ones are
numbered); declarations may omit them. -/
structure Param where
  ty : Ty
  attrs : List Attr := []
  name : Option Name := none
  deriving Repr, BEq, Inhabited

/-- A function declaration (`body = none`) or definition. -/
structure Function where
  name : Name
  sym : Symbol := {}
  cc : Option CallConv := none
  retAttrs : List Attr := []
  retTy : Ty
  params : List Param
  varArgs : Bool := false
  addrSpace : Option Nat := none
  fnAttrs : List Attr := []
  «section» : Option String := none
  partition : Option String := none
  comdat : Option ComdatRef := none
  align : Option Nat := none
  prefAlign : Option Nat := none
  gc : Option String := none
  pre : Option TValue := none
  prologue : Option TValue := none
  personality : Option TValue := none
  md : List (String × Md) := []
  body : Option (List Block) := none
  deriving Repr, BEq, Inhabited

/-- A named type definition `%T = type …`. -/
inductive TypeDef where
  | opaque
  | ty (t : Ty)
  deriving Repr, BEq, Inhabited

/-- Comdat selection kinds. -/
inductive ComdatKind where
  | any | exactmatch | largest | nodeduplicate | samesize
  deriving Repr, BEq, Inhabited, DecidableEq

/-- A module. Top-level entities are grouped by kind, each group in source order. -/
structure Module where
  sourceFilename : Option String := none
  dataLayout : Option String := none
  triple : Option String := none
  asm : List String := []
  types : List (Name × TypeDef) := []
  comdats : List (String × ComdatKind) := []
  globals : List GlobalVar := []
  aliases : List Alias := []
  functions : List Function := []
  namedMd : List (String × List Md) := []
  mdNodes : List (Nat × Md) := []
  deriving Repr, BEq, Inhabited

/-! ## Queries -/

/-- Whether a call returns `void`; its type is either the return type or a function type. -/
def Call.returnsVoid (c : Call) : Bool :=
  match c.ty with
  | .void | .fn .void _ _ => true
  | _ => false

/-- Whether an instruction produces no value, so that it takes no result name. -/
def Inst.isVoid : Inst → Bool
  | .store .. | .fence .. => true
  | .call _ _ c => c.returnsVoid
  | _ => false

/-- Whether a terminator produces no value. -/
def Term.isVoid : Term → Bool
  | .invoke c .. | .callBr c .. => c.returnsVoid
  | _ => true

/-- The labels a terminator may branch to, in syntactic order. -/
def Term.successors : Term → List Name
  | .ret _ | .resume _ | .unreachable => []
  | .br t => [t]
  | .condBr _ t f => [t, f]
  | .switch _ d cs => d :: cs.map (·.2)
  | .indirectBr _ ds => ds
  | .invoke _ n u => [n, u]
  | .callBr _ d is => d :: is

/-- The metadata attached to a statement under `kind` (`"range"`, `"tbaa"`, …). -/
def Stmt.attachment? {α : Type} (s : Stmt α) (kind : String) : Option Md :=
  -- The parser keeps one attachment per kind on statements (the last written, as LLVM's
  -- `setMetadata`); the reverse search keeps that rule for hand-built statements too.
  (s.md.reverse.find? (·.1 == kind)).map (·.2)

/-- The definition of a named type. -/
def Module.typeDef? (m : Module) (n : Name) : Option TypeDef :=
  (m.types.find? (·.1 == n)).map (·.2)

/-- The text of a metadata string, when it is UTF-8. -/
def Md.string? : Md → Option String
  | .str b => String.fromUTF8? ⟨b⟩
  | _ => none

/-- A numbered metadata node. Linear in the number of nodes: for repeated lookups build a
`MdIndex` once (`Frontend.Metadata`, `Module.mdIndex`). -/
def Module.mdNode? (m : Module) (id : Nat) : Option Md :=
  (m.mdNodes.find? (·.1 == id)).map (·.2)

end LLVM2Lean.Frontend.Raw
