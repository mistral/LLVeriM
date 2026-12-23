import Vellvm.Syntax.LLVMAst
import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.Frontend.Elab.Func
import LLVM2Lean.Frontend.Parser.Attributes
import Equiv.Corr.Attrs

/-!
# Function attributes in `Corr`

`FnAttrRel site decl l a`: the Vellvm function-attribute list `l` (of a declaration, `decl`, or of a
call site) is the LLVM2Lean record `a : IR.FnAttrs`, which is what LLVM2Lean's elaborator makes of
the same attributes.

**How the relation is built.** `fnRaw? decl` reads each Vellvm attribute as the raw attribute
LLVM2Lean's parser makes of the same text (`LLVM2Lean.Frontend.Raw.Attr`, `LLVM2Lean/Frontend/Raw.lean:209-253`), by
an explicit table: one keyword constructor gives one keyword (`fnEnumName`), a keyword Vellvm's
lexer does not know (`FNATTR_UNKNOWN s`) is read only if `s` is in `unknownFnNames`, and a string
attribute only if its key is in `strKeys`. Every other attribute (an unknown keyword or key, an
unresolved group `#n`, `builtin`/`nobuiltin` on a call site, `convergent`, …) has no raw
counterpart, so the list is not related. The record is then **LLVM2Lean's own fold**
`Elab.elabFnAttrs site` (`Frontend/Elab/Attrs.lean:278-279`) of the raw list, with the fields the
elaborator sets around it (`declFix`, `callFix`). The relation therefore copies none of
`applyFnAttr`; an attribute the elaborator rejects is not related, and one it drops (`fnAttrsDropped`,
`uwtable`, `alignstack`, `vscale_range`, strings) is related to no field.

**Two-sided condition on dropped attributes.** An attribute that LLVM2Lean
drops is admitted only if Vellvm's semantics does not read it either. Vellvm's semantics reads
three function attributes, `nounwind`, `noreturn` and `nocreateundeforpoison` (`check_call_result`,
`Vellvm/Semantics/Attributes.lean:258-272`, through `fn_attr_is_*`, `Vellvm/Syntax/LLVMAst.lean:902-909`;
called at `Denotation.lean:644, 761, 972`); a `grep FNATTR_ Vellvm/Semantics` finds no other.
LLVM2Lean keeps all three in fields (`nounwind`, `noreturn`, `noCreatePoison`), and
`droppedFnNames_not_read` checks that no admitted dropped attribute is one of them.

**Drift.** `droppedFnNames_sub` checks by `decide` that every keyword this file admits as dropped is
in the vendored `Elab.fnAttrsDropped`, and `fnAttrsDropped_sub` the converse, up to the one named
exception `builtin`; since the fold is the elaborator's, a change of
`applyFnAttr` changes the relation, not a copy of it.

**What `FnAttrRel` does not say.** Corr relating a pair is a front-end fact: both front ends read the
same attributes. It is not a claim that an attribute is inert or that the two semantics agree on it.
Vellvm reads only the three attributes above and ignores the others; LLVM2Lean gives several of them
a meaning: `memory(…)` and the legacy `readonly`/`readnone`/… (an environment call may not touch
other memory, D-0029 for the parameter forms), `nofree` (D-0023), `willreturn`, `nosync`,
`norecurse` and `mustprogress` (UB in LLVM2Lean when violated, not checked by Vellvm), `allocsize`,
`allockind` and `"alloc-family"` (an environment allocator's result), `returns_twice`
(`unsupported`), and on declarations `noInfer` (`optnone`, `nobuiltin`, `"no-builtins"`). The
recorded differences belong to these: D-0023 (`memory(none)`, `nofree`, `norecurse` broken), D-0025
(writes under `memory(read)`), D-0029 (the parameter forms of `readonly`/`readnone`) and D-0035
(`mustprogress`/`willreturn`: a silent cycle diverges in Vellvm and is UB in LLVM2Lean). The three
attributes both sides read (`nounwind`, `noreturn`, `nocreateundeforpoison`; Vellvm in
`check_call_result`, LLVM2Lean in `IR/Sem/Env.lean:55,172` and `IR.noCreatePoisonRefused?`,
`IR/Sem/Callback.lean:1773`)
are related faithfully, field to field; whether the two readings agree is the simulation's question.
A simulation stated from `Corr` must take all of these as hypotheses or exclude them. "Dropped"
here means only that LLVM2Lean's front end does not read the attribute; it is not a claim that the
attribute is inert. String attributes are read by an explicit key list (`strKeys`), not a wildcard,
although Vellvm reads none of them and LLVM2Lean drops all but `"alloc-family"` and `"no-builtins"`.
The fragments are not widened: `InF0`/`InF1` (`inertFnAttr`) still decide which attributes the
theorems allow.

**One attribute per kind.** LLVM2Lean's parser keeps one attribute per kind, the last written, and
folds the legacy memory keywords into one `memory(…)` that replaces a written one
(`Parser.resolveFnList`, `Parser.mergeGroups`, `Frontend/Parser/Attributes.lean:497-524`). Vellvm
keeps the list as written, groups appended. `fnKindsNodup` asks for distinct kinds, counting every
legacy memory keyword as `memory`, so the parser's list is a permutation of `fnRaw?`'s and the fold
does not depend on the order (each field is set by one kind; `mem` is a meet).
-/

namespace Equiv.Corr

open Vellvm.Syntax.LLVMAst (fn_attr mem_loc mem_access_kind)

/-- The keyword of a Vellvm keyword attribute, as LLVM spells it (Vellvm's lexer,
`third_party/vellvm/src/ml/libvellvm/llvm_lexer.mll`, and `ShowAST.lean:440-516`). `none`: the
constructor is not a plain keyword (it has arguments, is a string, a group or `UNKNOWN`), or it is
not related:
- `FNATTR_Nobuiltin`, which Vellvm's parser makes of both `builtin` and `nobuiltin`
  (`llvm_parser.mly:1316,1333`): read as `nobuiltin` on a declaration only (`fnRaw?`), where LLVM
  rejects `builtin` (`Elab/Verify.lean:316`);
- `FNATTR_Builtin` (Vellvm's parser never makes it), `naked`, `no-jump-tables` as a keyword,
  `null_pointer_is_valid`, `indirect-tls-seg-refs`, `tls-load-hoist`: the elaborator rejects or has no
  such keyword;
- `convergent`: rejected on a declaration and on a call outside the GPU mode
  (`Elab/Attrs.lean:230-233`, `Elab/Func.lean:435-438`). -/
def fnEnumName : fn_attr → Option String
  | .FNATTR_Alwaysinline => some "alwaysinline"
  | .FNATTR_Cold => some "cold"
  | .FNATTR_Disable_sanitizer_instrumentation => some "disable_sanitizer_instrumentation"
  | .FNATTR_Fn_ret_thunk_extern => some "fn_ret_thunk_extern"
  | .FNATTR_Hot => some "hot"
  | .FNATTR_Inaccessiblememonly => some "inaccessiblememonly"
  | .FNATTR_Inaccessiblemem_or_argmemonly => some "inaccessiblemem_or_argmemonly"
  | .FNATTR_Inlinehint => some "inlinehint"
  | .FNATTR_Jumptable => some "jumptable"
  | .FNATTR_Minsize => some "minsize"
  | .FNATTR_Noduplicate => some "noduplicate"
  | .FNATTR_Nofree => some "nofree"
  | .FNATTR_Noimplicitfloat => some "noimplicitfloat"
  | .FNATTR_Noinline => some "noinline"
  | .FNATTR_Nomerge => some "nomerge"
  | .FNATTR_Nonlazybind => some "nonlazybind"
  | .FNATTR_Noprofile => some "noprofile"
  | .FNATTR_Noredzone => some "noredzone"
  | .FNATTR_Noreturn => some "noreturn"
  | .FNATTR_Norecurse => some "norecurse"
  | .FNATTR_Willreturn => some "willreturn"
  | .FNATTR_Nosync => some "nosync"
  | .FNATTR_Nounwind => some "nounwind"
  | .FNATTR_Nocreateundeforpoison => some "nocreateundeforpoison"
  | .FNATTR_Nosanitize_bounds => some "nosanitize_bounds"
  | .FNATTR_Nosanitize_coverage => some "nosanitize_coverage"
  | .FNATTR_Optforfuzzing => some "optforfuzzing"
  | .FNATTR_Optnone => some "optnone"
  | .FNATTR_Optsize => some "optsize"
  | .FNATTR_Readnone => some "readnone"
  | .FNATTR_Readonly => some "readonly"
  | .FNATTR_Writeonly => some "writeonly"
  | .FNATTR_Argmemonly => some "argmemonly"
  | .FNATTR_Returns_twice => some "returns_twice"
  | .FNATTR_Safestack => some "safestack"
  | .FNATTR_Sanitize_address => some "sanitize_address"
  | .FNATTR_Sanitize_memory => some "sanitize_memory"
  | .FNATTR_Sanitize_thread => some "sanitize_thread"
  | .FNATTR_Sanitize_hwaddress => some "sanitize_hwaddress"
  | .FNATTR_Sanitize_memtag => some "sanitize_memtag"
  | .FNATTR_Speculative_load_hardening => some "speculative_load_hardening"
  | .FNATTR_Speculatable => some "speculatable"
  | .FNATTR_Ssp => some "ssp"
  | .FNATTR_Sspstrong => some "sspstrong"
  | .FNATTR_Sspreq => some "sspreq"
  | .FNATTR_Strictfp => some "strictfp"
  | .FNATTR_Nocf_check => some "nocf_check"
  | .FNATTR_Shadowcallstack => some "shadowcallstack"
  | .FNATTR_Mustprogress => some "mustprogress"
  | _ => none

/-- The keywords Vellvm's lexer does not know and turns into `FNATTR_UNKNOWN s`
(`llvm_lexer.mll:510`, `llvm_parser.mly:1394`) that `Corr` reads, each as LLVM2Lean's keyword of
the same name: `nocallback` (a field) and the keywords of `Elab.fnAttrsDropped` without a Vellvm
keyword. Any other unknown keyword is not related. -/
def unknownFnNames : List String :=
  ["nocallback", "optdebug", "skipprofile", "sanitize_type", "sanitize_numerical_stability",
   "sanitize_realtime", "sanitize_realtime_blocking", "sanitize_alloc_token", "hybrid_patchable",
   "nooutline", "noipa", "flatten", "nodivergencesource"]

/-- The string attributes `Corr` reads, by key (no wildcard; a key not listed is not related). The
elaborator drops them all (`Elab/Attrs.lean:270`), but for `"alloc-family"`, kept at an environment
site, and the keys it reads elsewhere: `"no-builtins"` (`noInferOf`, a declaration's `noInfer`). They
are code-generation and optimisation settings (target, stack protector, frame pointer, fast-math
flags of the old function-level kind). Not listed: `"denormal-fp-math"` and `"denormal-fp-math-f32"`,
which make a caller's floating-point environment non-default (`Elab.fpEnvAttr`), and
`"no-builtin-<name>"`, which would need a wildcard. -/
def strKeys : List String :=
  ["target-cpu", "target-features", "tune-cpu", "stack-protector-buffer-size", "no-trapping-math",
   "min-legal-vector-width", "frame-pointer", "probe-stack", "zero-call-used-regs",
   "use-soft-float", "unsafe-fp-math", "no-nans-fp-math", "no-infs-fp-math",
   "no-signed-zeros-fp-math", "less-precise-fpmad", "correctly-rounded-divide-sqrt-fp-math",
   "disable-tail-calls", "no-jump-tables", "no-frame-pointer-elim",
   "no-frame-pointer-elim-non-leaf", "darwin-stkchk-strong-link", "alloc-family", "no-builtins"]

/-- An access kind of `memory(…)`. -/
def accRaw : mem_access_kind → LLVM2Lean.Frontend.Raw.ModRef
  | .ACC_None => .none
  | .ACC_Read => .read
  | .ACC_Write => .write
  | .ACC_Readwrite => .readwrite

/-- A location of `memory(…)` other than the default. -/
def locRaw? : mem_loc → Option LLVM2Lean.Frontend.Raw.MemLoc
  | .LOC_Argmem => some .argmem
  | .LOC_Inaccessiblemem => some .inaccessiblemem
  | .LOC_Errnomem => some .errnomem
  | .LOC_Default => none

/-- Vellvm's `memory(…)` as LLVM2Lean's raw one: an optional default entry first, then the
locations. LLVM's parser rejects a default after a location (`Parser.parseMemoryArgs`), so such a
list, or one with two defaults, is not related. -/
def memRaw? : List (mem_loc × mem_access_kind) → Option LLVM2Lean.Frontend.Raw.Attr
  | (.LOC_Default, k) :: ls =>
    (ls.mapM fun (l, k) => (locRaw? l).map (·, accRaw k)).map (.memory (some (accRaw k)))
  | ls => (ls.mapM fun (l, k) => (locRaw? l).map (·, accRaw k)).map (.memory none)

/-- **One attribute**, as LLVM2Lean's parser reads the same text; `decl`: on a declaration. `none`:
not related. -/
def fnRaw? (decl : Bool) : fn_attr → Option LLVM2Lean.Frontend.Raw.Attr
  | .FNATTR_Nobuiltin => if decl then some (.enum "nobuiltin") else none
  | .FNATTR_UNKNOWN s =>
    if unknownFnNames.contains s.toString then some (.enum s.toString) else none
  | .FNATTR_String s =>
    if strKeys.contains s.toString then some (.str s.toString none) else none
  | .FNATTR_Key_value (k, v) =>
    if strKeys.contains k.toString then some (.str k.toString (some v.toString)) else none
  | .FNATTR_Uwtable o => some (.uwtable (o.map fun b => if b then "sync" else "async"))
  | .FNATTR_Alignstack n => (paNat n).map .alignStack
  | .FNATTR_Vscale_range lo hi =>
    match paNat lo, hi.map paNat with
    | some l, none => some (.vscaleRange l none)
    | some l, some (some h) => some (.vscaleRange l (some h))
    | _, _ => none
  | .FNATTR_Allocsize n m =>
    match paNat n, m.map paNat with
    | some k, none => some (.allocSize k none)
    | some k, some (some j) => some (.allocSize k (some j))
    | _, _ => none
  | .FNATTR_Allockind s => some (.allocKind s.toString)
  | .FNATTR_Memory l => memRaw? l
  | f => (fnEnumName f).map .enum

/-- The kind under which LLVM2Lean's parser keeps one attribute of a list: `LLVM2Lean.Frontend.Raw.Attr.kind`, with
every legacy memory keyword counted as `memory` (`Parser.resolveFnList`). -/
def fnRawKind (a : LLVM2Lean.Frontend.Raw.Attr) : String :=
  match a with
  | .enum n => if (LLVM2Lean.Frontend.Parser.legacyMemory? n).isSome then "memory" else a.kind
  | _ => a.kind

/-- The kinds of a raw list are distinct. -/
def fnKindsNodup (rs : List LLVM2Lean.Frontend.Raw.Attr) : Bool := decide (rs.map fnRawKind).Nodup

/-- What `Elab.elabDecl` sets around the fold on a declaration (`Elab/Func.lean:1886-1891` at
llvm2lean v0.3.1): `convergent` off (it is rejected anyway), no joined `captures(ret: …)`
(`PAttrRel` relates no `ret:` component), `noInfer` from the raw list, and `optnone` when the raw
list has it (`:1891`). -/
def declFix (rs : List LLVM2Lean.Frontend.Raw.Attr) (a : LLVM2Lean.IR.FnAttrs) : LLVM2Lean.IR.FnAttrs :=
  { a with convergent := false, capturesRetJoined := [],
           noInfer := LLVM2Lean.Frontend.Elab.noInferOf true rs,
           optnone := rs.contains (.enum "optnone") }

/-- What `Elab.elabCall` sets around the fold on a call (`Elab/Func.lean:568-576`): `convergent`
off (no `convergent` is related) and `fpEnvNonDefault` off, since the calling definition has no
function attribute in `Corr` (`FuncRel`), so its floating-point environment is the default one. -/
def callFix (a : LLVM2Lean.IR.FnAttrs) : LLVM2Lean.IR.FnAttrs :=
  { a with convergent := false, fpEnvNonDefault := false }

/-- **The checker of `FnAttrRel`.** -/
def fnAttrs? (site : LLVM2Lean.Frontend.Elab.AttrSite) (decl : Bool) (l : List fn_attr)
    (a : LLVM2Lean.IR.FnAttrs) : Bool :=
  match l.mapM (fnRaw? decl) with
  | some rs =>
    fnKindsNodup rs &&
    match LLVM2Lean.Frontend.Elab.elabFnAttrs site rs with
    | .ok b => decide (a = if decl then declFix rs b else callFix b)
    | .error _ => false
  | none => false

/-- **Function attributes.** `FnAttrRel site decl l a`: every attribute of the Vellvm list `l` has
a raw LLVM2Lean counterpart (`fnRaw?`), of distinct kinds, and `a` is the elaborator's record of
them at `site` (`env` for a declaration or a call of one, `checked` for a call of a definition). -/
def FnAttrRel (site : LLVM2Lean.Frontend.Elab.AttrSite) (decl : Bool) (l : List fn_attr)
    (a : LLVM2Lean.IR.FnAttrs) : Prop :=
  fnAttrs? site decl l a = true

instance (site decl l a) : Decidable (FnAttrRel site decl l a) :=
  inferInstanceAs (Decidable (_ = true))

/-- No attribute is the empty record on a call. -/
theorem FnAttrRel.nil_call (site) : FnAttrRel site false [] {} := by
  unfold FnAttrRel fnAttrs?
  cases site <;> rfl

/-- On a call, an empty Vellvm list is related only to the empty record. -/
theorem FnAttrRel.nil_call_eq {site} {a : LLVM2Lean.IR.FnAttrs} (h : FnAttrRel site false [] a) :
    a = {} := by
  unfold FnAttrRel fnAttrs? at h
  cases site <;> exact (of_decide_eq_true (Bool.and_eq_true_iff.1 h).2 : a = callFix {})

/-! ## Definitions -/

/-- What `Elab.elabDecl` sets around the fold on a **definition** (`Elab/Func.lean:1886-1891` at
llvm2lean v0.3.1, site `AttrSite.forDefinition = .checked` under the default options): `convergent`
off (outside the GPU mode), no joined `captures(ret: …)` (set only at `env` sites), `optnone` when
the raw list has it (`:1891`), and `noInfer` at least `noInferOf false rs` (`optnone`). `Elab.elabModule` may then raise `noInfer` for a definition that is
not exact (`Frontend/Elab/Module.lean:971-975`: `linkonce_odr`, `weak_odr`, interposable), so the
relation leaves `noInfer` free above `noInferOf false rs`. Only `Module.wrInferred` (progress, not
the semantics) reads `noInfer`. -/
def defFix (rs : List LLVM2Lean.Frontend.Raw.Attr) (n : Bool) (a : LLVM2Lean.IR.FnAttrs) :
    LLVM2Lean.IR.FnAttrs :=
  { a with convergent := false, capturesRetJoined := [],
           noInfer := LLVM2Lean.Frontend.Elab.noInferOf false rs || n,
           optnone := rs.contains (.enum "optnone") }

/-- **The checker of `DefAttrRel`.** -/
def defAttrs? (l : List fn_attr) (a : LLVM2Lean.IR.FnAttrs) : Bool :=
  match l.mapM (fnRaw? false) with
  | some rs =>
    fnKindsNodup rs &&
    match LLVM2Lean.Frontend.Elab.elabFnAttrs .checked rs with
    | .ok b => decide (a = defFix rs a.noInfer b)
    | .error _ => false
  | none => false

/-- **Function attributes of a definition.** `DefAttrRel l a`: every attribute of the Vellvm list
`l` has a raw LLVM2Lean counterpart (`fnRaw? false`, as on a call site: `nobuiltin` is not related
on a definition), of distinct kinds, and `a` is the elaborator's record of them at the `checked`
site of a definition (`defFix`). As for `FnAttrRel`, this is a front-end fact, not a claim that the
attributes are inert: the fragments decide which ones the theorems allow (`inertFnAttr`, and
`FuncRel.attrs_inert` on the LLVM2Lean side). -/
def DefAttrRel (l : List fn_attr) (a : LLVM2Lean.IR.FnAttrs) : Prop :=
  defAttrs? l a = true

instance (l a) : Decidable (DefAttrRel l a) := inferInstanceAs (Decidable (_ = true))

/-- No attribute on a definition: the empty record, up to `noInfer`. -/
theorem DefAttrRel.nil {a : LLVM2Lean.IR.FnAttrs} (h : DefAttrRel [] a) :
    a = { noInfer := a.noInfer } := by
  unfold DefAttrRel defAttrs? at h
  exact (of_decide_eq_true (Bool.and_eq_true_iff.1 h).2 : a = defFix [] a.noInfer {})

/-- The empty record is related to no attribute. -/
theorem DefAttrRel.nil_empty : DefAttrRel [] {} := by
  unfold DefAttrRel defAttrs?; rfl

/-! ## The conditions on dropped attributes -/

/-- The keywords this file admits that the elaborator drops: those of `fnEnumName` and
`unknownFnNames` in no field. -/
def droppedFnNames : List String :=
  ["alwaysinline", "cold", "disable_sanitizer_instrumentation", "fn_ret_thunk_extern", "hot",
   "inlinehint", "jumptable", "minsize", "noduplicate", "noimplicitfloat", "noinline", "nomerge",
   "nonlazybind", "noprofile", "noredzone", "nosanitize_bounds", "nosanitize_coverage",
   "optforfuzzing", "optnone", "optsize", "safestack", "sanitize_address", "sanitize_memory",
   "sanitize_thread", "sanitize_hwaddress", "sanitize_memtag", "speculative_load_hardening", "ssp",
   "sspstrong", "sspreq", "strictfp", "nocf_check", "shadowcallstack", "nobuiltin",
   "optdebug", "skipprofile", "sanitize_type", "sanitize_numerical_stability", "sanitize_realtime",
   "sanitize_realtime_blocking", "sanitize_alloc_token", "hybrid_patchable", "nooutline", "noipa",
   "flatten", "nodivergencesource"]

/-- **Drift check**: every dropped keyword admitted here is in the
vendored `Elab.fnAttrsDropped` (`Frontend/Elab/Attrs.lean:157-167`). -/
theorem droppedFnNames_sub :
    droppedFnNames.all (LLVM2Lean.Frontend.Elab.fnAttrsDropped.contains ·) = true := by
  decide

/-- **Drift check, converse**: every keyword of the vendored `Elab.fnAttrsDropped` is admitted here,
except `builtin`. Vellvm's parser makes `FNATTR_Nobuiltin` of both `builtin` and `nobuiltin`
(`llvm_parser.mly:1316,1333`), so the two cannot be told apart and `builtin` is not related.
With `droppedFnNames_sub`, the two lists agree up to that one named exception, so a change of
`fnAttrsDropped` in either direction breaks the build. -/
theorem fnAttrsDropped_sub :
    LLVM2Lean.Frontend.Elab.fnAttrsDropped.all
      (fun n => droppedFnNames.contains n || n == "builtin") = true := by
  decide

/-- The keyword names Vellvm's semantics reads (`fn_attr_is_noreturn`, `fn_attr_is_nounwind`,
`fn_attr_is_nocreateundeforpoison`). -/
def vellvmReadFnNames : List String := ["noreturn", "nounwind", "nocreateundeforpoison"]

/-- The keywords Vellvm reads are exactly the constructors its semantics tests. -/
theorem vellvmReadFnNames_spec (f : fn_attr) :
    (Vellvm.Syntax.LLVMAst.fn_attr_is_noreturn f || Vellvm.Syntax.LLVMAst.fn_attr_is_nounwind f ||
      Vellvm.Syntax.LLVMAst.fn_attr_is_nocreateundeforpoison f) = true ↔
    ∃ n, fnEnumName f = some n ∧ n ∈ vellvmReadFnNames := by
  cases f <;> simp [fnEnumName, vellvmReadFnNames, Vellvm.Syntax.LLVMAst.fn_attr_is_noreturn,
    Vellvm.Syntax.LLVMAst.fn_attr_is_nounwind,
    Vellvm.Syntax.LLVMAst.fn_attr_is_nocreateundeforpoison]

/-- **Two-sided condition**: no dropped keyword is one Vellvm's
semantics reads. -/
theorem droppedFnNames_not_read :
    droppedFnNames.all (fun n => !vellvmReadFnNames.contains n) = true := by
  decide

/-- **Two-sided condition for string attributes**: Vellvm's semantics reads no
string or key-value attribute, since no `fn_attr_is_*` test is true of `FNATTR_String`/`FNATTR_Key_value`.
So every `strKeys` entry is "not read" on Vellvm's side, even those LLVM2Lean reads
(`"no-builtins"`, `"alloc-family"`), which the module doc lists among the attributes the simulation must
exclude or take as hypotheses. -/
theorem strAttrs_not_read (f : fn_attr)
    (hf : (∃ s, f = .FNATTR_String s) ∨ ∃ kv, f = .FNATTR_Key_value kv) :
    (Vellvm.Syntax.LLVMAst.fn_attr_is_noreturn f || Vellvm.Syntax.LLVMAst.fn_attr_is_nounwind f ||
      Vellvm.Syntax.LLVMAst.fn_attr_is_nocreateundeforpoison f) = false := by
  rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  simp [Vellvm.Syntax.LLVMAst.fn_attr_is_noreturn, Vellvm.Syntax.LLVMAst.fn_attr_is_nounwind,
    Vellvm.Syntax.LLVMAst.fn_attr_is_nocreateundeforpoison]

/-- Every keyword this file admits is either dropped (`droppedFnNames`) or a field the elaborator
sets: the classification above is complete. -/
theorem fnEnumName_classified (f : fn_attr) (n : String) (h : fnEnumName f = some n) :
    n ∈ droppedFnNames ∨ n ∈ ["nofree", "noreturn", "norecurse", "willreturn", "nosync",
      "nounwind", "nocreateundeforpoison", "readnone", "readonly", "writeonly", "argmemonly",
      "inaccessiblememonly", "inaccessiblemem_or_argmemonly", "returns_twice", "speculatable",
      "mustprogress"] := by
  cases f <;> simp [fnEnumName] at h <;> subst h <;> simp [droppedFnNames]

theorem unknownFnNames_classified :
    unknownFnNames.all (fun n => n == "nocallback" || droppedFnNames.contains n) = true := by
  decide

end Equiv.Corr
