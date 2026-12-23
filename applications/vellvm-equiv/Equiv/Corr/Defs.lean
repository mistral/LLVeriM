import Equiv.Bridge.Ty
import Equiv.Corr.Attrs
import Equiv.Corr.FnAttrs
import Vellvm.Syntax.CFG
import Vellvm.Syntax.AstLib
import Vellvm.Utils.Assoc
import Vellvm.Semantics.IntrinsicsDefinitions
import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Syntax.Builtin
import LLVM2Lean.Frontend.Elab.DefaultLayout
import LLVM2Lean.Frontend.Strip
import Equiv.Bridge.Float
import Vellvm.Semantics.VellvmFloats

/-!
# Program correspondence `Corr`

`Corr p m`: the Vellvm program `p : mcfg dtyp` and the LLVM2Lean module `m : IR.Module` are the same
program, read by two different front ends. The Vellvm side is the linked, type-converted program
that `TopLevel.interpreter` runs: `convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog))`
(`Vellvm/Semantics/TopLevel.lean:327-335`); the LLVM2Lean side is the elaborator's module
(`LLVM2Lean/Frontend/Elab.lean`). Nothing is proved about either front end: `corr?`
(`Equiv/Corr/Check.lean`) validates a given pair, and `corr?_sound` (`Equiv/Corr/Sound.lean`) says it
only accepts pairs in `Corr`.

## What is related to what

* **Functions by name.** Vellvm's definitions and `m.funcs` are related in order, one by one
  (`ModRel`): the elaborator numbers the definitions in source order (`FnId`), as `mcfg_of_tle` lists
  them. The names are `string.ofString fn.name` (`FuncRel`) and are distinct (`ModRel`), so a call
  `@f` and `Callee.defined i` designate the same function (`CallRel`).
* **Blocks by label.** A function witness `FnWit` lists, for each LLVM2Lean label `l`, the Vellvm
  block id `labels[l]`; label `0` is the entry `init`. The Vellvm block of a label is the first one
  with that id (`findBlock`, Vellvm's `ocfg_map` keeps the first). The elaborator drops unreachable
  blocks, so Vellvm may have more blocks than LLVM2Lean; those are related to nothing.
* **Registers through a renaming.** LLVM2Lean's operands are de Bruijn levels into a scope
  (`Opd.loc`, `IR/Syntax/Ast.lean:136-141`): the first `inherit` slots of the immediate dominator's
  scope, then the block's parameters (the function's for the entry, the φ-nodes for the others), then
  one slot per instruction. The renaming is the witness's `scopes[l] : Scope`, the Vellvm local that
  each slot stands for (`none` for the slot of a `void` call, which Vellvm does not write). A level
  is related to the local of its slot (`OpdRel.loc`); every instruction sees only the slots before
  its own (`CodeRel`).
* **φ-nodes as jump arguments.** The elaborator turns φ-nodes into block parameters, and every edge
  `Jump` carries the values of the target's φ-nodes. An edge from Vellvm block `src` to `tgt` is
  related to `j` when `j.target` is a label of `tgt` and `j.args` are, in order, the incoming values
  `assoc src args` of `tgt`'s φ-nodes (`PhiArgsRel`): Vellvm's `denote_phi`
  (`Vellvm/Semantics/Denotation.lean:812-822`).
* **Instructions and operands one by one** (`InstRel`, `ExpInstRel`, `CallRel`, `TermRel`), with
  their opcodes and flags (`ibinopTr`, `icmpTr`).
* **Types by `TyRel`** (`Equiv/Bridge/Ty.lean`).
* **Constants, syntactically** (`ConstRel`, used by `OpdRel.const`): a literal `EXP_Integer x` at
  `iN` is `Const.int N (BitVec.ofInt N x)`, `true`/`false` are `i1` literals, `undef`, `poison`,
  `null`, `zeroinitializer` are their LLVM2Lean constants (the latter also in the folded forms the
  elaborator produces, `ZeroConst`), `@f` is `Const.func`, and structure, array, string and vector
  literals and `splat` are their aggregate constants, element by element (`ConstsRel`). The
  constants are compared as syntax, which is decidable; that their denotations are related by
  `ValRel ι` is a lemma about `denote_exp` and LLVM2Lean's evaluation, for the simulation.

## Scope of this version

Integer binary operations with `nuw`/`nsw`/`exact`/`disjoint`, `icmp` with `samesign`, `select`,
`freeze`, `trunc`/`zext`/`sext` with their flags, φ, `br`, `switch`, `ret`, `unreachable`, and direct
calls of defined functions, without attributes, calling conventions or `!range`. The same operations
on vectors (integer arithmetic lane by lane, `OP_IBinop` at `<n x iN>`; `icmp`,
`select`, casts and `freeze` at any related type), `extractvalue`, `insertvalue`, `extractelement`,
`insertelement`, `shufflevector` with a constant mask (`MaskRel`), and aggregate and vector
constants (`ConstRel`). Local memory: `alloca` (element count `CountRel`, alignment
`AlignRel`), plain `load`/`store` (not volatile, not atomic, without value metadata), and scalar
`getelementptr` with its flags (`GepIdxsRel`), all in address space 0. The module's symbols:
defined global variables with their initialisers (`GlobalRel`), declarations (`DeclRel`), the
addresses of globals and declarations as constants (`ConstRel.global`, `.decl`), and direct calls
of declarations (`CalleeRel.external`), whose outcome is an external call on both sides.
Parameter and return attributes of definitions, declarations and calls, related faithfully
(`Equiv.Corr.Attrs`: the same attribute with the same argument on both sides; Corr accepting a
pair does not mean the attribute's semantics agree, see the D-entries listed there).
Floating point at `float` and `double` (Vellvm errors on the other formats): `fadd`/`fsub`/`fmul`/
`fdiv` (`fbinopTr`; `frem` is related to nothing, Vellvm makes no claim on it), `fneg`, `fcmp`
(`fcmpTr`), `fpext`, `fptrunc`, `fptoui`/`fptosi`, `uitofp`/`sitofp`, `bitcast` between `i32` and
`float` or `i64` and `double` (`fpBitcast`), and literals by their bits (`ConstRel.fp`). Fast-math
flags map field by field (`fmfTr`, `fcmpFmfTr`, as `elabFmf`/`elabFcmpFmf`), restricted to the flags
LLVM2Lean's elaborator keeps (`fmfOk`, `fcmpFmfOk`); floating point itself excludes every flag.
`ptrtoint` and `inttoptr` (`convTr`) between `ptr` and `iN`; `icmp` on `ptr` is F0's `icmp` at
the related type. Everything else is related to nothing, so `corr?` rejects it: external globals,
aliases, intrinsics (also `llvm.lifetime.*`, and `malloc`/`free`, which are Vellvm intrinsics),
variadic declarations, `frem`, `half`/`x86_fp80`/other formats, constant expressions, function
attributes, the parameter attributes `Attrs.pAttr?` rejects. Each extension adds constructors.

Not compared, because Vellvm does not have it: the parameter types of a definition (after
`convert_types`, `dc_type` is `DTYPE_Pointer`, `Vellvm/Syntax/TypToDtyp.lean:96`), `tail` markers
(Vellvm ignores them), and LLVM2Lean's side tables `mpLatches`/`mpOpen` (loop progress, which
Vellvm does not model: a semantic difference, not a front-end one).

## Well-formedness

`Corr p m` does not claim that LLVM2Lean's elaborator accepts `p`'s text (`Corr` sees the elaborator's
output, not its run). It gives the facts that make a rejected program lack a counterpart:
`m.check = true` (`Module.wf`: types, scoping, dominance, call signatures), SSA on the Vellvm side
(`FuncRel`), and `PhisWf` with `PhiArgsRel`: the φ-nodes of every block, reachable or not, have one
entry per incoming edge, and the entries for one edge agree (LLVM2Lean's `checkPhis`). So a
program in the integer fragment with ill-formed φ-nodes, `stage1/upstream/verify.ll`, has no `m`
(`Equiv.Corr.Examples.not_corr_verify`). Other checks of the elaborator, if a program fails them and
still has an `m` with `Corr`, are front-end differences `corr?`'s corpus scan would show.

## Obligations for extensions

These are the conditions that the simulation and bridge theorems leave to `Corr`. Each extension
discharges the ones it touches.

1. **Vector lane counts.** Related vector binops, `icmp`, `select` and conversions
   need equal lane counts on their operands and result:
   - `ExpInstRel.vbin` uses one `n` for both operands and the result (`some n.toNat`).
   - `icmp`, `select` and `freeze` relate their operands at a single `dt`, through `TyRel`; a vector
     `select` condition has the arms' lane count by `m.check` (`ct == t.boolLike`, `Wf.lean:513`).
   - `cast` gets `n = k` from `m.check` (`CastOp.ok`, `IR/Syntax/Wf.lean:172-176`).
2. **Aggregate indices** (`IdxRel`, `Equiv/Ops/Agg.lean:63`). For
   `extractValue`/`insertValue`, the premise `idxs.map litInt = is.map Int.ofNat` is `IdxRel` read
   through `denote_int_syntax` (`litInt`). Path in range, and for `insertvalue` the inserted
   element's type at the path, come from `m.check` (`Inst.shapeOk`, `Wf.lean:515-518`, `t.path? is`).
   Relating `t.path?` to `pathTy` is a bridge lemma for the simulation. As theorems
   (`Equiv/Corr/Obligations.lean`):
   `idxRel_of_lit` (the premise is `Equiv.Ops.IdxRel`), `shapeOk_of_check` (every instruction of
   a checked module passes `Inst.shapeOk`), `cast_lanes_of_shapeOk` and `select_cond_of_shapeOk`
   (item 1's lane counts for conversions and `select` conditions).
3. **Pointer map.** Statements built on `Corr` assume `PtrMap.Injective`.
4. **Pointer access.** `PtrRel` relates the wildcard `(a, none)` both to `noprov a` and to
   `nullBlockWild`. A load/store case must not draw access behaviour from `PtrRel` alone; it needs
   the provenance or block fact from `Corr` (`ConstRel.global`/`.decl`) or `MemRel`.
5. **Composed integer op.** `eval_int_op_arith` (`Equiv/Ops/IntArith.lean`) is proved.
6. **Calls of declarations are not always external.** Vellvm runs `puts`
   and `putchar` itself whatever their declared type (`Libraries.lean:129-132`), and raises an error
   when `puts` gets other than one argument, e.g. through a variadic `declare i32 @puts(ptr, ...)`
   with an extra argument; LLVM2Lean runs the declarations `Decl.builtin?` recognises. `CallTyRel`
   relates such a call syntactically only; the simulation must not assume that a (variadic) call of
   declaration is an `ExternalCall`/`extCall`, i.e. `noClaim`.

Names: `Z`, `N`, `positive` are Rocq's; no Vellvm namespace is opened.
-/

namespace Equiv.Corr

open Equiv.Bridge (TyRel)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

/-! ## Vellvm's syntax at `dtyp` -/

abbrev VExp := Vellvm.Syntax.LLVMAst.exp dtyp
abbrev VInstr := Vellvm.Syntax.LLVMAst.instr dtyp
abbrev VTerm := Vellvm.Syntax.LLVMAst.terminator dtyp
abbrev VMd := List (Vellvm.Syntax.LLVMAst.metadata dtyp)
abbrev VPhi := Vellvm.Syntax.LLVMAst.phi dtyp
abbrev VPhis := List ((Vellvm.Syntax.LLVMAst.local_id × VPhi) × VMd)
abbrev VCode := Vellvm.Syntax.LLVMAst.code dtyp
abbrev VBlock := Vellvm.Syntax.LLVMAst.block dtyp
abbrev VDef := Vellvm.Syntax.LLVMAst.definition dtyp (Vellvm.Syntax.CFG.cfg dtyp)
abbrev VProg := Vellvm.Syntax.CFG.mcfg dtyp
abbrev BlockId := Vellvm.Syntax.LLVMAst.block_id
abbrev LocalId := Vellvm.Syntax.LLVMAst.local_id

/-- The block a jump to `bid` enters: the first with that id, as `ocfg_map` (a `foldr` of
`RM.add`, `Vellvm/Syntax/CFG.lean:160`) keeps it. -/
def findBlock (bid : BlockId) (bs : List VBlock) : Option VBlock :=
  bs.find? (fun b => decide (b.blk_id = bid))

/-- The local an instruction writes: `IId x` writes `x`, `IVoid` nothing. -/
def slotOf : Vellvm.Syntax.LLVMAst.instr_id → Option LocalId
  | .IId x => some x
  | .IVoid _ => none

/-- The value of an integer literal at width `w`, as Vellvm reads it (`denote_int_syntax` then
`repr` at the width, `Vellvm/Semantics/Denotation.lean:197-201`). -/
def litBV (w : Nat) (x : Vellvm.Syntax.LLVMAst.int_syntax) : BitVec w :=
  BitVec.ofInt w (Z.of_num_int x).toInt

/-! ## Opcodes and flags -/

/-- Vellvm's integer binary operation, with its flags, as LLVM2Lean's. -/
def ibinopTr : Vellvm.Syntax.LLVMAst.ibinop → LLVM2Lean.IR.IBinOp × LLVM2Lean.IR.IFlags
  | .Add nuw nsw => (.add, { nuw, nsw })
  | .Sub nuw nsw => (.sub, { nuw, nsw })
  | .Mul nuw nsw => (.mul, { nuw, nsw })
  | .Shl nuw nsw => (.shl, { nuw, nsw })
  | .UDiv exact => (.udiv, { exact })
  | .SDiv exact => (.sdiv, { exact })
  | .LShr exact => (.lshr, { exact })
  | .AShr exact => (.ashr, { exact })
  | .URem => (.urem, {})
  | .SRem => (.srem, {})
  | .And => (.and, {})
  | .Or disjoint => (.or, { disjoint })
  | .Xor => (.xor, {})

/-- Vellvm's `icmp` predicate as LLVM2Lean's. -/
def icmpTr : Vellvm.Syntax.LLVMAst.icmp → LLVM2Lean.IR.ICmpPred
  | .Eq => .eq | .Ne => .ne
  | .Ugt => .ugt | .Uge => .uge | .Ult => .ult | .Ule => .ule
  | .Sgt => .sgt | .Sge => .sge | .Slt => .slt | .Sle => .sle

/-- The integer conversions of F0, with their flags: `trunc nuw nsw`, `zext nneg`, `sext`; and F6's
pointer casts `ptrtoint` and `inttoptr` (no flags on either side; the types are related by `TyRel`,
which has only address space 0, as LLVM2Lean's `addrSpaceZero` check). Their values differ by
address (D-0020: E3, an address oracle); `inttoptr` without provenance carries no claim on access. -/
def convTr : Vellvm.Syntax.LLVMAst.conversion_type → Option (LLVM2Lean.IR.CastOp × LLVM2Lean.IR.CastFlags)
  | .CONV_Pure (.Trunc nuw nsw) => some (.trunc, { nuw, nsw })
  | .CONV_Pure (.Zext nneg) => some (.zext, { nneg })
  | .CONV_Pure .Sext => some (.sext, {})
  | .CONV_Impure .Ptrtoint => some (.ptrtoint, {})
  | .CONV_Impure .Inttoptr => some (.inttoptr, {})
  | _ => none

/-! ### F5: floating point -/

/-- F5: the floating-point formats both sides compute in, `float` and `double`: Vellvm raises an
error on every other format (`denote_float_syntax_as_float`, `Denotation.lean:184-195`; `eval_fop`),
so the other formats are related to nothing. -/
def fpArith? : Vellvm.Syntax.LLVMAst.floating_point_variant → Option LLVM2Lean.IR.FTy
  | .FP_float => some .float
  | .FP_double => some .double
  | _ => none

/-- F5: Vellvm's floating-point binary operation as LLVM2Lean's. `frem` is related to nothing:
Vellvm raises an error on it (`frem_noclaim64/32`). -/
def fbinopTr : Vellvm.Syntax.LLVMAst.fbinop → Option LLVM2Lean.IR.FBinOp
  | .FAdd => some .fadd | .FSub => some .fsub | .FMul => some .fmul | .FDiv => some .fdiv
  | .FRem => none

/-- F5: Vellvm's `fcmp` predicate as LLVM2Lean's (`elabFCmpPred`, `Frontend/Elab/Func.lean:809`). -/
def fcmpTr : Vellvm.Syntax.LLVMAst.fcmp → LLVM2Lean.IR.FCmpPred
  | .FFalse => .false | .FOeq => .oeq | .FOgt => .ogt | .FOge => .oge | .FOlt => .olt
  | .FOle => .ole | .FOne => .one | .FOrd => .ord | .FUno => .uno | .FUeq => .ueq
  | .FUgt => .ugt | .FUge => .uge | .FUlt => .ult | .FUle => .ule | .FUne => .une
  | .FTrue => .true

/-- F5: Vellvm's fast-math flags as LLVM2Lean's value flags (`elabFmf`, `Func.lean:782`): `nnan`,
`ninf`, `nsz`. `contract` is not a value flag: on `fadd`/`fsub`/`fmul` it makes the front end
compute contractions (`ExpInstRel.fbin`). -/
def fmfTr (fm : List Vellvm.Syntax.LLVMAst.fast_math) : LLVM2Lean.IR.FFlags :=
  { nnan := fm.contains .Nnan, ninf := fm.contains .Ninf, nsz := fm.contains .Nsz }

/-- F5: `fcmp`'s flags (`elabFcmpFmf`, `Func.lean:792`): `nnan` and `ninf` only; LLVM2Lean accepts
and drops `nsz`, `contract`, `arcp` and `afn` there. -/
def fcmpFmfTr (fm : List Vellvm.Syntax.LLVMAst.fast_math) : LLVM2Lean.IR.FFlags :=
  { nnan := fm.contains .Nnan, ninf := fm.contains .Ninf }

/-- F5: the flags LLVM2Lean accepts on arithmetic, `fneg`, `fpext` and `fptrunc`: no `fast`,
`reassoc`, `arcp`, `afn` (`elabFmf` rejects them; they have no per-instruction set of results). -/
def fmfOk (fm : List Vellvm.Syntax.LLVMAst.fast_math) : Bool :=
  !fm.contains .Fast && !fm.contains .Reassoc && !fm.contains .Arcp && !fm.contains .Afn

/-- F5: the flags LLVM2Lean accepts on `fcmp`: no `fast`, `reassoc` (`elabFcmpFmf`). -/
def fcmpFmfOk (fm : List Vellvm.Syntax.LLVMAst.fast_math) : Bool :=
  !fm.contains .Fast && !fm.contains .Reassoc

/-- F5: `fptoui`/`fptosi` as LLVM2Lean's floating-point conversion (`fpCastOp?`, `Func.lean:815`). -/
def fptoiTr : Vellvm.Syntax.LLVMAst.pure_conversion → Option LLVM2Lean.IR.FCastOp
  | .Fptoui => some .fptoui
  | .Fptosi => some .fptosi
  | _ => none

/-- F5: `uitofp [nneg]`/`sitofp` as LLVM2Lean's conversion and its `nneg` flag. -/
def itofpTr : Vellvm.Syntax.LLVMAst.pure_conversion → Option (LLVM2Lean.IR.FCastOp × Bool)
  | .Uitofp nneg => some (.uitofp, nneg)
  | .Sitofp => some (.sitofp, false)
  | _ => none

/-- F5: the bits of the floating-point literal `fs` read at the format `v`, as Vellvm denotes it
(`denote_float_syntax_as_float`, `Denotation.lean:184-195`: `float32_of_float_syntax` /
`float_of_float_syntax`, `Vellvm/Semantics/VellvmFloats.lean:119,156`); `none` where Vellvm raises
an error. A `double` hex literal needs `Z.of_hex_uint u < 2^64` (`hexadecimal_uint_to_float`);
a `float` hex literal is compared by its bits, so a literal of more than 16 significant digits,
where Vellvm's `b64_of_bits` and LLVM2Lean's `hexIntToVal` read different patterns
(`Equiv/Ops/FloatLit.lean`, obligation G4), is related only where both give the same bits. -/
def fpLit? : Vellvm.Syntax.LLVMAst.floating_point_variant → Vellvm.Syntax.LLVMAst.float_syntax →
    Option Nat
  | .FP_float, fs => (Vellvm.Semantics.VellvmFloats.float32_of_float_syntax fs).map
      (fun x => (Equiv.Bridge.Float.toBits32 x).toNat)
  | .FP_double, fs => (Vellvm.Semantics.VellvmFloats.float_of_float_syntax fs).map
      (fun x => (Equiv.Bridge.Float.toBits64 x).toNat)
  | _, _ => none

/-- F5: the `bitcast`s related: between `i32` and `float`, and between `i64` and `double`, either
way. -/
def fpBitcast : dtyp → dtyp → Bool
  | .DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_FP .FP_float)
  | .DTYPE_Base (.DTYPE_FP .FP_float), .DTYPE_Base (.DTYPE_I 32)
  | .DTYPE_Base (.DTYPE_I 64), .DTYPE_Base (.DTYPE_FP .FP_double)
  | .DTYPE_Base (.DTYPE_FP .FP_double), .DTYPE_Base (.DTYPE_I 64) => true
  | _, _ => false

/-- Vellvm's tail-call marker (the first `ANN_tail` of a call) as LLVM2Lean's. -/
def tailTr : Option Vellvm.Syntax.LLVMAst.tailcall → LLVM2Lean.IR.TailKind
  | none => .none
  | some .Tail => .tail
  | some .Musttail => .musttail
  | some .Notail => .notail

/-- F3: Vellvm's `getelementptr` flags as LLVM2Lean's (`inbounds`, `nusw`, `nuw`). -/
def gepTr (fl : Vellvm.Syntax.LLVMAst.gep_flags) : LLVM2Lean.IR.GepFlags :=
  { inbounds := fl.gep_inbounds, nusw := fl.gep_nusw, nuw := fl.gep_nuw }

/-! ## Operands -/

/-- A scope: for each de Bruijn level, the Vellvm local the slot stands for (`none`: the slot of an
instruction that writes no local, a `void` call). -/
abbrev Scope := List (Option LocalId)

/-- P2.4f4-decl: **the heap functions**, `malloc` and `free`. Vellvm makes them intrinsics by name
(`lookup_intrinsic`, `IntrinsicsDefinitions.lean:367-370`: `Intr_malloc`, `Intr_free`, whatever the
declared type); LLVM2Lean makes a declaration of that name and C prototype the built-in `Libc.Fn.malloc`
or `.free` (`Decl.builtin?`, `IR/Syntax/Builtin.lean:121-122`). `heapFn? s` is the built-in a Vellvm
intrinsic name stands for, `none` for any other name. -/
def heapFn? (s : string) : Option LLVM2Lean.IR.Libc.Fn :=
  match Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s with
  | some .Intr_malloc => some .malloc
  | some .Intr_free => some .free
  | _ => none

/-- P2.4f4-mem: **the memory intrinsics** `llvm.memcpy.*`, `llvm.memmove.*` and `llvm.memset.*`.
Vellvm knows them by family name followed by a type mangling (`lookup_intrinsic`,
`IntrinsicsDefinitions.lean:284-286,339-347`: `Intr_memcpy`, `Intr_memmove`, `Intr_memset`), which
it runs itself (`handle_intrinsicM`, `Implementations/Memory.lean:350`: `handle_memtransfer`,
`handle_memset`); the elaborator makes a call of such a name the callee `Callee.intrinsic` of the
same family (`Elab.intrinsicBases`, `Frontend/Elab/Intrinsics.lean:56-57`). `memIntr? s` is the
LLVM2Lean intrinsic a Vellvm name stands for, `none` for any other name. Not related:
`llvm.memcpy.inline.*` and `llvm.memset.inline.*` (Vellvm's `starts_mangling` refuses `.inline`, so
Vellvm calls them as ordinary functions, while the elaborator makes them `memcpyInline` and
`memset`), and the `element.unordered.atomic` forms (no intrinsic on either side). -/
def memIntr? (s : string) : Option LLVM2Lean.IR.Intrinsic :=
  match Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s with
  | some .Intr_memcpy => some .memcpy
  | some .Intr_memmove => some .memmove
  | some .Intr_memset => some .memset
  | _ => none

/-- Whether a Vellvm global name may be a **callee or an address in Corr** when it is an intrinsic
(`lookup_intrinsic`): the heap functions as a call of a declaration, and the memory
intrinsics as a call of the same LLVM2Lean intrinsic (`memIntr?`, P2.4f4-mem). Any other name that
Vellvm sends to `intrinsic` (`Denotation.lean:633-641`) has no counterpart. -/
def callNameOk (s : string) (cl : LLVM2Lean.IR.Callee) : Bool :=
  match Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s with
  | none => true
  | some _ => ((heapFn? s).isSome && (match cl with | .external _ => true | _ => false)) ||
    (match cl with | .intrinsic i => decide (memIntr? s = some i) | _ => false)

/-- A defined callee passes `callNameOk` only if Vellvm does not treat its name as an intrinsic. -/
theorem callNameOk_defined {s : string} {g : Nat} (h : callNameOk s (.defined g) = true) :
    Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none := by
  unfold callNameOk at h
  split at h
  · assumption
  · simp at h

/-- The forms of `zeroinitializer` at the LLVM2Lean type `t`: `zero t`, and the folded forms of the
elaborator, `0` at `iN` (`Elab.normInt`, `Frontend/Elab/Consts.lean:245`) and `null` at a pointer
type. -/
inductive ZeroConst : LLVM2Lean.IR.Ty → LLVM2Lean.IR.Const → Prop where
  | zero (t : LLVM2Lean.IR.Ty) : ZeroConst t (.zero t)
  | int (w : Nat) : ZeroConst (.int w) (.int w 0)
  | null (as : Nat) : ZeroConst (.ptr as) (.null as)

/-- The integer an integer literal denotes (`denote_int_syntax`, `Vellvm/Semantics/Attributes.lean:62`),
as a Lean `Int`: the indices of `extractvalue`/`insertvalue` and the lanes of a `shufflevector` mask. -/
def litInt (x : Vellvm.Syntax.LLVMAst.int_syntax) : Int := (Z.of_num_int x).toInt

mutual
/-- **Constants.** `ConstRel m dt e c`: the Vellvm constant expression `e`, read at type `dt`, is the
LLVM2Lean constant `c`, as the elaborator builds it (`elabConst`, `Frontend/Elab/Consts.lean:531`).
Aggregate and vector literals are related element by element (`ConstsRel`), each element at its own
written type. A global name is the address of the definition, global variable or declaration of
that name (`func`, `global`, `decl`). F5: a `float`/`double` literal is its bits (`fp`). Not related
(so rejected): constant expressions, literals of other floating-point formats, `blockaddress`, and the empty array literal `[]` (which the elaborator reads as `poison`,
`Consts.lean:578`). -/
inductive ConstRel (m : LLVM2Lean.IR.Module) : dtyp → VExp → LLVM2Lean.IR.Const → Prop where
  /-- An integer literal at `iN` is its value modulo `2^N`. -/
  | int {sz : positive} {x : Vellvm.Syntax.LLVMAst.int_syntax} :
      ConstRel m (.DTYPE_Base (.DTYPE_I sz)) (.EXP_Integer x) (.int sz.toNat (litBV sz.toNat x))
  /-- `true` and `false` are the `i1` literals `1` and `0`. -/
  | bool {b : Bool} :
      ConstRel m (.DTYPE_Base (.DTYPE_I .xH)) (.EXP_Bool b) (.int 1 (if b then 1 else 0))
  | undef {dt : dtyp} {t : LLVM2Lean.IR.Ty} :
      TyRel dt t → ConstRel m dt .EXP_Undef (.undef t)
  | poison {dt : dtyp} {t : LLVM2Lean.IR.Ty} :
      TyRel dt t → ConstRel m dt .EXP_Poison (.poison t)
  | zero {dt : dtyp} {t : LLVM2Lean.IR.Ty} {c : LLVM2Lean.IR.Const} :
      TyRel dt t → ZeroConst t c → ConstRel m dt .EXP_Zero_initializer c
  | null : ConstRel m (.DTYPE_Base .DTYPE_Pointer) .EXP_Null (.null 0)
  /-- F5: a floating-point literal at `float`/`double` is the elaborator's form of an FP constant,
  its bits reinterpreted (`fpConst`, `Frontend/Elab/Consts.lean:206`), with the bits of Vellvm's
  value (`fpLit?`). -/
  | fp {v : Vellvm.Syntax.LLVMAst.floating_point_variant} {f : LLVM2Lean.IR.FTy}
      {fs : Vellvm.Syntax.LLVMAst.float_syntax} {k : BitVec f.width} :
      fpArith? v = some f → fpLit? v fs = some k.toNat →
      ConstRel m (.DTYPE_Base (.DTYPE_FP v)) (.EXP_Float fs) (.cast .bitcast {} (.int f.width) (.fp f) (.int f.width k))
  /-- The address of a defined function, by name. -/
  | func {s : string} {f : LLVM2Lean.IR.FnId} {fn : LLVM2Lean.IR.Func} :
      m.funcs[f]? = some fn → string.ofString fn.name = s →
      ConstRel m (.DTYPE_Base .DTYPE_Pointer) (.EXP_Ident (.ID_Global (.Name s))) (.func f)
  /-- F4: the address of a global variable, by name (address space 0). -/
  | global {s : string} {g : LLVM2Lean.IR.GlobalId} {gl : LLVM2Lean.IR.Global} :
      m.globals[g]? = some gl → string.ofString gl.name = s →
      ConstRel m (.DTYPE_Base .DTYPE_Pointer) (.EXP_Ident (.ID_Global (.Name s))) (.global g 0)
  /-- F4: the address of a declared (external) function, by name. Not an intrinsic of Vellvm
  (P2.4f4-decl: `malloc`/`free` are declarations on LLVM2Lean's side, but Vellvm allocates no address
  for them, `allocate_declaration`, `TopLevel.lean:221-223`). -/
  | decl {s : string} {d : LLVM2Lean.IR.DeclId} {dc : LLVM2Lean.IR.Decl} :
      m.decls[d]? = some dc → string.ofString dc.name = s →
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none →
      ConstRel m (.DTYPE_Base .DTYPE_Pointer) (.EXP_Ident (.ID_Global (.Name s))) (.extern d)
  /-- A structure literal `{ … }`: the fields one by one, at the structure type of their written
  types. -/
  | struct {dts : List dtyp} {fs : List (dtyp × VExp)} {cs : List LLVM2Lean.IR.Const} :
      dts = fs.map Prod.fst → ConstsRel m fs cs →
      ConstRel m (.DTYPE_Struct false dts) (.EXP_Struct fs) (.struct false cs)
  /-- A packed structure literal `<{ … }>`, the same way. -/
  | packedStruct {dts : List dtyp} {fs : List (dtyp × VExp)} {cs : List LLVM2Lean.IR.Const} :
      dts = fs.map Prod.fst → ConstsRel m fs cs →
      ConstRel m (.DTYPE_Struct true dts) (.EXP_Packed_struct fs) (.struct true cs)
  /-- A non-empty array literal `[ … ]`: every element at the element type, as many as the length. -/
  | array {n : N} {de : dtyp} {t : LLVM2Lean.IR.Ty} {es : List (dtyp × VExp)}
      {cs : List LLVM2Lean.IR.Const} :
      TyRel de t → (∀ x ∈ es, x.1 = de) → es ≠ [] → n.toNat = es.length → ConstsRel m es cs →
      ConstRel m (.DTYPE_Array false n de) (.EXP_Array es) (.arr t cs)
  /-- A string `c"…"`: Vellvm's parser makes it a list of `i8` literals, the elaborator an `i8`
  array (`Consts.lean:560-564`), also when it is empty. -/
  | cstring {n : N} {de : dtyp} {t : LLVM2Lean.IR.Ty} {es : List (dtyp × VExp)}
      {cs : List LLVM2Lean.IR.Const} :
      TyRel de t → (∀ x ∈ es, x.1 = de) → n.toNat = es.length → ConstsRel m es cs →
      ConstRel m (.DTYPE_Array false n de) (.EXP_Cstring es) (.arr t cs)
  /-- A vector literal `< … >`: every lane at the element type, as many as the length. -/
  | vector {n : N} {de : dtyp} {t : LLVM2Lean.IR.Ty} {es : List (dtyp × VExp)}
      {cs : List LLVM2Lean.IR.Const} :
      TyRel de t → (∀ x ∈ es, x.1 = de) → n.toNat = es.length → ConstsRel m es cs →
      ConstRel m (.DTYPE_Array true n de) (.EXP_Vector es) (.vec t cs)
  /-- `splat (T v)` at `<n x T>`, `n > 0`: `n` lanes, each related to `v` (`Consts.lean:588-590`
  makes them `n` copies of one constant; `ConstRel` relates `v` to that constant up to the folded
  forms of `zeroinitializer`, `ZeroConst`). Vellvm's `EXP_Splat` takes the length from the type it
  is read at (`Denotation.lean:385-391`). The lanes need not be syntactically equal: each is related
  to `v` on its own (e.g. a `zero` form and `int w 0`), which is looser than the elaborator's `n`
  copies. This is sound as long as the simulation relates the value of every `ConstRel` constant
  to `v`'s denotation. -/
  | splat {n : N} {de : dtyp} {t : LLVM2Lean.IR.Ty} {e : VExp} {cs : List LLVM2Lean.IR.Const} :
      TyRel de t → n.toNat = cs.length → cs ≠ [] → (∀ c ∈ cs, ConstRel m de e c) →
      ConstRel m (.DTYPE_Array true n de) (.EXP_Splat (de, e)) (.vec t cs)

/-- `ConstRel` on the typed elements of an aggregate literal, one by one. -/
inductive ConstsRel (m : LLVM2Lean.IR.Module) : List (dtyp × VExp) → List LLVM2Lean.IR.Const → Prop where
  | nil : ConstsRel m [] []
  | cons {dt : dtyp} {e : VExp} {c : LLVM2Lean.IR.Const} {es : List (dtyp × VExp)}
      {cs : List LLVM2Lean.IR.Const} :
      ConstRel m dt e c → ConstsRel m es cs → ConstsRel m ((dt, e) :: es) (c :: cs)
end

/-- **Operands.** `OpdRel m sc dt e o`: the Vellvm operand `e`, read at type `dt`, is the LLVM2Lean
operand `o` in scope `sc`: a local is the level of its slot, a constant is its constant. -/
inductive OpdRel (m : LLVM2Lean.IR.Module) (sc : Scope) : dtyp → VExp → LLVM2Lean.IR.Opd → Prop where
  /-- A local is the level of its slot. -/
  | loc {dt : dtyp} {x : LocalId} {lvl : Nat} :
      sc[lvl]? = some (some x) → OpdRel m sc dt (.EXP_Ident (.ID_Local x)) (.loc lvl)
  | const {dt : dtyp} {e : VExp} {c : LLVM2Lean.IR.Const} :
      ConstRel m dt e c → OpdRel m sc dt e (.const c)

/-- **A lane of a `shufflevector` mask** (`Elab.shuffleMask`, `Frontend/Elab/Func.lean:760-773`): a
non-negative `i32` literal is its lane index, `undef` and `poison` a poison lane (`none`). The index
is below `2 ^ 32`: Vellvm reads the lane at `i32` (modulo `2 ^ 32`), and LLVM2Lean keeps the literal
as written, so they agree only there. A poison lane is at `i32` too, as LLVM's
verifier requires of a mask's lanes; at another type Vellvm's lane value need not be poison. -/
inductive MaskLane : dtyp × VExp → Option Nat → Prop where
  | int {x : Vellvm.Syntax.LLVMAst.int_syntax} {k : Nat} :
      litInt x = (k : Int) → k < 2 ^ 32 → MaskLane (.DTYPE_Base (.DTYPE_I 32), .EXP_Integer x) (some k)
  | undef : MaskLane (.DTYPE_Base (.DTYPE_I 32), .EXP_Undef) none
  | poison : MaskLane (.DTYPE_Base (.DTYPE_I 32), .EXP_Poison) none

/-- `MaskLane`, lane by lane. -/
inductive MaskLanes : List (dtyp × VExp) → List (Option Nat) → Prop where
  | nil : MaskLanes [] []
  | cons {x : dtyp × VExp} {k : Option Nat} {xs : List (dtyp × VExp)} {ks : List (Option Nat)} :
      MaskLane x k → MaskLanes xs ks → MaskLanes (x :: xs) (k :: ks)

/-- **A `shufflevector` mask** of type `<n x i32>` as LLVM2Lean's list of lanes
(`Elab.shuffleMask`): a vector literal lane by lane, `zeroinitializer` as `n` lanes `0`, `undef` and
`poison` as `n` poison lanes, `splat` as `n > 0` copies of its lane. -/
inductive MaskRel : dtyp → VExp → List (Option Nat) → Prop where
  | vector {n : N} {es : List (dtyp × VExp)} {mask : List (Option Nat)} :
      n.toNat = es.length → MaskLanes es mask →
      MaskRel (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I 32))) (.EXP_Vector es) mask
  | zero {n : N} :
      MaskRel (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I 32))) .EXP_Zero_initializer
        (List.replicate n.toNat (some 0))
  | undef {n : N} :
      MaskRel (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I 32))) .EXP_Undef (List.replicate n.toNat none)
  | poison {n : N} :
      MaskRel (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I 32))) .EXP_Poison (List.replicate n.toNat none)
  | splat {n : N} {x : dtyp × VExp} {k : Option Nat} :
      n.toNat ≠ 0 → MaskLane x k →
      MaskRel (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I 32))) (.EXP_Splat x) (List.replicate n.toNat k)

/-- F3: **the indices of a `getelementptr`**, one by one: an `iN` index is the pair of its width `N`
and its operand (`Elab.elabInst`, `Frontend/Elab/Func.lean:1437-1447`; the elaborator's folding of
`iN zeroinitializer` to `iN 0` is `ZeroConst.int`). Vector indices are not related. -/
inductive GepIdxsRel (m : LLVM2Lean.IR.Module) (sc : Scope) :
    List (dtyp × VExp) → List (Nat × LLVM2Lean.IR.Opd) → Prop where
  | nil : GepIdxsRel m sc [] []
  | cons {sz : positive} {e : VExp} {o : LLVM2Lean.IR.Opd} {es : List (dtyp × VExp)}
      {os : List (Nat × LLVM2Lean.IR.Opd)} :
      OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e o → GepIdxsRel m sc es os →
      GepIdxsRel m sc ((.DTYPE_Base (.DTYPE_I sz), e) :: es) ((sz.toNat, o) :: os)

/-! ## Instructions -/

/-- **Operations** (the expression of an `INSTR_Op`) as LLVM2Lean instructions. -/
inductive ExpInstRel (m : LLVM2Lean.IR.Module) (sc : Scope) : VExp → LLVM2Lean.IR.Inst → Prop where
  /-- Scalar integer arithmetic: same operation, same flags, same width. -/
  | bin {iop : Vellvm.Syntax.LLVMAst.ibinop} {sz : positive} {e1 e2 : VExp}
      {a b : LLVM2Lean.IR.Opd} :
      OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e1 a → OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e2 b →
      ExpInstRel m sc (.OP_IBinop iop (.DTYPE_Base (.DTYPE_I sz)) e1 e2)
        (.bin (ibinopTr iop).1 (ibinopTr iop).2 sz.toNat a b none)
  | icmp {ss : Bool} {cmp : Vellvm.Syntax.LLVMAst.icmp} {dt : dtyp} {e1 e2 : VExp}
      {t : LLVM2Lean.IR.Ty} {a b : LLVM2Lean.IR.Opd} :
      TyRel dt t → OpdRel m sc dt e1 a → OpdRel m sc dt e2 b →
      ExpInstRel m sc (.OP_ICmp ss cmp dt e1 e2) (.icmp (icmpTr cmp) ss t a b)
  | cast {conv : Vellvm.Syntax.LLVMAst.conversion_type} {dfrom dto : dtyp} {e : VExp}
      {op : LLVM2Lean.IR.CastOp} {fl : LLVM2Lean.IR.CastFlags} {src dst : LLVM2Lean.IR.Ty}
      {a : LLVM2Lean.IR.Opd} :
      convTr conv = some (op, fl) → TyRel dfrom src → TyRel dto dst → OpdRel m sc dfrom e a →
      ExpInstRel m sc (.OP_Conversion conv dfrom e dto) (.cast op fl src dst a)
  /-- `select` without fast-math flags (F0 has no floating point); both arms at the same type. -/
  | select {dc dt : dtyp} {c e1 e2 : VExp} {ct t : LLVM2Lean.IR.Ty} {c' a b : LLVM2Lean.IR.Opd} :
      TyRel dc ct → TyRel dt t →
      OpdRel m sc dc c c' → OpdRel m sc dt e1 a → OpdRel m sc dt e2 b →
      ExpInstRel m sc (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) (.select ct t c' a b)
  | freeze {dt : dtyp} {e : VExp} {t : LLVM2Lean.IR.Ty} {a : LLVM2Lean.IR.Opd} :
      TyRel dt t → OpdRel m sc dt e a → ExpInstRel m sc (.OP_Freeze (dt, e)) (.freeze t a)
  /-- F2: integer arithmetic lane by lane on `<n x iN>` (`Elab.elabInst`, `Func.lean:1313`). -/
  | vbin {iop : Vellvm.Syntax.LLVMAst.ibinop} {n : N} {sz : positive} {e1 e2 : VExp}
      {a b : LLVM2Lean.IR.Opd} :
      OpdRel m sc (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) e1 a →
      OpdRel m sc (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) e2 b →
      ExpInstRel m sc (.OP_IBinop iop (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) e1 e2)
        (.bin (ibinopTr iop).1 (ibinopTr iop).2 sz.toNat a b (some n.toNat))
  /-- F2: `extractvalue`, the same constant path. -/
  | extractValue {dt : dtyp} {e : VExp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
      {t : LLVM2Lean.IR.Ty} {a : LLVM2Lean.IR.Opd} {is : List Nat} :
      TyRel dt t → OpdRel m sc dt e a → idxs.map litInt = is.map Int.ofNat →
      ExpInstRel m sc (.OP_ExtractValue (dt, e) idxs) (.extractValue t a is)
  /-- F2: `insertvalue`, the same constant path; the element at its written type. -/
  | insertValue {dt det : dtyp} {e v : VExp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
      {t et : LLVM2Lean.IR.Ty} {a x : LLVM2Lean.IR.Opd} {is : List Nat} :
      TyRel dt t → TyRel det et → OpdRel m sc dt e a → OpdRel m sc det v x →
      idxs.map litInt = is.map Int.ofNat →
      ExpInstRel m sc (.OP_InsertValue (dt, e) (det, v) idxs) (.insertValue t a et x is)
  /-- F2: `extractelement`, the index an `iN` (`Func.lean:1458-1463`). -/
  | extractElement {dt : dtyp} {v i : VExp} {isz : positive} {t : LLVM2Lean.IR.Ty}
      {a ix : LLVM2Lean.IR.Opd} :
      TyRel dt t → OpdRel m sc dt v a → OpdRel m sc (.DTYPE_Base (.DTYPE_I isz)) i ix →
      ExpInstRel m sc (.OP_ExtractElement (dt, v) (.DTYPE_Base (.DTYPE_I isz), i))
        (.extractElement t a isz.toNat ix)
  /-- F2: `insertelement`; the element's written type is the vector's element type (the elaborator
  reads the element at its written type and drops it, `Func.lean:1464-1470`). -/
  | insertElement {dt dte : dtyp} {v e i : VExp} {isz : positive} {k : Nat}
      {et : LLVM2Lean.IR.Ty} {a x ix : LLVM2Lean.IR.Opd} :
      TyRel dt (.vec k et) → TyRel dte et → OpdRel m sc dt v a → OpdRel m sc dte e x →
      OpdRel m sc (.DTYPE_Base (.DTYPE_I isz)) i ix →
      ExpInstRel m sc (.OP_InsertElement (dt, v) (dte, e) (.DTYPE_Base (.DTYPE_I isz), i))
        (.insertElement (.vec k et) a x isz.toNat ix)
  /-- F2: `shufflevector` with both operands at one type and a constant mask (`MaskRel`). -/
  | shuffleVector {dt dm : dtyp} {e1 e2 em : VExp} {t : LLVM2Lean.IR.Ty} {a b : LLVM2Lean.IR.Opd}
      {mask : List (Option Nat)} :
      TyRel dt t → OpdRel m sc dt e1 a → OpdRel m sc dt e2 b → MaskRel dm em mask →
      ExpInstRel m sc (.OP_ShuffleVector (dt, e1) (dt, e2) (dm, em)) (.shuffleVector t a b mask)
  /-- F3: scalar `getelementptr` on a pointer of address space 0, with the same flags, the same
  source element type and the same indices (`GepIdxsRel`). -/
  | gep {fl : Vellvm.Syntax.LLVMAst.gep_flags} {dt : dtyp} {e : VExp} {idxs : List (dtyp × VExp)}
      {t : LLVM2Lean.IR.Ty} {b : LLVM2Lean.IR.Opd} {is : List (Nat × LLVM2Lean.IR.Opd)} :
      TyRel dt t → OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e b → GepIdxsRel m sc idxs is →
      ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)
        (.gep (gepTr fl) t b is 0)
  /-- F5: `fadd`/`fsub`/`fmul`/`fdiv` at `float`/`double`, the flags `fmfTr` (`fmfOk`: no flag
  LLVM2Lean rejects). Without `contract` the contraction list is empty; with it, the front end's
  list (`contractions`, `Func.lean:1322`) is LLVM2Lean's extra behaviour (D-0040), not compared
  here: the E1 claim excludes it, the E3 claim needs it oracle-free (`Equiv/Sim/InstrFloat.lean`). -/
  | fbin {fop : Vellvm.Syntax.LLVMAst.fbinop} {fm : List Vellvm.Syntax.LLVMAst.fast_math}
      {v : Vellvm.Syntax.LLVMAst.floating_point_variant} {e1 e2 : VExp}
      {op : LLVM2Lean.IR.FBinOp} {f : LLVM2Lean.IR.FTy} {a b : LLVM2Lean.IR.Opd}
      {cs : List LLVM2Lean.IR.Contraction} :
      fbinopTr fop = some op → fpArith? v = some f → fmfOk fm = true →
      (fm.contains .Contract = false → cs = []) →
      OpdRel m sc (.DTYPE_Base (.DTYPE_FP v)) e1 a → OpdRel m sc (.DTYPE_Base (.DTYPE_FP v)) e2 b →
      ExpInstRel m sc (.OP_FBinop fop fm (.DTYPE_Base (.DTYPE_FP v)) e1 e2) (.fbin op (fmfTr fm) f a b cs)
  /-- F5: `fneg` at `float`/`double`. -/
  | fneg {fm : List Vellvm.Syntax.LLVMAst.fast_math}
      {v : Vellvm.Syntax.LLVMAst.floating_point_variant} {e : VExp} {f : LLVM2Lean.IR.FTy}
      {a : LLVM2Lean.IR.Opd} :
      fpArith? v = some f → fmfOk fm = true → OpdRel m sc (.DTYPE_Base (.DTYPE_FP v)) e a →
      ExpInstRel m sc (.OP_Fneg fm (.DTYPE_Base (.DTYPE_FP v), e)) (.fneg (fmfTr fm) f a)
  /-- F5: `fcmp` at `float`/`double`, with `fcmp`'s flags (`fcmpFmfTr`, `fcmpFmfOk`). -/
  | fcmp {c : Vellvm.Syntax.LLVMAst.fcmp} {fm : List Vellvm.Syntax.LLVMAst.fast_math}
      {v : Vellvm.Syntax.LLVMAst.floating_point_variant} {e1 e2 : VExp} {f : LLVM2Lean.IR.FTy}
      {a b : LLVM2Lean.IR.Opd} :
      fpArith? v = some f → fcmpFmfOk fm = true →
      OpdRel m sc (.DTYPE_Base (.DTYPE_FP v)) e1 a → OpdRel m sc (.DTYPE_Base (.DTYPE_FP v)) e2 b →
      ExpInstRel m sc (.OP_FCmp c fm (.DTYPE_Base (.DTYPE_FP v)) e1 e2)
        (.fcmp (fcmpTr c) (fcmpFmfTr fm) f a b)
  /-- F5: `fpext` from `float` to `double`. -/
  | fpext {fs : List Vellvm.Syntax.LLVMAst.fast_math} {e : VExp} {a : LLVM2Lean.IR.Opd} :
      fmfOk fs = true → OpdRel m sc (.DTYPE_Base (.DTYPE_FP .FP_float)) e a →
      ExpInstRel m sc (.OP_Conversion (.CONV_Pure (.Fpext fs)) (.DTYPE_Base (.DTYPE_FP .FP_float)) e
          (.DTYPE_Base (.DTYPE_FP .FP_double)))
        (.fcast .fpext (fmfTr fs) false (.fp .float) (.fp .double) a)
  /-- F5: `fptrunc` from `double` to `float`, without `contract` (which LLVM2Lean rejects there,
  `Func.lean:833`). -/
  | fptrunc {fs : List Vellvm.Syntax.LLVMAst.fast_math} {e : VExp} {a : LLVM2Lean.IR.Opd} :
      fmfOk fs = true → fs.contains .Contract = false →
      OpdRel m sc (.DTYPE_Base (.DTYPE_FP .FP_double)) e a →
      ExpInstRel m sc (.OP_Conversion (.CONV_Pure (.Fptrunc fs)) (.DTYPE_Base (.DTYPE_FP .FP_double)) e
          (.DTYPE_Base (.DTYPE_FP .FP_float)))
        (.fcast .fptrunc (fmfTr fs) false (.fp .double) (.fp .float) a)
  /-- F5: `fptoui`/`fptosi` from `float`/`double` to `iN`, without flags (`elabFCast`). -/
  | fptoi {c : Vellvm.Syntax.LLVMAst.pure_conversion}
      {v : Vellvm.Syntax.LLVMAst.floating_point_variant} {sz : positive} {e : VExp}
      {op : LLVM2Lean.IR.FCastOp} {f : LLVM2Lean.IR.FTy} {a : LLVM2Lean.IR.Opd} :
      fptoiTr c = some op → fpArith? v = some f → OpdRel m sc (.DTYPE_Base (.DTYPE_FP v)) e a →
      ExpInstRel m sc (.OP_Conversion (.CONV_Pure c) (.DTYPE_Base (.DTYPE_FP v)) e (.DTYPE_Base (.DTYPE_I sz)))
        (.fcast op {} false (.fp f) (.int sz.toNat) a)
  /-- F5: `uitofp [nneg]`/`sitofp` from `iN` to `float`/`double`, without fast-math flags:
  Vellvm's parser accepts none on these conversions (`KW_UITOFP n=KW_NNEG?` / `KW_SITOFP`,
  `llvm_parser.mly:1484-1485`), so a text with `uitofp nsz …` has no Vellvm AST and every pair
  read from one text has `fl = {}` (as for `fptoi`). Only `nneg` is compared. -/
  | itofp {c : Vellvm.Syntax.LLVMAst.pure_conversion}
      {v : Vellvm.Syntax.LLVMAst.floating_point_variant} {sz : positive} {e : VExp}
      {op : LLVM2Lean.IR.FCastOp} {nneg : Bool} {f : LLVM2Lean.IR.FTy}
      {a : LLVM2Lean.IR.Opd} :
      itofpTr c = some (op, nneg) → fpArith? v = some f →
      OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e a →
      ExpInstRel m sc (.OP_Conversion (.CONV_Pure c) (.DTYPE_Base (.DTYPE_I sz)) e (.DTYPE_Base (.DTYPE_FP v)))
        (.fcast op {} nneg (.int sz.toNat) (.fp f) a)
  /-- F5: `bitcast` between `i32` and `float` or `i64` and `double`, either way (`fpBitcast`). -/
  | bitcastF {dfrom dto : dtyp} {e : VExp} {src dst : LLVM2Lean.IR.Ty} {a : LLVM2Lean.IR.Opd} :
      fpBitcast dfrom dto = true → TyRel dfrom src → TyRel dto dst → OpdRel m sc dfrom e a →
      ExpInstRel m sc (.OP_Conversion .CONV_Bitcast dfrom e dto) (.cast .bitcast {} src dst a)

/-- **The parameter and return attributes of a callee**, as LLVM2Lean's module declares them: a
definition's or a declaration's (`([], {})` for any other callee, which `CallRel` does not relate). -/
def calleeAttrs (m : LLVM2Lean.IR.Module) : LLVM2Lean.IR.Callee →
    List LLVM2Lean.IR.ParamAttrs × LLVM2Lean.IR.ParamAttrs
  | .defined f => match m.funcs[f]? with
    | some fn => (fn.paramAttrs, fn.retAttrs)
    | none => ([], {})
  | .external d => match m.decls[d]? with
    | some dc => (dc.paramAttrs, dc.retAttrs)
    | none => ([], {})
  | _ => ([], {})

/-- **Call arguments**, one by one: type, value and attributes. `cps` are the callee's parameter
attributes (`calleeAttrs`), from the first argument on. Vellvm's `resolve_module_refs` appends the
callee's attributes of parameter `i` to argument `i`'s (`merge_callee_attrs`), while LLVM2Lean keeps
the call site's on the argument and the callee's on the callee. So Vellvm's list is the call site's
followed by the callee's (`PSplitRel`), the latter `[]` past the callee's parameters, for both
sides. The elaborator rejects `noalias` on a call's argument (`Frontend/Elab/Func.lean:449-458`),
so the call site's record has none. -/
inductive ArgsRel (m : LLVM2Lean.IR.Module) (sc : Scope) :
    List LLVM2Lean.IR.ParamAttrs →
    List ((dtyp × VExp) × List Vellvm.Syntax.LLVMAst.param_attr) → List LLVM2Lean.IR.Arg → Prop where
  | nil {cps : List LLVM2Lean.IR.ParamAttrs} : ArgsRel m sc cps [] []
  | cons {cps : List LLVM2Lean.IR.ParamAttrs} {dt : dtyp} {e : VExp}
      {pas : List Vellvm.Syntax.LLVMAst.param_attr}
      {a : LLVM2Lean.IR.Arg} {rest : List ((dtyp × VExp) × List Vellvm.Syntax.LLVMAst.param_attr)}
      {as : List LLVM2Lean.IR.Arg} :
      PSplitRel a.ty pas a.attrs (cps.headD {}) → a.attrs.noalias = false →
      TyRel dt a.ty → OpdRel m sc dt e a.val → ArgsRel m sc cps.tail rest as →
      ArgsRel m sc cps (((dt, e), pas) :: rest) (a :: as)

/-- **The callee of a direct call** `@s`: the definition (`Callee.defined`) or, F4, the declaration
(`Callee.external`) of that name. The elaborator makes a direct call whose type is not the callee's
an indirect one (`Frontend/Elab/Func.lean:534-541`), which is not related; `Module.wf` checks that
the call's type is the callee's, `c.fty = fn.ty` or `c.fty = decl.ty` (`IR/Syntax/Wf.lean:398,403`),
which `CorrWith` requires. -/
inductive CalleeRel (m : LLVM2Lean.IR.Module) (s : string) : LLVM2Lean.IR.Callee → Prop where
  | defined {f : LLVM2Lean.IR.FnId} {fn : LLVM2Lean.IR.Func} :
      m.funcs[f]? = some fn → string.ofString fn.name = s → CalleeRel m s (.defined f)
  | external {d : LLVM2Lean.IR.DeclId} {dc : LLVM2Lean.IR.Decl} :
      m.decls[d]? = some dc → string.ofString dc.name = s → CalleeRel m s (.external d)
  /-- P2.4f4-mem: a memory intrinsic (`memIntr?`). Vellvm allocates no address for the intrinsic and
  the elaborator gives it no `DeclId` (`keptDecls`); the declaration's types are LLVM2Lean's checks
  (`checkIntrinsicCall`; `Intrinsic.sigOk`, which `Module.wf` checks, `IR/Syntax/Wf.lean`, and so
  `CorrWith`'s `m.check`), and its parameter attributes reach Vellvm's call through `merge_callee_attrs`, where
  `ArgsRel` compares them with the call site's on LLVM2Lean's side (`calleeAttrs` is empty for an
  intrinsic). -/
  | intrinsic {i : LLVM2Lean.IR.Intrinsic} :
      memIntr? s = some i → CalleeRel m s (.intrinsic i)

/-- **The type of a direct call**. A call that is not variadic (`c.fty.varargs = false`):
Vellvm's type `dt` is the return type (`TyRel`) and the arguments have the parameter types. A
**variadic** call (`call i32 (ptr, ...) @printf(…)`): LLVM2Lean's `c.fty` is the callee's declared
type with `varargs`, and the fixed arguments have the parameter types (`Module.wf`'s own check,
`IR/Syntax/Wf.lean:415-418`); on Vellvm's side the call carries its function type
`TYPE_Function ret params true`, which `typ_to_dtyp` erases to `DTYPE_Pointer`
(`Vellvm/Syntax/TypToDtyp.lean:96`; Rocq `TypToDtyp.v:95`), so `dt = DTYPE_Pointer` and the return
type is **not** related: Vellvm calls the callee at type `ptr`. The callee of a variadic call must be
a declaration (`Callee.external`): a variadic definition (which needs `llvm.va_start`) is out of
scope (`FuncRel`). The call then goes to the environment on both sides (Vellvm: `ExternalCall`,
unless the name is `puts` or `putchar`, which Vellvm runs itself whatever the declared type,
`Libraries.lean:138`; LLVM2Lean: `extCall`, or a builtin such as `printf`, `Decl.builtin?`); where
either side emits an external call `Obs` makes the run `noClaim`, and the others are the simulation's
to relate, as for `CallRel`. So Corr does not imply anything about varargs semantics (`va_arg`,
`llvm.va_start`, the varargs save area, D-0016-like attribute questions on the extra arguments): it
relates the call syntactically: the callee, the fixed and the extra arguments (`ArgsRel`, the
callee's parameter attributes on the fixed ones only, as `merge_arg_attrs` and `calleeAttrs`) and the
annotations. -/
def CallTyRel (dt : dtyp) (c : LLVM2Lean.IR.Call) : Prop :=
  if c.fty.varargs then
    (∃ d, c.callee = .external d) ∧ dt = .DTYPE_Base .DTYPE_Pointer ∧
      c.fty.params.length ≤ c.args.length ∧
      (c.args.take c.fty.params.length).map (·.ty) = c.fty.params
  else TyRel dt c.fty.ret ∧ c.fty.params = c.args.map (·.ty)

/-- The attribute site of a call's function attributes (`Elab.elabCall`, `Elab/Func.lean:439-441`):
`env` for a call of a declaration (or an intrinsic), `checked` for a call of a definition (the
default options, as `ll_def` and `ll_file%` elaborate). -/
def callSite (c : LLVM2Lean.IR.Call) : LLVM2Lean.Frontend.Elab.AttrSite :=
  match c.callee with
  | .external _ | .intrinsic _ => .env
  | _ => .checked

/-- **Direct calls** of a function `@s` that is not an intrinsic (Vellvm sends a name that
`lookup_intrinsic` knows to `intrinsic`, `Denotation.lean:633-641`), or a call of the
declaration of `malloc` or `free` (`callNameOk`: Vellvm's `Intr_malloc`/`Intr_free` against
LLVM2Lean's built-in, which `DeclRel` requires; the two are related syntactically here, their
semantics has recorded differences D-0004, D-0005, D-0039, D-0042, D-0044), or
a call of `llvm.memcpy`/`llvm.memmove`/`llvm.memset` (`memIntr?`: Vellvm's
`handle_memtransfer`/`handle_memset` against LLVM2Lean's `Mem.memcpy`/`Mem.memset`;
related syntactically here): the callee by name
(`CalleeRel`: a definition, a declaration, or a memory intrinsic), the call's type (`CallTyRel`:
the return type, or a variadic call of a declaration), the arguments with their
attributes (`ArgsRel`), the return attributes (the call site's followed by the callee's, as for the
arguments, `PSplitRel`), the function attributes (`FnAttrRel` at `callSite`: the
elaborator's record of the same attributes; not a claim that the semantics agree on them), and no
calling convention, operand bundle or `!range` on either side; the same tail-call marker (`tail`,
`musttail`, `notail` or none). A call of a declaration is not always an external call. Vellvm runs
`puts` and `putchar` itself (`Libraries.lean:138`) and makes any other declaration an `ExternalCall`
event. LLVM2Lean runs the libc declarations that `Decl.builtin?` recognises (`puts`, `putchar`, `exit`,
`abort`, `memcpy`, `strlen`, the math functions, `malloc`/`free`, …; `IR/Syntax/Builtin.lean:121`,
names at `:42-63`) and the C++ runtime's `__cxa_*` through `Eh.Fn.ofDecl?` (`IR/Sem/Eh.lean:397-419`),
and makes the others `extCall`. So a `puts`/`putchar` call is an output
event on both sides, which the simulation must relate. `Obs` makes a run `noClaim` only where at
least one side emits `ExternalCall`/`extCall` (`Equiv/Obs.lean`); Corr itself relates the call only
syntactically. -/
def CallRel (m : LLVM2Lean.IR.Module) (sc : Scope) (md : VMd) (dt : dtyp) (f : VExp)
    (args : List ((dtyp × VExp) × List Vellvm.Syntax.LLVMAst.param_attr))
    (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp))
    (obs : List (Vellvm.Syntax.LLVMAst.operand_bundle dtyp)) (c : LLVM2Lean.IR.Call) : Prop :=
  ∃ (s : string),
    f = .EXP_Ident (.ID_Global (.Name s)) ∧
    callNameOk s c.callee = true ∧
    CalleeRel m s c.callee ∧
    CallTyRel dt c ∧
    ArgsRel m sc (calleeAttrs m c.callee).1 args c.args ∧
    obs = [] ∧
    Vellvm.Syntax.LLVMAst.anns_cconv anns = .CC_Ccc ∧ c.cc = none ∧
    FnAttrRel (callSite c) false (Vellvm.Syntax.LLVMAst.ann_fun_attributes anns) c.attrs ∧
    PSplitRel c.fty.ret (Vellvm.Syntax.LLVMAst.ann_ret_attributes anns) c.retAttrs
      (calleeAttrs m c.callee).2 ∧
    Vellvm.Syntax.LLVMAst.metadata_range md = none ∧ c.md = {} ∧
    tailTr (Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_tail anns) = c.tail

/-! Named projections of `CallRel`, so that users do not depend on the conjuncts' order. -/

theorem CallRel.args {m sc md dt f args anns obs c} (h : CallRel m sc md dt f args anns obs c) :
    ArgsRel m sc (calleeAttrs m c.callee).1 args c.args := by
  obtain ⟨_, -, -, -, -, ha, -⟩ := h; exact ha

theorem CallRel.ret {m sc md dt f args anns obs c} (h : CallRel m sc md dt f args anns obs c) :
    PSplitRel c.fty.ret (Vellvm.Syntax.LLVMAst.ann_ret_attributes anns)
      c.retAttrs (calleeAttrs m c.callee).2 := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, hr, -⟩ := h; exact hr

/-- The return type of a non-variadic call (the hypothesis is used once calls of variadic
declarations are related, P2.4g-va). -/
theorem CallRel.retTy {m sc md dt f args anns obs c} (h : CallRel m sc md dt f args anns obs c)
    (hva : c.fty.varargs = false) : TyRel dt c.fty.ret := by
  obtain ⟨_, -, -, -, ht, -⟩ := h
  simp only [CallTyRel, hva, Bool.false_eq_true, ↓reduceIte] at ht; exact ht.1

theorem CallRel.cc {m sc md dt f args anns obs c} (h : CallRel m sc md dt f args anns obs c) :
    c.cc = none := by
  obtain ⟨_, -, -, -, -, -, -, -, hcc, -⟩ := h; exact hcc

/-- F3: the annotations of a `load` or `store` the relation covers: `align` only (no `volatile`, no
`atomic`, ordering or `syncscope`). -/
def accAnnsOk (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)) : Bool :=
  anns.all fun
    | .ANN_align _ => true
    | _ => false

/-- F3: the annotations of an `alloca` the relation covers: `align` and the element count (no
`inalloca`, no address space). -/
def allocaAnnsOk (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)) : Bool :=
  anns.all fun
    | .ANN_align _ | .ANN_num_elements _ => true
    | _ => false

/-- F3: **the alignment** of a memory instruction. Vellvm reads the first `ANN_align`
(`explicit_alignment`, `find_option ann_align`, `Vellvm/Semantics/Attributes.lean:66,131`); the
elaborator writes the explicit alignment, or a default when there is none (`align.getD …`,
`Frontend/Elab/Func.lean:1377,1388,1399`). `AlignRel anns dflts a`: an explicit `align x` is `a`;
without one, `a` is one of the defaults `dflts`. -/
def AlignRel (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)) (dflts : List Nat) (a : Nat) : Prop :=
  match Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align anns with
  | some x => litInt x = (a : Int)
  | none => a ∈ dflts

/-- F3: the default alignment of a `load` or `store` of `t` without `align`: the ABI alignment of the
module's data layout (`TypeDefs.abiAlign`, `Frontend/Elab/Types.lean:113`), which is x86-64's
(`IR.Ty.abiAlign`) or, for a module without `target datalayout`, LangRef's default specifications
(`Elab.defaultLayout`). The module does not record which, so both are allowed. Vellvm checks no
alignment then (`assert_alignment` with no `ANN_align`): relating the two is the simulation's
business (a semantic difference, not a front-end one: D-0003, an omitted `align` is the ABI
alignment in LLVM2Lean and unchecked in Vellvm, so the F3 simulation needs D-0003's hypothesis). -/
def accDefaults (t : LLVM2Lean.IR.Ty) : List Nat :=
  [t.abiAlign, (LLVM2Lean.Frontend.Elab.defaultLayout t).align]

/-- F3: **the element count of an `alloca`**: none is LLVM2Lean's `i32 1` (`Func.lean:1373-1375`,
Vellvm's `alloca dt 1`), an `iN` count is its operand at width `N`. -/
inductive CountRel (m : LLVM2Lean.IR.Module) (sc : Scope) :
    Option (dtyp × VExp) → Nat → LLVM2Lean.IR.Opd → Prop where
  | none : CountRel m sc none 32 (.const (.int 32 1))
  | some {sz : positive} {e : VExp} {o : LLVM2Lean.IR.Opd} :
      OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e o →
      CountRel m sc (some (.DTYPE_Base (.DTYPE_I sz), e)) sz.toNat o

/-- F3: a `load`'s metadata carries nothing Vellvm's `load` reads: no `!nonnull`, `!noundef`,
`!align`, `!nofpclass` (`load_metadata_attrs`), no `!range`, no `!dereferenceable(_or_null)`
(`Vellvm/Semantics/Denotation.lean:607-618`). -/
def loadMdNone (md : VMd) : Bool :=
  (Vellvm.Syntax.LLVMAst.load_metadata_attrs md).isEmpty &&
  (Vellvm.Syntax.LLVMAst.metadata_range md).isNone &&
  (Vellvm.Syntax.LLVMAst.load_metadata_dereferenceable md).isNone

/-- **Instructions.** An operation writes a local; a call writes one unless it is `IVoid`; F3: an
`alloca` and a `load` write one, a `store` none. -/
inductive InstRel (m : LLVM2Lean.IR.Module) (sc : Scope) :
    Vellvm.Syntax.LLVMAst.instr_id → VInstr → VMd → LLVM2Lean.IR.Inst → Prop where
  | op {x : LocalId} {e : VExp} {md : VMd} {i : LLVM2Lean.IR.Inst} :
      ExpInstRel m sc e i → InstRel m sc (.IId x) (.INSTR_Op e) md i
  | call {id : Vellvm.Syntax.LLVMAst.instr_id} {dt : dtyp} {f : VExp}
      {args : List ((dtyp × VExp) × List Vellvm.Syntax.LLVMAst.param_attr)}
      {anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)}
      {obs : List (Vellvm.Syntax.LLVMAst.operand_bundle dtyp)} {md : VMd} {c : LLVM2Lean.IR.Call} :
      CallRel m sc md dt f args anns obs c →
      InstRel m sc id (.INSTR_Call (dt, f) args anns obs) md (.call c)
  /-- F3: `alloca` of a related type, with its element count (`CountRel`) and alignment, defaulted
  to the preferred alignment on both sides (`Ty.prefAlign`; Vellvm's handler
  `preferred_alignment (dtyp_alignment t)`, `Vellvm/Semantics/Implementations/Memory.lean:209-219`),
  and not started dead (no `llvm.lifetime.start`, which `CallRel` does not relate either). -/
  | alloca {x : LocalId} {dt : dtyp} {anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)} {md : VMd}
      {t : LLVM2Lean.IR.Ty} {cw : Nat} {count : LLVM2Lean.IR.Opd} {a : Nat} :
      TyRel dt t → allocaAnnsOk anns = true →
      CountRel m sc (Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_num_elements anns) cw
        count →
      AlignRel anns [t.prefAlign] a →
      InstRel m sc (.IId x) (.INSTR_Alloca dt anns) md (.alloca t cw count a false)
  /-- F3: a plain `load` (not volatile, not atomic) of a related type through a pointer of address
  space 0, without value metadata (`loadMdNone`, LLVM2Lean's `md = {}`) or `!noalias.addrspace`
  (`sp = {}`). -/
  | load {x : LocalId} {dt : dtyp} {e : VExp} {anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)}
      {md : VMd} {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.Opd} {a : Nat} :
      TyRel dt t → accAnnsOk anns = true → OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p →
      AlignRel anns (accDefaults t) a → loadMdNone md = true →
      InstRel m sc (.IId x) (.INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) md
        (.load t p a false {} none {})
  /-- F3: a plain `store` (not volatile, not atomic) of a related type through a pointer of address
  space 0, without `!noalias.addrspace`. -/
  | store {n : Vellvm.Syntax.LLVMAst.int_ast} {dt : dtyp} {v e : VExp}
      {anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)} {md : VMd} {t : LLVM2Lean.IR.Ty}
      {vo p : LLVM2Lean.IR.Opd} {a : Nat} :
      TyRel dt t → accAnnsOk anns = true → OpdRel m sc dt v vo →
      OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p → AlignRel anns (accDefaults t) a →
      InstRel m sc (.IVoid n) (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) md
        (.store t vo p a false none {})

/-- **No alias metadata** on a statement: none of the kinds `!tbaa`, `!tbaa.struct`, `!alias.scope`,
`!noalias`, `!llvm.access.group` (`Frontend.Raw.aliasMdKinds`). The elaborator drops them from the
instruction and collects them, for any statement, into the module's alias table (`hasAliasMd`,
`Frontend/Elab/Func.lean:1622-1624`), which is not a field of `IR.Module` but which LLVM2Lean's
default exact run judges; Vellvm ignores them (D-0018). So `Corr` excludes them: a pair in `Corr`
runs with LLVM2Lean's empty alias table. -/
def noAliasMd (md : VMd) : Bool :=
  md.all fun
    | .METADATA_Pair (.METADATA_Id (.Name k)) _ =>
      !LLVM2Lean.Frontend.Raw.aliasMdKinds.any (fun s => decide (string.ofString s = k))
    | _ => true

/-- **Straight-line code**, one instruction after the other: each sees the scope `sc` extended by
the slots of the instructions before it; no statement carries alias metadata (`noAliasMd`). -/
inductive CodeRel (m : LLVM2Lean.IR.Module) : Scope → VCode → List LLVM2Lean.IR.Inst → Prop where
  | nil {sc : Scope} : CodeRel m sc [] []
  | cons {sc : Scope} {id : Vellvm.Syntax.LLVMAst.instr_id} {ins : VInstr} {md : VMd}
      {rest : VCode} {i : LLVM2Lean.IR.Inst} {is : List LLVM2Lean.IR.Inst} :
      InstRel m sc id ins md i → noAliasMd md = true → CodeRel m (sc ++ [slotOf id]) rest is →
      CodeRel m sc (((id, ins), md) :: rest) (i :: is)

/-- The slots that straight-line code adds to the scope. -/
def codeSlots (code : VCode) : Scope := code.map (fun ((id, _), _) => slotOf id)

/-! ## Control flow -/

/-- A witness for a function: the Vellvm block id of each label, and the scope of each block's
terminator (the renaming). Computed by `Check.infer`, checked by `checkWith`. -/
structure FnWit where
  labels : List BlockId
  scopes : List Scope
  deriving Inhabited, Repr

/-- The values a jump from `src` passes to the φ-nodes `phis` of its target, read in the source
scope: for each φ in order, its incoming value for `src` (Vellvm's `assoc`, the first entry for
`src`). Every other entry for `src` is related to the same operand: a φ with two entries for one
predecessor (one per edge, `PhisWf`) is related only if they are the same value, as LLVM2Lean's
`checkPhis` requires (`Frontend/Elab/Func.lean:1713`), so `assoc` taking the first one hides
nothing. -/
inductive PhiArgsRel (m : LLVM2Lean.IR.Module) (sc : Scope) (src : BlockId) :
    VPhis → List LLVM2Lean.IR.Opd → Prop where
  | nil : PhiArgsRel m sc src [] []
  | cons {x : LocalId} {fm : List Vellvm.Syntax.LLVMAst.fast_math} {dt : dtyp}
      {ins : List (BlockId × VExp)} {md : VMd} {e : VExp} {o : LLVM2Lean.IR.Opd} {rest : VPhis}
      {os : List LLVM2Lean.IR.Opd} :
      Vellvm.Utils.Assoc.assoc src ins = some e → OpdRel m sc dt e o →
      (∀ e', (src, e') ∈ ins → OpdRel m sc dt e' o) → PhiArgsRel m sc src rest os →
      PhiArgsRel m sc src (((x, .Phi fm dt ins), md) :: rest) (o :: os)

/-- **Edges.** The jump `j` out of block `src` is the Vellvm jump to `tgt`: its target is a label of
`tgt` other than the entry, and it carries the values of `tgt`'s φ-nodes for `src`. -/
def JumpRel (m : LLVM2Lean.IR.Module) (bs : List VBlock) (w : FnWit) (sc : Scope) (src : BlockId)
    (tgt : BlockId) (j : LLVM2Lean.IR.Jump) : Prop :=
  0 < j.target ∧ w.labels[j.target]? = some tgt ∧
  ∃ b, findBlock tgt bs = some b ∧ PhiArgsRel m sc src b.blk_phis j.args

/-- The cases of a `switch` on `iN`, one by one: same value, related edges. -/
inductive CasesRel (m : LLVM2Lean.IR.Module) (bs : List VBlock) (w : FnWit) (sc : Scope)
    (src : BlockId) (sz : positive) :
    List (Vellvm.Syntax.LLVMAst.tint_literal × BlockId) →
    List (BitVec sz.toNat × LLVM2Lean.IR.Jump) → Prop where
  | nil : CasesRel m bs w sc src sz [] []
  | cons {x : Vellvm.Syntax.LLVMAst.int_syntax} {tgt : BlockId} {j : LLVM2Lean.IR.Jump}
      {rest : List (Vellvm.Syntax.LLVMAst.tint_literal × BlockId)}
      {cs : List (BitVec sz.toNat × LLVM2Lean.IR.Jump)} :
      JumpRel m bs w sc src tgt j → CasesRel m bs w sc src sz rest cs →
      CasesRel m bs w sc src sz ((.TInt_Literal sz x, tgt) :: rest) ((litBV sz.toNat x, j) :: cs)

/-- **Terminators** of the Vellvm block `src`, in the scope `sc` of its last instruction; `ret` is
the function's return type. -/
inductive TermRel (m : LLVM2Lean.IR.Module) (bs : List VBlock) (w : FnWit) (sc : Scope)
    (src : BlockId) (ret : LLVM2Lean.IR.Ty) : VTerm → LLVM2Lean.IR.Term → Prop where
  | ret {dt : dtyp} {e : VExp} {o : LLVM2Lean.IR.Opd} :
      TyRel dt ret → OpdRel m sc dt e o → TermRel m bs w sc src ret (.TERM_Ret (dt, e)) (.ret (some o))
  | retVoid : ret = .void → TermRel m bs w sc src ret .TERM_Ret_void (.ret none)
  | condBr {e : VExp} {c : LLVM2Lean.IR.Opd} {b1 b2 : BlockId} {j1 j2 : LLVM2Lean.IR.Jump} :
      OpdRel m sc (.DTYPE_Base (.DTYPE_I .xH)) e c →
      JumpRel m bs w sc src b1 j1 → JumpRel m bs w sc src b2 j2 →
      TermRel m bs w sc src ret (.TERM_Br (.DTYPE_Base (.DTYPE_I .xH), e) b1 b2) (.condBr c j1 j2)
  | br {b : BlockId} {j : LLVM2Lean.IR.Jump} :
      JumpRel m bs w sc src b j → TermRel m bs w sc src ret (.TERM_Br_1 b) (.br j)
  | switch {sz : positive} {e : VExp} {c : LLVM2Lean.IR.Opd} {dflt : BlockId}
      {jd : LLVM2Lean.IR.Jump} {brs : List (Vellvm.Syntax.LLVMAst.tint_literal × BlockId)}
      {cs : List (BitVec sz.toNat × LLVM2Lean.IR.Jump)} :
      OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e c → JumpRel m bs w sc src dflt jd →
      CasesRel m bs w sc src sz brs cs →
      TermRel m bs w sc src ret (.TERM_Switch (.DTYPE_Base (.DTYPE_I sz), e) dflt brs)
        (.switch sz.toNat c jd cs)
  | unreachable : TermRel m bs w sc src ret .TERM_Unreachable .unreachable

/-! ## Blocks, functions, modules -/

/-- The parameters of a non-entry block are its φ-nodes, one by one, at related types (and without
fast-math flags: F0 has no floating point). -/
inductive PhiParamsRel : VPhis → List LLVM2Lean.IR.Ty → Prop where
  | nil : PhiParamsRel [] []
  | cons {x : LocalId} {dt : dtyp} {ins : List (BlockId × VExp)} {md : VMd}
      {t : LLVM2Lean.IR.Ty} {rest : VPhis} {ts : List LLVM2Lean.IR.Ty} :
      TyRel dt t → PhiParamsRel rest ts → PhiParamsRel (((x, .Phi [] dt ins), md) :: rest) (t :: ts)

/-- The locals a block's φ-nodes define. -/
def phiIds (phis : VPhis) : List LocalId := phis.map (fun ((x, _), _) => x)

/-- **Blocks.** The Vellvm block `vb` is the LLVM2Lean block `b` at label `l` of a function with
arguments `args` and return type `ret`. The scope of the block's first instruction is the inherited
prefix of the immediate dominator's scope, then the arguments (entry block) or the φ-nodes;
`w.scopes[l]` is the scope of the terminator. The terminator carries no alias metadata either
(`noAliasMd`): the elaborator collects a terminator's into the alias table too
(`Frontend/Elab/Func.lean:1635`). -/
def BlockRel (m : LLVM2Lean.IR.Module) (bs : List VBlock) (w : FnWit) (args : List LocalId)
    (ret : LLVM2Lean.IR.Ty) (l : Nat) (vb : VBlock) (b : LLVM2Lean.IR.Block) : Prop :=
  ∃ sc0 : Scope,
    (if l = 0 then
        b.idom = none ∧ b.inherit = 0 ∧ vb.blk_phis = [] ∧ b.params.length = args.length ∧
        sc0 = args.map some
      else
        ∃ d dsc, b.idom = some d ∧ d < l ∧ w.scopes[d]? = some dsc ∧
          PhiParamsRel vb.blk_phis b.params ∧
          sc0 = dsc.take b.inherit ++ (phiIds vb.blk_phis).map some) ∧
    b.landing = none ∧ noAliasMd vb.blk_term.2 = true ∧
    CodeRel m sc0 vb.blk_code b.insts ∧
    w.scopes[l]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    TermRel m bs w (sc0 ++ codeSlots vb.blk_code) vb.blk_id ret vb.blk_term.1.2 b.term

/-- The successors of a Vellvm terminator, one per edge (a `br` with two equal targets has two), as
LLVM2Lean's `Raw.Term.successors` (`Frontend/Raw.lean:576`). Vellvm has no `callbr`, so the
catch-all `[]` is exact today; an extension of Corr to `callbr` must add its edges here. -/
def termSuccs : VTerm → List BlockId
  | .TERM_Br _ b1 b2 => [b1, b2]
  | .TERM_Br_1 b => [b]
  | .TERM_Switch _ d brs => d :: brs.map Prod.snd
  | .TERM_IndirectBr _ bs _ => bs
  | .TERM_Invoke _ _ n u _ _ => [n, u]
  | _ => []

/-- The predecessors of the block `bid` among the blocks `bs`, one per edge. -/
def preds (bs : List VBlock) (bid : BlockId) : List BlockId :=
  bs.flatMap fun b => ((termSuccs b.blk_term.1.2).filter (· = bid)).map fun _ => b.blk_id

/-- The blocks a φ-node has entries for, in order. -/
def phiSrcs : VPhi → List BlockId
  | .Phi _ _ ins => ins.map Prod.fst

/-- **φ-nodes match the predecessors.** In every block of `bs`, reachable or not, each φ-node has
one entry per incoming edge: its entries' blocks are a permutation of the block's predecessors. This
is LLVM's verifier rule, which LLVM2Lean's elaborator checks on the whole body (`checkPhis`,
`Frontend/Elab/Func.lean:1713-1745`) and Vellvm does not (it reads the first entry, `assoc`). With
`PhiArgsRel`, which requires the entries for one predecessor to agree, a program LLVM2Lean rejects
for its φ-nodes (`stage1/upstream/verify.ll`, `Examples.not_corr_verify`) has no counterpart. -/
def PhisWf (bs : List VBlock) : Prop :=
  ∀ vb ∈ bs, ∀ ph ∈ vb.blk_phis, (phiSrcs ph.1.2).Perm (preds bs vb.blk_id)

instance (bs : List VBlock) : Decidable (PhisWf bs) := by unfold PhisWf; infer_instance

/-- The locals a Vellvm block defines: its φ-nodes, then its instructions with a result. -/
def blockDefs (vb : VBlock) : List LocalId := phiIds vb.blk_phis ++ (codeSlots vb.blk_code).filterMap id

/-- **Functions.** Same name, same arity, the same parameter and return attributes (`PAttrRel`,
`ParamsAttrRel`), related function attributes (`DefAttrRel`), no calling convention (this version), the
entry `init` at label `0`, distinct block ids for distinct labels, and each label's block related
to the Vellvm block of its id. The Vellvm function is in SSA form: its arguments and the locals its
blocks define are distinct, so the local of a slot keeps its value in Vellvm's frame for as long as
the slot is in scope. The φ-nodes of every block match its predecessors (`PhisWf`).

**Function attributes.** `DefAttrRel d.df_prototype.dc_attrs fn.attrs`: the
definition's attributes are related as LLVM2Lean's elaborator reads them at a definition's `checked`
site (`Corr/FnAttrs.lean`). This is a front-end fact; which attributes the theorems allow is the
fragments' business (`inertFnAttr` on Vellvm's side, `inertAttrsL` on LLVM2Lean's), and
`FuncRel.attrs_inert` shows that the record of a definition with inert attributes only has
`nounwind`, `nofree`, `nosync` and `noInfer` set, so `noreturn`, `norecurse`, `speculatable` and
`mem` keep their defaults. -/
def FuncRel (m : LLVM2Lean.IR.Module) (w : FnWit) (d : VDef) (fn : LLVM2Lean.IR.Func) : Prop :=
  d.df_prototype.dc_name = .Name (string.ofString fn.name) ∧
  d.df_args.length = fn.ty.params.length ∧ fn.ty.varargs = false ∧
  PAttrRel fn.ty.ret d.df_prototype.dc_param_attrs.1 fn.retAttrs ∧
  ParamsAttrRel fn.ty.params d.df_prototype.dc_param_attrs.2 fn.paramAttrs ∧
  DefAttrRel d.df_prototype.dc_attrs fn.attrs ∧
  Vellvm.Syntax.LLVMAst.anns_cconv d.df_prototype.dc_annotations = .CC_Ccc ∧ fn.cc = none ∧
  fn.personality = none ∧ fn.deadLabels = 0 ∧
  w.labels.length = fn.blocks.size ∧ w.scopes.length = fn.blocks.size ∧
  w.labels[0]? = some d.df_instrs.init ∧ w.labels.Nodup ∧
  (d.df_args ++ d.df_instrs.blks.flatMap blockDefs).Nodup ∧
  PhisWf d.df_instrs.blks ∧
  ∀ (l : Nat) (b : LLVM2Lean.IR.Block), fn.blocks[l]? = some b →
    ∃ bid vb, w.labels[l]? = some bid ∧ findBlock bid d.df_instrs.blks = some vb ∧
      BlockRel m d.df_instrs.blks w d.df_args fn.ty.ret l vb b

/-! Named projections of `FuncRel`, so that users (`Equiv/Whole`, P3c/P3d) do not depend on the
conjuncts' order, which the attribute extensions change. -/

theorem FuncRel.name {m w d fn} (h : FuncRel m w d fn) :
    d.df_prototype.dc_name = .Name (string.ofString fn.name) := h.1

theorem FuncRel.len {m w d fn} (h : FuncRel m w d fn) :
    d.df_args.length = fn.ty.params.length := h.2.1

theorem FuncRel.va {m w d fn} (h : FuncRel m w d fn) : fn.ty.varargs = false := h.2.2.1

theorem FuncRel.retAttrs {m w d fn} (h : FuncRel m w d fn) :
    PAttrRel fn.ty.ret d.df_prototype.dc_param_attrs.1 fn.retAttrs := h.2.2.2.1

theorem FuncRel.paramAttrs {m w d fn} (h : FuncRel m w d fn) :
    ParamsAttrRel fn.ty.params d.df_prototype.dc_param_attrs.2 fn.paramAttrs := h.2.2.2.2.1

theorem FuncRel.cc {m w d fn} (h : FuncRel m w d fn) : fn.cc = none := by
  obtain ⟨-, -, -, -, -, -, -, hcc, -⟩ := h; exact hcc

/-- No Vellvm return attribute: no LLVM2Lean return attribute. -/
theorem FuncRel.retAttrs_empty {m w d fn} (h : FuncRel m w d fn)
    (hl : d.df_prototype.dc_param_attrs.1 = []) : fn.retAttrs = {} :=
  PAttrRel.nil_eq (hl ▸ h.retAttrs)

/-- No Vellvm parameter attribute: no LLVM2Lean parameter attribute. -/
theorem FuncRel.paramAttrs_empty {m w d fn} (h : FuncRel m w d fn)
    (hl : d.df_prototype.dc_param_attrs.2.all List.isEmpty = true) :
    fn.paramAttrs.all (· = {}) = true :=
  h.paramAttrs.all_empty hl

theorem FuncRel.attrs {m w d fn} (h : FuncRel m w d fn) :
    DefAttrRel d.df_prototype.dc_attrs fn.attrs := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := h; exact h1

theorem FuncRel.cconv {m w d fn} (h : FuncRel m w d fn) :
    Vellvm.Syntax.LLVMAst.anns_cconv d.df_prototype.dc_annotations = .CC_Ccc := by
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := h; exact hc

theorem FuncRel.personality {m w d fn} (h : FuncRel m w d fn) : fn.personality = none := by
  obtain ⟨-, -, -, -, -, -, -, -, hp, -⟩ := h; exact hp

theorem FuncRel.deadLabels {m w d fn} (h : FuncRel m w d fn) : fn.deadLabels = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hd, -⟩ := h; exact hd

theorem FuncRel.labelsLen {m w d fn} (h : FuncRel m w d fn) : w.labels.length = fn.blocks.size := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hl, -⟩ := h; exact hl

theorem FuncRel.scopesLen {m w d fn} (h : FuncRel m w d fn) : w.scopes.length = fn.blocks.size := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h; exact hl

theorem FuncRel.label0 {m w d fn} (h : FuncRel m w d fn) : w.labels[0]? = some d.df_instrs.init := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h; exact hl

theorem FuncRel.labelsNodup {m w d fn} (h : FuncRel m w d fn) : w.labels.Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h; exact hl

theorem FuncRel.defsNodup {m w d fn} (h : FuncRel m w d fn) :
    (d.df_args ++ d.df_instrs.blks.flatMap blockDefs).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h; exact hl

theorem FuncRel.phis {m w d fn} (h : FuncRel m w d fn) : PhisWf d.df_instrs.blks := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h; exact hl

theorem FuncRel.blocks {m w d fn} (h : FuncRel m w d fn) :
    ∀ (l : Nat) (b : LLVM2Lean.IR.Block), fn.blocks[l]? = some b →
      ∃ bid vb, w.labels[l]? = some bid ∧ findBlock bid d.df_instrs.blks = some vb ∧
        BlockRel m d.df_instrs.blks w d.df_args fn.ty.ret l vb b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl⟩ := h; exact hl

/-- Three lists related position by position. -/
inductive Forall3 {α β γ : Type} (R : α → β → γ → Prop) : List α → List β → List γ → Prop where
  | nil : Forall3 R [] [] []
  | cons {a : α} {b : β} {c : γ} {as : List α} {bs : List β} {cs : List γ} :
      R a b c → Forall3 R as bs cs → Forall3 R (a :: as) (b :: bs) (c :: cs)

/-- Metadata that is only Vellvm's source positions (`METADATA_File_info`, which its parser attaches
everywhere). Vellvm keeps an attachment `!llvm.loop !N` as `METADATA_Pair (METADATA_Id (Name
"llvm.loop")) …` in the list (`Vellvm/Syntax/ModuleRefs.lean:40-46`), so a terminator that carries
one does not pass. -/
def mdPosOnly (md : VMd) : Bool :=
  md.all fun
    | .METADATA_File_info _ => true
    | _ => false

/-- **`!llvm.loop`** (the side tables `mpLatches` and `mpOpen`). The elaborator records in
`m.mpLatches` the labels whose terminator carries `!llvm.loop` with `llvm.loop.mustprogress`
(`Frontend/Elab/Func.lean:1969-1973`), and in `m.mpOpen` headers of loops with such a latch
(`:2003-2010`). `Corr` relates them in the sound direction: the Vellvm terminator of a flagged
latch carries metadata other than source positions, and an open header comes with a flagged latch
of the same function. The relation is **one-way**: it does not say that a Vellvm terminator with
`!llvm.loop` metadata is a latch in `m.mpLatches`. A Corr extension that relates mustprogress loops
(D-0035) needs the converse. -/
def LoopRel (ws : List FnWit) (p : VProg) (m : LLVM2Lean.IR.Module) : Prop :=
  (∀ k l, (k, l) ∈ m.mpLatches → ∃ d w bid vb, p.m_definitions[k]? = some d ∧ ws[k]? = some w ∧
    w.labels[l]? = some bid ∧ findBlock bid d.df_instrs.blks = some vb ∧
    mdPosOnly vb.blk_term.2 = false) ∧
  (∀ k h, (k, h) ∈ m.mpOpen → ∃ l, (k, l) ∈ m.mpLatches)

/-- Two lists related position by position. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

/-- F4: the linkages of a global variable the relation covers: `private`, `internal` and
`external` (the default). The elaborator rejects the interposable ones and `appending`
(`checkSymbol`, `Frontend/Elab/Module.lean:129`); `linkonce_odr`/`weak_odr` (`Global.odr`), `common`,
`extern_weak` and `available_externally` are not related. -/
def gLinkageOk : Vellvm.Syntax.LLVMAst.linkage → Bool
  | .LINKAGE_Private | .LINKAGE_Internal | .LINKAGE_External => true
  | _ => false

/-- F4: the annotations of a global variable the relation covers: a linkage of `gLinkageOk`,
`dso_local`/`dso_preemptable`, a visibility, `unnamed_addr`/`local_unnamed_addr` and `align`. Not
related: `thread_local`, `addrspace`, `section`, `partition`, `comdat`, DLL storage, sanitizer
attributes, attached metadata. -/
def gAnnOk : Vellvm.Syntax.LLVMAst.annotation dtyp → Bool
  | .ANN_linkage l => gLinkageOk l
  | .ANN_preemption_specifier _ | .ANN_visibility _ | .ANN_unnamed_addr _ | .ANN_align _ => true
  | _ => false

/-- A global of `private` or `internal` linkage (`Elab.localSyms`, `Frontend/Elab/Module.lean:241`). -/
def gLocal (g : Vellvm.Syntax.LLVMAst.global dtyp) : Bool :=
  match Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_linkage g.g_annotations with
  | some .LINKAGE_Private | some .LINKAGE_Internal => true
  | _ => false

/-- **Global variables**, in order (`Elab.buildSyms` numbers them in source order,
`Frontend/Elab/Module.lean:164`, as `mcfg_of_tle` lists them): the name; the type by `TyRel`;
`constant` (`isConst`, which is also LLVM2Lean's read-only spaces, none at x86-64 space 0); a
**defined** global, its initialiser related by `ConstRel` at the global's type (Vellvm stores
`denote_exp` of it, `allocate_global`/`initialize_global`; the elaborator's `staticInitOf` keeps it
at x86-64 space 0); `align` as written; `unnamed_addr` as written. LLVM2Lean makes the address of
such a constant unobservable (`Mem.unnamedAt`): a program that observes it (`icmp`, `ptrtoint` on
it) gets the verdict **unsupported**, so it is in LLVM2Lean's scope limit, not a disagreement, and
needs no D-entry. A theorem from Corr speaks only of LLVM2Lean outcomes
that are not unsupported, as for every unsupported construct; an observation that `unnamedAt`
misses and that gives a defined value different from Vellvm's would need a D-entry.
Address
space 0, an ordinary global (`GlobalKind.plain`), no section, not `odr`. Not related: aliases,
`externally_initialized`, external globals (without initialiser: Vellvm allocates them with a
poison value, LLVM2Lean takes them from the environment). -/
def GlobalRel (m : LLVM2Lean.IR.Module) (g : Vellvm.Syntax.LLVMAst.global dtyp)
    (gl : LLVM2Lean.IR.Global) : Prop :=
  g.g_ident = .Name (string.ofString gl.name) ∧
  TyRel g.g_typ gl.ty ∧ gl.isConst = g.g_constant ∧
  g.g_alias = false ∧ g.g_externally_initialized = false ∧
  (∃ e c, g.g_exp = some e ∧ gl.init = some c ∧ ConstRel m g.g_typ e c) ∧
  g.g_annotations.all gAnnOk ∧
  (match Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations with
   | some x => ∃ a : Nat, gl.align = some a ∧ litInt x = (a : Int)
   | none => gl.align = none) ∧
  gl.unnamedAddr =
    (Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_unnamed_addr g.g_annotations).isSome ∧
  gl.space = 0 ∧ gl.kind = .plain ∧ gl.inSection = false ∧ gl.odr = false

/-- The positions of the `private`/`internal` globals: `m.localGlobals` (no alias, `@llvm.used` or
`@llvm.compiler.used` names them in a program `Corr` relates, `Elab.localSyms`). -/
def localGlobalIds (gs : List (Vellvm.Syntax.LLVMAst.global dtyp)) : List Nat :=
  (gs.zipIdx.filter (fun (g, _) => gLocal g)).map (·.2)

/-- The positions of the `private`/`internal` definitions: `m.localFns` (`Elab.localSyms`). -/
def localFnIds (ds : List VDef) : List Nat :=
  (ds.zipIdx.filter (fun (d, _) =>
    match Vellvm.Syntax.LLVMAst.dc_linkage d.df_prototype with
    | some .LINKAGE_Private | some .LINKAGE_Internal => true
    | _ => false)).map (·.2)

/-- The positions of the `unnamed_addr`/`local_unnamed_addr` definitions: `m.unnamedFns`, in
definition order (`Elab.elabModule` pushes `funcs.size` when `fn.sym.unnamedAddr.isSome`). Vellvm
keeps the annotation (`dc_unnamed_addr`) and gives it no meaning; LLVM2Lean makes the address of
such a function unobservable (`IR.initModule`, `allocCode … unnamedFns.contains`); observing it
gives the verdict unsupported, a scope limit with no D-entry (see `GlobalRel`). Corr relates
the annotation as written; whether it changes an observation is a P3 question, not a Corr one.
`unnamed_addr` is observable only through function addresses (comparing or merging them), which
F0–F5 cannot form, so F6 must revisit it. -/
def unnamedFnIds (ds : List VDef) : List Nat :=
  (ds.zipIdx.filter (fun (d, _) =>
    (Vellvm.Syntax.LLVMAst.dc_unnamed_addr d.df_prototype).isSome)).map (·.2)

/-- The declarations LLVM2Lean keeps: Vellvm's, without the intrinsics, which neither side
allocates (Vellvm's `allocate_declaration` skips `is_intrinsic` names; the elaborator gives
`llvm.*` intrinsics no `DeclId`, `Elab.buildSyms`). Vellvm's intrinsics also include `malloc` and
`free` (`lookup_intrinsic`), which the elaborator keeps as declarations (`Decl.builtin?`): they stay
in the list, related by `DeclRel` to LLVM2Lean's built-in declaration, although Vellvm
allocates no address for them (so `ConstRel.decl` excludes them). A *definition* named `malloc` or
`free` is not affected: Vellvm still calls the intrinsic, so a call of it is not related
(`callNameOk`), consistent with D-0046's exclusion of such definitions from F0/F1. -/
def keptDecls (ds : List (Vellvm.Syntax.LLVMAst.declaration dtyp)) :
    List (Vellvm.Syntax.LLVMAst.declaration dtyp) :=
  ds.filter (fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic d.dc_name ||
    (match d.dc_name with | .Name s => (heapFn? s).isSome | _ => false))

/-- P2.4f4-decltype: **the pinned library functions**, `malloc`, `free`, `puts` and `putchar` (the
C library of F4, `FragmentX.libDecls`): the built-in `Libc.Fn.ofName? s` names, if it is one of
them. A declaration of such a name must have its C prototype (`heapDeclOk`). Other names that
LLVM2Lean reads as library functions (`printf`, `calloc`, ...) are not pinned: at another type both
sides make the same environment call (e.g. Vellvm's `heapsort.ll` declares
`void @printf(ptr, i64, ...14 × i64)`, not variadic). The pinned set equals F4's library
(non-intrinsic) `FragX.libDecls` names: `pinnedFn?_isSome_iff` (Corr/FragmentF2.lean). -/
def pinnedFn? (s : String) : Option LLVM2Lean.IR.Libc.Fn :=
  (LLVM2Lean.IR.Libc.Fn.ofName? s).filter fun f => f == .malloc || f == .free || f == .puts || f == .putchar

/-- P2.4f4-decl, widened by P2.4f4-decltype: a declaration whose name is a pinned library function
(`pinnedFn?`: `malloc` and `free`, Vellvm's heap intrinsics, and `puts`, `putchar`) is LLVM2Lean's
built-in of that name at its C prototype (`Decl.builtin?`), so neither side makes an environment
call, and F4's library glue sees the built-in. On Vellvm's side, `malloc`/`free` are heap
intrinsics (`lookup_intrinsic`), while `puts`/`putchar` are library functions from
`built_in_functions` (`_LIBRARIES`, Vellvm/Semantics/Libraries.lean:138-140): not intrinsics
(`lookup_intrinsic "puts" = none`, so `callNameOk` passes and they get addresses), and run at
whatever type they are declared ("no check about that", :143). -/
def heapDeclOk (dc : LLVM2Lean.IR.Decl) : Bool :=
  match pinnedFn? dc.name with
  | some f => decide (dc.builtin? = some f)
  | none => true

/-- **Declarations** (F4), in order (`Elab.buildSyms`): the name; the same parameter
and return attributes (`PAttrRel`, `ParamsAttrRel`, at the LLVM2Lean declaration's types); the
function attributes (`FnAttrRel` at an `env` site, P2.4g-fnattr: what the elaborator makes of the
same attributes, `Elab.elabDecl`; not a claim that the semantics agree on them, see
`Equiv.Corr.FnAttrs`); the C calling convention on either side. A definition still has no function
attribute (`FuncRel`; widening it is P2.4g-defattr). The parameter and return types are not compared: after `convert_types` Vellvm's
`dc_type` is `DTYPE_Pointer` (`Vellvm/Syntax/TypToDtyp.lean:96`); a call's type is related by
`CallRel` and is the declaration's by `Module.wf` (`IR/Syntax/Wf.lean:403`). A declaration of
`malloc`, `free`, `puts` or `putchar` is LLVM2Lean's built-in (`heapDeclOk`, P2.4f4-decl and
P2.4f4-decltype), so its prototype is fixed. A declaration may be
variadic: its `varargs` flag has no counterpart in Vellvm's lowered program (`dc_type` is
`DTYPE_Pointer`), and a call of it is related by `CallTyRel` (Vellvm's call type `DTYPE_Pointer`, the
erased `TYPE_Function … true`). -/
def DeclRel (vd : Vellvm.Syntax.LLVMAst.declaration dtyp) (dc : LLVM2Lean.IR.Decl) : Prop :=
  vd.dc_name = .Name (string.ofString dc.name) ∧
  PAttrRel dc.ty.ret vd.dc_param_attrs.1 dc.retAttrs ∧
  ParamsAttrRel dc.ty.params vd.dc_param_attrs.2 dc.paramAttrs ∧
  FnAttrRel .env true vd.dc_attrs dc.attrs ∧
  Vellvm.Syntax.LLVMAst.anns_cconv vd.dc_annotations = .CC_Ccc ∧ dc.cc = none ∧
  heapDeclOk dc = true

/-- **Modules**, with a witness per function: the module passes LLVM2Lean's well-formedness gate
(`Module.check`, i.e. `Module.wf = .ok ()`, which `ll_def` and the elaborator apply), so a program
has no counterpart unless LLVM2Lean accepts it (this also gives what `CallRel` leaves to it: a direct
call is at the callee's own type, `c.fty = fn.ty` or `c.fty = decl.ty`, `IR/Syntax/Wf.lean:398,403`;
and every block's `inherit` and `idom` are the dominator tree's, `:632,681-694`); the target is
x86-64, the data layout Vellvm fixes (LLVM2Lean's `nvptx` target is out of scope); the global
variables in order (`GlobalRel`), with `m.localGlobals` their `private`/`internal` ones (and
`m.localFns` the definitions'); `m.unnamedFns` the `unnamed_addr` definitions (`unnamedFnIds`);
no GPU kernel; the
declarations in order (`keptDecls`, `DeclRel`); the definitions in order; all names distinct, so a
name `@s` is one function or global (`ConstRel`, `CalleeRel`); the `!llvm.loop` side tables as
`LoopRel` says. -/
def CorrWith (ws : List FnWit) (p : VProg) (m : LLVM2Lean.IR.Module) : Prop :=
  m.check = true ∧ m.target = .x86 ∧
  Forall2 (GlobalRel m) p.m_globals m.globals.toList ∧
  m.localGlobals = localGlobalIds p.m_globals ∧ m.localFns = localFnIds p.m_definitions ∧
  Forall2 DeclRel (keptDecls p.m_declarations) m.decls.toList ∧
  (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
    m.funcs.toList.map (·.name)).Nodup ∧
  m.unnamedFns = unnamedFnIds p.m_definitions ∧ m.kernels = [] ∧
  Forall3 (fun d fn w => FuncRel m w d fn) p.m_definitions m.funcs.toList ws ∧
  LoopRel ws p m

/-- **The program correspondence.** -/
def Corr (p : VProg) (m : LLVM2Lean.IR.Module) : Prop := ∃ ws, CorrWith ws p m

/-! Named projections of `CorrWith`, so that users (`Equiv/Whole`, P3c/P3d) do not depend on the
conjuncts' order, which the extensions of Corr (F4, P2.4g) change. -/

theorem CorrWith.check {ws p m} (h : CorrWith ws p m) : m.check = true := h.1

theorem CorrWith.target {ws p m} (h : CorrWith ws p m) : m.target = .x86 := h.2.1

theorem CorrWith.globals {ws p m} (h : CorrWith ws p m) :
    Forall2 (GlobalRel m) p.m_globals m.globals.toList := h.2.2.1

theorem CorrWith.decls {ws p m} (h : CorrWith ws p m) :
    Forall2 DeclRel (keptDecls p.m_declarations) m.decls.toList := by
  obtain ⟨-, -, -, -, -, hd, -⟩ := h; exact hd

theorem CorrWith.kernels {ws p m} (h : CorrWith ws p m) : m.kernels = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := h; exact hk

theorem CorrWith.funcs {ws p m} (h : CorrWith ws p m) :
    Forall3 (fun d fn w => FuncRel m w d fn) p.m_definitions m.funcs.toList ws := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := h; exact hf

theorem CorrWith.loops {ws p m} (h : CorrWith ws p m) : LoopRel ws p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hl⟩ := h; exact hl

/-! ### P2.4f4-decltype: the prototypes of library declarations

`heapDeclOk` (in `DeclRel`) pins every declaration named `malloc`, `free`, `puts` or `putchar`
(`pinnedFn?`) to that function's C prototype (`Decl.builtin?`). Vellvm's `dc_type` is
`DTYPE_Pointer` after `convert_types`, so this is the one place the prototype is fixed: a
`declare i64 @putchar(i64)` or `declare i32 @puts(ptr, ...)` has no counterpart. -/

/-- A declaration related by `DeclRel` whose name is a library function's is that built-in. -/
theorem DeclRel.builtin {vd dc f} (h : DeclRel vd dc) (hf : pinnedFn? dc.name = some f) :
    dc.builtin? = some f := by
  obtain ⟨-, -, -, -, -, -, hh⟩ := h
  unfold heapDeclOk at hh; rw [hf] at hh; exact of_decide_eq_true hh

/-- ... so its type is the C prototype `Fn.ty f`. -/
theorem DeclRel.ty_eq {vd dc f} (h : DeclRel vd dc) (hf : pinnedFn? dc.name = some f) :
    dc.ty = f.ty := by
  have hb := h.builtin hf
  unfold LLVM2Lean.IR.Decl.builtin? at hb
  cases ho : LLVM2Lean.IR.Libc.Fn.ofName? dc.name with
  | none => rw [ho] at hb; cases hb
  | some g =>
    rw [ho] at hb; simp only [Option.filter] at hb
    split at hb
    · cases hb; exact (beq_iff_eq.1 (by assumption)).symm
    · cases hb

/-- A `Forall2` relates every element of the right list to one of the left. -/
theorem Forall2.exists_left {α β} {R : α → β → Prop} {as : List α} {bs : List β} (h : Forall2 R as bs)
    {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hr⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- Every declaration of a related module, by index. -/
theorem CorrWith.decl_at {ws p m} (h : CorrWith ws p m) {d : Nat} {dc : LLVM2Lean.IR.Decl}
    (hd : m.decls[d]? = some dc) : ∃ vd ∈ keptDecls p.m_declarations, DeclRel vd dc := by
  have hm : dc ∈ m.decls.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
  exact Forall2.exists_left h.decls hm

/-- **The library declarations of a related module are LLVM2Lean's built-ins**: a declaration
whose name is pinned (`pinnedFn? = some f`) has `builtin? = some f`, hence the type `Fn.ty f`. -/
theorem Corr.decl_builtin {p m} (h : Corr p m) {d : Nat} {dc : LLVM2Lean.IR.Decl}
    (hd : m.decls[d]? = some dc) {f} (hf : pinnedFn? dc.name = some f) :
    dc.builtin? = some f := by
  obtain ⟨ws, h⟩ := h
  obtain ⟨vd, -, hr⟩ := h.decl_at hd
  exact hr.builtin hf

theorem Corr.decl_ty {p m} (h : Corr p m) {d : Nat} {dc : LLVM2Lean.IR.Decl}
    (hd : m.decls[d]? = some dc) {f} (hf : pinnedFn? dc.name = some f) :
    dc.ty = f.ty := by
  obtain ⟨ws, h⟩ := h
  obtain ⟨vd, -, hr⟩ := h.decl_at hd
  exact hr.ty_eq hf

/-- A pinned library function is not variadic. -/
theorem pinnedFn?_varargs {s f} (h : pinnedFn? s = some f) : f.ty.varargs = false := by
  unfold pinnedFn? at h
  cases ho : LLVM2Lean.IR.Libc.Fn.ofName? s with
  | none => rw [ho] at h; cases h
  | some g =>
    rw [ho] at h; simp only [Option.filter] at h
    split at h
    · cases h; rename_i hg
      cases f <;> simp_all <;> rfl
    · cases h

/-- **A pinned declaration of a related module is not variadic** (`DeclsNoVarargs`
for F4, whose declarations are `libDecls`' names: `malloc`, `free`, `puts`, `putchar`; the `llvm.*`
ones have no `DeclId`). -/
theorem Corr.decl_varargs {p m} (h : Corr p m) {d : Nat} {dc : LLVM2Lean.IR.Decl}
    (hd : m.decls[d]? = some dc) {f} (hf : pinnedFn? dc.name = some f) :
    dc.ty.varargs = false := by
  rw [h.decl_ty hd hf]; exact pinnedFn?_varargs hf

end Equiv.Corr
