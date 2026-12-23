import LLVM2Lean.IR.Memory.DataLayout
import LLVM2Lean.IR.Syntax.Ast

/-!
# Calls at a type other than the callee's (docs: calls, "Calls at another type")

LangRef `call`: "if the signature of the call does not match the signature of the called function,
the behavior is target-specific. For a significant mismatch, this likely results in undefined
behavior" (`LangRef c46feed:14346-14350`), for a direct call as for an indirect one
(`:14353`). The semantics answers every mismatch `unsupported` (`Callee.resolve`) but, on x86-64
Linux, the two K&R shapes its SysV psABI defines: Clang's call through an unprototyped C
declaration or function pointer (`FnTy.knrCompatible`), under the conditions of `FnTy.knrCallOk`,
into a function that is not a built-in library function (`Code.isBuiltin`).
The elaborator keeps such a direct call direct, at its callee's type (`Elab.elabCall`); the
semantics accepts such an indirect call at its callee's type (`Call.knrOk`).
-/

namespace LLVM2Lean.IR

mutual
/-- **A parameter passed in a vector register wider than 128 bits** (`%ymm`, `%zmm`) by a
non-variadic call that has AVX or AVX-512: a vector, or one inside a struct or array (an aggregate
argument is passed as its fields, each a separate value), whose register type, the elements
widened to at least 8 bits and to a power of two, is wider than 128 bits. That is `n * w > 128`
for `<n x T>`, `w` the next power of two of `max 8 (bits T)`, since a vector of `n` lanes is
widened to a power-of-two count (`<5 x i32>` to `<8 x i32>`) and its `i1` lanes promoted
(`<32 x i1>` is passed as `<32 x i8>`, `X86CallingConv.td:568-571` at `llvmorg-23.1.3`). The
over-approximation (a `<2 x i128>` is passed in general-purpose registers) only keeps such a call
a mismatch (`unsupported`). -/
def Ty.wideVecArg : Ty → Bool
  | .vec n t => 128 < n * Nat.nextPowerOfTwo (max 8 t.bits)
  | .arr _ t => Ty.wideVecArg t
  | .struct _ fs => Ty.wideVecArgs fs
  | _ => false
/-- `Ty.wideVecArg` of some type of the list. -/
def Ty.wideVecArgs : List Ty → Bool
  | [] => false
  | t :: ts => Ty.wideVecArg t || Ty.wideVecArgs ts
end

/-- **A call at type `call` behaves as a call at its callee's type `callee`** on x86-64 Linux
(SysV psABI), for a call passing `nargs` arguments. LangRef `call` makes any other
signature mismatch "target-specific", "likely" UB when significant, and the semantics answers it
`unsupported`.
Both shapes are Clang's call through an unprototyped C declaration or function pointer, typed
variadic on x86-64 so that `%al` is set:

1. a variadic call type `(P1..Pn, ...)` passing exactly `n` arguments, of a non-variadic callee
   `(P1..Pn)`, same return type (C `void f(); f();` against `void f(void) {}`, the call
   `call void (...) @f()`; `void (*p)() = f; p();`, the call `call void (...) %p()`), where no
   `Pi` is or holds a vector wider than 128 bits (`Ty.wideVecArg`). LLVM's x86-64 backend then
   passes each argument where a call at the callee's type does, and adds `%al`, an upper bound on
   the vector registers used, which a non-variadic callee ignores. A wider vector is the
   exception: the backend passes it in `%ymm`/`%zmm` only in a non-variadic call
   (`CCIfNotVarArg`, `X86CallingConv.td:578-591` at `llvmorg-23.1.3`), so a variadic call puts it
   on the stack where the callee reads a register; the psABI makes passing `__m256` or `__m512`
   without a prototype undefined (`x86-64-ABI/low-level-sys-info.tex:802-804` at `e1ce0983`), and
   Clang does not type such a call variadic (`isNoProtoCallVariadic`,
   `clang/lib/CodeGen/Targets/X86.cpp:1471-1493` at `llvmorg-23.1.3`). The call stays a mismatch;
2. a variadic call type `(Q1..Qk, R1..Rm, ...)` of a variadic callee `(Q1..Qk, ...)`, same return
   type (`int f(); f(1, 2)` against `declare i32 @f(...)`): the `R` arguments travel in the
   registers and stack slots the callee's `va_arg` reads, and `%al` is set, so the call is a
   variadic call at the callee's type whose `R` arguments are its variadic ones: for a variadic
   definition, its extra arguments, laid out in its areas (`vaNoteCall`, at the callee's type,
   `IR/Sem/VaList.lean`). Wide vectors need no
   exception here: both types are variadic, so `CCIfNotVarArg` excludes the vector registers
   from both alike, and `llc` emits the same code for the two calls, `<8 x float>` under `+avx`
   and `<16 x float>` under `+avx512f` included.

A non-variadic call type of a variadic callee stays a mismatch: the psABI requires `%al` "for
calls that may call functions that use varargs or stdargs (prototype-less calls or calls to
functions containing ellipsis (...) in the declaration)" (x86-64 psABI,
`x86-64-ABI/low-level-sys-info.tex:792-800` and `:2248-2250` at `e1ce0983`), and a non-variadic
call does not set it. So do an extra argument in shape 1 (C17 6.5.2.2p6: a number of arguments
other than the parameters' is UB), a differing parameter or return type, and any other shape. The
call-site conditions are `FnTy.knrCallOk`'s. -/
def FnTy.knrCompatible (call callee : FnTy) (nargs : Nat) : Bool :=
  call.ret == callee.ret && call.varargs &&
    if callee.varargs then callee.params.isPrefixOf call.params
    else call.params == callee.params && nargs == callee.params.length &&
      !Ty.wideVecArgs callee.params

/-- **A call site at which a K&R shape is defined** (`FnTy.knrCompatible`): a call of type `call`
whose arguments have the types `argTys`, under the call-site conditions (`tk` its tail marker, `cc`
its convention):

* the C convention (`cc = none`), which "tolerates some mismatch in the declared prototype and
  implemented declaration of the function (as does normal C)", where `fastcc` and `coldcc`
  require prototypes to "exactly match" (LangRef `ccc`, `fastcc`, `coldcc`);
* the module's target is x86-64 (`Target.x86`): the shapes are the SysV psABI's;
* not `musttail`, whose rules compare the call's own type with the caller's (`Block.musttailOk`);
* the call well formed at its own type (`Call.shapeOk`'s arity and fixed-parameter types), so that
  running it at the callee's type checks no fewer arguments.

The elaborator applies it to a direct call (`Elab.elabCall`), the semantics to an indirect one
(`Call.knrOk`). -/
def FnTy.knrCallOk (target : Target) (tk : TailKind) (cc : Option CallConv) (call : FnTy)
    (argTys : List Ty) (callee : FnTy) : Bool :=
  tk != .musttail && cc.isNone && target == .x86 &&
    call.params.length ≤ argTys.length && argTys.take call.params.length == call.params &&
    call.knrCompatible callee argTys.length

/-- **A call `c` of module `m` runs at its callee's type `callee`** although that type is not the
call's: a K&R shape at a call site that defines it (`FnTy.knrCallOk`), the callee's convention
`calleeCC` being C too (a call whose convention is not its target's is UB,
`LangRef c46feed:14311-14312`). -/
def Call.knrOk (m : Module) (c : Call) (callee : FnTy) (calleeCC : Option CallConv) : Bool :=
  calleeCC.isNone && FnTy.knrCallOk m.target c.tail c.cc c.fty (c.args.map (·.ty)) callee

/-- **What a K&R shape keeps**: the return type, the callee's parameters a prefix of the call's,
and, unless the callee is variadic, as many arguments as its parameters. -/
theorem FnTy.knrCompatible_facts {call callee : FnTy} {nargs : Nat}
    (h : call.knrCompatible callee nargs = true) :
    call.ret = callee.ret ∧ callee.params <+: call.params ∧
      (callee.varargs = true ∨ nargs = callee.params.length) := by
  unfold FnTy.knrCompatible at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hret, -⟩, h⟩ := h
  refine ⟨hret, ?_, ?_⟩
  · split at h
    · exact List.isPrefixOf_iff_prefix.mp h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1 ▸ List.prefix_refl _
  · split at h
    · exact Or.inl ‹_›
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr h.1.2

/-- What a call that runs at its callee's type by `Call.knrOk` keeps (`FnTy.knrCompatible_facts`),
over its arguments. -/
theorem Call.knrOk_facts {m : Module} {c : Call} {callee : FnTy} {cc : Option CallConv}
    (h : c.knrOk m callee cc = true) :
    c.fty.ret = callee.ret ∧ callee.params <+: c.fty.params ∧
      (callee.varargs = true ∨ c.args.length = callee.params.length) := by
  simp only [Call.knrOk, FnTy.knrCallOk, Bool.and_eq_true] at h
  have := FnTy.knrCompatible_facts h.2.2
  simpa using this

end LLVM2Lean.IR
