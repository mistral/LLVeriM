import LLVM2Lean.Frontend.Elab.Dead

/-!
# The rules of LLVM's verifier that the syntax cannot carry

(docs: reading a module, "Verifier rules checked on the raw module")

LLVM 23.1.3's verifier, and a few checks of its parser, rule on attributes the syntax drops
(`nest`, `inreg`, `swiftself`, `immarg`, the optimisation hints, …), on combinations of the ones
it keeps (`readnone` with `readonly`, two `sret` parameters, …), on calling conventions, on
aliases and on linkages. `verifyModule` makes those checks on the raw module, before elaboration,
so that every definition, declaration and call site is checked, in unreachable blocks too, and
whether or not the elaborator keeps the attribute. Each message ends with LLVM's, `(LLVM: …)`.
References are to `llvm/lib/IR/Verifier.cpp` and `llvm/lib/AsmParser/LLParser.cpp` at
`llvmorg-23.1.3`:

* one parameter's or return value's attributes: `Verifier::verifyParameterAttrs` (2077-2148);
* the attribute list of a function or call site: `Verifier::verifyFunctionAttrs` (2263-2471),
  and its `"modular-format"` string attribute (2577-2603);
* `"alloc-variant-zeroed"` on a function or call site: a value, and a function of the module it
  names has the site's `"alloc-family"`, `allockind("zeroed")`, the site's function type and, for
  a function, its calling convention (`checkZeroedVariant`; `Verifier::verifyFunctionAttrs`,
  2473-2501 at `llvmorg-23.1.6`, called for functions at 3058 and for call sites at 3893);
* functions: `sret` with a non-`void` result, `builtin`, a declaration's personality, `jumptable`
  without `unnamed_addr`, the calling conventions of other targets (`Verifier::visitFunction`,
  3042-3138, 3212; `LLParser::parseFunctionHeader`, 7170, 7193). An intrinsic's declaration
  (`llvm.*`) gets the attributes of LLVM's intrinsic table in place of the written ones
  (`UpgradeIntrinsicFunction`, which `LLParser::validateEndOfModule` runs on every function), so
  the verifier's rules on attributes never see the written ones; the parser's (`builtin`, `sret`
  with a result) still do;
* call sites: a calling convention that cannot be called (`isCallableCC`, `CallingConv.h`),
  `speculatable` and `immarg` that the callee does not have (an intrinsic: in LLVM's table,
  `intrinsicSpeculatable`, `intrinsicImmArgs`), the attributes of a call's variadic part,
  `musttail`'s ABI attributes, types compared as LLVM's (`Verifier::visitCallBase`, 3852-4003;
  `Verifier::verifyMustTailCall`, 4144-4236);
* aliases: the aliasee is a global value or a constant expression of pointer type, and the walk
  through it reaches no declaration, no alias twice and no interposable alias; it stops at an
  ifunc, which is not a `GlobalAlias` (`Verifier::visitGlobalAlias`, `visitAliaseeSubExpr`,
  834-890; `LLParser`, 1287);
* sizes and alignments under the x86-64 data layout: a `byval` type of 2^32 bytes or more (2176),
  a type aligned to more than 2^32 bytes passed to or returned from a function other than an
  intrinsic (3860-3874);
* globals: `appending` only on arrays (651); `dso_local` with `dllimport` (`LLParser`, 2177);
* the module flag `require-logical-pointer`: no `getelementptr` and no `alloca`
  (`checkLogicalPointer`; `Verifier::visitGetElementPtrInst`, `visitAllocaInst` at
  `llvmorg-23.1.6`);
* metadata: a reference to a node the module does not define (`LLParser::validateEndOfModule`,
  338); debug records together with calls of `llvm.dbg.declare`, `llvm.dbg.value` or
  `llvm.dbg.assign` (`checkDebugFormat`; `LLParser`, 7425, 8879 at `llvmorg-23.1.6`); local names longer than the 1024 bytes LLVM keeps (`-non-global-value-max-name-size`,
  `LLParser`, 4012: a longer name is truncated, so two of them could collide).

The semantics needs some of these rules (two `returned` parameters, `sret` and `byval` rules,
`writable` with a memory effect that forbids the write it promises); the others are about
attributes it drops, checked so that the front end rejects what LLVM rejects.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean FVM

/-! ## Attribute lists -/

/-- Whether the list has an attribute of kind `k` (`Raw.Attr.kind`). -/
def hasAttr (as : List Raw.Attr) (k : String) : Bool := as.any (·.kind == k)

/-- A broken rule: our description, then LLVM's message. -/
def llvmRule {α : Type} (ours llvm : String) : M α := throw s!"{ours} (LLVM: {llvm})"

/-- The pairs of parameter attributes LLVM rejects together, with its messages
(`Verifier::verifyParameterAttrs`, 2102-2148). -/
def paramAttrPairs : List (String × String × String) :=
  [("inalloca", "readonly", "Attributes 'inalloca and readonly' are incompatible!"),
   ("sret", "returned", "Attributes 'sret and returned' are incompatible!"),
   ("zeroext", "signext", "Attributes 'zeroext and signext' are incompatible!"),
   ("readnone", "readonly", "Attributes 'readnone and readonly' are incompatible!"),
   ("readnone", "writeonly", "Attributes 'readnone and writeonly' are incompatible!"),
   ("readonly", "writeonly", "Attributes 'readonly and writeonly' are incompatible!"),
   ("writable", "readnone", "Attributes writable and readnone are incompatible!"),
   ("writable", "readonly", "Attributes writable and readonly are incompatible!")]

/-- The rules on one parameter's, argument's or return value's attributes. -/
def checkParamAttrSet (as : List Raw.Attr) : M Unit := do
  let h := hasAttr as
  if h "immarg" && as.length - (if h "range" then 1 else 0) != 1 then
    llvmRule "immarg with another attribute" "Attribute 'immarg' is incompatible with other \
      attributes except the 'range' attribute"
  let abi := [h "byval", h "inalloca", h "preallocated", h "sret" || h "inreg", h "nest",
    h "byref"]
  if abi.count true > 1 then
    llvmRule "two of byval, inalloca, preallocated, inreg, nest, byref and sret on one value"
      "Attributes 'byval', 'inalloca', 'preallocated', 'inreg', 'nest', 'byref', and 'sret' are \
      incompatible!"
  for (a, b, msg) in paramAttrPairs do
    if h a && h b then llvmRule s!"attributes {a} and {b} on one value" msg

/-- An attribute list: of a function or of a call site, with the types and attributes of the
fixed parameters (a call site's variadic arguments are checked by `checkVarArgs`). -/
structure AttrList where
  fn : List Raw.Attr
  ret : List Raw.Attr
  params : List (Raw.Ty × List Raw.Attr)

/-- The access to argument memory that a function attribute list allows (`MemoryEffects`; no
`memory(…)` allows everything). The parser folds the legacy keywords into `memory(…)`; they are
read here too, for hand-built raw modules. -/
def argMemAccess (fn : List Raw.Attr) : IR.Access :=
  fn.foldl (init := IR.Access.readwrite) fun acc a => match a with
    | .memory d locs => Access.meet acc (MemEffects.ofMemory d locs).argmem
    | .enum "readnone" => Access.meet acc .none
    | .enum "readonly" => Access.meet acc .read
    | .enum "writeonly" => Access.meet acc .write
    | _ => acc

/-- The function attributes LLVM rejects together, with its messages: `(a, b, msg)` rejects `a`
with `b` (`Verifier::verifyFunctionAttrs`, 2350-2388). -/
def fnAttrPairs : List (String × String × String) :=
  [("noinline", "alwaysinline", "Attributes 'noinline and alwaysinline' are incompatible!"),
   ("optnone", "optsize", "Attributes 'optsize and optnone' are incompatible!"),
   ("optnone", "minsize", "Attributes 'minsize and optnone' are incompatible!"),
   ("optnone", "optdebug", "Attributes 'optdebug and optnone' are incompatible!"),
   ("sanitize_realtime", "sanitize_realtime_blocking",
    "Attributes 'sanitize_realtime and sanitize_realtime_blocking' are incompatible!"),
   ("optdebug", "optsize", "Attributes 'optsize and optdebug' are incompatible!"),
   ("optdebug", "minsize", "Attributes 'minsize and optdebug' are incompatible!")]

/-- **`Verifier::verifyFunctionAttrs`** on a function or call site. `intrinsic`: the function, or
the callee, is an intrinsic (`llvm.*`). -/
def checkAttrList (al : AttrList) (intrinsic : Bool) : M Unit := do
  checkParamAttrSet al.ret
  let mut seen : List String := []
  let n := al.params.length
  for ((_, as), i) in al.params.zipIdx do
    if !intrinsic && hasAttr as "immarg" then
      llvmRule s!"immarg on parameter {i} of a function that is not an intrinsic"
        "immarg attribute only applies to intrinsics"
    checkParamAttrSet as
    for (k, msg) in [("nest", "More than one parameter has attribute nest!"),
        ("returned", "More than one parameter has attribute returned!"),
        ("sret", "Cannot have multiple 'sret' parameters!"),
        ("swiftself", "Cannot have multiple 'swiftself' parameters!"),
        ("swiftasync", "Cannot have multiple 'swiftasync' parameters!"),
        ("swifterror", "Cannot have multiple 'swifterror' parameters!")] do
      if hasAttr as k then
        if seen.contains k then llvmRule s!"two parameters with {k}" msg
        seen := k :: seen
    if hasAttr as "sret" && i > 1 then
      llvmRule s!"sret on parameter {i}, neither the first nor the second"
        "Attribute 'sret' is not on first or second parameter!"
    if hasAttr as "inalloca" && i + 1 != n then
      llvmRule s!"inalloca on parameter {i}, not the last" "inalloca isn't on the last parameter!"
  -- LLVM returns here when the list has no function attribute.
  if al.fn.isEmpty then return
  let h := hasAttr al.fn
  if h "optnone" && !h "noinline" then
    llvmRule "optnone without noinline" "Attribute 'optnone' requires 'noinline'!"
  for (a, b, msg) in fnAttrPairs do
    if h a && h b then llvmRule s!"function attributes {a} and {b}" msg
  if (hasAttr al.ret "writable" || al.params.any (hasAttr ·.2 "writable")) &&
      !Access.writes (argMemAccess al.fn) then
    llvmRule "a writable parameter of a function whose memory effects forbid writing argument \
      memory" "Attribute writable and memory without argmem: write are incompatible!"
  for a in al.fn do
    match a with
    | .allocSize e k =>
      let check (what : String) (j : Nat) : M Unit :=
        match al.params[j]? with
        | none => llvmRule s!"allocsize {what} argument {j} is out of bounds"
            s!"'allocsize' {what} argument is out of bounds"
        | some (t, _) => unless t matches .int _ do
            llvmRule s!"allocsize {what} argument {j} is not an integer parameter"
              s!"'allocsize' {what} argument must refer to an integer parameter"
      check "element size" e
      if let some k := k then check "number of elements" k
    | .allocKind ks =>
      let ks := ks.splitOn ","
      let kinds := ["alloc", "realloc", "free"].filter ks.contains
      unless kinds.length == 1 do
        llvmRule s!"allockind with {kinds.length} of alloc, realloc and free"
          "'allockind()' requires exactly one of alloc, realloc, and free"
      if kinds == ["free"] && (["uninitialized", "zeroed", "aligned"].any ks.contains) then
        llvmRule "allockind(\"free\") with a modifier"
          "'allockind(\"free\")' doesn't allow uninitialized, zeroed, or aligned modifiers."
      if ks.contains "zeroed" && ks.contains "uninitialized" then
        llvmRule "allockind zeroed and uninitialized"
          "'allockind()' can't be both zeroed and uninitialized"
    | _ => pure ()

/-- The attributes of a call's variadic arguments (`Verifier::visitCallBase`, 3967-4003). `fixed`
are the attributes of the fixed arguments. -/
def checkVarArgs (fixed rest : List (List Raw.Attr)) : M Unit := do
  let mut sawNest := fixed.any (hasAttr · "nest")
  let mut sawReturned := fixed.any (hasAttr · "returned")
  for (as, i) in rest.zipIdx do
    checkParamAttrSet as
    if hasAttr as "nest" then
      if sawNest then
        llvmRule "two arguments with nest" "More than one parameter has attribute nest!"
      sawNest := true
    if hasAttr as "returned" then
      if sawReturned then
        llvmRule "two arguments with returned" "More than one parameter has attribute returned!"
      sawReturned := true
    if hasAttr as "sret" then
      llvmRule "sret on a variadic argument"
        "Attribute 'sret' cannot be used for vararg call arguments!"
    if hasAttr as "inalloca" && i + 1 != rest.length then
      llvmRule "inalloca on an argument that is not the last" "inalloca isn't on the last argument!"

/-! ## Calling conventions -/

/-- The conventions that cannot be called, only entered by hardware or by special intrinsics
(`isCallableCC`, `llvm/IR/CallingConv.h` at `llvmorg-23.1.3`): `amdgpu_cs_chain`,
`amdgpu_cs_chain_preserve`, `amdgpu_gfx_whole_wave`, `amdgpu_cs`, `amdgpu_es`, `amdgpu_gs`,
`amdgpu_hs`, `amdgpu_kernel`, `amdgpu_ls`, `amdgpu_ps`, `amdgpu_vs`, `spir_kernel`, `ptx_kernel`. -/
def uncallableCCs : List IR.CallConv := [104, 105, 124, 90, 96, 88, 93, 91, 95, 89, 87, 76, 71]

/-- The rules of `Verifier::visitFunction` on a function's calling convention (3076-3138):
GPU kernels and shaders, `x86_intrcc`, and the conventions without varargs. -/
def checkFnCC (f : Raw.Function) : M Unit := do
  let some cc ← elabCC f.cc | return
  let sret := (f.params.take 2).any (hasAttr ·.attrs "sret")
  let noVarArgs : M Unit := if f.varArgs then
    llvmRule s!"variadic function with calling convention cc {cc}"
      "Calling convention does not support varargs or perfect forwarding!" else pure ()
  -- `x86_intrcc`
  if cc == 83 then
    if let some p := f.params.head? then
      unless hasAttr p.attrs "byval" do
        llvmRule "x86_intrcc function whose first parameter is not byval"
          "Calling convention parameter requires byval"
  -- `amdgpu_kernel`, `spir_kernel`, `amdgpu_cs_chain`, `amdgpu_cs_chain_preserve`
  if [91, 76, 104, 105].contains cc && !(f.retTy matches .void) then
    llvmRule s!"function with calling convention cc {cc} and a result"
      "Calling convention requires void return type"
  -- the same and `amdgpu_vs`, `amdgpu_hs`, `amdgpu_gs`, `amdgpu_ps`, `amdgpu_cs`
  if [91, 76, 104, 105, 87, 93, 88, 89, 90].contains cc then
    if sret then
      llvmRule s!"sret parameter with calling convention cc {cc}"
        "Calling convention does not allow sret"
    if cc != 76 then
      for p in f.params do
        for (k, msg) in [("byval", "Calling convention disallows byval"),
            ("preallocated", "Calling convention disallows preallocated"),
            ("inalloca", "Calling convention disallows inalloca")] do
          if hasAttr p.attrs k then llvmRule s!"{k} parameter with calling convention cc {cc}" msg
        if hasAttr p.attrs "byref" && (p.ty matches .ptr 0) then
          llvmRule s!"byref parameter in the stack address space with calling convention cc {cc}"
            "Calling convention disallows stack byref"
  -- the same and `fastcc`, `coldcc`, `intel_ocl_bicc`, `ptx_kernel`, `ptx_device`
  if [91, 76, 104, 105, 87, 93, 88, 89, 90, 8, 9, 77, 71, 72].contains cc then noVarArgs
  -- `amdgpu_gfx_whole_wave`
  if cc == 124 then
    match f.params.head? with
    | some p =>
      unless p.ty matches .int 1 do
        llvmRule "amdgpu_gfx_whole_wave function whose first parameter is not i1"
          "Calling convention requires first argument to be i1"
      if hasAttr p.attrs "inreg" then
        llvmRule "amdgpu_gfx_whole_wave function whose first parameter is inreg"
          "Calling convention requires first argument to not be inreg"
    | none =>
      llvmRule "amdgpu_gfx_whole_wave function without parameters"
        "Calling convention requires first argument to be i1"
    noVarArgs

/-! ## Sizes and alignments -/

/-- Whether `t`, elaborated, satisfies `p`; a type the elaborator rejects is left to it. -/
def tyOk (types : TypeDefs) (t : Raw.Ty) (p : IR.Ty → Bool) : Bool :=
  match elabTy types t with
  | .ok t => p t
  | .error _ => true

/-- LLVM's largest alignment, `Value::MaximumAlignment`. -/
def maxAlignment : Nat := 2 ^ 32

/-- `byval(T)` with `T` of 2^32 bytes or more (`Verifier::verifyParameterAttrs`, 2176). -/
def checkByvalSize (types : TypeDefs) (as : List Raw.Attr) : M Unit := do
  for a in as do
    if let .type "byval" t := a then
      unless tyOk types t (·.allocSize < 2 ^ 32) do
        llvmRule "a byval type of 2^32 bytes or more" "huge 'byval' arguments are unsupported"

/-! ## Functions -/

/-- A decimal as `StringRef::getAsInteger(10, unsigned)` reads it: digits only, below 2^32. -/
def decU32? (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit && s.toNat! < 2 ^ 32 then some s.toNat! else none

/-- **The `"modular-format"` attribute** of a function or call site whose function type has
`nParams` parameters, variadic when `va` (`Verifier::verifyFunctionAttrs`, 2577-2603): at least
five comma-separated fields; the format string's index a decimal in `1 … n` and the first
argument's index a decimal in `0 … n`, where `n` counts the parameters and one more for `...`;
the fourth and fifth fields not empty. The elaborator drops the attribute, a hint for LLVM's
splitting of `printf`-like calls. -/
def checkModularFormat (fn : List Raw.Attr) (nParams : Nat) (va : Bool) : M Unit := do
  let some s := fn.findSome? (fun a => match a with
      | .str "modular-format" v => some (v.getD "")
      | _ => none)
    | return
  let args := (s.splitOn ",").toArray
  let n := nParams + (if va then 1 else 0)
  let rule (ours llvm : String) : M Unit :=
    llvmRule s!"\"modular-format\"=\"{s}\" {ours}" s!"modular-format attribute {llvm}"
  if args.size < 5 then rule "with fewer than 5 fields" "requires at least 5 arguments"
  let some fi := decU32? args[1]!
    | rule "whose format index is not a decimal" "format string index is not an integer"
  if fi == 0 then rule "whose format index is 0" "format string index must be greater than 0"
  if fi > n then rule s!"whose format index is above {n}" "format string index is out of bounds"
  let some ai := decU32? args[2]!
    | rule "whose first argument index is not a decimal" "first arg index is not an integer"
  if ai > n then rule s!"whose first argument index is above {n}" "first arg index is out of bounds"
  if args[3]!.isEmpty then
    rule "with an empty 4th field" "modular implementation function name cannot be empty"
  if args[4]!.isEmpty then rule "with an empty 5th field" "implementation name cannot be empty"

/-- The rules on a function, defined or declared. -/
def checkFunction (types : TypeDefs) (f : Raw.Function) : M Unit := do
  let name := nameStr f.name
  if hasAttr f.fnAttrs "builtin" then
    llvmRule "builtin on a function (it is a call-site attribute)"
      "'builtin' attribute not valid on function"
  if (f.params.take 2).any (hasAttr ·.attrs "sret") && !(f.retTy matches .void) then
    llvmRule "sret parameter in a function with a result"
      "functions with 'sret' argument must return void"
  -- The verifier sees an intrinsic's attributes from LLVM's table, not the written ones (module
  -- docstring). Every `llvm.*` name is taken as an intrinsic LLVM knows: for a name it does not
  -- know, it checks the written attributes, which are accepted here (an unused declaration;
  -- a call to it is rejected as an unsupported intrinsic).
  unless name.startsWith "llvm." do
    checkAttrList
      { fn := f.fnAttrs, ret := f.retAttrs, params := f.params.map fun p => (p.ty, p.attrs) }
      false
    checkModularFormat f.fnAttrs f.params.length f.varArgs
    if hasAttr f.fnAttrs "jumptable" && f.sym.unnamedAddr != some .unnamed_addr then
      llvmRule "jumptable on a function without unnamed_addr"
        "Attribute 'jumptable' requires 'unnamed_addr'"
    for p in f.params do checkByvalSize types p.attrs
  checkFnCC f
  if f.body.isNone && f.personality.isSome then
    llvmRule "a declaration with a personality"
      "Function declaration shouldn't have a personality routine"

/-! ## The zeroed variant of an allocator -/

/-- **The rules on `"alloc-variant-zeroed"`** in the function attributes `as` of a function or a
call site of type `ret (params, va)`, with the function's calling convention `cc` (`none` for a
call site), as `Verifier::verifyFunctionAttrs` has them (2473-2501 at `llvmorg-23.1.6`): the value
is not empty, and a function of the module under that name (`fns`; an alias or a variable is not
one, `Module::getFunction`) has the site's `"alloc-family"` if the site has one,
`allockind("zeroed")`, the site's function type and, for a function, its calling convention.
`checkZeroedVariants` refuses a variant the module defines. -/
def checkZeroedVariant (types : TypeDefs) (fns : Std.HashMap Raw.Name Raw.Function)
    (as : List Raw.Attr) (ret : Raw.Ty) (params : List Raw.Ty) (va : Bool)
    (cc : Option (Option Raw.CallConv)) : M Unit := do
  let strVal (bs : List Raw.Attr) (k : String) : Option String := bs.findSome? fun
    | .str k' v => if k' == k then some (v.getD "") else none
    | _ => none
  let some v := strVal as "alloc-variant-zeroed" | return
  if v.isEmpty then
    llvmRule "\"alloc-variant-zeroed\" with an empty value"
      "'alloc-variant-zeroed' must not be empty"
  let some g := fns.get? (.named v) | return
  let why := s!"\"alloc-variant-zeroed\" names {showName "@" g.name}"
  if let some fam := strVal as "alloc-family" then
    unless strVal g.fnAttrs "alloc-family" == some fam do
      llvmRule s!"{why}, outside the site's \"alloc-family\"=\"{fam}\""
        "'alloc-variant-zeroed' must name a function belonging to the same 'alloc-family'"
  let zeroed := g.fnAttrs.any fun
    | .allocKind ks => (ks.splitOn ",").contains "zeroed"
    | _ => false
  unless zeroed do
    llvmRule s!"{why}, which is not allockind(\"zeroed\")"
      "'alloc-variant-zeroed' must name a function with 'allockind(\"zeroed\")'"
  let norm := aliasFreeTy types.named
  unless norm ret == norm g.retTy && params.map norm == g.params.map (norm ·.ty) &&
      va == g.varArgs do
    llvmRule s!"{why}, of another function type"
      "'alloc-variant-zeroed' must name a function with the same signature"
  if let some c := cc then
    unless (← elabCC c) == (← elabCC g.cc) do
      llvmRule s!"{why}, of another calling convention"
        "'alloc-variant-zeroed' must name a function with the same calling convention"

/-! ## Call sites -/

/-- The parameters that LLVM's intrinsic table marks `immarg`, for the intrinsics of the fragment
(`llvm/include/llvm/IR/Intrinsics.td` at `llvmorg-23.1.3`, read as `llvm-as | llvm-dis` prints
each declaration; `llvm.memset.inline` as `memset`). -/
def intrinsicImmArgs : IR.Intrinsic → List Nat
  | .memcpy | .memcpyInline | .memmove | .memset => [3]
  | .abs | .ctlz | .cttz => [1]
  | .objectsize => [1, 2, 3]
  | _ => []

/-- Whether LLVM's intrinsic table marks the intrinsic `speculatable` (as `intrinsicImmArgs`;
`sqrt` and the round-to-integral ones `Intrinsics.td:1205-1243`, `ucmp`/`scmp` `:1848-1855`; the
minimum and maximum ones as `llvm-dis` prints their declarations). -/
def intrinsicSpeculatable : IR.Intrinsic → Bool
  | .umin | .umax | .smin | .smax | .abs | .ctlz | .cttz | .ctpop | .bswap | .bitreverse | .fshl
  | .fshr | .saddWithOverflow | .uaddWithOverflow | .ssubWithOverflow | .usubWithOverflow
  | .smulWithOverflow | .umulWithOverflow | .saddSat | .uaddSat | .ssubSat | .usubSat | .ushlSat
  | .sshlSat | .objectsize | .fabs | .copysign | .fma | .fmuladd | .sqrt | .fround _ | .fminmax _
  | .ucmp | .scmp => true
  | _ => false

/-- An attribute with its type as LLVM holds it (`aliasFreeTy`). -/
def aliasFreeAttr (named : List (Raw.Name × Raw.TypeDef)) : Raw.Attr → Raw.Attr
  | .type k t => .type k (aliasFreeTy named t)
  | a => a

/-- The function types of a call: its fixed parameters' types, and whether it is variadic (a call
written with its return type only has the arguments' types). -/
def callParams (c : Raw.Call) : List Raw.Ty × Bool :=
  match c.ty with
  | .fn _ ps va => (ps, va)
  | _ => (c.args.map (·.ty), false)

/-- The attributes that decide how an argument is passed (`getParameterABIAttributes`, 4161-4179):
`align` only with `byval` or `byref`. -/
def abiAttrs (as : List Raw.Attr) : List Raw.Attr :=
  let kinds := ["sret", "byval", "inalloca", "inreg", "alignstack", "swiftself", "swiftasync",
    "swifterror", "preallocated", "byref"]
  let keepAlign := hasAttr as "byval" || hasAttr as "byref"
  as.filter fun a => kinds.contains a.kind || (keepAlign && a.kind == "align")

/-- The same attributes, kind for kind (each kind occurs once in a resolved list). -/
def sameAttrs (as bs : List Raw.Attr) : Bool :=
  as.length == bs.length && as.all bs.contains

/-- `musttail`'s rule on ABI attributes (`Verifier::verifyMustTailCall`, 4181-4236): with
`tailcc` or `swifttailcc` no parameter of the caller or argument of the call has `inalloca`,
`inreg`, `swifterror`, `preallocated` or `byref`; with another convention each parameter of the
caller has the ABI attributes of the call's argument at its position. -/
def checkMustTailAbi (types : TypeDefs) (caller : Raw.Function) (c : Raw.Call) : M Unit := do
  let cc ← elabCC c.cc
  let (ps, _) := callParams c
  let argAttrs := (c.args.take ps.length).map (·.attrs)
  if cc == some 18 || cc == some 20 then
    let ccName := if cc == some 18 then "tailcc" else "swifttailcc"
    let banned := ["inalloca", "inreg", "swifterror", "preallocated", "byref"]
    for (who, lists) in [("caller", caller.params.map (·.attrs)), ("callee", argAttrs)] do
      for as in lists do
        for k in banned do
          if hasAttr (abiAttrs as) k then
            llvmRule s!"{k} in a {ccName} musttail {who}"
              s!"{k} attribute not allowed in {ccName} musttail {who}"
    if caller.varArgs then
      llvmRule s!"{ccName} musttail call in a variadic function"
        s!"cannot guarantee {ccName} tail call for varargs function"
  else
    for (p, i) in caller.params.zipIdx do
      let norm (as : List Raw.Attr) := (abiAttrs as).map (aliasFreeAttr types.named)
      unless sameAttrs (norm p.attrs) (norm ((argAttrs[i]?).getD [])) do
        llvmRule s!"musttail call whose argument {i} is passed otherwise than the caller's \
          parameter {i}" "cannot guarantee tail call due to mismatched ABI impacting function \
          attributes"

/-- The rules on a call site (also `invoke`, `callbr`) in definition `caller`. `fns` are the
module's functions by name. -/
def checkCall (types : TypeDefs) (fns : Std.HashMap Raw.Name Raw.Function)
    (caller : Raw.Function) (tk : Raw.TailKind) (c : Raw.Call) : M Unit := do
  let (ps, va) := callParams c
  checkZeroedVariant types fns c.fnAttrs (match c.ty with | .fn r .. => r | t => t) ps va none
  let callee? : Option Raw.Function := match c.callee with
    | .global n => fns.get? n
    | _ => none
  let intrinsic := match c.callee with
    | .global (.named n) => n.startsWith "llvm."
    | _ => false
  -- An intrinsic's declaration has the attributes of LLVM's table (module docstring): known for
  -- the fragment; for another `llvm.*` name not known here, so not checked (a call to it is
  -- rejected as an unsupported intrinsic).
  let table? : Option IR.Intrinsic := match c.callee with
    | .global (.named n) => (intrinsicOf? n).toOption.join
    | _ => none
  let calleeSpeculatable : Bool := match table? with
    | some i => intrinsicSpeculatable i
    | none => intrinsic || callee?.any (hasAttr ·.fnAttrs "speculatable")
  let calleeImmArg (j : Nat) : Bool := match table? with
    | some i => (intrinsicImmArgs i).contains j
    | none => intrinsic || callee?.any fun f => (f.params[j]?).any (hasAttr ·.attrs "immarg")
  if let some cc ← elabCC c.cc then
    if uncallableCCs.contains cc then
      llvmRule s!"call with calling convention cc {cc}, which hardware or special intrinsics \
        enter" "calling convention does not permit calls"
  if hasAttr c.fnAttrs "speculatable" && !calleeSpeculatable then
    llvmRule "speculatable on a call to a function that is not speculatable"
      "speculatable attribute may not apply to call sites"
  if hasAttr c.fnAttrs "denormal_fpenv" then
    llvmRule "denormal_fpenv on a call" "denormal_fpenv attribute may not apply to call sites"
  let (ps, va) := callParams c
  unless intrinsic do
    let ret := match c.ty with | .fn r .. => r | r => r
    let aligned (t : Raw.Ty) := (t matches .void) || tyOk types t (·.abiAlign ≤ maxAlignment)
    unless aligned ret do
      llvmRule "a call returning a type aligned to more than 2^32 bytes"
        "Incorrect alignment of return type to called function!"
    unless ps.all aligned do
      llvmRule "a call passing a type aligned to more than 2^32 bytes"
        "Incorrect alignment of argument passed to called function!"
  for a in c.args do checkByvalSize types a.attrs
  let fixed := (c.args.take ps.length).map (·.attrs)
  checkAttrList { fn := c.fnAttrs, ret := c.retAttrs, params := ps.zip fixed } intrinsic
  checkModularFormat c.fnAttrs ps.length va
  for (as, i) in fixed.zipIdx do
    if hasAttr as "immarg" && !calleeImmArg i then
      llvmRule s!"immarg on argument {i} of a call, not on the callee's parameter"
        "immarg may not apply only to call sites"
  if va then checkVarArgs fixed ((c.args.drop ps.length).map (·.attrs))
  if tk == .musttail then checkMustTailAbi types caller c

/-! ## Aliases -/

/-- A global value of the module, by kind. -/
inductive GlobalValue where
  | var (g : Raw.GlobalVar)
  | fn (f : Raw.Function)
  | alias (a : Raw.Alias)

def GlobalValue.sym : GlobalValue → Raw.Symbol
  | .var g => g.sym
  | .fn f => f.sym
  | .alias a => a.sym

/-- `GlobalValue::isDeclarationForLinker`: an `available_externally` value or a declaration (a
variable without initialiser, a function without body; an alias or ifunc never is one). -/
def GlobalValue.declForLinker (gv : GlobalValue) : Bool :=
  gv.sym.linkage == some .available_externally || match gv with
    | .var g => g.init.isNone
    | .fn f => f.body.isNone
    | .alias _ => false

/-- `GlobalValue::isDSOLocal`, with LLVM's implicit `dso_local` for local linkage and non-default
visibility (`GlobalValue::maybeSetDsoLocal`). -/
def symDsoLocal (s : Raw.Symbol) : Bool :=
  s.dsoLocal == some true || s.linkage == some .«private» || s.linkage == some .internal ||
    ((s.visibility == some .hidden || s.visibility == some .«protected») &&
      s.linkage != some .extern_weak)

/-- The module's flags (`!llvm.module.flags`), each as the key and value of its
`!{behaviour, key, value}` node; a flag of another shape is skipped. -/
def moduleFlags (rm : Raw.Module) : List (String × Raw.Md) :=
  let flags := (rm.namedMd.find? (·.1 == "llvm.module.flags")).map (·.2) |>.getD []
  flags.filterMap fun m =>
    let m := match m with
      | .ref n => (rm.mdNode? n).getD .null
      | m => m
    match m with
    | .tuple _ [_, k, v] => k.string?.map (·, v)
    | _ => none

/-- Whether module flag `SemanticInterposition` is set (`Module::getSemanticInterposition`). -/
def semanticInterposition (rm : Raw.Module) : Bool :=
  (moduleFlags rm).any fun
    | ("SemanticInterposition", .value ⟨_, .int v⟩) => v != 0
    | _ => false

/-- `GlobalValue::isInterposable` of an alias: an interposable linkage (`weak`, `linkonce`,
`common`, `extern_weak`), or not `dso_local` under semantic interposition. -/
def aliasInterposable (si : Bool) (a : Raw.Alias) : Bool :=
  [some .weak, some .linkonce, some .common, some .extern_weak].contains a.sym.linkage ||
    (si && !symDsoLocal a.sym)

/-- The constants a constant is built of (`Constant::operands`): the elements of an aggregate,
the operands of an expression, the function of `blockaddress`, `dso_local_equivalent`, `no_cfi`. -/
def constOperands : Raw.Value → List Raw.Value
  | .struct _ es | .array es | .vector es => es.map (·.val)
  | .splat a | .cast _ a _ => [a.val]
  | .bin _ _ a b | .extractelement a b => [a.val, b.val]
  | .insertelement a b c | .shufflevector a b c => [a.val, b.val, c.val]
  | .gep _ _ _ b is => (b :: is).map (·.val)
  | .blockAddress f _ | .dsoLocalEquivalent f | .noCfi f => [.global f]
  | _ => []

/-- **`Verifier::visitAliaseeSubExpr`** for alias `ga`, at constant `c`. The state is the set of
aliases met as the constant itself (`Visited`, shared by the whole walk). `path` are the aliases
stepped through as operands on the way to `c` (`operand`: `c` is an operand of the constant
before): LLVM steps through such an alias to its aliasee without recording it, so a cycle through
operands would not end (`llvm-as` crashes); the walk rejects an alias met twice on one path. The
walk stops at an ifunc, which is not a `GlobalAlias`. -/
partial def walkAliasee (gvs : Std.HashMap Raw.Name GlobalValue) (si : Bool) (ga : Raw.Alias)
    (path : List Raw.Name) (operand : Bool) (c : Raw.Value) : StateT (List Raw.Name) M Unit := do
  let gaName := showName "@" ga.name
  if operand then
    if let .global m := c then
      if let some (.alias a3) := gvs.get? m then
        unless a3.ifunc do
          if path.contains m then
            llvmRule s!"aliases in a cycle through {gaName}" "Aliases cannot form a cycle"
          return ← walkAliasee gvs si ga (m :: path) false a3.aliasee
  let availExt := ga.sym.linkage == some .available_externally
  if availExt then
    let ok : Bool := match c with
      | .global n => (gvs.get? n).any (·.sym.linkage == some .available_externally)
      | _ => false
    unless ok do
      llvmRule s!"available_externally alias {gaName} of something else than an \
        available_externally global value"
        "available_externally alias must point to available_externally global value"
  if let .global n := c then
    -- An undefined name is reported by the elaborator.
    let some gv := gvs.get? n | return
    if !availExt && gv.declForLinker then
      llvmRule s!"alias {gaName} of the declaration {showName "@" n}"
        "Alias must point to a definition"
    let .alias a2 := gv | return
    if a2.ifunc then return
    let seen ← get
    if seen.contains n then
      llvmRule s!"aliases in a cycle through {gaName}" "Aliases cannot form a cycle"
    set (n :: seen)
    if aliasInterposable si a2 then
      llvmRule s!"alias {gaName} of the interposable alias {showName "@" n}"
        "Alias cannot point to an interposable alias"
    walkAliasee gvs si ga path true a2.aliasee
  else
    for op in constOperands c do walkAliasee gvs si ga path true op

/-- Whether module flag `require-logical-pointer` is set: present with any value but the integer
`0`. LLVM's verifier reads a non-zero integer (`Verifier::visitGetElementPtrInst`,
`visitAllocaInst` at `llvmorg-23.1.6`); LangRef gives the value no reading, so another value is
read as set, the reading that refuses. -/
def requireLogicalPointer (rm : Raw.Module) : Bool :=
  (moduleFlags rm).any fun
    | ("require-logical-pointer", .value ⟨_, .int v⟩) => v != 0
    | ("require-logical-pointer", _) => true
    | _ => false

/-- Whether a raw constant is or contains a `getelementptr` constant expression. -/
partial def hasGepExpr : Raw.Value → Bool
  | .gep .. => true
  | v => (constOperands v).any hasGepExpr

/-- **The module flag `require-logical-pointer`**: "this module must only use logical pointer
intrinsics such as `@llvm.structured.gep` or `@llvm.structured.alloca`. Using a normal
`getelementptr` or `alloca` is illegal" (`LangRef c46feed:9906-9911`). A `getelementptr` or
`alloca` instruction, in unreachable code too, is invalid IR, as LLVM's verifier rules ("Non-logical
getelementptr disallowed for this module.", "Non-logical alloca disallowed for this module.").
A `getelementptr` constant expression, which the verifier does not check, is a normal
`getelementptr` to LangRef's text: refused, since the two readings differ. -/
def checkLogicalPointer (rm : Raw.Module) : M Unit := do
  unless requireLogicalPointer rm do return
  let flag := "under the module flag require-logical-pointer"
  for f in rm.functions do
    withCtx s!"function {showName "@" f.name}" do
      for b in f.body.getD [] do
        for s in b.insts do
          if s.op matches .gep .. then
            llvmRule s!"getelementptr {flag}" "Non-logical getelementptr disallowed for this module."
          if s.op matches .alloca .. then
            llvmRule s!"alloca {flag}" "Non-logical alloca disallowed for this module."
  let vals := rm.globals.flatMap (·.init.toList) ++ rm.aliases.map (·.aliasee) ++
    rm.functions.flatMap fun f => f.personality.toList.map (·.val) ++
      (f.body.getD []).flatMap fun b => b.insts.flatMap (instValues ·.op) ++ termValues b.term.op
  if vals.any hasGepExpr then
    throw s!"unsupported getelementptr constant expression {flag}: LangRef makes a normal \
      getelementptr illegal there, LLVM's verifier checks only the instruction"

/-- The debug-information intrinsics of the old format (`isOldDbgFormatIntrinsic` in
`LLParser.cpp` at `llvmorg-23.1.6`: `llvm.dbg.label` is not one). -/
def oldDbgIntrinsics : List String := ["llvm.dbg.declare", "llvm.dbg.value", "llvm.dbg.assign"]

/-- **Debug records and debug intrinsics in one module**: LLVM's parser reads debug information in
one format per module and rejects a module that has both a debug record (`#dbg_value(…)`, …) and a
call of an old-format debug intrinsic (`oldDbgIntrinsics`), in any function and in unreachable code
too ("debug record should not appear in a module containing debug info intrinsics", or, the call
after the record, "llvm.dbg intrinsic should not appear in a module using non-intrinsic debug
info"). -/
def checkDebugFormat (rm : Raw.Module) : M Unit := do
  let blocks := rm.functions.flatMap (·.body.getD [])
  let records := blocks.any fun b => b.insts.any (!·.dbg.isEmpty) || !b.term.dbg.isEmpty
  let calls := blocks.any fun b => b.insts.any fun s => match s.op with
    | .call _ _ c => match c.callee with
      | .global (.named n) => oldDbgIntrinsics.contains n
      | _ => false
    | _ => false
  if records && calls then
    llvmRule "debug records and calls of llvm.dbg intrinsics in one module"
      "debug record should not appear in a module containing debug info intrinsics"

/-- Whether a raw constant is a global value or a constant expression
(`Verifier::visitGlobalAlias`: "Aliasee should be either GlobalValue or ConstantExpr"). -/
def globalOrExpr : Raw.Value → Bool
  | .global _ | .cast .. | .bin .. | .gep .. | .extractelement .. | .insertelement ..
  | .shufflevector .. => true
  | _ => false

/-- The rules on an alias (not an ifunc). -/
def checkAlias (gvs : Std.HashMap Raw.Name GlobalValue) (si : Bool) (a : Raw.Alias) : M Unit := do
  let what := s!"alias {showName "@" a.name}"
  unless a.aliaseeTy.all (· matches .ptr _) do
    llvmRule s!"{what} of a non-pointer" "An alias or ifunc must have pointer type"
  unless globalOrExpr a.aliasee do
    llvmRule s!"{what} of a constant that is neither a global value nor a constant expression"
      "Aliasee should be either GlobalValue or ConstantExpr"
  _ ← (walkAliasee gvs si a [] false a.aliasee).run [a.name]

/-! ## Metadata and names -/

/-- The numbered nodes a metadata tree refers to (`!N`). -/
partial def mdRefs : Raw.Md → List Nat
  | .ref n => [n]
  | .tuple _ es => es.flatMap mdRefs
  | .node _ _ fs => fs.flatMap fun f => match f.val with
    | .md m => mdRefs m
    | .list ms => ms.flatMap mdRefs
    | _ => []
  | .value v => valueMdRefs v.val
  | _ => []
where
  valueMdRefs : Raw.Value → List Nat
    | .md m => mdRefs m
    | v => (constOperands v).flatMap valueMdRefs

/-- The metadata of a statement: attachments, debug records, `metadata` operands. -/
def stmtMds {α : Type} (w : String) (s : Raw.Stmt α) (vals : List Raw.Value) :
    List (String × Raw.Md) :=
  s.md.map (w, ·.2) ++ s.dbg.flatMap (·.args.map (w, ·)) ++
    vals.flatMap fun | .md m => [(w, m)] | _ => []

/-- Every metadata tree of the module, with where it is. -/
def moduleMds (rm : Raw.Module) : List (String × Raw.Md) :=
  rm.namedMd.flatMap (fun (n, ms) => ms.map (s!"!{n}", ·)) ++
  rm.mdNodes.map (fun (k, m) => (s!"!{k}", m)) ++
  rm.globals.flatMap (fun g => g.md.map (s!"{showName "@" g.name}", ·.2)) ++
  rm.aliases.flatMap (fun a => a.md.map (s!"{showName "@" a.name}", ·.2)) ++
  rm.functions.flatMap fun f =>
    let w := showName "@" f.name
    f.md.map (w, ·.2) ++ (f.body.getD []).flatMap fun b =>
      b.insts.flatMap (fun s => stmtMds w s (instValues s.op)) ++
        stmtMds w b.term (termValues b.term.op)

/-- LLVM keeps at most this many bytes of a local name (`-non-global-value-max-name-size`). -/
def maxLocalName : Nat := 1024

/-- The local names a definition defines: parameters, block labels, results. -/
def definedLocals (f : Raw.Function) : List Raw.Name :=
  f.params.filterMap (·.name) ++ (f.body.getD []).flatMap fun b =>
    b.label :: b.insts.filterMap (·.result) ++ b.term.result.toList

/-! ## The module -/

/-- A named type resolved to its definition, through named types that name others. -/
def resolveTy (rm : Raw.Module) (t : Raw.Ty) : Raw.Ty :=
  go (rm.types.length + 1) t
where
  go : Nat → Raw.Ty → Raw.Ty
    | k + 1, .named n => match rm.typeDef? n with
      | some (.ty t) => go k t
      | _ => .named n
    | _, t => t

/-- **Check the raw module against the rules above.** -/
def verifyModule (rm : Raw.Module) (types : TypeDefs) : M Unit := do
  let mut gvs : Std.HashMap Raw.Name GlobalValue := {}
  for g in rm.globals do gvs := gvs.insert g.name (.var g)
  for f in rm.functions do gvs := gvs.insert f.name (.fn f)
  for a in rm.aliases do gvs := gvs.insert a.name (.alias a)
  let fns : Std.HashMap Raw.Name Raw.Function :=
    rm.functions.foldl (init := {}) fun m f => m.insert f.name f
  -- Linkage and DLL storage.
  let syms : List (String × Raw.Symbol) :=
    rm.globals.map (fun g => (showName "@" g.name, g.sym)) ++
    rm.functions.map (fun f => (showName "@" f.name, f.sym)) ++
    rm.aliases.map (fun a => (showName "@" a.name, a.sym))
  for (w, s) in syms do
    if s.dsoLocal == some true && s.dllStorage == some .dllimport then
      llvmRule s!"{w} is dso_local and dllimport" "dso_location and DLL-StorageClass mismatch"
  for g in rm.globals do
    if g.sym.linkage == some .appending && !(resolveTy rm g.ty matches .arr ..) then
      llvmRule s!"appending global {showName "@" g.name} that is not an array"
        "Only global arrays can have appending linkage!"
  checkLogicalPointer rm
  checkDebugFormat rm
  -- Metadata references.
  let defined : Std.HashSet Nat := rm.mdNodes.foldl (init := {}) fun s (k, _) => s.insert k
  for (w, m) in moduleMds rm do
    if let some k := (mdRefs m).find? (!defined.contains ·) then
      llvmRule s!"{w} refers to !{k}, which the module does not define"
        s!"use of undefined metadata '!{k}'"
  -- Aliases.
  let si := semanticInterposition rm
  for a in rm.aliases do
    unless a.ifunc do checkAlias gvs si a
  -- Functions and their call sites.
  for f in rm.functions do
    withCtx s!"function {showName "@" f.name}" do
      checkFunction types f
      -- An intrinsic's written attributes are not the verifier's (module docstring).
      unless (nameStr f.name).startsWith "llvm." do
        checkZeroedVariant types fns f.fnAttrs f.retTy (f.params.map (·.ty)) f.varArgs (some f.cc)
      for n in definedLocals f do
        if let .named s := n then
          if s.utf8ByteSize > maxLocalName then
            llvmRule s!"local name of {s.utf8ByteSize} bytes, more than LLVM keeps \
              ({maxLocalName})" "name is too long which can result in name collisions, consider \
              making the name shorter or increasing -non-global-value-max-name-size"
      for b in f.body.getD [] do
        for s in b.insts do
          if let .call tk _ c := s.op then checkCall types fns f tk c
        match b.term.op with
        | .invoke c .. | .callBr c .. => checkCall types fns f .none c
        | _ => pure ()

end LLVM2Lean.Frontend.Elab
