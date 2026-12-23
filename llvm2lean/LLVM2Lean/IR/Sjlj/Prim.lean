import LLVM2Lean.FrameWrap.JumpRecs
import LLVM2Lean.IR.Sem.Frame

/-!
# Non-local jumps: the primitives, where they take effect, and the module the wrapper runs

The C library's non-local jumps (C17 7.13) run under the generic wrapper `FrameWrap.withJump`
through its records layer (`FrameWrap.JumpHooks.ofRecs`): a call of a `setjmp` primitive writes
bytes into its buffer and records the calling activation under the buffer's location; a call of a
jump primitive reads the buffer and lands at the innermost activation that holds a record there.
This module fixes what the records layer needs of LLVM's calls:

* **The primitives** (`Prim`, `primOf`), by declaration name: the C library's `setjmp` and
  `longjmp` families and TinyGo's pair. A module that declares none (`Module.usesJumps = false`)
  runs exactly as without the wrapper (`IR/Sjlj/Sem.lean`, `callJ_eq`).
* **Where a primitive takes effect** (`siteOK`): a `setjmp` only where LLVM itself sees a second
  return, a direct `call` of a declaration marked `returns_twice` (LangRef c46feed:2705-2709), not
  a `tail` call, whose result has the primitive's width; a jump at any `call`, C's with an `int`
  value. Every other call of a primitive is `unsupported`.
* **The module the wrapper runs** (`Module.forJumps`): `returns_twice` dropped from the primitives'
  declarations that carry it and from their direct `call` sites, so that `Call.targetRefusal?`,
  which refuses every call that may return twice, lets those calls reach the wrapper.
* **The call's operation** (`classify`): the buffer's location, a block and an offset without the
  pointer's roots, so that the same buffer reached through a `noalias` argument or a copy of the
  pointer has one location.
-/

namespace LLVM2Lean.IR.Sjlj

open LLVM2Lean FrameWrap

/-! ## The primitives -/

/-- A jump primitive: a `setjmp` (`off`: the offset in the buffer of the register area, where it
writes the bytes it records; `ruleC`: whether C's rule on local objects at the landing applies,
else the rule of TinyGo's assembly; `size`: the area's length in bytes, a multiple of 8) or a jump
(`off`: where it reads them; `hasVal`: whether a value argument follows the buffer; `size`: the
area's length it reads at once: C's whole area, TinyGo's first template's 8 bytes; where its block
holds them it reads 8 bytes more of a longer area, `Hooks.readBody`). -/
inductive Prim where
  | set (off : Nat) (ruleC : Bool) (size : Nat)
  | jump (off : Nat) (hasVal : Bool) (size : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The name of the declaration the front end gives TinyGo's defer-frame `setjmp` assembly
(`Frontend.Elab.Asm.tinygoSetjmp`), outside C's namespace. -/
def tinygoSetjmp : String := "llvm2lean.asm.tinygo_setjmp"

/-- The name of the declaration the front end gives the defer-frame `setjmp` assembly of TinyGo
v0.45.0, which also stores `rbp` at offset 16 (`Frontend.Elab.Asm.tinygoSetjmpRbp`). Its register
area is 16 bytes, the resume address and the frame pointer. -/
def tinygoSetjmpRbp : String := "llvm2lean.asm.tinygo_setjmp_rbp"

/-- TinyGo's jump, `tinygo_longjmp`: it reads the stack pointer at offset 0 and the first template's
area, 8 bytes from offset 8. Where its block holds them it reads the 8 bytes more of the 16-byte
area (`tinygoSetjmpRbp`), as it does the first 16 (`Hooks.readBody`), and a block too short for them
cannot hold a record of that area. -/
def tinygoJump : Prim := .jump 8 false 8

/-- The primitive a declaration's name denotes: the C library's entry points (C17 7.13.1.1,
7.13.2.1; POSIX's `sigsetjmp`, `siglongjmp`, `_setjmp`, `_longjmp`; glibc's `__sigsetjmp` and
`__longjmp_chk`, which its headers call in place of `sigsetjmp` and `longjmp`) and TinyGo's
`setjmp` templates and jump. -/
def primOf (name : String) : Option Prim :=
  if name == "_setjmp" || name == "setjmp" || name == "__sigsetjmp" || name == "sigsetjmp" then
    some (.set 0 true 96)
  else if name == tinygoSetjmp then some (.set 8 false 8)
  else if name == tinygoSetjmpRbp then some (.set 8 false 16)
  else if name == "longjmp" || name == "_longjmp" || name == "siglongjmp" ||
      name == "__longjmp_chk" then some (.jump 0 true 96)
  else if name == "tinygo_longjmp" then some tinygoJump
  else none

/-- The width of the integer a `setjmp` primitive returns: C's `int`, 32 bits (C17 7.13.1.1), or
TinyGo's `rax`, 64 bits (its assembly is called as `call i64 asm`). A jump primitive returns
nothing; its width is that of the `setjmp` it lands at. -/
def Prim.retWidth : Prim → Nat
  | .set _ true _ | .jump _ true _ => 32
  | .set _ false _ | .jump _ false _ => 64

/-- **A `setjmp`'s first return**: zero at the primitive's width (C17 7.13.1.1p3: "If the return
is from a direct invocation, the setjmp macro returns the value zero"; TinyGo's assembly clears
`rax`). -/
def Prim.firstRet (p : Prim) : Ret := .ret (.int p.retWidth (.val 0))

/-- **The module declares a jump primitive**: only then does a run need the wrapper. -/
def _root_.LLVM2Lean.IR.Module.usesJumps (m : Module) : Bool :=
  m.decls.any fun d => (primOf d.name).isSome

/-- The primitive the declaration `d` denotes. -/
def declPrim (m : Module) (d : DeclId) : Option Prim :=
  (m.decls[d]?).bind fun dc => primOf dc.name

/-- The primitive a call names: its code is a declaration whose name is in the table. An indirect
call reaches the wrapper with its code resolved (`CallTarget.code`), so a primitive called through a
pointer is named too, and `siteOK` decides what it may do. -/
def primOfCall (m : Module) (c : CallTarget) : Option Prim :=
  match c.code with
  | .decl d => declPrim m d
  | _ => none

/-- A module that declares no jump primitive names none at any call. -/
theorem primOfCall_eq_none {m : Module} (hm : m.usesJumps = false) (c : CallTarget) :
    primOfCall m c = none := by
  unfold primOfCall declPrim
  split
  · rename_i d _
    cases hd : m.decls[d]? with
    | none => rfl
    | some dc =>
      obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hd
      simp only [Module.usesJumps, Array.any_eq_false] at hm
      have h := hm d hlt
      rw [hget] at h
      simpa using h
  · rfl

/-! ## Where a primitive takes effect -/

/-- **Where a primitive takes effect**, read off the suspended caller's pending call
(`FnFrame.k`, `FnFrame.tail`, `FnFrame.site`). A `setjmp` takes effect only where LLVM itself sees
`returns_twice` and gives the call a second return (LangRef c46feed:2705-2709): a direct `call`
(`k = .inst`, callee `.external d`) that is not `tail` or `musttail` (`tail = false`: the frame's
stack blocks are hidden during such a call), of a declaration `d` of the original module that
carries the attribute. A jump takes effect at any `call`, direct or not. An `invoke` of a primitive,
a `tail` `setjmp`, a `setjmp` reached through a pointer or declared without the attribute, and a
primitive called by the environment are refused: either LLVM compiles the call as returning once,
or the semantics does not follow the second return there. A call at a type that differs from the
declaration's but that the front end keeps direct (a K&R-shaped call, `FnTy.knrCallOk`) is a
direct call of the declaration. Both returns bind an integer of the primitive's width
(`Prim.retWidth`) in the call's result, so a `setjmp` call whose type returns anything else, and a
C jump whose value parameter is not an `int`, are refused too: the second return carries the jump's
value at its own width. -/
def siteOK (m : Module) : Prim → CallFrame → Bool
  | .set o c n, .fn f =>
    (f.k matches .inst) && !f.tail && f.site.fty.ret == .int (Prim.set o c n).retWidth &&
      (match f.site.callee with
        | .external d => (m.decls[d]?).any (·.attrs.returnsTwice)
        | _ => false)
  | .jump _ v _, .fn f =>
    (f.k matches .inst) && (!v || f.site.fty.params[1]? == some (.int 32))
  | _, .env _ => false

/-! ## The module the wrapper runs -/

/-- The declaration `d` is a jump primitive that carries `returns_twice` in the original module: its
direct `call` sites are where LLVM sees a second return. -/
def rtPrim (m : Module) (d : DeclId) : Bool :=
  (declPrim m d).isSome && (m.decls[d]?).any (·.attrs.returnsTwice)

/-- A direct `call` of a `returns_twice` primitive, without its call site's `returns_twice`. -/
def dropRTCall (m : Module) (c : Call) : Call :=
  match c.callee with
  | .external d =>
    if rtPrim m d then { c with attrs := { c.attrs with returnsTwice := false } } else c
  | _ => c

/-- `dropRTCall` on a `call` instruction. An `invoke` keeps the attribute, so the plain semantics
still refuses it, and `siteOK` refuses it in the wrapper. -/
def dropRTInst (m : Module) : Inst → Inst
  | .call c => .call (dropRTCall m c)
  | i => i

/-- **The module the wrapper runs**: `returns_twice` dropped only from the primitives' declarations
that carry it and from the direct `call` sites of those, so that `Call.targetRefusal?` lets those
calls reach the wrapper. Every other callee that may return twice (`vfork`, `getcontext`) stays
refused. The plain semantics of the result still refuses the primitives, as standard-library names,
at their environment frame's first step (`Decl.envRefusal?`). The identity on a module that
declares no primitive (`forJumps_of_usesJumps`), at no cost there. -/
def _root_.LLVM2Lean.IR.Module.forJumps (m : Module) : Module :=
  if m.usesJumps then
    { m with
      decls := m.decls.map fun dc =>
        if (primOf dc.name).isSome && dc.attrs.returnsTwice then
          { dc with attrs := { dc.attrs with returnsTwice := false } }
        else dc
      funcs := m.funcs.map fun f =>
        { f with blocks := f.blocks.map fun b => { b with insts := b.insts.map (dropRTInst m) } } }
  else m

theorem forJumps_of_usesJumps {m : Module} (hm : m.usesJumps = false) : m.forJumps = m := by
  simp [Module.forJumps, hm]

/-! ## The call's operation -/

/-- A location in memory: a block and an offset, without the pointer's roots (`Ptr.untagged` drops
them). The same buffer reached through a rooted (`noalias`) pointer or a copy of the pointer has one
location. -/
abbrev Loc := BlockId × BitVec 64

/-- The location a pointer with provenance addresses. -/
def _root_.LLVM2Lean.IR.Ptr.loc (p : Ptr) : Loc := (p.blk, p.off)

@[simp] theorem loc_untagged (p : Ptr) : p.untagged.loc = p.loc := rfl

/-- The location of a primitive's buffer, its first argument, when that is a pointer with
provenance. -/
def bufLoc? : List Val → Option Loc
  | .ptr (.val p) :: _ => some p.loc
  | _ => none

/-- **The jump operation a call requests**, for the records layer: a `setjmp` primitive records at
its buffer's location; a jump primitive jumps through it with its value argument, if it takes one.
A call that names no primitive is an ordinary call. So is a primitive's call whose buffer is not a
pointer with provenance (an address made by `inttoptr`, or poison): the location is not known
without the state, and the plain semantics refuses the primitive by name (`Decl.envRefusal?`). -/
def classify (m : Module) (c : CallTarget) : Option (Op Loc (Option Val) Prim) := do
  let p ← primOfCall m c
  let l ← bufLoc? c.args
  match p with
  | .set .. => some (.set l p)
  | .jump _ hasVal _ => some (.jump l (if hasVal then c.args[1]? else none) p)

/-- A module that declares no jump primitive classifies no call. -/
theorem classify_eq_none {m : Module} (hm : m.usesJumps = false) (c : CallTarget) :
    classify m c = none := by
  simp [classify, primOfCall_eq_none hm c]

/-- A call that names no primitive is ordinary. -/
theorem classify_eq_none_of {m : Module} {c : CallTarget} (h : primOfCall m c = none) :
    classify m c = none := by
  simp [classify, h]

end LLVM2Lean.IR.Sjlj
