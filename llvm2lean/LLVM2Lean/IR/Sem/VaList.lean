import LLVM2Lean.IR.Sem.Eh

/-!
# Variable arguments on x86-64 (docs: calls, "Variable arguments")

A variadic definition reads its variable arguments the way the x86-64 System V ABI lays them out
(psABI §3.5.7). Clang lowers `va_arg` to loads through the 24-byte tag
`%struct.__va_list_tag = { i32 gp_offset, i32 fp_offset, ptr overflow_arg_area,
ptr reg_save_area }`, so the semantics needs the tag's fields and the two areas laid out as the
hardware has them, and the three intrinsics; the `va_arg` instruction is not in the fragment.

* **The areas** (`vaPrep`, `vaBuild`, `vaAreas`). The entry of a call (`vaInit`, `Sem/Frame.lean`)
  lays the extra arguments out and records the layout on the activation; its first `va_start`
  makes the two areas as blocks of its frame: the register save area, 176 bytes aligned to 16
  (the six general-purpose registers at `0..47`, the eight SSE registers at `48..175`), and the
  overflow area, the arguments passed in memory. LLVM makes the first a fixed object of the frame
  (`LowerVASTART`'s save object) and the second is the caller's outgoing argument area: both last
  for the rest of the activation, so the frame's pop ends them (a `va_list` "must not outlive
  the function that created it", `LangRef c46feed:14726-14727`) and a `tail` call hides them with
  the frame. A first `va_start` after any `llvm.stacksave` of the activation is `unsupported`,
  the token's scope closed or not: a token stays restorable after its `llvm.stackrestore`, and a
  later restore would free areas the hardware keeps.
* **The layout** (`vaClassOf`, `vaFixedRegs`, `vaLayout`), LLVM's `CC_X86_64_C` on the types Clang
  passes, which has already split or demoted aggregates to fit the registers left: an `i32`,
  `i64` or pointer takes a general-purpose register, else an 8-byte stack slot; an `i128` two
  registers if two are left (the one left stays free), else a 16-aligned slot; a `float` or
  `double` an SSE register, else an 8-byte slot; an `fp128` an SSE register, else a 16-aligned
  slot; a `byval` argument its bytes in a slot aligned to the larger of 8 and its alignment (any
  power of two), of its size rounded up to 8 and at least 8 (`CCPassByVal<8, 8>`). The tag's
  offsets after the fixed parameters are `gp = 8 · GP` and `fp = 48 + 16 · SSE`.
* **The bytes**: an argument's encoding in its slot; every other byte of both areas is poison (the
  fixed parameters' register slots, the unused registers, padding): the backend's prologue writes
  only the registers after the fixed ones, and the SSE ones only when `%al` is nonzero.
* **The types**: each extra argument's slot and IR type are recorded next to the areas
  (`VaRec.slots`), where a later `v*printf` finds them from a tag by its save area's block
  (`vaRecordOf`), a copy of the tag (`va_copy`, `memcpy`) included.
* **The intrinsics**: `va_start` writes the tag and records it live in the activation; `va_copy`
  is `memcpy` of 24 bytes (`LangRef c46feed:14854-14856`) and records its destination live;
  `va_end` must find its tag live in the activation (C17 7.16.1p1, "in the same function";
  7.16.1.3p2), removes it and overwrites the tag with unspecified bytes without provenance (LangRef:
  it "destroys" the list; C17 7.16.1.3p2: it "may modify" it). Starting or copying onto a tag live in
  any activation of the thread is UB (C17 7.16.1.2p2, 7.16.1.4p3), and so is a variadic
  definition's exit with a tag left live (`vaExit`). None of the three asks an alignment of the
  tag: LangRef asks none, and Clang's tags are 16-aligned. Under a `tail` marker the caller's frame
  is hidden from all three (`beginCall`; `vaTailTag` for `va_start`).
* **`unsupported`**, each after the step's UB checks: the first `va_start` of an activation whose
  layout was refused at its entry (`VaPrep.bad`: an extra argument of another type, such as `i1`,
  `i8` and `i16`, whatever their `zeroext` or `signext` (without one LLVM leaves the bits above
  the value unspecified), `half`, `bfloat`, `x86_fp80`, which has no arithmetic here, vectors,
  first-class aggregates, byte types, other integer widths, pointers of another space; a fixed
  parameter that is a vector, an aggregate, a byte type or `nest`, `swiftself` or `swiftasync`,
  whose registers are not the argument registers; a variadic definition entered without a call
  instruction, from the environment), or made after a `llvm.stacksave`; and `va_copy` in a
  function that is not variadic (the exit check runs on variadic definitions only, `vaExit`). The
  front end rejects a variadic definition, or a `va_*` intrinsic call, in a function of a
  convention other than C or `x86_64_sysvcc`, and an extra argument with `nest`, `swiftself` or
  `swiftasync`.

Clang rounds the overflow pointer up to a type's alignment with `llvm.ptrmask` (`Intrinsic.exec`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! ## The classification and the layout -/

/-- How an argument is passed on x86-64 (`CC_X86_64_C`): in `n` general-purpose registers if that
many are left, else in a stack slot of `8 · n` bytes aligned to `8 · n` (`gp n`, `n ∈ {1, 2}`); in
one SSE register, else a stack slot of `w` bytes aligned to `w` (`sse w`); or in memory, `n` bytes
aligned to `a` (`mem n a`). -/
inductive VaCls where
  | gp (n : Nat)
  | sse (w : Nat)
  | mem (n a : Nat)
  deriving DecidableEq, Repr

/-- The class of a variable argument of IR type `t`, `byval` of `n` bytes at alignment `a` when
`bv = some (n, a)`; `none` for a type this semantics does not lay out (module docstring). -/
def vaClassOf (t : Ty) (bv : Option (Nat × Nat)) : Option VaCls :=
  match bv, t with
  | some (n, a), .ptr 0 => some (.mem n (max 8 a))
  | some _, _ => none
  | none, .int 32 | none, .int 64 | none, .ptr 0 => some (.gp 1)
  | none, .int 128 => some (.gp 2)
  | none, .fp .float | none, .fp .double => some (.sse 8)
  | none, .fp .fp128 => some (.sse 16)
  | none, _ => none

/-- The class of a fixed parameter of type `t` with attributes `a`, for the registers it takes: any
integer up to 64 bits or a pointer takes one general-purpose register, an `i128` two, a
floating-point format but `x86_fp80` an SSE register; `x86_fp80` and a `byval` pointer go in
memory. `none` for a vector, an aggregate, a byte type, another integer width, and a `nest`,
`swiftself` or `swiftasync` parameter, which `CC_X86_64_C` puts in `R10`, `R13` or `R14`. -/
def vaFixedClassOf (t : Ty) (a : ParamAttrs) : Option VaCls :=
  if a.abi.nest || a.abi.swiftself || a.abi.swiftasync then none else
  match a.byval, t with
  | some s, _ => some (.mem s.allocSize 8)
  | none, .int w => if w ≤ 64 then some (.gp 1) else if w = 128 then some (.gp 2) else none
  | none, .ptr _ => some (.gp 1)
  | none, .fp .x86_fp80 => some (.mem 16 16)
  | none, .fp _ => some (.sse 8)
  | none, _ => none

/-- The registers the fixed parameters `ps` (types and attributes) take, general-purpose then SSE,
from `(gp, sse)`: at most six and eight; an `i128` that does not fit goes in memory and leaves the
register free. `none` when a parameter has no class. -/
def vaFixedRegs : List (Ty × ParamAttrs) → Nat × Nat → Option (Nat × Nat)
  | [], r => some r
  | (t, a) :: ps, (gp, sse) =>
    match vaFixedClassOf t a with
    | some (.gp n) => vaFixedRegs ps (if gp + n ≤ 6 then (gp + n, sse) else (gp, sse))
    | some (.sse _) => vaFixedRegs ps (gp, if sse < 8 then sse + 1 else sse)
    | some (.mem ..) => vaFixedRegs ps (gp, sse)
    | none => none

/-- The layout of the extra arguments `ins` (index `i` on): with `gp` general-purpose and `sse` SSE
registers taken and the overflow area filled up to `off`, the slots, and the overflow area's size
and alignment (at least 16, the stack's alignment at a call). `none` when an argument has no
class. -/
def vaLayout : Nat → List (Ty × Option (Nat × Nat)) → Nat → Nat → Nat → Nat →
    Option (List VaSlot × Nat × Nat)
  | _, [], _, _, off, al => some ([], off, al)
  | i, (t, bv) :: ins, gp, sse, off, al => do
    let c ← vaClassOf t bv
    let (slot, gp', sse', off', al') : VaSlot × Nat × Nat × Nat × Nat := match c with
      | .gp n =>
        if gp + n ≤ 6 then ({ idx := i, ty := t, area := .save, off := 8 * gp }, gp + n, sse, off, al)
        else
          let o := alignTo off (8 * n)
          ({ idx := i, ty := t, area := .over, off := o }, gp, sse, o + 8 * n, max al (8 * n))
      | .sse w =>
        if sse < 8 then ({ idx := i, ty := t, area := .save, off := 48 + 16 * sse }, gp, sse + 1, off, al)
        else
          let o := alignTo off w
          ({ idx := i, ty := t, area := .over, off := o }, gp, sse, o + alignTo w 8, max al w)
      | .mem n a =>
        let o := alignTo off a
        ({ idx := i, ty := t, byval := some n, area := .over, off := o }, gp, sse,
          o + alignTo (max n 8) 8, max al a)
    let (rest, sz, al'') ← vaLayout (i + 1) ins gp' sse' off' al'
    return (slot :: rest, sz, al'')

/-- `bs` with the bytes `xs` written from offset `o` (an image's slot). -/
def Bytes.putAt (bs : List Byte) (o : Nat) (xs : List Byte) : List Byte :=
  bs.take o ++ xs ++ bs.drop (o + xs.length)

/-- The bytes of the `slots` of area `ar` over `n` poison bytes: slot `idx`'s value `vs[idx]` at its
offset, encoded at its type, or the bytes of its `byval` copy (`bvs[idx]`, read at the entry). -/
def vaImage (ar : VaArea) (n : Nat) (slots : List VaSlot) (vs : List Val)
    (bvs : List (Option (List Byte))) : List Byte :=
  slots.foldl (init := Byte.poisons n) fun bs sl =>
    if sl.area == ar then
      match sl.byval, bvs[sl.idx]? with
      | some _, some (some xs) => Bytes.putAt bs sl.off xs
      | _, _ => Bytes.putAt bs sl.off (encode sl.ty (vs.getD sl.idx .unit))
    else bs

/-- The tag's type, `%struct.__va_list_tag = { i32, i32, ptr, ptr }` (24 bytes). -/
def vaTagTy : Ty := .struct false [.int 32, .int 32, .ptr, .ptr]

/-- The tag `va_start` writes from the activation's record `r`: the offsets of the first free
registers, the overflow area, the register save area. -/
def VaRec.tag (r : VaRec) : Val :=
  .agg [.int 32 (.val (BitVec.ofNat 32 r.gp)), .int 32 (.val (BitVec.ofNat 32 r.fp)),
    .ptr (.val r.over), .ptr (.val r.save)]

/-- **The record of the areas whose save area is block `b`**, in the thread's activations (a
built-in such as `vprintf` reads a tag's `reg_save_area` and finds the extra arguments' types
here): `none` for a tag made on another thread, by no `va_start`, or by an activation that has
returned. A consumer checks the save area's liveness first: the C library's read of the areas of
a returned activation is UB (their blocks are dead, C17 6.2.4p2, `Libc.cArea`), not
`unsupported`. -/
def vaRecordOf {H : Type} (s : StG H) (b : BlockId) : Option VaRec :=
  s.acts.findSome? fun a => a.va.filter (·.save.blk == b)

/-! ## Entering a variadic definition -/

/-- Add the tag `k` to the live tags of the innermost activation. -/
def Act.vaAddLive (k : BlockId × Nat) : List Act → List Act
  | a :: rest => { a with vaLive := k :: a.vaLive } :: rest
  | [] => []

/-- Remove one occurrence of the tag `k` from the live tags of the innermost activation. -/
def Act.vaDropLive (k : BlockId × Nat) : List Act → List Act
  | a :: rest => { a with vaLive := a.vaLive.erase k } :: rest
  | [] => []

/-- The innermost activation's record `r` of its areas. -/
def Act.vaSet (r : VaRec) : List Act → List Act
  | a :: rest => { a with va := some r } :: rest
  | [] => []

/-- The innermost activation's layout `pr` of its variable arguments. -/
def Act.vaSetPrep (pr : VaPrep) : List Act → List Act
  | a :: rest => { a with vaPrep := some pr } :: rest
  | [] => []

/-- The pending call's variable arguments `v` noted on the innermost activation (`vaNoteCall`), or
cleared (`none`, `vaTakeCall`). -/
def Act.vaSetCall (v : Option (List (Ty × Option (Nat × Nat)))) : List Act → List Act
  | a :: rest => { a with vaCall := v } :: rest
  | [] => []

section
variable {H : Type} [LHeap H] [Who]

/-- **A call to a variadic definition notes its extra arguments** on the caller's activation
(`beginCall`, for a callee `code` entered at type `fty`): each one's type and, for a `byval` one,
its size and alignment (`abiCheck` makes an `align` required). The callee's entry takes them
(`vaTakeCall`). Nothing for a callee that is not variadic or is external. -/
def vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) : MG H Unit :=
  if fty.varargs then
    match code with
    | .fn _ =>
      modify fun s => s.setActs (Act.vaSetCall (some ((args.drop fty.params.length).map fun a =>
        (a.ty, a.attrs.byval.map fun t => (t.allocSize, a.attrs.align.getD 0)))) s.acts)
    | _ => pure ()
  else pure ()

/-- **The entry of a variadic definition takes its call's extra arguments** from the caller's
activation, the innermost one before the callee's is pushed (`vaNoteCall`), and clears them:
`none` when no call instruction noted them (an entry from the environment). -/
def vaTakeCall : MG H (Option (List (Ty × Option (Nat × Nat)))) := do
  let s ← get
  match s.acts with
  | a :: _ =>
    modify fun s => s.setActs (Act.vaSetCall none s.acts)
    return a.vaCall
  | [] => return none

/-- **What the entry of variadic definition `fn` with arguments `args` prepares** from its call's
extra arguments `ins` (`vaTakeCall`), before the callee's frame is pushed: the registers the fixed
parameters take, the extra arguments' layout, and the two images, from the values and the
`byval` copies' bytes (a read). A parameter or an argument this semantics does not lay out gives a
refused layout (`VaPrep.refused`), which the first `va_start` answers `unsupported`, after its UB
checks. -/
def vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) : MG H VaPrep := do
  let n := fn.ty.params.length
  if args.length ≠ n + ins.length then
    return .refused "llvm.va_start in a variadic definition entered with other arguments than its \
      call noted"
  let some (gp, sse) := vaFixedRegs
      (fn.ty.params.zip (fn.paramAttrs ++ List.replicate n ({} : ParamAttrs))) (0, 0)
    | return .refused "llvm.va_start in a variadic definition with a vector, aggregate, byte-typed, \
        wide-integer, nest, swiftself or swiftasync parameter"
  let some (slots, size, al) := vaLayout 0 ins gp sse 0 16
    | return .refused "llvm.va_start with a variable argument of a type this semantics does not \
        lay out (an integer other than i32, i64 and i128, half, bfloat, x86_fp80, a vector, an \
        aggregate, a byte type, another address space)"
  let extra := args.drop n
  if (extra.zip ins).any (fun (v, _, bv) => bv.isSome && !(v matches .ptr _)) then
    return .refused "llvm.va_start with a byval variable argument that is not a pointer"
  -- The `byval` copies' bytes (`makeCopies`), read at the entry: the overflow area holds them.
  let bvs ← (extra.zip ins).mapM fun (v, _, bv) =>
    match bv, v with
    | some (n, a), .ptr p => do
      let bs ← LHeap.access ‹Who› (.byvalBytes p n (max 1 a) [])
      return some bs
    | _, _ => pure none
  return { gp := 8 * gp, fp := 48 + 16 * sse, slots,
           save := vaImage .save 176 slots extra bvs,
           over := vaImage .over size slots extra bvs, overAlign := al }

/-- **The areas of the running activation** (its first `va_start`): the register save area and the
overflow area as blocks of its frame, of the images' sizes, and the record (`VaRec`) on the
activation. The images are written after the tag (`vaFill`). -/
def vaBuild (pr : VaPrep) : MG H VaRec := do
  let c₁ ← chooseInt
  let save ← LHeap.access ‹Who› (.alloca pr.save.length 16 false c₁)
  let c₂ ← chooseInt
  let over ← LHeap.access ‹Who› (.alloca pr.over.length pr.overAlign false c₂)
  let r : VaRec := { gp := pr.gp, fp := pr.fp, save, over, slots := pr.slots }
  modify fun s => s.setActs (Act.vaSet r s.acts)
  return r

/-- **An area's image `bs` written over its block** `p` (made just now by `vaBuild`, of the image's
size): a write of the whole block (`CReq.initGlobal`, a plain write that reads nothing, so that the
step that makes the areas stays reads then writes), `unsupported` if the block is not of that
size. -/
def vaFill (p : Ptr) (bs : List Byte) : MG H Unit := do
  if bs.isEmpty then return
  match ← LHeap.access ‹Who› (.fixedOf p.blk) with
  | some k =>
    if bs.length = k.size then
      LHeap.access ‹Who› (.initGlobal p.blk (.byte (8 * bs.length)) (.byte bs))
    else unsupported "llvm.va_start: an area of another size than its image"
  | none => unsupported "llvm.va_start: an area that does not exist"

/-- **The activation's areas**: the ones it has, or, at its first `va_start`, made from its layout
(`vaBuild`), with the layout whose images are still to write. `unsupported` for a refused layout
(`VaPrep.bad`), and after any `llvm.stacksave` of the frame, its scope closed or not: the areas
would be newer than the token, which stays restorable after its `llvm.stackrestore`, and a later
restore would free them while the `va_list` is in use (a false UB). Called after the tag's UB
checks (`vaStartExec`). -/
def vaAreas : MG H (VaRec × Option VaPrep) := do
  let s ← get
  match s.acts.head?.bind (·.va), s.acts.head?.bind (·.vaPrep) with
  | some r, _ => return (r, none)
  | none, some pr =>
    if let some why := pr.bad then unsupported why
    else if (s.stack.frames.head?.map (!·.saves.isEmpty)).getD false then
      unsupported "llvm.va_start after an llvm.stacksave of the function: a later \
        llvm.stackrestore to its token would free the variable argument areas"
    else do
      let r ← vaBuild pr
      return (r, some pr)
  | none, none => unsupported "llvm.va_start in a function that is not a variadic definition"

/-- **`llvm.va_start(p)`**: the tag at `p` gets the activation's offsets and areas (a 24-byte
write, `VaRec.tag`; the first `va_start` makes the areas, `vaAreas`, and writes their images after
the tag, `vaFill`), and becomes live in the activation. UB on a tag live in an activation of the
thread (C17 7.16.1.4p3), and on a 24-byte write the tag's block does not allow (`checkR`), both
checked before `vaAreas`' `unsupported` answers. -/
def vaStartExec (p : Val) : MG H Unit := do
  let .val q ← p.asPtr | ub "llvm.va_start on a poison or provenance-less pointer"
  if (← get).acts.any (·.vaLive.contains (q.blk, q.off.toNat)) then
    ub "llvm.va_start on a va_list started or copied and not ended (C17 7.16.1.4p3)"
  discard <| checkEffect (.val q) 24 true
  let _ ← checkR q 24 1 .write
  let ra ← vaAreas
  LHeap.access ‹Who› (.store {} vaTagTy (.val q) ra.1.tag 1 none)
  match ra.2 with
  | some pr => do
    vaFill ra.1.save pr.save
    vaFill ra.1.over pr.over
  | none => pure ()
  modify fun s => s.setActs (Act.vaAddLive (q.blk, q.off.toNat) s.acts)

/-- The 24 bytes `llvm.va_end` leaves in the tag: unspecified (`Byte.unspec`). -/
def vaEndBytes : List Byte := List.replicate 24 Byte.unspec

/-- **`llvm.va_end(p)`**: the tag at `p` must be live in the activation (C17 7.16.1p1: matched "in
the same function"; 7.16.1.3p2), one occurrence is removed, and its 24 bytes become unspecified
(`Byte.unspec`, one `b192` store of `vaEndBytes`; LangRef: `va_end` "destroys" the list,
`LangRef c46feed:14814-14815`; C17 7.16.1.3p2: it "may modify" `ap`, with no value given). A copy
of the tag carries them; a read of one at a leaf (a byte inspection, a `va_arg` through the tag)
is `unsupported` (`Mem.loadU`). -/
def vaEndExec (p : Val) : MG H Unit := do
  let .val q ← p.asPtr | ub "llvm.va_end on a poison or provenance-less pointer"
  unless ((← get).acts.head?.map (·.vaLive.contains (q.blk, q.off.toNat))).getD false do
    ub "llvm.va_end of a va_list this function did not start or copy, or ended already \
      (C17 7.16.1p1, 7.16.1.3p2)"
  discard <| checkEffect (.val q) 24 true
  LHeap.access ‹Who› (.store {} (.byte 192) (.val q) (.byte vaEndBytes) 1 none)
  modify fun s => s.setActs (Act.vaDropLive (q.blk, q.off.toNat) s.acts)

/-- The 24 bytes of a tag copied from `s` to `d`, as `llvm.memcpy` copies them
(`Intrinsic.exec`'s arm, at a length of 24): the source's read and the destination's effect
check, the copy, the post-read poison outside the destination, the read's mask carried over. -/
def vaCopyBytes (d s : PPtr) : MG H Val := do
  let (ur, pz) ← do
    let r ← checkRead s 24
    discard <| checkEffect d 24 true
    pure r
  LHeap.access ‹Who› (.copy False d s 24)
  poisonInits (InitPz.outside pz d 24)
  unless ur.isEmpty do LHeap.access ‹Who› (.maskCopied d s ur)
  return .unit

/-- **`llvm.va_copy(d, s)`**: `memcpy` of the 24-byte tag (`LangRef c46feed:14854-14856`), the
destination then live in the activation. UB on a destination live in an activation of the thread
(C17 7.16.1.2p2) and the copy's own UB (`vaCopyBytes`); then `unsupported` in a function that is
not a variadic definition, whose exit does not check the matching `va_end` (`vaExit`). The source
need not be live. -/
def vaCopyExec (d s : Val) : MG H Unit := do
  let .val q ← d.asPtr | ub "llvm.va_copy to a poison or provenance-less pointer"
  let sp ← s.asPtr
  if (← get).acts.any (·.vaLive.contains (q.blk, q.off.toNat)) then
    ub "llvm.va_copy onto a va_list started or copied and not ended (C17 7.16.1.2p2)"
  discard <| vaCopyBytes (.val q) sp
  unless ((← get).acts.head?.bind (·.vaPrep)).isSome do
    unsupported "llvm.va_copy in a function that is not variadic: its matching llvm.va_end is \
      checked at the exit of a variadic definition only"
  modify fun s => s.setActs (Act.vaAddLive (q.blk, q.off.toNat) s.acts)

/-! ## The exit -/

/-- **The exit of an activation of `fn`** (`leave`, and unwinding past its frame in `fnResume`):
for a variadic definition, a tag still live is UB ("Each invocation of the `va_start` and
`va_copy` macros shall be matched by a corresponding invocation of the `va_end` macro in the same
function", C17 7.16.1p1; `LangRef c46feed:14814-14822`). Nothing for another function, which
starts and copies no tag (`Func.wf`, `vaCopyExec`). -/
def vaExit (fn : Func) : MG H Unit :=
  if fn.ty.varargs then do
    if (← get).acts.head?.any (!·.vaLive.isEmpty) then
      ub "va_start or va_copy without a matching va_end before the function's exit (C17 7.16.1p1)"
  else pure ()

end

end LLVM2Lean.IR
