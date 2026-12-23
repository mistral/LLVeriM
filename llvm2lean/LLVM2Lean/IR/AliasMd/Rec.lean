import LLVM2Lean.IR.Syntax.AliasMd
import LLVM2Lean.IR.Sem.Exec

/-!
# The record of a step: what the alias judgement reads (docs: metadata, "The alias judgement")

The alias judgement (`IR/AliasMd/Judge.lean`) reads a run of the base machine, `SemM.machineStep (sem
cfg m) o` over `MCfg`, and the module's side table `T : AATable`. Of each step it reads one
record, `AARec.of T m o x`, worked out from the instruction at the step's position over the
pre-state `x`; the base semantics does not change, and no step reads the table.

* **The position** is the running frame's: a step from `.exec (.fn ff) _` runs the statement at
  `ff.pc` of block `ff.blk` of definition `ff.fn` (`fnStep`), the terminator when `ff.pc` is past
  the instructions (its position then has index `insts.length`, as `StmtPos` says). Every other
  configuration (a call being set up, a return, an environment frame) runs no statement of the
  module: no record.
* **Tagged accesses** (`AAAcc`), for a statement whose entry has a `!tbaa` tag: a `load` or
  `store`, atomic forms included (they are load and store instructions, `LangRef c46feed:7564`),
  touches `AALoc.of q t`, the bytes `[q.off, q.off + storeSize t)` of `q`'s block, as the byte
  binding's `AccLoc.of q t` (`IR/Concurrency/Label.lean`); `llvm.memcpy`, `llvm.memcpy.inline`
  and `llvm.memmove` touch their source and destination ranges, `llvm.memset` its destination
  range, of the call's length. The pointer and the length are the operands evaluated in the
  frame's environment at the pre-state (`Opd.eval`, which reads the state's addresses and nothing
  the step changes before it evaluates them).
* **Triggers** (`AATrig`): the execution of a statement carrying a kind the judgement does not
  decide yet (`AAMd.unjudged`); of a constant-flagged access (`constTag`, a pending `unsupported`
  whatever the bytes); of a tagged `atomicrmw`, `cmpxchg`, `invoke` or call other than the four
  memory intrinsics (`callTag`: LangRef attaches access tags to loads and stores only). A tagged
  `atomicrmw` or `cmpxchg` is also recorded as an access (`AAAcc.call`), so that the interpreter
  can place it; a tagged statement whose footprint the record cannot compute (an operand that does
  not evaluate to a pointer with provenance or a defined length, a tag on a statement that
  accesses nothing) is the trigger `unresolved`, so that no tagged access goes unjudged.
* **A record only for a completed step.** The record is a function of the pre-state alone; the
  judgement folds it only over a step that continues the run (`SemM.machineStep … x = (es, .inl x')`,
  `AAReach`). A step that throws (its own UB, an `unsupported`, an `illFormed`) adds nothing: its
  outcome is the base semantics' verdict, which comes first (decided UB before any
  `unsupported` of the same step; docs: semantics, "Refusals come after decided UB").
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! ## Footprints, accesses, triggers, records -/

/-- **The bytes `[off, off + size)` of block `blk`**: the footprint of a tagged access. The
fields are those of the byte binding's locations (`FVM.Memory.Binding.AccLoc BlockId`), which this layer
does not import. -/
structure AALoc where
  /-- The block. -/
  blk : BlockId
  /-- The offset of the first byte. -/
  off : Nat
  /-- The number of bytes. -/
  size : Nat
  deriving DecidableEq, Repr, Inhabited

namespace AALoc

/-- **The footprint of an access of type `t` through `q`**: `AccLoc.of q t`'s bytes. -/
def of (q : Ptr) (t : Ty) : AALoc := ⟨q.blk, q.off.toNat, t.storeSize⟩

/-- The footprint of `n` bytes from `q` (a memory intrinsic's range). -/
def ofLen (q : Ptr) (n : Nat) : AALoc := ⟨q.blk, q.off.toNat, n⟩

/-- The offsets of the footprint's bytes, in order. -/
def offs (x : AALoc) : List Nat := List.range' x.off x.size

theorem mem_offs {x : AALoc} {i : Nat} : i ∈ x.offs ↔ x.off ≤ i ∧ i < x.off + x.size := by
  simp only [offs, List.mem_range'_1]

end AALoc

/-- **A tagged access** of a step: its footprint, its tag, whether it writes, and whether it is a
call's (a memory intrinsic, `atomicrmw` or `cmpxchg`), whose conflicts LangRef does not decide. -/
structure AAAcc where
  loc : AALoc
  tag : TagRef
  write : Bool
  call : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- **A first-execution trigger**: the step executes a statement whose metadata the judgement
does not decide (a kind of `AAKind`), or one whose tagged access it cannot place. -/
inductive AATrig where
  /-- An unjudged kind (`AAMd.unjudged`), the constant flag (`constTag`), or a tag on a call,
  `atomicrmw`, `cmpxchg` or `invoke` (`callTag`). -/
  | kind (k : AAKind)
  /-- A tagged statement whose footprint the record does not compute. -/
  | unresolved
  deriving DecidableEq, Repr, Inhabited

/-- Whether the trigger is terminal: a `!tbaa.struct` copy with gaps leaves bytes unspecified, so
the values of the run after it are one reading among several. The interpreter's run goes on: a
terminal copy makes the verdict `unsupported` unless a UB pair or a UB of the base run comes later.
Every other trigger leaves the values of the run unchanged (pending). The judgement `AAOk` treats
both alike. -/
def AATrig.terminal : AATrig → Bool
  | .kind (.tbaaStruct gaps) => gaps
  | _ => false

/-- **The record of a step**: the position of the statement it runs, its tagged accesses, and the
triggers it fires. -/
structure AARec where
  pos : StmtPos
  accs : List AAAcc := []
  trigs : List AATrig := []
  deriving DecidableEq, Repr, Inhabited

/-! ## Reading a statement -/

/-- A pointer with provenance, if the value is one. -/
def Val.ptrVal? : Val → Option Ptr
  | .ptr (.val q) => some q
  | _ => none

/-- A defined integer as a natural number, if the value is one (a memory intrinsic's length). -/
def Val.natVal? : Val → Option Nat
  | .int _ (.val k) => some k.toNat
  | _ => none

/-- The memory intrinsics whose footprints the record computes: the copies (`memcpy`,
`memcpy.inline`, `memmove`) and `memset`. -/
def Intrinsic.isMemBulk : Intrinsic → Bool
  | .memcpy | .memcpyInline | .memmove | .memset => true
  | _ => false

/-- The triggers an entry fires whatever its statement: its unjudged kinds, and the constant
flag (any execution of a constant-flagged access is a pending `unsupported`). -/
def AAMd.kindTrigs (md : AAMd) : List AATrig :=
  md.unjudged.map .kind ++ (if md.const then [.kind .constTag] else [])

/-- One tagged access, or `unresolved` when its pointer is not one with provenance. -/
def accOrTrig (ptr : Option Val) (mk : Ptr → AAAcc) : List AAAcc × List AATrig :=
  match ptr.bind Val.ptrVal? with
  | some q => ([mk q], [])
  | none => ([], [.unresolved])

/-- **The tagged accesses and tag triggers of an instruction** with tag `tg`, its operands read
by `ev`. -/
def instAccs (ev : Opd → Option Val) (tg : TagRef) : Inst → List AAAcc × List AATrig
  | .load t p .. => accOrTrig (ev p) fun q => ⟨.of q t, tg, false, false⟩
  | .store t _ p .. => accOrTrig (ev p) fun q => ⟨.of q t, tg, true, false⟩
  | .cmpxchg t p .. =>
    let (a, tr) := accOrTrig (ev p) fun q => ⟨.of q t, tg, true, true⟩
    (a, .kind .callTag :: tr)
  | .atomicrmw _ t p .. =>
    let (a, tr) := accOrTrig (ev p) fun q => ⟨.of q t, tg, true, true⟩
    (a, .kind .callTag :: tr)
  | .call c =>
    match c.callee, c.args with
    | .intrinsic i, d :: s :: n :: _ =>
      if i.isMemBulk then
        match (ev d.val).bind Val.ptrVal?, (ev n.val).bind Val.natVal? with
        | some qd, some len =>
          let dst : AAAcc := ⟨.ofLen qd len, tg, true, true⟩
          if i == .memset then ([dst], [])
          else match (ev s.val).bind Val.ptrVal? with
            | some qs => ([dst, ⟨.ofLen qs len, tg, false, true⟩], [])
            | none => ([], [.unresolved])
        | _, _ => ([], [.unresolved])
      else ([], [.kind .callTag])
    | _, _ => ([], [.kind .callTag])
  | _ => ([], [.unresolved])

/-- **The tagged accesses and triggers of a statement** (an instruction, or the terminator) with
metadata `md`, its operands read by `ev`. -/
def stmtAccs (ev : Opd → Option Val) (md : AAMd) : Inst ⊕ Term → List AAAcc × List AATrig
  | st =>
    let (accs, trigs) : List AAAcc × List AATrig := match md.tbaa, st with
      | none, _ => ([], [])
      | some tg, .inl i => instAccs ev tg i
      | some _, .inr (.invoke ..) => ([], [.kind .callTag])
      | some _, .inr _ => ([], [.unresolved])
    (accs, md.kindTrigs ++ trigs)

/-- **The statement a running frame executes next** and its position (`fnStep`): the
instruction at `pc`, or the block's terminator at index `insts.length`. `none` if the frame names
no block of the module (the step is then `illFormed`). -/
def stmtAt? (m : Module) (ff : FnFrame) : Option (StmtPos × (Inst ⊕ Term)) := do
  let fn ← m.funcs[ff.fn]?
  let b ← fn.blocks[ff.blk]?
  match b.insts[ff.pc]? with
  | some i => some ((ff.fn, ff.blk, ff.pc), .inl i)
  | none => some ((ff.fn, ff.blk, b.insts.length), .inr b.term)

section
variable [Who]

/-- **The value of an operand at a step's pre-state** (`Opd.eval` in environment `ρ`, at oracles
`o` and state `s`): what the step's own evaluation of it returns. `none` if it throws. -/
def opdVal? (o : Orc) (s : St) (ρ : Env) (op : Opd) : Option Val :=
  match (op.eval ρ : M Val).run o s with
  | .ret _ (.ok v, _) => some v
  | _ => none

/-- **The record of the step from configuration `x`** at oracles `o` (module doc): `none` unless
`x` runs a statement of a defined function whose position carries metadata in `T`. -/
def AARec.of (T : AATable) (m : Module) (o : Orc) : MCfg → Option AARec
  | (.exec (.fn ff) _, s) => do
    let (p, st) ← stmtAt? m ff
    let md ← T.md? p
    let (accs, trigs) := stmtAccs (opdVal? o s ff.env) md st
    some { pos := p, accs, trigs }
  | _ => none

/-- A table with no statement records nothing. -/
theorem AARec.of_noTags {T : AATable} (hT : T.noTags = true) (m : Module) (o : Orc) (x : MCfg) :
    AARec.of T m o x = none := by
  rcases x with ⟨_ | ⟨_ | _, _⟩ | _, s⟩ <;> simp only [AARec.of]
  cases stmtAt? m _ with
  | none => rfl
  | some ps => simp [AATable.md?_of_noTags hT]

/-- Only a defined function's running frame makes a record. -/
theorem AARec.of_not_exec {T : AATable} {m : Module} {o : Orc} {x : MCfg}
    (h : ∀ ff st, x.1 ≠ .exec (.fn ff) st) : AARec.of T m o x = none := by
  rcases x with ⟨_ | ⟨_ | _, st⟩ | _, s⟩ <;> try rfl
  exact absurd rfl (h _ st)

end

end LLVM2Lean.IR
