import Equiv.Whole.ArgvStrStepKind

/-!
# What the step pieces may assume at a `"todo"` configuration

The pieces of `StepStrSimStmt` (`ArgvStrStepKind`: `.ops`, `.mem`, `.alloc`, `.call`, `.triv`) each
need facts about the `"todo"` run's configuration `x` that `ReachL` alone does not give: that no value
the step reads points into the two `argv` blocks, and that the placements the step makes are the
oracle's answers. This file states them, as one structure `StrLockFacts m o sb x`, and the claim that
every `ReachL` configuration of the `"todo"` run satisfies them (`StrLinkStmt`). It is an interface:
definitions and statements only, nothing is assumed.

The `argv` blocks are `sb` (the string, `argvSetupL`'s first block, Vellvm's aid 2) and `sb + 1`
(the pointer array, Vellvm's aid 1), with `sb = s1.mem.blocks.size` (`blockOf2_eq_sb`). Write
`A = argvBlks sb = [sb, sb + 1]`.

- F1 `regs`: registers of every function frame, pending call arguments, call target arguments,
  environment frame arguments and results, frame results: every pointer leaf avoids `A` (`ValOff`),
  except `@main`'s `argv` (level 1, argument 1), which avoids `sb`. Source: L-side invariant.
- F2 `mem`: no byte outside block `sb + 1` is a fragment of a pointer into `A`; neither `argv`
  block is escaped. Source: L-side invariant.
- F5 `low`: every block other than `sb`, `sb + 1` ends at or below `argvLow`; `sb` is at `argvLow`.
  Source: L-side invariant (from F4), `StrLowStmt`.
- F6 `addrs`: the address table avoids `A`. Source: L-side invariant (set before `argvSetupL`).
- F7 `stack`: no stack frame owns a block of `A`. Source: L-side invariant.
- F3 `acc`: an access's address (load, store, memcpy/memmove/memset, `free`'s and `puts`'s
  argument) is a pointer with provenance off `A` (an instruction's and an environment frame's may
  also be poison, `AccOffP`; `free`'s may be null; `puts`' poison case is vacuous, `libArgsOk`).
  Source: Vellvm (NoWildAccess, PtrRel, `blockOf2_eq_sb`).
- F4 `place`: an `alloca`'s or `malloc`'s answer is admissible over the occupied ranges and below
  `argvLow`. Source: Vellvm (AddrAdmissible's PlaceOk through `oracleOf6`), for the oracle half and
  the correspondence.
- F8 `shape`: an acting environment frame is `puts`, `putchar`, `malloc` or `free`; frames end by
  returning; no callback result. Source: InF6, CorrP.

F3 and F4 cannot be L-side: an `inttoptr` access into `[argvLow, argvLow + 2^33)` resolves
differently on the two names, so they come from Vellvm's run through R_F6's lock. The L-side
fields are preserved by a step only given F3 and F4 at the configuration before it (a load from
`sb + 1` would give a fragment of `sb`), so `StrLinkLStmt` takes them as a premise.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)

/-- The two `argv` blocks: the string `sb` and the array `sb + 1`. -/
def argvBlks (sb : BlockId) : List BlockId := [sb, sb + 1]

/-! ## Values that avoid a set of blocks -/

/-- A pointer value avoids `A`: a pointer with provenance outside `A`; an address without provenance
whose recorded contributor (`res`) is outside `A`; poison. The `.noprov` case does not constrain the
integer address (an `inttoptr` result may lie in `[argvLow, …)`): a piece that needs address-range
facts takes them from its bundle (e.g. `OpsStrHyp`'s `AddrsOffSb`), not from `PPtrOff`. -/
def PPtrOff (A : List BlockId) : PPtr → Prop
  | .val r => r.blk ∉ A
  | .noprov _ res _ _ => ∀ q, res = some q → q.blk ∉ A
  | .poison => True

/-- A byte avoids `A`: not a fragment of a pointer into `A`. -/
def ByteOff (A : List BlockId) : Byte → Prop
  | .frag p _ _ => p.blk ∉ A
  | _ => True

/-- A value avoids `A`: every pointer leaf (`PPtrOff`) and every byte leaf (`ByteOff`). -/
inductive ValOff (A : List BlockId) : Val → Prop
  | int (w : Nat) (v : PVal w) : ValOff A (.int w v)
  | ptr (p : PPtr) : PPtrOff A p → ValOff A (.ptr p)
  | byte (bs : List Byte) : (∀ b ∈ bs, ByteOff A b) → ValOff A (.byte bs)
  | vec (vs : List Val) : (∀ v ∈ vs, ValOff A v) → ValOff A (.vec vs)
  | agg (vs : List Val) : (∀ v ∈ vs, ValOff A v) → ValOff A (.agg vs)
  | unit : ValOff A .unit

/-- A frame result avoids `A`. -/
def RetOff (A : List BlockId) : Ret → Prop
  | .ret v => ValOff A v
  | .unwind e => ValOff A e

/-- **`@main`'s `argv` register**: level `1` of a frame of a definition named `main` with two
parameters (`initFn` binds the arguments at levels `0` and `1`, `Env.jump` keeps them). -/
def ArgvLvl (m : Module) (fn : FnId) (k : Nat) : Prop :=
  ∃ d, m.funcs[fn]? = some d ∧ k = 1 ∧ d.name = "main" ∧ d.ty.params.length = 2

/-- **`@main`'s `argv` argument** of a call target: argument `1` of a call of `main`. -/
def ArgvArg (m : Module) (c : CallTarget) (i : Nat) : Prop :=
  ∃ f, c.code = .fn f ∧ ArgvLvl m f i

/-- The frames of a machine state: the running one (if any) and the suspended ones. -/
def cfgFrames : MState CallTarget CallFrame Ret → List CallFrame
  | .call _ st => st
  | .exec fr st => fr :: st
  | .ret _ st => st

/-! ## The L-side fields (F1, F2, F5, F6, F7) -/

/-- **F1: registers and values in flight avoid the `argv` blocks**, except `@main`'s `argv`, which
avoids the string block `sb` (it points to the array `sb + 1`). -/
structure StrRegs (m : Module) (sb : BlockId) (x : MCfg) : Prop where
  /-- Every register of every function frame (running or suspended). -/
  env : ∀ fr, .fn fr ∈ cfgFrames x.1 → ∀ k v, fr.env[k]? = some v →
    ValOff (argvBlks sb) v ∨ (ArgvLvl m fr.fn k ∧ ValOff [sb] v)
  /-- The pending call's arguments of every function frame. -/
  callArgs : ∀ fr, .fn fr ∈ cfgFrames x.1 → ∀ v ∈ fr.callArgs, ValOff (argvBlks sb) v
  /-- Every environment frame's arguments and recorded result. -/
  envArgs : ∀ e, .env e ∈ cfgFrames x.1 →
    (∀ v ∈ e.args, ValOff (argvBlks sb) v) ∧ (∀ v, e.exit = some (.ret v) → ValOff (argvBlks sb) v)
  /-- The arguments of a call about to be set up. -/
  target : ∀ c st, x.1 = .call c st → ∀ i v, c.args[i]? = some v →
    ValOff (argvBlks sb) v ∨ (ArgvArg m c i ∧ ValOff [sb] v)
  /-- A frame's result on its way to the frame below. -/
  ret : ∀ r st, x.1 = .ret r st → RetOff (argvBlks sb) r

/-- **F2: memory holds no pointer into the `argv` blocks** outside the array `sb + 1` (whose first
entry points to `sb`), and neither `argv` block is escaped. -/
structure StrMem (sb : BlockId) (mem : Mem) : Prop where
  frag : ∀ b o, b ≠ sb + 1 → ByteOff (argvBlks sb) (mem.byteAt b o)
  notEscaped : ∀ b ∈ argvBlks sb, ∀ k, mem.meta? b = some k → k.escaped = false

/-- **F5: every other block of positive size lies below the `argv` region**, which starts at
`sb`'s address `argvLow` (live or dead blocks alike). Zero-size blocks (code and label blocks) are
exempt: a label's answer is `0`, so `Mem.place` bump-places it at `alignUp 16 floor`, and nothing
bounds the number of blocks, so a label can lie past `argvLow`
(`ArgvStrLowGuardExamples.not_below_unguarded`). A
zero-size block is never `Mem.reused` (`Layout.Disjoint _ 0 _`), the one reader of F5. -/
structure StrLow (sb : BlockId) (mem : Mem) : Prop where
  sbAddr : ∃ k, mem.meta? sb = some k ∧ k.addr.toNat = argvLow
  below : ∀ b k, b ∉ argvBlks sb → mem.meta? b = some k → 0 < k.size →
    k.addr.toNat + k.size ≤ argvLow

/-- **F6: the address table avoids the `argv` blocks** (`initModule` fills it before
`argvSetupL`). -/
def StrAddrs (sb : BlockId) (a : Addrs) : Prop :=
  (∀ q ∈ a.globals, q.blk ∉ argvBlks sb) ∧ (∀ q ∈ a.funcs, q.blk ∉ argvBlks sb) ∧
    (∀ q ∈ a.decls, q.blk ∉ argvBlks sb) ∧ ∀ e ∈ a.blocks, e.2.blk ∉ argvBlks sb

/-- **F7: no stack frame owns an `argv` block** (they are globals; `alloca` conses fresh blocks). -/
def StrStack (sb : BlockId) (mem : Mem) : Prop :=
  ∀ fr ∈ mem.frames, ∀ b ∈ fr.blks, b ∉ argvBlks sb

/-- **The L-side fields** F1, F2, F5, F6, F7. -/
structure StrLockL (m : Module) (sb : BlockId) (x : MCfg) : Prop where
  regs : StrRegs m sb x
  mem : StrMem sb x.2.mem
  low : StrLow sb x.2.mem
  addrs : StrAddrs sb x.2.addrs
  stack : StrStack sb x.2.mem

/-! ## The Vellvm-derived fields (F3, F4) -/

/-- The value of operand `op` in registers `ρ` at the state `s` (a run of `Opd.eval`, which reads
the registers or, for a constant, the address table). -/
def OpdVal (o : Orc) (s : St) (ρ : Env) (op : Opd) (v : Val) : Prop :=
  ∃ l s', (letI : Who := Who.main; (Opd.eval ρ op : M Val)).run o s = .ret l (.ok v, s')

/-- An access address off the `argv` blocks: a pointer with provenance, outside `A`. -/
def AccOff (sb : BlockId) (v : Val) : Prop := ∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ∉ argvBlks sb

/-- **An instruction's access address**: off the `argv` blocks (`AccOff`), or poison. A poison
address is in F6 (`load ptr poison`, `ptr undef`, or a local holding a poison pointer: `atomD`
admits `EXP_Poison`/`EXP_Undef`) and no `RunHypF6` clause excludes it (`BadWild` needs a
`DVALUE_Pointer`, `BadAccess`/`BadAlign` an allocation id). Its access is UB on both sides and
reads no block. -/
def AccOffP (sb : BlockId) (v : Val) : Prop := AccOff sb v ∨ v = .ptr .poison

/-- The address operands of an instruction's access: a load's and a store's pointer, `memcpy`'s and
`memmove`'s two pointers, `memset`'s pointer. -/
def accOpds : Inst → List Opd
  | .load _ p .. => [p]
  | .store _ _ p .. => [p]
  | .call c =>
    match c.callee, c.args with
    | .intrinsic .memcpy, d :: s :: _ | .intrinsic .memmove, d :: s :: _ => [d.val, s.val]
    | .intrinsic .memset, d :: _ => [d.val]
    | _, _ => []
  | _ => []

/-- The head instruction of a function frame, if it is at one. -/
def headInst (m : Module) (fr : FnFrame) : Option Inst := do
  let fn ← m.funcs[fr.fn]?
  let b ← fn.blocks[fr.blk]?
  b.insts[fr.pc]?

/-- **A `free` or `puts` argument off the `argv` blocks** (F3 at an environment frame): `AccOffP`
(a pointer with provenance off `A`, or poison), null, or a pointer without provenance at address
`0`. `free`'s argument may be poison (`call void @free(ptr poison)`, `ptr undef` or a poison local
is in F6 and no `RunHypF6` clause excludes it: `GlueF4.BadFree` needs a `DVALUE_Pointer`; UB on
both sides, no block touched), null, or `inttoptr` of
`0` (`free(inttoptr i64 0)`, `inttoptr (sub %x, %x)`: `PVal.toPtr` gives `.noprov 0 ..`, and
`BadFree` needs a nonzero address; `free` of it is a no-op on both sides). `puts`' poison and `noprov` cases are vacuous
(`FragmentX.libArgsOk` makes its argument a module global). -/
def FreeArgOk (sb : BlockId) (v : Val) : Prop :=
  AccOffP sb v ∨ v = .ptr (.val Ptr.null) ∨ ∃ r s st, v = .ptr (.noprov 0 r s st)

/-- **F3: accesses avoid the `argv` blocks**: at a function frame, every access operand of the head
instruction evaluates to a pointer with provenance off `A`, or to poison (`AccOffP`); at an
environment frame acting for `free` or `puts`, the first argument is `FreeArgOk`: `AccOffP`, null,
or a pointer without provenance at address `0`. -/
structure StrAcc (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Prop where
  inst : ∀ fr st i, x.1 = .exec (.fn fr) st → headInst m fr = some i →
    ∀ op ∈ accOpds i, ∀ v, OpdVal o x.2 fr.env op v → AccOffP sb v
  env : ∀ e st dc, x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc →
    (dc.name = "free" ∨ dc.name = "puts") → ∀ v, e.args.head? = some v → FreeArgOk sb v

/-- **The oracle's placement answer is taken as is**: admissible over the alive ranges (so
`Mem.place` returns `c`, `place_eq_of_admissible`) and below the `argv` region. -/
def PlaceAt (mem : Mem) (size align c : Nat) : Prop :=
  Layout.Admissible Mem.layout mem.occupied size align c ∧ c + size < argvLow

/-- **F4: placements are below `argvLow` and taken as is.** At an `alloca` of `n` elements of `t`
(`allocaStep`: the answer at the next internal tick, alignment `max (alignOr t al) 1` as `Mem.alloc`
passes it to `place`); at an environment frame acting for `malloc` of `k` bytes whose success answer
(at the next tick) is not `1` (`allocSucceeds`), the answer at the tick after, alignment `16`. -/
structure StrPlace (m : Module) (o : Orc) (x : MCfg) : Prop where
  alloca : ∀ fr st t cw count al sd, x.1 = .exec (.fn fr) st →
    headInst m fr = some (.alloca t cw count al sd) →
    ∀ n, OpdVal o x.2 fr.env count (.int cw (.val n)) → n.toNat * t.allocSize < Mem.maxAlloc →
      PlaceAt x.2.mem (n.toNat * t.allocSize) (max (alignOr t al) 1) (o.int x.2.ticks.int)
  malloc : ∀ e st dc (k : BitVec 64), x.1 = .exec (.env e) st → e.exit = none → e.started = false →
    m.decls[e.decl]? = some dc → dc.name = "malloc" → e.args.head? = some (.int 64 (.val k)) →
    o.int x.2.ticks.int ≠ 1 → k.toNat < Mem.maxAlloc →
      PlaceAt x.2.mem k.toNat 16 (o.int (x.2.ticks.int + 1))

/-- **The Vellvm-derived fields** F3, F4. -/
structure StrLockV (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Prop where
  acc : StrAcc m o sb x
  place : StrPlace m o x

/-! ## The shape field (F8) -/

/-- **F8: the F6 shape of a configuration**: an acting environment frame is one of F6's library
functions; a frame ends by returning (no unwinding in F6); an acting environment frame never
receives a result (no callbacks). -/
structure StrShape (m : Module) (x : MCfg) : Prop where
  envDecl : ∀ e st, x.1 = .exec (.env e) st → e.exit = none →
    ∃ dc, m.decls[e.decl]? = some dc ∧ dc.name ∈ ["puts", "putchar", "malloc", "free"]
  noUnwind : ∀ r fr st, x.1 = .ret r (fr :: st) → ∃ v, r = .ret v
  noCallback : ∀ v e st, x.1 = .ret (.ret v) (.env e :: st) → e.exit ≠ none

/-! ## The facts and the link -/

/-- **What every step piece may assume** at a `"todo"` configuration `x` of module `m` at oracle
`o`, with string block `sb` (module docstring). -/
structure StrLockFacts (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Prop where
  l : StrLockL m sb x
  v : StrLockV m o sb x
  shape : StrShape m x

/-- **The setting of the link**: an argc `@main` of an F6 program, and `initModule`'s run to `s1`
at `oracleOf6 p m "todo"` (`StepStrOn`'s binders). -/
def StrCtx (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func) (l : List Event)
    (s1 : St) : Prop :=
  Equiv.Fragment.InF6 p ∧ Equiv.Corr.CorrP p m ∧ RunHypF6 p ∧ mainIdx m = some f ∧
    m.funcs[f]? = some fn ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
    (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
      .ret l (.ok (), s1)

/-- A property of every `ReachL` configuration of the `"todo"` run, in the setting `StrCtx`. -/
def OnReach (Q : Equiv.Fragment.Prog → Module → Orc → BlockId → MCfg → Prop) : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 → ∀ x,
    ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      Q p m (oracleOf6 p m "todo") s1.mem.blocks.size x

/-- **The link**: every `ReachL` configuration of the `"todo"` run satisfies `StrLockFacts`. A
`Prop`; nothing assumes it. -/
def StrLinkStmt : Prop := OnReach fun _ m o sb x => StrLockFacts m o sb x

/-- **The Vellvm half** (F3, F4): the correspondence and F4's oracle half. -/
def StrLinkVStmt : Prop := OnReach fun _ m o sb x => StrLockV m o sb x

/-- **The shape half** (F8). -/
def StrShapeStmt : Prop := OnReach fun _ m _ _ x => StrShape m x

/-- **The L-side half** (F1, F2, F5, F6, F7), given the Vellvm half on the same run. -/
def StrLinkLStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    (∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLockV m (oracleOf6 p m "todo") s1.mem.blocks.size x) →
    ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLockL m s1.mem.blocks.size x

/-- **F5 alone** (`StrLow`), from the same premise as `StrLinkLStmt`. F5 needs neither
F1 nor F2 (record addresses and sizes never change; new blocks are placed by F4), so it is proved
apart and `StrLinkLStmt`'s proof takes it as an input. -/
def StrLowStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 →
    (∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLockV m (oracleOf6 p m "todo") s1.mem.blocks.size x) →
    ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      StrLow s1.mem.blocks.size x.2.mem

/-- **The three halves give the link.** -/
theorem strLink_of (hV : StrLinkVStmt) (hL : StrLinkLStmt) (hS : StrShapeStmt) : StrLinkStmt :=
  fun p m f fn l s1 hc x hx =>
    ⟨hL p m f fn l s1 hc (fun y hy => hV p m f fn l s1 hc y hy) x hx, hV p m f fn l s1 hc x hx,
      hS p m f fn l s1 hc x hx⟩

end Equiv.Whole.ArgvStrEq
