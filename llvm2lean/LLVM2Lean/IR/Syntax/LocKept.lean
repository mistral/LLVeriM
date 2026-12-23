import LLVM2Lean.IR.Syntax.Wf

/-!
# The globals GlobalOpt keeps: the static exemption from the localization refusal

(docs: threads and GPU launches, "A global read across overlapping activations")

GlobalOpt makes a global that one `norecurse` function accesses, and stores before every load, a
local of that function (`GlobalOpt.cpp:1482-1489` at `llvmorg-23.1.6`). The semantics refuses a
read that such a rewrite would change across threads (`Reg.armedForeign`,
`IR/Concurrency/Registry.lean`). The rewrite is tested only once `GlobalStatus::analyzeGlobal`
has walked the global's uses without giving up (`GlobalOpt.cpp:1657-1658`), so a global with a use
that makes it give up is never localized, and no read of it needs the refusal.

`Module.locKept m g` decides, from the module alone, that `g` has such a use, and that the passes
before GlobalOpt keep it. It counts three kinds of use, each at a pointer derived from `g`:

* a volatile access (`GlobalStatus.cpp:94-96`, `:103-105`): a `load` or a `store` with `volatile`
  set, the `store`'s address only; a call of `llvm.memcpy`, `llvm.memcpy.inline`, `llvm.memmove`
  (destination or source, `:161-163`) or `llvm.memset` (destination, `:169-171`) whose
  `isvolatile` is not the literal false. The optimizers keep the number of volatile operations
  (`LangRef c46feed:4050-4051`);
* an update, `cmpxchg` or `atomicrmw`, at the address (no case of its own: "any other non-load
  instruction", `:182-183`). InstCombine rewrites only an update's operation or operand
  (`InstCombineAtomicRMW.cpp:102-157`);
* the address as an argument of a declared function of the thread library (`threadLibNames`),
  not as the callee (`:177-179`). LLVM's library table names no `pthread_*` function, so no pass
  inlines, rewrites or drops an argument of such a call.

**The pointers derived from `g`** are those `analyzeGlobalAux` follows (`GlobalStatus.cpp:64-192`):
the constant `@g`, constant `getelementptr` and `addrspacecast` over it (`:74-78`), and, in each
function, the SSA values the `getelementptr` and `addrspacecast` instructions (`:146-150`), the
`select`s and the phis (`:151-158`) compute from one. Phis are block parameters here, so a phi is
derived when a jump to its block passes it a derived value. A fixpoint per function, as
`analyzeGlobalAux` recurses.

**Not counted**, though `analyzeGlobal` gives up on them, because the passes before GlobalOpt can
remove them: a store of the address (`:100-101`; SROA, mem2reg, GVN and DSE), a store of a
thread-dependent constant (`:120-123`), the address passed to a defined or a C-library function
(inlining, SimplifyLibCalls), any other instruction user (`ptrtoint`, `ret`, the address as an
update's value), and a constant user that is not safe to destroy (`:80-82`). A test that counted
them would exempt a global the build localizes: `c109a`'s address is a call argument in the
source, and `-O2` inlines the callee and localizes the global. A pointer derived otherwise (a
`bitcast`, an `inttoptr` of a `ptrtoint`) is not followed either: missing a use only keeps a
global under the refusal, which is safe.

**Only anchored uses count** (`Module.anchoredFns`, `LocKept.prefixInsts`): a pass deletes a
use it proves dead, and IPSCCP, SimplifyCFG and GlobalOpt prove dead much that the control flow
and the call graph reach. At `llvmorg-23.1.6`, `-O2` localizes a global whose every counted use
sits behind a branch IPSCCP folds from a constant argument, a constant result, an internal
global never stored, a value range or a local constant (IPSCCP erases the blocks it finds not
executable, `SCCP.cpp:222-249`); after a call of a function FunctionAttrs finds never returns
(`FunctionAttrs.cpp:2075-2086`; SimplifyCFG ends the block there, `Local.cpp:2741-2746`); or in a
start routine passed only on such a branch (GlobalOpt deletes the dead function,
`GlobalOpt.cpp:1960`): `c112a`-`c112c`. GlobalOpt then runs again after the inliner
(`PassBuilderPipelines.cpp:1340-1341`), with `norecurse` inferred. A use is anchored when it lies
in the **anchored prefix** of an **anchored function**:

* the anchored prefix of a function is its entry chain (the entry, then the target of each block's
  unconditional jump, until a block repeats or ends otherwise), up to and including the first
  instruction that does not pass (`passInst`). An instruction passes when no pass can read it as
  not returning or as undefined: a call of a declared thread-library function other than
  `pthread_exit`, with no `noreturn`, which no pass knows; an access at a global or at one of the
  function's `alloca`s; and an instruction that cannot be undefined (no division);
* `main` is anchored, and so is each function an anchored prefix calls directly or passes, as an
  argument, to a declared function, which no pass sees through (`prefixFns`).

No branch, no call that may not return and no undefined instruction stands before an anchored use,
and no pass can delete its function, so no pass proves it dead. That is the exemption's remaining
assumption: no pass deletes a use on that path (docs: threads and GPU launches).

The function needs no front end: any module, a hand-built one included, carries its own answer.
-/

namespace LLVM2Lean.IR

/-- The functions of the thread library whose pointer arguments a counted use passes
(`ThreadFn.name`, `IR/Concurrency/ThreadLib.lean`, the `pthread_*` ones): every one that takes a
pointer. The `__cxa_guard_*` functions are left out: LLVM's library table names them, so a pass may
read them as library calls. -/
def threadLibNames : List String :=
  ["pthread_create", "pthread_join", "pthread_exit", "pthread_mutex_init",
    "pthread_mutex_destroy", "pthread_mutex_lock", "pthread_mutex_trylock",
    "pthread_mutex_unlock", "pthread_cond_init", "pthread_cond_destroy", "pthread_cond_wait",
    "pthread_cond_signal", "pthread_cond_broadcast"]

namespace LocKept

/-- Iterate `f` from `a` until a fixpoint, at most `n` times. -/
def fix {α : Type} [BEq α] (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => let b := f a; if b == a then a else fix f n b

/-- The constant is a pointer derived from global `g`: `@g`, or a constant `getelementptr` or
`addrspacecast` over one (`GlobalStatus.cpp:74-78`). -/
def constFrom (g : GlobalId) : Const → Bool
  | .global g' _ => g' == g
  | .gep _ _ base _ => constFrom g base
  | .cast .addrspacecast _ _ _ c => constFrom g c
  | _ => false

mutual
/-- The functions a constant names (`Const.func`): their addresses are taken. -/
def constFns : Const → List FnId
  | .func f => [f]
  | .vec _ cs | .arr _ cs | .struct _ cs => constsFns cs
  | .bin _ _ _ a b => constFns a ++ constFns b
  | .cast _ _ _ _ c => constFns c
  | .gep _ _ base idxs => constFns base ++ constsFns idxs
  | _ => []

/-- The functions a list of constants names (`constFns`), by structural recursion, so that the
kernel evaluates it (`decide`, `kernel_rfl` over a module's initialisation). -/
def constsFns : List Const → List FnId
  | [] => []
  | c :: cs => constFns c ++ constsFns cs
end

/-- The functions an operand names. -/
def opdFns : Opd → List FnId
  | .const c => constFns c
  | .loc _ => []

/-- The slot a level of block `l`'s scope designates: the block that defines it and its index
among that block's own slots (its parameters, then its instructions' results). A level below the
block's `inherit` is its dominator's; `fuel` bounds the walk up the dominator tree. -/
def resolve (fn : Func) : Nat → Label → Nat → Option (Label × Nat)
  | 0, _, _ => none
  | fuel + 1, l, lvl =>
    match fn.blocks[l]? with
    | none => none
    | some b =>
      if lvl < b.inherit then
        match b.idom with
        | some p => resolve fn fuel p lvl
        | none => none
      else some (l, lvl - b.inherit)

/-- The derived marks of a function: for each block, one per own slot. -/
abbrev Der := Array (Array Bool)

/-- No slot marked. -/
def Der.empty (fn : Func) : Der :=
  fn.blocks.map fun b => Array.replicate (b.params.length + b.insts.length) false

/-- Operand `o`, read in block `l`, is a pointer derived from `g` under the marks `d`. A level past
the block's scope (an `invoke`'s result, read by its normal jump) is a call's result: not derived. -/
def der (fn : Func) (g : GlobalId) (d : Der) (l : Label) : Opd → Bool
  | .const c => constFrom g c
  | .loc lvl =>
    match resolve fn fn.blocks.size l lvl with
    | some (l', i) => (d[l']?.bind (·[i]?)).getD false
    | none => false

/-- The instruction's result is derived when one of its operands is: `getelementptr` and
`addrspacecast` from their base (`GlobalStatus.cpp:146-150`), `select` from either value
(`:151-158`). -/
def instDer (dr : Opd → Bool) : Inst → Bool
  | .gep _ _ base _ _ => dr base
  | .cast .addrspacecast _ _ _ a => dr a
  | .select _ _ _ a b => dr a || dr b
  | _ => false

/-- Mark slot `i` of block `l`. -/
def mark (d : Der) (l : Label) (i : Nat) : Der :=
  d.modify l (·.modify i fun _ => true)

/-- One pass over the live blocks: mark the results `instDer` derives and the phis a jump passes a
derived value. A landing pad's first parameter is the payload, so an unwind jump's arguments start
at its second. -/
def step (fn : Func) (g : GlobalId) (live : Array Bool) (d : Der) : Der := Id.run do
  let mut d := d
  for h : l in [0:fn.blocks.size] do
    let b := fn.blocks[l]'h.upper
    if live[l]?.getD false then
      let np := b.params.length
      for (i, k) in b.insts.zipIdx do
        if instDer (der fn g d l) i then d := mark d l (np + k)
      for j in b.term.jumps do
        let off := if (fn.blocks[j.target]?.bind (·.landing)).isSome then 1 else 0
        for (a, k) in j.args.zipIdx do
          if der fn g d l a then d := mark d j.target (off + k)
  return d

/-- The marks of the pointers derived from `g` in the live blocks: the fixpoint of `step`. Each pass
before it marks a new slot, so the slot count plus one bounds them. -/
def derived (fn : Func) (g : GlobalId) (live : Array Bool) : Der :=
  let slots := fn.blocks.foldl (fun n b => n + b.params.length + b.insts.length) 0
  fix (step fn g live) (slots + 1) (Der.empty fn)

/-- The literal `isvolatile` operand of a bulk intrinsic is not false (the elaborator's
`instVolatile`, `Frontend/Elab/Module.lean`). -/
def volArg : Opd → Bool
  | .const (.int _ k) => k.toNat != 0
  | _ => true

/-- A call is a counted use of a pointer `dr` derives: a volatile `llvm.memcpy`,
`llvm.memcpy.inline` or `llvm.memmove` with it as destination or source, a volatile `llvm.memset`
with it as destination, or a call of a declared thread-library function (`threadLibNames`) with it
as an argument. -/
def callCounts (m : Module) (dr : Opd → Bool) (c : Call) : Bool :=
  match c.callee with
  | .intrinsic i =>
    match c.args with
    | [dst, src, _, v] =>
      volArg v.val &&
        (((i matches .memcpy | .memcpyInline | .memmove) && (dr dst.val || dr src.val)) ||
          ((i matches .memset) && dr dst.val))
    | _ => false
  | .external dc =>
    match m.decls[dc]? with
    | some d => threadLibNames.contains d.name && c.args.any (dr ·.val)
    | none => false
  | _ => false

/-- An instruction is a counted use of a pointer `dr` derives: a volatile `load` or `store` at it
(the `store`'s address), a `cmpxchg` or `atomicrmw` at it, or a counted call (`callCounts`). -/
def instCounts (m : Module) (dr : Opd → Bool) : Inst → Bool
  | .load _ p _ vol .. => vol && dr p
  | .store _ _ p _ vol .. => vol && dr p
  | .cmpxchg _ p .. => dr p
  | .atomicrmw _ _ p .. => dr p
  | .call c => callCounts m dr c
  | _ => false

/-- A terminator is a counted use: an `invoke` whose call is (`callCounts`). -/
def termCounts (m : Module) (dr : Opd → Bool) : Term → Bool
  | .invoke c .. => callCounts m dr c
  | _ => false

/-- The constant is the address of a global, or an `addrspacecast` of one: never null, never
undefined. -/
def constGlobal : Const → Bool
  | .global _ _ => true
  | .cast .addrspacecast _ _ _ c => constGlobal c
  | _ => false

/-- The address, read in block `l`, is one no pass can read as null or undefined: a global's
(`constGlobal`) or the result of one of the function's `alloca`s. -/
def safeAddr (fn : Func) (l : Label) : Opd → Bool
  | .const c => constGlobal c
  | .loc lvl =>
    match resolve fn fn.blocks.size l lvl with
    | some (l', i) =>
      match fn.blocks[l']? with
      | some b =>
        decide (b.params.length ≤ i) && (b.insts[i - b.params.length]? matches some (.alloca ..))
      | none => false
    | none => false

/-- The anchored prefix passes the call: one of a declared thread-library function
(`threadLibNames`) other than `pthread_exit`, with no `noreturn` on the call or the declaration.
LLVM's library table names none of them, so no pass reads one as not returning. -/
def passCall (m : Module) (c : Call) : Bool :=
  !c.attrs.noreturn &&
    match c.callee with
    | .external dc =>
      match m.decls[dc]? with
      | some d => threadLibNames.contains d.name && d.name != "pthread_exit" && !d.attrs.noreturn
      | none => false
    | _ => false

/-- The anchored prefix passes the instruction, read in block `l`: no pass can read it as not
returning or as undefined. A call passes as `passCall` says; a memory access passes at a safe
address (`safeAddr`); a division or remainder never passes, nor does an instruction not listed. -/
def passInst (m : Module) (fn : Func) (l : Label) : Inst → Bool
  | .bin op .. => !(op matches .udiv | .sdiv | .urem | .srem)
  | .load _ p .. => safeAddr fn l p
  | .store _ _ p .. => safeAddr fn l p
  | .cmpxchg _ p .. => safeAddr fn l p
  | .atomicrmw _ _ p .. => safeAddr fn l p
  | .call c => passCall m c
  | .alloca .. | .icmp .. | .cast .. | .fbin .. | .fneg .. | .fcmp .. | .fcast .. | .select ..
  | .freeze .. | .extractValue .. | .insertValue .. | .gep .. | .fence .. => true
  | _ => false

/-- The entry chain of `fn` from block `l`: `l`, then the target of each block's unconditional
jump, until a block repeats or ends otherwise; `acc` holds the blocks so far, last first, and
`fuel` bounds the walk. -/
def chain (fn : Func) : Nat → Label → List Label → List Label
  | 0, _, acc => acc.reverse
  | fuel + 1, l, acc =>
    if acc.contains l then acc.reverse else
      match fn.blocks[l]? with
      | some b =>
        match b.term with
        | .br j => chain fn fuel j.target (l :: acc)
        | _ => (l :: acc).reverse
      | none => acc.reverse

/-- The instructions of the list up to and including the first that does not pass. -/
def takePass (m : Module) (fn : Func) : List (Label × Inst) → List (Label × Inst)
  | [] => []
  | (l, i) :: rest => if passInst m fn l i then (l, i) :: takePass m fn rest else [(l, i)]

/-- **The anchored prefix of `fn`**, each instruction with its block: the instructions of the entry
chain (`chain`), in order, up to and including the first that does not pass (`passInst`). -/
def prefixInsts (m : Module) (fn : Func) : List (Label × Inst) :=
  takePass m fn ((chain fn (fn.blocks.size + 1) 0 []).flatMap fun l =>
    (((fn.blocks[l]?).map (·.insts)).getD []).map ((l, ·)))

/-- The functions the anchored prefix of `fn` reaches: those it calls directly, and those whose
address it passes to a declared function, which no pass sees through. -/
def prefixFns (m : Module) (fn : Func) : List FnId :=
  (prefixInsts m fn).flatMap fun
    | (_, .call c) =>
      match c.callee with
      | .defined f => [f]
      | .external _ => c.args.flatMap (opdFns ·.val)
      | _ => []
    | _ => []

end LocKept

open LocKept

/-- **The blocks reachable from the entry**, by the terminators' jumps: one mark per block. -/
def Func.liveBlocks (fn : Func) : Array Bool :=
  let entry := (Array.replicate fn.blocks.size false).modify 0 fun _ => true
  fix (fun live => Id.run do
      let mut live := live
      for h : l in [0:fn.blocks.size] do
        if live[l]?.getD false then
          for j in (fn.blocks[l]'h.upper).term.jumps do
            live := live.modify j.target fun _ => true
      return live)
    (fn.blocks.size + 1) entry

/-- **The anchored functions**: `main`, and each function an anchored function's prefix reaches
(`prefixFns`). One mark per definition. No pass deletes one: each is the program's entry, called
where no pass can prove the call dead, or passed out of the module's sight. -/
def Module.anchoredFns (m : Module) : Array Bool :=
  let next := m.funcs.map (prefixFns m)
  fix (fun live => Id.run do
      let mut live := live
      for h : f in [0:m.funcs.size] do
        if live[f]?.getD false then
          for f' in next[f]'(by simpa [next] using h.upper) do
            live := live.modify f' fun _ => true
      return live)
    (m.funcs.size + 1) (m.funcs.map (·.name == "main"))

/-- Function `fn` of module `m` has, in its anchored prefix (`prefixInsts`), a counted use of a
pointer derived from `g`. -/
def Func.keeps (m : Module) (fn : Func) (g : GlobalId) : Bool :=
  let d := derived fn g fn.liveBlocks
  (prefixInsts m fn).any fun (l, i) => instCounts m (der fn g d l) i

/-- Global `g` has a counted use in the anchored prefix of a function `anch` marks
(`Module.anchoredFns`). -/
def Module.keptIn (m : Module) (anch : Array Bool) (g : GlobalId) : Bool :=
  (List.range m.funcs.size).any fun f =>
    match m.funcs[f]?, anch[f]?.getD false with
    | some fn, true => fn.keeps m g
    | _, _ => false

/-- **Global `g` is kept**: an anchored function has a counted use of it in its anchored prefix,
so no pass deletes the use and GlobalOpt never localizes it (`GlobalStatus::analyzeGlobal` gives
up, `GlobalOpt.cpp:1657-1658`), and the localization refusal exempts it. -/
def Module.locKept (m : Module) (g : GlobalId) : Bool := m.keptIn m.anchoredFns g

/-- The kept globals of `m` (`Module.locKept`), in order; the anchored functions are found once. -/
def Module.keptGlobals (m : Module) : List GlobalId :=
  let anch := m.anchoredFns
  (List.range m.globals.size).filter (m.keptIn anch)

/-- **The module declares `pthread_create`**, the only way it runs a second thread on the CPU
(`Module.spawns`): only then can the localization refusal, and so its exemption, apply. Cheap, so
module initialisation asks it before `Module.locKept`. -/
def Module.declaresCreate (m : Module) : Bool := m.decls.any (·.name == "pthread_create")

/-- One flag per global, `Module.locKept`'s, in order; the anchored functions are found once. -/
def Module.keptMask (m : Module) : List Bool :=
  let anch := m.anchoredFns
  (List.range m.globals.size).map (m.keptIn anch)

end LLVM2Lean.IR
