import Plausible.Shrinkable
import Plausible.Arbitrary
import LLVM2Lean.Frontend.Printer
import Pbt.Util

/-!
# Generated programs: integer functions over a DAG of blocks

A generated function is first built as an abstract program (`Func`): values are numbered ids,
blocks are indices `0 … n-1` with every edge going forward (a DAG, so every run terminates), and
each block's phis and instructions only use values that dominate them. It is then *named* (`Naming`)
and converted to the front end's raw AST (`Func.toRaw`), which the properties print, parse,
elaborate and run.

**Well-formed by construction** (LLVM's verifier rules, checked on samples with `llvm-as` 23.1.3):
* every block but the entry has a predecessor (each block `j ≥ 1` gets a parent `< j`), no edge
  enters the entry block;
* a phi has exactly one entry per incoming *edge*: `br i1 %c, label %b, label %b` and a switch
  with two cases to `%b` give `%b`'s phis two entries for the same predecessor, with the same value
  (`Verifier::visitBasicBlock`);
* switch case values are distinct modulo `2^w`;
* a use is dominated by its definition: operands come from the parameters, the blocks that
  strictly dominate the current one, and earlier values of the block; a phi's incoming value for
  predecessor `p` comes from the values available at the end of `p`;
* flags only where LLVM accepts them (`nuw`/`nsw` on `add`/`sub`/`mul`/`shl`, `exact` on
  `udiv`/`sdiv`/`lshr`/`ashr`, `disjoint` on `or`, `samesign` on `icmp`, `nuw`/`nsw` on `trunc`,
  `nneg` on `zext`).

**Names** exercise the parser's numbering and the printer's quoting: each value and block is either
numbered (increasing in text order, with occasional gaps, which LLVM 23 allows) or named, sometimes
with a name that needs quotes or escapes (`"a b"`, `"1"`, `"é"`, `"a\"b"`). Non-entry blocks are
printed in a random order, so text order is not dominance order.
-/

namespace Pbt.Prog

open LLVM2Lean.IR (IBinOp IFlags ICmpPred CastOp CastFlags)
open LLVM2Lean.Frontend
open Plausible

/-! ## Abstract programs -/

/-- A literal of the operand's width: an integer as written (any spelling, see `Pbt.spell`), a
boolean (`i1` only), `poison` or `undef`. -/
inductive Lit where
  | int (v : Int)
  | bool (b : Bool)
  | poison
  | undef
  deriving Repr, BEq, Inhabited

inductive Opnd where
  | var (id : Nat)
  | lit (l : Lit)
  deriving Repr, BEq, Inhabited

/-- An instruction's operation; its result width is `Inst.w`. -/
inductive Op where
  | bin (op : IBinOp) (fl : IFlags) (a b : Opnd)
  /-- `icmp` on operands of width `w`; the result is `i1`. -/
  | icmp (ss : Bool) (p : ICmpPred) (w : Nat) (a b : Opnd)
  | select (c a b : Opnd)
  | freeze (a : Opnd)
  /-- A conversion from width `src`. -/
  | cast (op : CastOp) (fl : CastFlags) (src : Nat) (a : Opnd)
  /-- A call of the integer intrinsic `llvm.<name>.iN` on operands of the result width; `imm` is
  the `i1` immediate of `abs` (`is_int_min_poison`) and `ctlz`/`cttz` (`is_zero_poison`). -/
  | intr (name : String) (args : List Opnd) (imm : Option Bool)
  /-- Field `field` (`0`: the result, `1`: the overflow bit) of
  `llvm.<name>.with.overflow.iW`, through `extractvalue`. -/
  | ovf (name : String) (w field : Nat) (a b : Opnd)
  deriving Repr, BEq, Inhabited

structure Inst where
  id : Nat
  w : Nat
  op : Op
  deriving Repr, BEq, Inhabited

/-- A phi: one value per *distinct* predecessor; `toRaw` repeats it once per edge. -/
structure Phi where
  id : Nat
  w : Nat
  inc : List (Nat × Opnd)
  deriving Repr, BEq, Inhabited

inductive Term where
  | ret (a : Opnd)
  | br (t : Nat)
  | condBr (c : Opnd) (t f : Nat)
  | switch (w : Nat) (c : Opnd) (dflt : Nat) (cases : List (Int × Nat))
  deriving Repr, BEq, Inhabited

/-- The edges of a terminator, with multiplicity. -/
def Term.edges : Term → List Nat
  | .ret _ => []
  | .br t => [t]
  | .condBr _ t f => [t, f]
  | .switch _ _ d cs => d :: cs.map (·.2)

structure Block where
  phis : List Phi := []
  insts : List Inst := []
  term : Term
  deriving Repr, BEq, Inhabited

/-- A function: parameters `(id, width)`, return width, blocks, and the text order of the
non-entry blocks. -/
structure Func where
  params : List (Nat × Nat)
  ret : Nat
  blocks : Array Block
  order : List Nat
  deriving Repr, BEq, Inhabited

/-- The number of edges from `p` to `t`. -/
def Func.mult (f : Func) (p t : Nat) : Nat := ((f.blocks.getD p default).term.edges.filter (· == t)).length

/-- The distinct predecessors of every block. -/
def Func.preds (f : Func) : Array (List Nat) := Id.run do
  let mut ps : Array (List Nat) := Array.replicate f.blocks.size []
  for i in [0:f.blocks.size] do
    for t in (f.blocks.getD i default).term.edges.eraseDups do
      ps := ps.modify t (· ++ [i])
  return ps

/-! ## Generation -/

/-- What the operand generator may use: the values in scope with their widths. -/
abbrev Env := List (Nat × Nat)

def genLit (w : Nat) : Gen Lit :=
  weighted (pure (.int 0)) [
    (88, do
      if w == 1 && (← chance 50) then return .bool (← chance 50)
      return .int (← spell w (← bitsNat w))),
    (8, pure .poison),
    (4, pure .undef)]

/-- An operand of width `w`: a value in scope (with probability `pVar` percent when there is
one), otherwise a literal. Values are biased towards the most recent one of the width, so that
results feed each other in chains and reach the returned value (a fold that loses poison deep in
a program must change the result to be seen). -/
def genOpnd (env : Env) (w : Nat) (pVar : Nat := 70) : Gen Opnd := do
  let cands := env.filter (·.2 == w) |>.map (·.1)
  if !cands.isEmpty && (← chance pVar) then
    if ← chance 50 then return .var (cands.getLast?.getD 0)
    return .var (← pickD 0 cands)
  return .lit (← genLit w)

/-- The flags LLVM accepts on `op`, each set with probability 35%. -/
def legalFlags (op : IBinOp) : Gen IFlags := do
  let f (b : Bool) : Gen Bool := if b then chance 35 else pure false
  let wrap := op matches .add | .sub | .mul | .shl
  return { nuw := ← f wrap, nsw := ← f wrap, exact := ← f (op matches .udiv | .sdiv | .lshr | .ashr),
           disjoint := ← f (op matches .or) }

/-- A width, biased towards the widths of the values in scope. -/
def envWidth (env : Env) : Gen Nat := do
  if !env.isEmpty && (← chance 60) then return (← pickD (0, 32) env).2
  progWidth

/-- The second operand of a binary operation: shift amounts mostly in range, divisors mostly
non-zero literals (so that division does not make most programs UB). -/
def genRhs (env : Env) (op : IBinOp) (w : Nat) : Gen Opnd := do
  match op with
  | .shl | .lshr | .ashr =>
    if ← chance 60 then return .lit (.int (← shiftAmt w))
    genOpnd env w
  | .udiv | .sdiv | .urem | .srem =>
    if ← chance 50 then return .lit (.int (← spell w (max 1 (← bitsNat w))))
    genOpnd env w
  | _ => genOpnd env w

def allBinOps : List IBinOp :=
  [.add, .sub, .mul, .udiv, .sdiv, .urem, .srem, .shl, .lshr, .ashr, .and, .or, .xor]

def allPreds : List ICmpPred := [.eq, .ne, .ugt, .uge, .ult, .ule, .sgt, .sge, .slt, .sle]

def widths : List Nat := [1, 8, 32, 64]

/-- One instruction with result id `id`. -/
def genInst (env : Env) (id : Nat) : Gen Inst := do
  weighted (pure ⟨id, 1, .freeze (.lit (.int 0))⟩) [
    (45, do
      let w ← envWidth env
      let op ← pick .add allBinOps
      return ⟨id, w, .bin op (← legalFlags op) (← genOpnd env w) (← genRhs env op w)⟩),
    (15, do
      let w ← envWidth env
      return ⟨id, 1, .icmp (← chance 20) (← pick .eq allPreds) w (← genOpnd env w) (← genOpnd env w)⟩),
    (12, do
      let w ← envWidth env
      return ⟨id, w, .select (← genOpnd env 1 85) (← genOpnd env w) (← genOpnd env w)⟩),
    (10, do
      let w ← envWidth env
      let a ← if ← chance 25 then pure (.lit .poison) else genOpnd env w
      return ⟨id, w, .freeze a⟩),
    (12, do
      let (name, arity, imm) ← pick ("umin", 2, false) [("umax", 2, false), ("smin", 2, false),
        ("smax", 2, false), ("uadd.sat", 2, false), ("usub.sat", 2, false), ("sadd.sat", 2, false),
        ("ssub.sat", 2, false), ("abs", 1, true), ("ctlz", 1, true), ("cttz", 1, true),
        ("ctpop", 1, false), ("bswap", 1, false), ("fshl", 3, false), ("fshr", 3, false),
        ("expect", 2, false)]
      -- `bswap` needs a whole number of 16-bit halves (`LangRef c46feed:18737-18738`).
      let w ← if name == "bswap" then pick 32 [64] else envWidth env
      let mut args := []
      for k in [0:arity] do
        -- `llvm.expect`'s expected value is a constant.
        args := args ++ [← if name == "expect" && k == 1 then (.lit ∘ .int) <$> spell w (← bitsNat w)
          else genOpnd env w]
      let immV ← if imm then some <$> chance 50 else pure none
      return ⟨id, w, .intr name args immV⟩),
    (5, do
      let w ← envWidth env
      let field ← pick 0 [1]
      return ⟨id, if field == 0 then w else 1,
        .ovf (← pick "sadd" ["uadd", "ssub", "usub", "smul", "umul"]) w field
          (← genOpnd env w) (← genOpnd env w)⟩),
    (18, do
      let src ← envWidth env
      let dst ← pickD 8 (widths.filter (· != src))
      if dst < src then
        return ⟨id, dst, .cast .trunc { nuw := ← chance 25, nsw := ← chance 25 } src (← genOpnd env src)⟩
      else if ← chance 50 then
        return ⟨id, dst, .cast .zext { nneg := ← chance 30 } src (← genOpnd env src)⟩
      else
        return ⟨id, dst, .cast .sext {} src (← genOpnd env src)⟩)]

/-- `n` distinct residues of width `w` (`n ≤ 2^w`), biased. -/
def distinctResidues (w n : Nat) : Gen (List Nat) := do
  let mut out : List Nat := []
  for _ in [0:4 * n] do
    if out.length < n then
      let v ← bitsNat w
      unless out.contains v do out := out ++ [v]
  let mut k := 0
  while out.length < n && k < 2 ^ w do
    unless out.contains k do out := out ++ [k]
    k := k + 1
  return out

/-- The terminator of block `i` over the distinct successors `succs` (all `> i`). -/
def genTerm (env : Env) (succs : List Nat) (retW : Nat) : Gen Term := do
  match succs with
  | [] => return .ret (← genOpnd env retW 85)
  | [t] =>
    weighted (pure (.br t)) [
      (14, pure (.br t)),
      (3, return .condBr (← genOpnd env 1 85) t t),
      (3, do
        let w ← progWidth
        let ncases ← natIn 0 (min 2 (2 ^ w - 1))
        let vs ← distinctResidues w ncases
        return .switch w (← genOpnd env w) t (← vs.mapM fun v => return (← spell w v, t)))]
  | t :: f :: rest =>
    if rest.isEmpty && (← chance 65) then return .condBr (← genOpnd env 1 85) t f
    let all := t :: f :: rest
    let w ← if all.length > 2 then pick 8 [32, 64] else progWidth
    let dflt ← pickD t all
    -- Every other successor gets a case; sometimes one more case repeats a target.
    let targets := all.filter (· != dflt)
    let targets ← if ← chance 30 then pure (targets ++ [← pickD t all]) else pure targets
    let targets ← shuffle targets
    let vs ← distinctResidues w targets.length
    return .switch w (← genOpnd env w) dflt (← (vs.zip targets).mapM fun (v, b) => return (← spell w v, b))

/-- The control-flow skeleton: the distinct successors of each block, every edge forward and
every block `j ≥ 1` with a predecessor. -/
def genCfg (n : Nat) : Gen (Array (List Nat)) := do
  let mut succ : Array (List Nat) := Array.replicate n []
  for j in [1:n] do
    let p ← natIn 0 (j - 1)
    succ := succ.modify p (· ++ [j])
  for i in [0:n] do
    if i + 1 < n && (← chance 35) then
      let k ← natIn (i + 1) (n - 1)
      unless (succ.getD i []).contains k do succ := succ.modify i (· ++ [k])
  return succ

/-- Dominators of a forward DAG: `dom j = {j} ∪ ⋂ dom p` over the predecessors `p < j`. -/
def dominators (n : Nat) (preds : Array (List Nat)) : Array (List Nat) := Id.run do
  let mut dom : Array (List Nat) := Array.replicate n []
  for j in [0:n] do
    let ps := preds.getD j []
    let common := match ps with
      | [] => []
      | p :: rest => rest.foldl (fun acc q => acc.filter ((dom.getD q []).contains ·)) (dom.getD p [])
    dom := dom.set! j (common ++ [j])
  return dom

/-- A function of size about `size`: up to `1 + size/2` blocks (at most 6) and up to
`1 + size` instructions per block (at most 8). -/
def genFunc (size : Nat) : Gen Func := do
  let np ← natIn 0 3
  let params ← (List.range np).mapM fun i => return (i, ← progWidth)
  let retW ← progWidth
  let n ← natIn 1 (min 6 (1 + size / 2))
  let succ ← genCfg n
  -- Terminator edges are fixed before values, since phis follow the edges.
  let mut terms : Array Term := Array.replicate n (.ret (.lit (.int 0)))
  let mut defsAt : Array Env := Array.replicate n []
  let mut nextId := np
  let mut blocks : Array Block := #[]
  -- Distinct predecessors and dominators come from the skeleton (a terminator over the
  -- successor set has exactly those distinct targets).
  let preds : Array (List Nat) := Id.run do
    let mut ps := Array.replicate n []
    for i in [0:n] do
      for t in succ.getD i [] do ps := ps.modify t (· ++ [i])
    return ps
  let dom := dominators n preds
  let envAt (j : Nat) (defsAt : Array Env) : Env :=
    params ++ ((dom.getD j []).filter (· != j)).flatMap (defsAt.getD · [])
  for j in [0:n] do
    let base := envAt j defsAt
    -- Phis: a value per distinct predecessor, from the scope at the end of that predecessor.
    let mut phis : List Phi := []
    let mut env := base
    let ps := preds.getD j []
    if !ps.isEmpty then
      let k ← natIn 0 (if ps.length > 1 then 2 else 1)
      for _ in [0:k] do
        let w ← progWidth
        let inc ← ps.mapM fun p => return (p, ← genOpnd (envAt p defsAt ++ defsAt.getD p []) w)
        phis := phis ++ [⟨nextId, w, ← shuffle inc⟩]
        nextId := nextId + 1
    env := env ++ phis.map fun φ => (φ.id, φ.w)
    let mut insts : List Inst := []
    let k ← natIn 0 (min 8 (1 + size))
    for _ in [0:k] do
      let i ← genInst env nextId
      insts := insts ++ [i]
      env := env ++ [(i.id, i.w)]
      nextId := nextId + 1
    -- A returning block sometimes returns a checksum: the `xor` of the (up to 12) most recent
    -- values in scope, each converted to the return width, so that a wrong value anywhere
    -- changes the result.
    let ss := succ.getD j []
    let mut retOpnd : Option Opnd := none
    if ss.isEmpty && (← chance 50) then
      let mut acc : Opnd := .lit (.int 0)
      for (vid, w) in (env.reverse.take 12).reverse do
        let x ← if w == retW then pure (Opnd.var vid) else do
          let op := if w < retW then CastOp.zext else .trunc
          insts := insts ++ [⟨nextId, retW, .cast op {} w (.var vid)⟩]
          env := env ++ [(nextId, retW)]
          nextId := nextId + 1
          pure (.var (nextId - 1))
        insts := insts ++ [⟨nextId, retW, .bin .xor {} acc x⟩]
        env := env ++ [(nextId, retW)]
        acc := .var nextId
        nextId := nextId + 1
      retOpnd := some acc
    -- A returning block sometimes returns a `freeze` (the `freeze` property).
    if ss.isEmpty && (← chance 25) then
      let a ← if ← chance 40 then pure (.lit .poison) else
        match retOpnd with
        | some o => pure o
        | none => genOpnd env retW
      insts := insts ++ [⟨nextId, retW, .freeze a⟩]
      env := env ++ [(nextId, retW)]
      retOpnd := some (.var nextId)
      nextId := nextId + 1
    let t ← match retOpnd, ss with
      | some o, [] => pure (Term.ret o)
      | _, _ => genTerm env (← shuffle ss) retW
    terms := terms.set! j t
    defsAt := defsAt.set! j (phis.map (fun φ => (φ.id, φ.w)) ++ insts.map fun i => (i.id, i.w))
    blocks := blocks.push { phis, insts, term := t }
  -- Unreachable blocks: no path from the entry reaches them, so LLVM checks no dominance there
  -- (`DominatorTree::dominates` holds for a use in an unreachable block) and their operands may
  -- be any value of the function; they may branch to themselves; their edges into reachable
  -- blocks still need phi entries (`Verifier::visitBasicBlock`). They have no phis.
  let nu ← weighted (pure 0) [(6, pure 0), (3, pure 1), (1, pure 2)]
  let mut allVals : Env := params ++ defsAt.toList.flatten
  let targets := (List.range (n + nu)).drop 1
  for u in [n:n + nu] do
    let mut env := allVals
    let mut insts : List Inst := []
    for _ in [0:← natIn 0 3] do
      let i ← genInst env nextId
      insts := insts ++ [i]
      env := env ++ [(i.id, i.w)]
      nextId := nextId + 1
    let t ← weighted (pure (Term.ret (.lit (.int 0)))) [
      (3, return .ret (← genOpnd env retW)),
      (4, return .br (← pickD u targets)),
      (2, return .condBr (← genOpnd env 1) (← pickD u targets) (← pickD u targets))]
    blocks := blocks.push { insts, term := t }
    allVals := env
  for u in [n:n + nu] do
    for t in ((blocks.getD u default).term.edges.eraseDups.filter (· < n)) do
      let b := blocks.getD t default
      let mut phis := []
      for φ in b.phis do
        phis := phis ++ [{ φ with inc := ← shuffle (φ.inc ++ [(u, ← genOpnd allVals φ.w)]) }]
      blocks := blocks.set! t { b with phis }
  let order ← shuffle (List.range (n + nu) |>.drop 1)
  return { params, ret := retW, blocks, order }

/-! ## Names -/

/-- One more than the largest value id (ids are dense when generated, not after shrinking). -/
def Func.idBound (f : Func) : Nat :=
  let ids := f.params.map (·.1) ++ f.blocks.toList.flatMap fun b => b.phis.map (·.id) ++ b.insts.map (·.id)
  ids.foldl (fun n i => max n (i + 1)) 0


/-- Names that need quoting or escaping, or look like numbers. -/
def oddNames : List String :=
  ["x", "a b", "1x", "x.y", "$z", "-q", "_", "é", "tmp.0", "1", "0", "42", "a\"b", "a\\b",
   "entry", "\t", "dé jà", "x-y", "z$", "%y", "@g", "!m", "a,b", "(", "😀"]

/-- The names of the values (by id) and blocks (by index) of a function. The numbered entities
listed in `implVals` and `implBlocks` take exactly the next free number, so that they can also be
printed without a name (the `implicit-names` property). -/
structure Naming where
  vals : Array Raw.Name
  blocks : Array Raw.Name
  implVals : List Nat := []
  implBlocks : List Nat := []
  deriving Repr, BEq, Inhabited

/-- Name every entity in text order: parameters, then each block's label, phis and instructions.
A numbered entity takes the next number, sometimes after a gap. -/
def genNaming (f : Func) : Gen Naming := do
  let mut vals : Array Raw.Name := Array.replicate f.idBound (.num 0)
  let mut blocks : Array Raw.Name := Array.replicate f.blocks.size (.num 0)
  let mut next := 0
  let mut used : List String := []
  let mut implVals := []
  let mut implBlocks := []
  let entities : List (Bool × Nat) :=
    f.params.map (fun (id, _) => (true, id)) ++ (0 :: f.order).flatMap fun b =>
      let blk := f.blocks.getD b default
      (false, b) :: (blk.phis.map (fun φ => (true, φ.id)) ++ blk.insts.map fun i => (true, i.id))
  for (isVal, k) in entities do
    let mode ← natIn 0 99
    let nm ← if mode < 35 then do
        let gap ← weighted (pure 0) [(17, pure 0), (3, natIn 1 3)]
        let n := next + gap
        next := n + 1
        if gap == 0 && (← chance 40) then
          if isVal then implVals := k :: implVals else implBlocks := k :: implBlocks
        pure (Raw.Name.num n)
      else if mode < 47 then do
        let s ← pickD "x" oddNames
        if used.contains s then pure (Raw.Name.named (if isVal then s!"v{k}" else s!"bb{k}"))
        else
          used := s :: used
          pure (Raw.Name.named s)
      else pure (Raw.Name.named (if isVal then s!"v{k}" else s!"bb{k}"))
    if isVal then vals := vals.set! k nm else blocks := blocks.set! k nm
  return { vals, blocks, implVals, implBlocks }

/-- Every entity named plainly (`%vN`, `%bbN`): the shrinker's simplest naming. -/
def Naming.plain (f : Func) : Naming :=
  { vals := (Array.range f.idBound).map (fun k => .named s!"v{k}"),
    blocks := (Array.range f.blocks.size).map (fun k => .named s!"bb{k}") }

/-! ## To the raw AST -/

def Lit.raw : Lit → Raw.Value
  | .int v => .int v
  | .bool b => .bool b
  | .poison => .poison
  | .undef => .undef

def Opnd.raw (nm : Naming) : Opnd → Raw.Value
  | .var id => .local (nm.vals.getD id (.num 0))
  | .lit l => l.raw

def ity (w : Nat) : Raw.Ty := .int w

/-- The name of an intrinsic at width `w`. -/
def intrName (name : String) (w : Nat) : String := s!"llvm.{name}.i{w}"

/-- The struct `{ iW, i1 }` of `*.with.overflow`. -/
def ovfTy (w : Nat) : Raw.Ty := .struct false [ity w, ity 1]

/-- The raw statements of an instruction: one, or a call and an `extractvalue` for `ovf` (whose
call result is named `%ovf.<id>`, a name the generator never uses otherwise). -/
def Inst.raw (nm : Naming) (i : Inst) : List (Raw.Stmt Raw.Inst) :=
  let v := Opnd.raw nm
  let res := some (nm.vals.getD i.id (.num 0))
  match i.op with
  | .intr name args imm =>
    let arg (t : Raw.Ty) (x : Raw.Value) : Raw.Arg := { ty := t, val := x }
    let call : Raw.Call :=
      { ty := ity i.w, callee := .global (.named (intrName name i.w)),
        args := args.map (arg (ity i.w) ∘ v) ++ (imm.map fun b => [arg (ity 1) (.bool b)]).getD [] }
    [{ result := res, op := .call .none {} call }]
  | .ovf name w field a b =>
    let aux : Raw.Name := .named s!"ovf.{i.id}"
    let arg (x : Raw.Value) : Raw.Arg := { ty := ity w, val := x }
    let call : Raw.Call :=
      { ty := ovfTy w, callee := .global (.named (intrName s!"{name}.with.overflow" w)),
        args := [arg (v a), arg (v b)] }
    [{ result := some aux, op := .call .none {} call },
     { result := res, op := .extractvalue ⟨ovfTy w, .local aux⟩ [field] }]
  | op => [{ result := res, op := match op with
      | .bin op fl a b => .bin op fl (ity i.w) (v a) (v b)
      | .icmp ss p w a b => .icmp ss p (ity w) (v a) (v b)
      | .select c a b => .select {} ⟨ity 1, v c⟩ ⟨ity i.w, v a⟩ ⟨ity i.w, v b⟩
      | .freeze a => .freeze ⟨ity i.w, v a⟩
      | .cast op fl src a =>
        let op' : Raw.CastOp := match op with
          | .trunc => .trunc | .zext => .zext | .sext => .sext | .ptrtoint => .ptrtoint
          | .ptrtoaddr => .ptrtoaddr | .inttoptr => .inttoptr | .bitcast => .bitcast
          | .addrspacecast => .addrspacecast
        .cast op' fl {} ⟨ity src, v a⟩ (ity i.w)
      | .intr .. | .ovf .. => .freeze ⟨ity i.w, .poison⟩ }]

def Func.toRaw (f : Func) (nm : Naming) (name : Raw.Name) : Raw.Function :=
  let bname (b : Nat) := nm.blocks.getD b (.num 0)
  let v := Opnd.raw nm
  let block (j : Nat) : Raw.Block :=
    let b := f.blocks.getD j default
    let phis := b.phis.map fun φ =>
      { result := some (nm.vals.getD φ.id (.num 0)),
        op := .phi {} (ity φ.w) (φ.inc.flatMap fun (p, o) =>
          List.replicate (f.mult p j) (v o, bname p)) : Raw.Stmt Raw.Inst }
    let term : Raw.Term := match b.term with
      | .ret a => .ret (some ⟨ity f.ret, v a⟩)
      | .br t => .br (bname t)
      | .condBr c t e => .condBr (v c) (bname t) (bname e)
      | .switch w c d cs => .switch ⟨ity w, v c⟩ (bname d) (cs.map fun (k, t) => (⟨ity w, .int k⟩, bname t))
    { label := bname j, insts := phis ++ b.insts.flatMap (Inst.raw nm), term := { op := term } }
  { name, retTy := ity f.ret,
    params := f.params.map fun (id, w) => { ty := ity w, name := some (nm.vals.getD id (.num 0)) },
    body := some ((0 :: f.order).map block) }

/-- `declare`s of the intrinsics the function calls, each once. -/
def Func.intrinsicDecls (f : Func) : List Raw.Function :=
  let sigs := f.blocks.toList.flatMap fun b => b.insts.filterMap fun i => match i.op with
    | .intr name args imm =>
      some (intrName name i.w, ity i.w, args.map (fun _ => ity i.w) ++ (imm.map fun _ => [ity 1]).getD [])
    | .ovf name w _ _ _ => some (intrName s!"{name}.with.overflow" w, ovfTy w, [ity w, ity w])
    | _ => none
  let names := (sigs.map (·.1)).eraseDups
  names.filterMap fun n => (sigs.find? (·.1 == n)).map fun (n, r, ps) =>
    { name := .named n, retTy := r, params := ps.map fun t => { ty := t } }

/-! ## Whole test modules -/

/-- The module header: present or not, and when present the values the elaborator accepts. -/
structure Header where
  sourceFilename : Option String := none
  dataLayout : Option String := none
  triple : Option String := none
  deriving Repr, BEq, Inhabited

/-- A generated test module: one function `@<fname>` and some integer globals, plus the arguments
and internal-oracle answers a run uses. -/
structure Case where
  f : Func
  nm : Naming
  fname : Raw.Name
  header : Header
  /-- `(name, isConstant, width, initialiser as written)`. -/
  globals : List (String × Bool × Nat × Int)
  /-- Argument residues, one per parameter. -/
  args : List Nat
  /-- Internal-oracle answers (position `k`; `0` beyond the list). -/
  oracle : List Nat
  deriving BEq, Inhabited

def Case.raw (c : Case) : Raw.Module :=
  { sourceFilename := c.header.sourceFilename, dataLayout := c.header.dataLayout,
    triple := c.header.triple,
    globals := c.globals.map fun (n, k, w, v) =>
      { name := .named n, isConstant := k, ty := ity w, init := some (.int v) },
    functions := c.f.intrinsicDecls ++ [c.f.toRaw c.nm c.fname] }

def Case.text (c : Case) : String := LLVM2Lean.Frontend.print c.raw

/-- The text with the entities of `implVals` and `implBlocks` unnamed: results and parameters
without `%N =`/`%N`, blocks without their `N:` line. The parser must number them back. -/
def Case.implicitText (c : Case) : String :=
  let r := c.raw
  let isImpl (n : Raw.Name) := (c.nm.implVals.map (c.nm.vals.getD · (.named ""))).contains n
  let unname {α : Type} (s : Raw.Stmt α) : Raw.Stmt α :=
    if s.result.any isImpl then { s with result := none } else s
  let r := { r with functions := r.functions.map fun f =>
    { f with
      params := f.params.map fun p => if p.name.any isImpl then { p with name := none } else p
      body := f.body.map (·.map fun b => { b with insts := b.insts.map unname }) } }
  let labels := c.nm.implBlocks.filterMap fun b => match c.nm.blocks.getD b (.named "") with
    | .num n => some s!"{n}:"
    | _ => none
  "\n".intercalate ((LLVM2Lean.Frontend.print r).splitOn "\n" |>.filter (!labels.contains ·))

instance : Repr Case where
  reprPrec c _ := s!"args {c.args}, oracle {c.oracle}\n" ++ c.text

def targetDataLayout : String :=
  "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

def genCase (size : Nat) : Gen Case := do
  let f ← genFunc size
  let nm ← genNaming f
  let fname ← weighted (pure (Raw.Name.named "f")) [(6, pure (.named "f")), (1, pure (.named "f g")),
    (1, pure (.named "main")), (1, pure (.num 0)), (1, pure (.named "é"))]
  let header : Header := {
    sourceFilename := ← (do if ← chance 30 then return some (← pick "t.c" ["a b.ll", "é\"\\"]) else return none),
    dataLayout := if ← chance 40 then some targetDataLayout else none,
    triple := if ← chance 40 then some "x86_64-unknown-linux-gnu" else none }
  let ng ← natIn 0 2
  let globals ← (List.range ng).mapM fun i => do
    let w ← progWidth
    return (s!"g{i}", ← chance 50, w, ← spell w (← bitsNat w))
  let args ← f.params.mapM fun (_, w) => bitsNat w
  let no ← natIn 0 16
  let oracle ← (List.range no).mapM fun _ => weighted (pure 0) [(2, pure 0), (2, natIn 1 7), (1, bitsNat 64)]
  return { f, nm, fname, header, globals, args, oracle }

instance : Arbitrary Case := ⟨do genCase (← Gen.getSize)⟩

/-! ## Shrinking

Shrinking keeps a case well-formed: an operand becomes the literal `0` (any width), a value no
one uses is removed (a numbered name then leaves a gap, which LLVM 23 accepts), globals, header,
odd names, arguments and oracle answers are dropped. The control-flow skeleton is kept. -/

/-- Rewrite the operands in a fixed traversal order, numbering them from `0`. -/
def Func.mapOpnds (f : Func) (g : Nat → Opnd → Opnd) : Func := Id.run do
  let mut k := 0
  let mut blocks := #[]
  for b in f.blocks do
    let mut phis := []
    for φ in b.phis do
      let mut inc := []
      for (p, o) in φ.inc do
        inc := inc ++ [(p, g k o)]
        k := k + 1
      phis := phis ++ [{ φ with inc }]
    let mut insts := []
    for i in b.insts do
      let (op, k') := match i.op with
        | .bin o fl a b => (Op.bin o fl (g k a) (g (k + 1) b), k + 2)
        | .icmp ss p w a b => (.icmp ss p w (g k a) (g (k + 1) b), k + 2)
        | .select c a b => (.select (g k c) (g (k + 1) a) (g (k + 2) b), k + 3)
        | .freeze a => (.freeze (g k a), k + 1)
        | .cast o fl s a => (.cast o fl s (g k a), k + 1)
        | .intr n args imm =>
          (.intr n (args.zipIdx.map fun (a, j) => g (k + j) a) imm, k + args.length)
        | .ovf n w fld a b => (.ovf n w fld (g k a) (g (k + 1) b), k + 2)
      k := k'
      insts := insts ++ [{ i with op }]
    let (term, k') := match b.term with
      | .ret a => (Term.ret (g k a), k + 1)
      | .br t => (.br t, k)
      | .condBr c t e => (.condBr (g k c) t e, k + 1)
      | .switch w c d cs => (.switch w (g k c) d cs, k + 1)
    k := k'
    blocks := blocks.push { phis, insts, term }
  return { f with blocks }

/-- The operands, in `mapOpnds` order. -/
def Func.opnds (f : Func) : Array Opnd := Id.run do
  let mut out := #[]
  for b in f.blocks do
    for φ in b.phis do for (_, o) in φ.inc do out := out.push o
    for i in b.insts do
      match i.op with
      | .bin _ _ a b | .icmp _ _ _ a b => out := (out.push a).push b
      | .select c a b => out := ((out.push c).push a).push b
      | .freeze a | .cast _ _ _ a => out := out.push a
      | .intr _ args _ => out := out ++ args.toArray
      | .ovf _ _ _ a b => out := (out.push a).push b
    match b.term with
    | .ret a | .condBr a .. | .switch _ a .. => out := out.push a
    | .br _ => pure ()
  return out

/-- Whether value `id` is used. -/
def Func.uses (f : Func) (id : Nat) : Bool := f.opnds.any (· == .var id)

/-- Remove the unused value `id` (a phi or an instruction). -/
def Func.removeVal (f : Func) (id : Nat) : Func :=
  { f with blocks := f.blocks.map fun b =>
      { b with phis := b.phis.filter (·.id != id), insts := b.insts.filter (·.id != id) } }

def Func.valIds (f : Func) : List Nat :=
  f.blocks.toList.flatMap fun b => b.phis.map (·.id) ++ b.insts.map (·.id)

instance : Shrinkable Case where
  shrink c :=
    let f := c.f
    let ops := f.opnds
    let zeroAt := (List.range ops.size).filterMap fun k =>
      if ops[k]! == .lit (.int 0) then none
      else some { c with f := f.mapOpnds fun i o => if i == k then .lit (.int 0) else o }
    let dead := f.valIds.filter (!f.uses ·) |>.map fun id => { c with f := f.removeVal id }
    let plain := Naming.plain f
    (if c.globals.isEmpty then [] else [{ c with globals := [] }]) ++
    (if c.header == {} then [] else [{ c with header := {} }]) ++
    (if c.nm == plain && c.fname == .named "f" then [] else [{ c with nm := plain, fname := .named "f" }]) ++
    dead ++ zeroAt ++
    (if c.args.all (· == 0) then [] else [{ c with args := c.args.map fun _ => 0 }]) ++
    (if c.oracle.isEmpty then [] else [{ c with oracle := [] }])

end Pbt.Prog
