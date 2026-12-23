import LLVM2Lean.IR.Spec.MemModel.Policy

/-!
# Tests for `LLVM2Lean.IR.Spec.MemModel.Policy`: LLVM's access policy

* **Exact `noalias`, both modes**: an activation with a `noalias` shadow on its parameter's block
  (`SemCfg.noaliasExact`) lets a store through the parameter pass, then refuses a read of the same
  byte through another pointer; with no shadow (the mode off) the policy lets both pass. The
  refusal is LangRef's: a byte modified and accessed both through the parameter and not
  (`naAccess`).
* **`readonly`**: a store through a `readonly` parameter is refused, a load passes.
* **The sites are the policy**: the effect check on a state is the observed policy step, run for
  run (`checkEffect_eq_policy`), here on a concrete state.
* **The mode enters through the state**: `bindRoots` of a `noalias` argument gives its parameter a
  `noalias` shadow under `SemCfg.noaliasExact` and none without it, and the policy then refuses
  the second access only in exact mode.
* **The fast path** passes every access unchanged (`pol_access_free`), so a store on it is a
  policed store whose policy state stays on the fast path (`LTriple.policedStore`).
* **Stores that change the policy state**, off the fast path: a store that marks an
  `initializes` shadow (`push`'s `%next`, `LLVM2Lean/Tests/Bench/B2/ListLen.lean`) and one that writes an
  exact `noalias` shadow are policed stores (`LTriple.policedStore`), the second also a row
  instance (`LTriple.checkEffect_policed`). At a block that does not exist the check answers the
  state unchanged, which is why `policedStore` asks its hypothesis at the block's fixed fields.
* **An atomic write** (`atomicWrite`) to an unmarked `initializes` byte is UB, where the plain
  write's check passes and marks it; the semantics' `checkAtomicWrite` and the policy step agree
  on a concrete state.
* **The store-back read** (`storeBack`) of a `readnone` parameter's block answers every byte
  poison where the access check is UB; with no byte it answers none; the semantics'
  `storeBackRead` and the policy step agree on a concrete state.
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Policy

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel LLVM2Lean.IR.MemInst MProp

/-- The fixed fields of a global block of 8 bytes. -/
def fx : Fixed := { size := 8, align := 8, addr := 64, kind := .global }

/-- An activation (id 1) whose parameter 0 points into block 5, with a `noalias` shadow when
`exact` (the mode on). -/
def actNa (exact : Bool) : Act :=
  { id := 1, params := [{ idx := 0, blk := 5, noalias := exact }] }

/-- The policy state with that activation, pointers tagged. -/
def psNa (exact : Bool) : PolSt := { acts := [actNa exact], nextAct := 2, tagged := true }

/-- A store of one byte at offset 0 of block 5 through the parameter, then a load of the same byte
through a pointer not based on it: the second verdict. -/
def storeThenOther (exact : Bool) : Except Outcome (PolSt × Option (Fixed × List Nat)) :=
  match pol (psNa exact) (some fx) (.check 5 0 [[.arg 1 0]] 1 true true) with
  | .ok (p, _) => pol p (some fx) (.check 5 0 [[]] 1 false true)
  | .error e => .error e

/-- Whether a verdict is undefined behaviour. -/
def isUb {β : Type} : Except Outcome β → Bool
  | .error (.ub _) => true
  | _ => false

-- exact mode: the store through the parameter passes, the other pointer's read is refused
#guard !isUb (pol (psNa true) (some fx) (.check 5 0 [[.arg 1 0]] 1 true true))
#guard isUb (storeThenOther true)
-- the mode off: no shadow, both pass
#guard !isUb (storeThenOther false)
-- a read and a write through the other pointer alone never break `noalias`
#guard !isUb (match pol (psNa true) (some fx) (.check 5 0 [[]] 1 true true) with
  | .ok (p, _) => pol p (some fx) (.check 5 0 [[]] 1 false true)
  | .error e => .error e)

/-- A `readonly` parameter 0 into block 5. -/
def psRo : PolSt :=
  { acts := [{ id := 1, params := [{ idx := 0, blk := 5, readonly := true }] }], nextAct := 2,
    tagged := true }

#guard isUb (pol psRo (some fx) (.check 5 0 [[.arg 1 0]] 4 true true))
#guard !isUb (pol psRo (some fx) (.check 5 0 [[.arg 1 0]] 4 false true))
-- a block that does not exist is left to the access itself
#guard (match pol psRo none (.check 5 0 [[.arg 1 0]] 4 false true) with
  | .ok (_, none) => true | _ => false)

/-! ## The mode enters through the state (`bindRoots`) -/

/-- A state whose running activation (pushed, no roots yet) is the only one. -/
def s₀ : St := { mem := Mem.empty, acts := [{}] }

/-- `bindRoots` of one `noalias` pointer argument into block 5, in mode `exact`: the argument it
gives the callee and the policy state after. -/
def bound (exact : Bool) : Option (Ptr × PolSt) :=
  match (bindRoots { noaliasExact := exact } {} [{ noalias := true }] [.ptr (.val ⟨5, 0, []⟩)] :
      M (List Val)).run Orc.zero s₀ with
  | .ret _ (.ok [.ptr (.val q)], s) => some (q, polA.get s)
  | _ => none

/-- A store of one byte through the bound argument, then a read of it through a pointer not based
on it: whether the second verdict is UB. -/
def boundStoreThenOther (exact : Bool) : Bool :=
  match bound exact with
  | some (q, p) =>
    match pol p (some fx) (.check 5 0 [q.tags] 1 true true) with
    | .ok (p', _) => isUb (pol p' (some fx) (.check 5 0 [[]] 1 false true))
    | .error _ => false
  | none => false

-- exact mode: the parameter has a `noalias` shadow, and the read through the other pointer is UB
#guard (match bound true with
  | some (_, p) => p.acts.any (·.params.any (·.noalias)) | none => false)
#guard boundStoreThenOther true
-- the mode off: `noalias` alone makes no root, so no shadow, and both accesses pass
#guard (match bound false with
  | some (q, p) => q.tags.isEmpty && p.acts.all (·.params.isEmpty) | none => false)
#guard !boundStoreThenOther false

/-! ## The site is the policy, on a concrete state -/

/-- A memory with one global block of 8 bytes (block 1). -/
def m₁ : Mem :=
  match Mem.empty.alloc 8 8 .global .alive 0 with
  | .ok (_, m) => m
  | .error _ => Mem.empty

/-- A store through a `readonly` parameter of the running activation, into block 1. -/
def sRo : St :=
  { mem := m₁, acts := [{ id := 1, params := [{ idx := 0, blk := 1, readonly := true }] }],
    nextAct := 2, tagged := true }

/-- The pointer of parameter 0 into block 1. -/
def pRo : PPtr := .val ⟨1, 0, [.arg 1 0]⟩

#guard (match (checkEffect pRo 4 true : M (List Nat)).run Orc.zero sRo with
  | .ret _ (.error (.ub _), _) => true | _ => false)
#guard (match (policyStepObs stL id polA id obs pol (.access pRo 4 true) : M (List Nat)).run
    Orc.zero sRo with
  | .ret _ (.error (.ub _), _) => true | _ => false)

example : (checkEffect pRo 4 true : M (List Nat)) =
    policyStepObs stL id polA id obs pol (.access pRo 4 true) :=
  checkEffect_eq_policy pRo 4 true

/-! ## The fast path: a policed store -/

/-- **A store on the fast path is a policed store**, the policy state staying on the fast path:
the effect check then the store, from the store's local spec and the fast path alone. -/
theorem store_fast (t : Ty) (r : Ptr) (v : Val) (a : Nat) (ht : t.storable = true)
    (hv : t.admits v = true) (q : Perm) (f : BlockId × Nat → Option Byte)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (checkEffect (.val r) t.storeSize true >>= fun _ =>
        (memOp stL id (Op.store {} t (.val r) v a) : M Unit))
      (fun _ s _ res => ((polA.get s).accessFree = true ∧
          AccessOK (glob (stL.get s)) r t.storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf r.blk = some k → True) ∧
        blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive res)
      (fun _ _ s _ res => ((polA.get s).accessFree = true ∧
          AccessOK (glob (stL.get s)) r t.storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf r.blk = some k → True) ∧
        blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
          (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive res) QE D :=
  LTriple.policedStore (Inv := fun p => p.accessFree = true)
    (Inv' := fun p => p.accessFree = true) (K := fun _ => True) ht hv q f
    (fun p _ hp _ => ⟨p, [], hp, pol_access_free hp _ _ _ _⟩)

/-! ## Stores that change the policy state, off the fast path -/

/-- The fixed fields of a global block of 16 bytes. -/
def fx16 : Fixed := { size := 16, align := 8, addr := 64, kind := .global }

/-- An activation (id 1) whose parameter 1 points into block `b` with `initializes((8, 16))`
(`push`'s `%n`, `LLVM2Lean/Tests/Bench/B2/ListLen.lean`), the bytes `marked` initialized so far. -/
def actInit (b : BlockId) (marked : List (Nat × Nat)) : Act :=
  { id := 1, params := [{ idx := 1, blk := b, inits := [(8, 8)], marked }] }

/-- The policy state with that activation over block 5, pointers tagged. -/
def psInit (marked : List (Nat × Nat)) : PolSt :=
  { acts := [actInit 5 marked], nextAct := 2, tagged := true }

/-- `%next`: offset 8 of block 5, based on parameter 1. -/
def rNext : Ptr := ⟨5, 8, [.arg 1 1]⟩

-- the store marks the bytes `[8, 16)`: the policy state changes
#guard (match pol (psInit []) (some fx16) (.access (.val rNext) 8 true) with
  | .ok (p, d) => p.acts == (psInit [(8, 16)]).acts && d.isEmpty | .error _ => false)
-- at a block that does not exist the check answers the state unchanged
#guard (match pol (psInit []) none (.access (.val rNext) 8 true) with
  | .ok (p, d) => p.acts == (psInit []).acts && d.isEmpty | .error _ => false)

/-- **A store that marks an `initializes` shadow is a policed store**: `push`'s
`store ptr %0, ptr %next`, here at `i64`; the policy state goes from nothing marked to `[8, 16)`
marked. -/
theorem store_initializes (v : Val) (hv : (Ty.int 64).admits v = true) (a : Nat) (q : Perm)
    (f : BlockId × Nat → Option Byte)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (checkEffect (.val rNext) (Ty.int 64).storeSize true >>= fun _ =>
        (memOp stL id (Op.store {} (.int 64) (.val rNext) v a) : M Unit))
      (fun _ s _ res => (polA.get s = psInit [] ∧
          AccessOK (glob (stL.get s)) rNext (Ty.int 64).storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf rNext.blk = some k → k = fx16) ∧
        blockPt (cellsIn rNext.blk rNext.off.toNat (Ty.int 64).storeSize) Perm.full f rNext.blk q
          .alive res)
      (fun _ _ s _ res => (polA.get s = psInit [(8, 16)] ∧
          AccessOK (glob (stL.get s)) rNext (Ty.int 64).storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf rNext.blk = some k → k = fx16) ∧
        blockPt (cellsIn rNext.blk rNext.off.toNat (Ty.int 64).storeSize) Perm.full
          (fun l => (encode (.int 64) v)[l.2 - rNext.off.toNat]?) rNext.blk q .alive res) QE D :=
  LTriple.policedStore (Inv := (· = psInit [])) (Inv' := (· = psInit [(8, 16)]))
    (K := (· = fx16)) rfl hv q f
    (fun _ _ hp hk => ⟨_, [], rfl, by subst hp hk; rfl⟩)

/-- The pointer of parameter 0 into block 5, offset 0, based on it. -/
def rNa : Ptr := ⟨5, 0, [.arg 1 0]⟩

/-- `psNa true` after a store of byte 0 through the parameter: the byte's `noalias` shadow says
modified through the parameter (`naAccess`). -/
def psNaW : PolSt :=
  { psNa true with
    acts := [{ actNa true with
      params := [{ idx := 0, blk := 5, noalias := true, na := [(0, ⟨true, false, true⟩)] }] }] }

#guard (match pol (psNa true) (some fx) (.access (.val rNa) 1 true) with
  | .ok (p, d) => p.acts == psNaW.acts && d.isEmpty | .error _ => false)
#guard psNaW.acts != (psNa true).acts

/-- **A store that writes an exact `noalias` shadow is a policed store**. -/
theorem store_noalias (v : Val) (hv : (Ty.int 8).admits v = true) (a : Nat) (q : Perm)
    (f : BlockId × Nat → Option Byte)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (checkEffect (.val rNa) (Ty.int 8).storeSize true >>= fun _ =>
        (memOp stL id (Op.store {} (.int 8) (.val rNa) v a) : M Unit))
      (fun _ s _ res => (polA.get s = psNa true ∧
          AccessOK (glob (stL.get s)) rNa (Ty.int 8).storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf rNa.blk = some k → k = fx) ∧
        blockPt (cellsIn rNa.blk rNa.off.toNat (Ty.int 8).storeSize) Perm.full f rNa.blk q .alive
          res)
      (fun _ _ s _ res => (polA.get s = psNaW ∧
          AccessOK (glob (stL.get s)) rNa (Ty.int 8).storeSize a .write ∧
          ∀ k, (glob (stL.get s)).fixedOf rNa.blk = some k → k = fx) ∧
        blockPt (cellsIn rNa.blk rNa.off.toNat (Ty.int 8).storeSize) Perm.full
          (fun l => (encode (.int 8) v)[l.2 - rNa.off.toNat]?) rNa.blk q .alive res) QE D :=
  LTriple.policedStore (Inv := (· = psNa true)) (Inv' := (· = psNaW)) (K := (· = fx)) rfl hv q f
    (fun _ _ hp hk => ⟨_, [], rfl, by subst hp hk; rfl⟩)

/-- **The row itself off the fast path**: the same store through `LTriple.checkEffect_policed`,
the block's fixed fields in the global fact. -/
theorem store_noalias_row (v : Val) (hv : (Ty.int 8).admits v = true) (a : Nat) (q : Perm)
    (f : BlockId × Nat → Option Byte)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (checkEffect (.val rNa) (Ty.int 8).storeSize true >>= fun _ =>
        (memOp stL id (Op.store {} (.int 8) (.val rNa) v a) : M Unit))
      (fun _ s _ res => (polA.get s = psNa true ∧ ((glob (stL.get s)).fixedOf 5 = some fx ∧
          AccessOK (glob (stL.get s)) rNa (Ty.int 8).storeSize a .write)) ∧
        blockPt (cellsIn rNa.blk rNa.off.toNat (Ty.int 8).storeSize) Perm.full f rNa.blk q .alive
          res)
      (fun _ _ s _ res => (polA.get s = psNaW ∧ ((glob (stL.get s)).fixedOf 5 = some fx ∧
          AccessOK (glob (stL.get s)) rNa (Ty.int 8).storeSize a .write)) ∧
        blockPt (cellsIn rNa.blk rNa.off.toNat (Ty.int 8).storeSize) Perm.full
          (fun l => (encode (.int 8) v)[l.2 - rNa.off.toNat]?) rNa.blk q .alive res) QE D :=
  LTriple.checkEffect_policed (p := psNa true) (p' := psNaW) (d := [])
    (φ := fun g => g.fixedOf 5 = some fx ∧ AccessOK g rNa (Ty.int 8).storeSize a .write)
    (ψ := fun _ g => g.fixedOf 5 = some fx ∧ AccessOK g rNa (Ty.int 8).storeSize a .write)
    (fun g h => by
      show pol _ (g.fixedOf 5) _ = _
      rw [h.1]
      rfl)
    (fun _ => Op.store {} (.int 8) (.val rNa) v a) (store_localG (.int 8) rNa v a rfl hv q f)
    (fun _ h => h.2) (fun _ _ _ h hg => hg ▸ h) (fun _ he => he.elim)

/-! ## An atomic write to an `initializes` byte -/

-- the atomic write to the unmarked bytes `[8, 16)` is UB; the plain write's check passes
#guard isUb (pol (psInit []) (some fx16) (.atomicWrite (.val rNext) 8))
#guard !isUb (pol (psInit []) (some fx16) (.access (.val rNext) 8 true))
-- once a plain store marked them, the atomic write passes
#guard !isUb (pol (psInit [(8, 16)]) (some fx16) (.atomicWrite (.val rNext) 8))

/-- A memory with one global block of 16 bytes (block 1). -/
def m₁₆ : Mem :=
  match Mem.empty.alloc 16 8 .global .alive 0 with
  | .ok (_, m) => m
  | .error _ => Mem.empty

/-- The `initializes` activation over block 1, nothing marked. -/
def sInit : St := { mem := m₁₆, acts := [actInit 1 []], nextAct := 2, tagged := true }

/-- `%next` into block 1. -/
def pNext : PPtr := .val ⟨1, 8, [.arg 1 1]⟩

#guard (match (checkAtomicWrite pNext 8 : M (List Nat × Option InitPz)).run Orc.zero sInit with
  | .ret _ (.error (.ub _), _) => true | _ => false)
#guard (match (policyStepObs stL id polA id obs pol (.atomicWrite pNext 8) :
    M (List Nat × Option InitPz)).run Orc.zero sInit with
  | .ret _ (.error (.ub _), _) => true | _ => false)

/-! ## The store-back read -/

/-- A `readnone` parameter 0 into block 5. -/
def psRn : PolSt :=
  { acts := [{ id := 1, params := [{ idx := 0, blk := 5, readnone := true }] }], nextAct := 2,
    tagged := true }

-- a refused read: every byte stored back poison, not UB; the access check itself is UB
#guard (match pol psRn (some fx) (.storeBack rNa 4) with
  | .ok (_, d) => d == [0, 1, 2, 3] | .error _ => false)
#guard isUb (pol psRn (some fx) (.access (.val rNa) 4 false))
-- no byte: nothing
#guard (match pol psRn (some fx) (.storeBack rNa 0) with
  | .ok (_, d) => d.isEmpty | .error _ => false)
-- a read the activations let pass (`readonly`): the read's mask, here empty
#guard (match pol psRo (some fx) (.storeBack rNa 4) with
  | .ok (_, d) => d.isEmpty | .error _ => false)

/-- The `readnone` activation over block 1. -/
def sRn : St :=
  { mem := m₁, acts := [{ id := 1, params := [{ idx := 0, blk := 1, readnone := true }] }],
    nextAct := 2, tagged := true }

#guard (match (storeBackRead ⟨1, 0, [.arg 1 0]⟩ 4 : M (List Nat)).run Orc.zero sRn with
  | .ret _ (.ok d, _) => d == [0, 1, 2, 3] | _ => false)
#guard (match (policyStepObs stL id polA id obs pol (.storeBack ⟨1, 0, [.arg 1 0]⟩ 4) :
    M (List Nat)).run Orc.zero sRn with
  | .ret _ (.ok d, _) => d == [0, 1, 2, 3] | _ => false)

end LLVM2Lean.Tests.IR.Logic.MemModel.Policy
