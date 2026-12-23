import LLVM2Lean.Tests.IR.Concurrency.Bind.Letter
import LLVM2Lean.IR.Concurrency.Bind.UBAlways

/-!
# Tests of a request that fails on its records (`IR/Concurrency/Bind/UBAlways.lean`)

The theorem that a move at a load the records refuse is UB whatever its oracle
(`tprogG_load_check_ubAlways`), instantiated on the null load and the out-of-bounds load of the
letter-first tests (`nullM`, `oobM`, `LLVM2Lean/Tests/IR/Concurrency/Bind/Letter.lean`, which show it there
by evaluating the move with the oracle a variable):

* **A null load** (`null_load_ubAlways`): every configuration, at every guessing heap, module and
  thread, whose thread is at a non-volatile load from `ptr null` through address space 0, at a
  type with a layout. The null pointer fails the access check whatever the records
  (`checkIn_null`). `nullM_ubAlways` specialises it to `nullM`'s `main` at its load.
* **An out-of-bounds load from a global** (`oob_global_load_ubAlways`): the global's address in the
  thread's table points into a block that exists, is not freed nor hidden, and is too small.
  `oobM_ubAlways` specialises it to `oobM`'s `main`, whose load of an `i64` at `@g` reads past its
  four bytes.
* **A read-modify-write and a `byval` argument through `ptr null`**: a `cmpxchg` and an
  `atomicrmw` with integer constants as operands, in a thread whose activations are quiet
  (`null_cmpxchg_ubAlways`, `null_atomicrmw_ubAlways`), and the check of a `byval(i32) align 4`
  argument, UB at every oracle from every state (`null_byval_fails`).
* **The configurations of the letter-first tests** satisfy those hypotheses, checked by evaluation
  (`atNullLoad`, `atOobLoad`, the `#guard` lines); `null_always'` and `oob_always'` read the
  theorem off them. No proof evaluates a move: the oracle is a variable of the theorem.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.UBAlways

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Letter (nullM oobM progOf k₀Of poZ cfgAfter)

variable {w : Who}

/-- A configuration of the pool over the guessing heap. -/
abbrev GCfg (pick : Pick) :=
  Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret

/-- A thread of it. -/
abbrev GThr (pick : Pick) := Thr (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret

/-! ## A null load -/

/-- **The null pointer fails the access check, whatever the records.** -/
theorem checkIn_null (rd : Mem.Rd) (n a : Nat) (acc : Mem.Access) :
    Mem.checkIn rd Ptr.null n a acc = .error (.ub "null pointer dereference") := rfl

/-- **A non-volatile load from `ptr null` through address space 0, at a type with a layout, is UB
whatever its oracle**, in every configuration whose thread is at it (`tprogG_load_check_ubAlways`),
an `unordered` load in a module that spawns included. -/
theorem null_load_ubAlways {pick : Pick} {cfg : SemCfg} {m : Module} {po : POrc} {k : GCfg pick}
    {i : Tid} {th : GThr pick} {fr : FnFrame} {st : List CallFrame} {fn : Func} {b : Block}
    {t : Ty} {al : Nat} {md : ValMd} {ao : Option Atomic}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.load t (.const (.null 0)) al false md ao {}))
    (ht : t.storable = true) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_load_check_ubAlways pick hk hs hfn hb hi (OpdAt.null _ _ _)
    (Mem.spaceCheckIn_generic _ _) ht (checkIn_null _ _ _ _) rfl

/-- **`nullM`'s `main` at its load is UB whatever its oracle**, at every guessing heap,
configuration and thread. -/
theorem nullM_ubAlways {pick : Pick} {cfg : SemCfg} {po : POrc} {k : GCfg pick} {i : Tid}
    {th : GThr pick} {fr : FnFrame} {st : List CallFrame} (hk : k.get i = some th)
    (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfr : fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 0) :
    UBAlways (tprogG (H := GMem pick) cfg nullM) po k i := by
  obtain ⟨h1, h2, h3⟩ := hfr
  exact null_load_ubAlways hk hs (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl) rfl

/-! ## An out-of-bounds load from a global -/

/-- **A load from a global whose block is too small is UB whatever its oracle**: the global's
address `q` in the thread's table points into a block that exists, is neither freed nor hidden,
and ends before the load does (`tprogG_load_check_ubAlways`). -/
theorem oob_global_load_ubAlways {pick : Pick} {cfg : SemCfg} {m : Module} {po : POrc}
    {k : GCfg pick} {i : Tid} {th : GThr pick} {fr : FnFrame} {st : List CallFrame} {fn : Func}
    {b : Block} {t : Ty} {g : GlobalId} {as : AddrSpace} {al : Nat} {md : ValMd}
    {ao : Option Atomic} {q : Ptr} {km : BlockMeta}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.load t (.const (.global g as)) al false md ao {}))
    (ht : t.storable = true)
    (hg : (k.stateOf (tprogG cfg m) th).addrs.globals[g]? = some q)
    (hm : (k.stateOf (tprogG cfg m) th).mem.mem.rd q.blk = some km) (h0 : q.blk ≠ 0)
    (hl : km.live ≠ .freed) (hh : km.hidden = false) (hsz : km.size < q.off.toNat + t.storeSize)
    (hn : t.storeSize ≠ 0 := by decide) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_load_check_ubAlways pick hk hs hfn hb hi (OpdAt.global _ _ hg)
    (Mem.spaceCheckIn_generic _ _) ht (e := .ub "out-of-bounds access")
    (by simp [Mem.checkIn, h0, hm, hl, hh, hsz, hn]) rfl

/-- **`oobM`'s `main` at its load is UB whatever its oracle**: an `i64` at `@g`, whose block, when
alive and of four bytes, ends before it. -/
theorem oobM_ubAlways {pick : Pick} {cfg : SemCfg} {po : POrc} {k : GCfg pick} {i : Tid}
    {th : GThr pick} {fr : FnFrame} {st : List CallFrame} {q : Ptr} {km : BlockMeta}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfr : fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 0)
    (hg : (k.stateOf (tprogG cfg oobM) th).addrs.globals[0]? = some q)
    (hm : (k.stateOf (tprogG cfg oobM) th).mem.mem.rd q.blk = some km) (h0 : q.blk ≠ 0)
    (hl : km.live = .alive) (hh : km.hidden = false) (hsz : km.size = 4) (hoff : q.off = 0) :
    UBAlways (tprogG (H := GMem pick) cfg oobM) po k i := by
  obtain ⟨h1, h2, h3⟩ := hfr
  exact oob_global_load_ubAlways hk hs (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl) rfl
    hg hm h0 (by rw [hl]; decide) hh (by rw [hsz, hoff]; decide)

/-! ## A read-modify-write and a `byval` argument through `ptr null` -/

/-- **The null pointer fails a read-modify-write's records check, whatever the records.** -/
theorem rmwCheckIn_null (rd : Mem.Rd) (t : Ty) (a : Nat) :
    Mem.rmwCheckIn rd t (.val Ptr.null) a = .error (.ub "null pointer dereference") := rfl

/-- **A non-volatile `cmpxchg` on `ptr null`, with integer constants as its operands, is UB
whatever its oracle**, weak or not (`tprogG_cmpxchg_ubAlways`), when no live activation of the
thread tracks accesses. -/
theorem null_cmpxchg_ubAlways {pick : Pick} {cfg : SemCfg} {m : Module} {po : POrc}
    {k : GCfg pick} {i : Tid} {th : GThr pick} {fr : FnFrame} {st : List CallFrame} {fn : Func}
    {b : Block} {w : Nat} {x y : BitVec w} {al : Nat} {weak : Bool} {so fo : AtomicOrd}
    {sc : SyncScope} (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.cmpxchg (.int w) (.const (.null 0)) (.const (.int w x))
      (.const (.int w y)) al weak false so fo sc))
    (hq : (k.stateOf (tprogG cfg m) th).acts.all (·.quiet) = true) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_cmpxchg_ubAlways pick hk hs hfn hb hi (OpdAt.null _ _ _) (OpdAt.int _ _ _ _)
    (OpdAt.int _ _ _ _) hq (rmwCheckIn_null _ _ _) rfl

/-- **So is an `atomicrmw` on `ptr null`**, whatever its operation. -/
theorem null_atomicrmw_ubAlways {pick : Pick} {cfg : SemCfg} {m : Module} {po : POrc}
    {k : GCfg pick} {i : Tid} {th : GThr pick} {fr : FnFrame} {st : List CallFrame} {fn : Func}
    {b : Block} {rop : RmwOp} {t : Ty} {w : Nat} {x : BitVec w} {al : Nat} {ao : Atomic}
    (hk : k.get i = some th) (hs : th.status = .run (.mach (.exec (.fn fr) st)))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.atomicrmw rop t (.const (.null 0)) (.const (.int w x)) al false
      ao))
    (hq : (k.stateOf (tprogG cfg m) th).acts.all (·.quiet) = true) :
    UBAlways (tprogG (H := GMem pick) cfg m) po k i :=
  tprogG_atomicrmw_ubAlways pick hk hs hfn hb hi (OpdAt.null _ _ _) (OpdAt.int _ _ _ _) hq
    (rmwCheckIn_null _ _ _) rfl

/-- The sources of a `byval(i32) align 4` argument. -/
def byvalI32 : List ParamAttrs := [{ byval := some (.int 32), align := some 4 }]

/-- **The ABI step of a `byval(i32) align 4` argument `ptr null` is UB at every oracle**, from
every state over the guessing heap (`checkAbi_byval_fails`). -/
theorem null_byval_fails (pick : Pick) (what : String) (o : Orc) (s : StG (GMem pick)) :
    UBOr (checkAbi what byvalI32 (.ptr (.val Ptr.null)) : MG (GMem pick) ArgPre) o s
      fun _ _ => False :=
  checkAbi_byval_fails pick (ty := .int 32) rfl (by decide) o
    (s₀ := s) (e := .ub "null pointer dereference") rfl rfl s
    (ReqKeeps.refl s)

/-! ## The configurations of the letter-first tests -/

/-- Whether thread `.root` of `k` runs `main`'s first instruction (function `0`, block `0`). -/
def atMain0 {pick : Pick} (k : GCfg pick) : Bool :=
  match k.get .root with
  | some th =>
    match th.status with
    | .run (.mach (.exec (.fn fr) _)) => fr.fn == 0 && fr.blk == 0 && fr.pc == 0
    | _ => false
  | none => false

/-- **`main` of `nullM` at its load**, checked on a configuration. -/
def atNullLoad (k : GCfg pickSC) : Bool := atMain0 k

/-- **`main` of `oobM` at its load, `@g`'s block alive and of four bytes**, checked on a
configuration. -/
def atOobLoad (k : GCfg pickSC) : Bool :=
  atMain0 k &&
    match k.get .root with
    | some th =>
      let s := k.stateOf (progOf oobM) th
      match s.addrs.globals[0]? with
      | some q =>
        match s.mem.mem.rd q.blk with
        | some km => q.blk != 0 && km.live == .alive && !km.hidden && km.size == 4 && q.off == 0
        | none => false
      | none => false
    | none => false

-- The configurations after two steps, where `main` is at its load (`null_always`, `oob_always`).
#guard atNullLoad (cfgAfter nullM poZ (k₀Of nullM) 2)
#guard atOobLoad (cfgAfter oobM poZ (k₀Of oobM) 2)

theorem atMain0_spec {pick : Pick} {k : GCfg pick} (h : atMain0 k = true) :
    ∃ th fr st, k.get .root = some th ∧ th.status = .run (.mach (.exec (.fn fr) st)) ∧
      (fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 0) := by
  unfold atMain0 at h
  split at h
  · rename_i th hth
    split at h
    · rename_i fr st hst
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨th, fr, st, hth, hst, h.1.1, h.1.2, h.2⟩
    · cases h
  · cases h

/-- **A configuration where `nullM`'s `main` is at its load is UB whatever its oracle**: the
theorem read off the check (`atNullLoad`), which the `#guard` above evaluates on the configuration
of `null_always`. -/
theorem null_always' {po : POrc} {k : GCfg pickSC} (h : atNullLoad k = true) :
    UBAlways (progOf nullM) po k .root := by
  obtain ⟨th, fr, st, hk, hs, hfr⟩ := atMain0_spec h
  exact nullM_ubAlways hk hs hfr

/-- **So is one where `oobM`'s `main` is at its load, `@g`'s block alive and of four bytes**
(`atOobLoad`, evaluated by the `#guard` above on the configuration of `oob_always`). -/
theorem oob_always' {po : POrc} {k : GCfg pickSC} (h : atOobLoad k = true) :
    UBAlways (progOf oobM) po k .root := by
  unfold atOobLoad at h
  rw [Bool.and_eq_true] at h
  obtain ⟨th, fr, st, hk, hs, hfr⟩ := atMain0_spec h.1
  have h2 := h.2
  rw [hk] at h2
  dsimp only at h2
  split at h2
  · rename_i q hq
    split at h2
    · rename_i km hkm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true'] at h2
      obtain ⟨⟨⟨⟨h0, hl⟩, hh⟩, hsz⟩, hoff⟩ := h2
      exact oobM_ubAlways hk hs hfr hq hkm h0 hl hh hsz hoff
    · cases h2
  · cases h2

end LLVM2Lean.Tests.IR.Concurrency.Bind.UBAlways
