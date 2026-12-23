import LLVM2Lean.IR.Sem.Run
import FVM.Core.Logic.Contracts
import Std.Tactic.Do

/-!
# Per-instruction specifications (docs: program logic, "Specifications and vcgen")

`@[spec]` lemmas that let `vcgen` walk `Inst.exec ρ i` on a literal instruction `i` with no
`simp only` pre-pass. Most specs are **transformer style**: the precondition is the `wp` of a
smaller program built from `pure`, `throw`, `bind`, `if` and `match`, which `vcgen` decomposes
natively (one goal per branch), so side conditions surface exactly where the semantics can fail;
the others are ∀-specs (`freeze`, `load`) or state a side condition as a VC (`ptrtoint`):

* `bin` (`Spec.binOp_int`): the `if` on `IBinOp.ubDec`, whose UB branch is the instruction's UB
  side condition; on defined operands without flags the higher-priority `Spec.binOp_<op>_val` give
  `.val` of the `BitVec` term (and, for `udiv`/`urem`/`sdiv`/`srem`, the UB `if` in arithmetic
  form: `y = 0` for `udiv`/`urem`, `y = 0 ∨ x = INT_MIN ∧ y = -1` for `sdiv`/`srem`); on vectors
  (`Spec.binOp_vec`, `Spec.runLanes`) the `if` on `IBinOp.ubDecLanes`, UB when a lane is;
* `icmp`, integer casts, `select` on an `i1`: no side condition, the value as a term
  (`Spec.icmpVal_val`, `Spec.castVal_*_val` on defined operands);
* `ptrtoint` (`Spec.castVal_ptrtoint`): the VC that the block has an address that may be read
  (not `unnamed_addr`, not a label) and that no live activation forbids capturing it
  (`StG.addrCaptureBarred`), the address as a term, the block escaped (`StG.expose`);
* the integer intrinsics `llvm.smax` and friends, `llvm.abs`, `ctlz`, `cttz`, `ctpop`, `bswap`,
  `bitreverse` (`Spec.exec_smax`, `Spec.exec_abs`, …): the lane-wise value;
* constants: integers, `undef`/`poison` at an integer type, `null`, a global's address
  (`Spec.const_global`), a constant `getelementptr` (`Spec.const_gep`);
* `freeze` (`Spec.freezeVal_int`): a **∀-spec** over the internal oracle's answer, an internal
  choice (docs: program logic, "Specifications and vcgen");
* `load iN` (`Spec.loadIntM`): `∀ x, Mem.loadU … = .ok (.int w x) → continuation`, so the next
  instruction sees an integer constructor and the memory laws (`Mem.load_store_same`, …) pin `x`
  in the VC; `store` (`Spec.memWriteM`): the memory's `Mem.store`, split into the new memory and
  the UB branch; `alloca` through `allocaStep` (`Spec/Block.lean`): the oracle's address choice,
  the stack charge (`Mem.charge`), then `Mem.alloca`; `getelementptr` (`Spec.exec_gep`): base and
  indices, then `gep`;
* boundary attributes (`Spec.checkAttrs_int`): on `plain` attributes, the `noundef` check only.

Operand reads (`Spec.opd_loc`) are a `match` on `ρ[lvl]?`; with the environment a literal array,
the LLVM simplification set (`Spec/Tactic.lean`) resolves the lookup, closes the `none` branch and
substitutes the value, so a read costs no VC.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

/-! ## `wp` on `M`, read off the run -/

section WP
variable {α : Type}

theorem M.wp_pure (a : α) (Q : α → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)
    (o : Orc) (s : St) (h : List Event) : wp (pure a : M α) Q E o s h = Q a o s h := by
  obtain ⟨EU, D⟩ := E
  rw [SemM.wp_eq]; simp

theorem M.wp_throw (e : Outcome) (Q : α → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)
    (o : Orc) (s : St) (h : List Event) : wp (throw e : M α) Q E o s h = E.1 e s h := by
  obtain ⟨EU, D⟩ := E
  rw [SemM.wp_eq]; simp

/-- A program equal to `y` has `y`'s `wp` as a precondition: the shape of every transformer-style
spec below (the Core's `FVM.triple_of_eq` at `M`). -/
theorem triple_of_eq {x y : M α} (h : x = y) (Q : α → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : Triple x (wp y Q E) Q E :=
  FVM.triple_of_eq h Q E

/-- A spec read off an equation and the `wp` of the right-hand side (the Core's
`FVM.triple_of_eq_wp` at `M`). -/
theorem triple_of_eq_wp {x y : M α} (h : x = y) {P : SemM.Assn St Event} {Q : α → SemM.Assn St Event}
    {E : SemM.EPost Outcome St Event} (hy : ∀ o s h, P o s h → wp y Q E o s h) : Triple x P Q E :=
  FVM.triple_of_eq_wp h hy

end WP

/-! ## Effects of `M` -/

section Effects
variable {α : Type} (Q : α → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

@[spec] theorem Spec.throwM (e : Outcome) :
    Triple (throw e : M α) (fun _ s h => E.1 e s h) Q E :=
  ⟨fun o s h hq => (M.wp_throw e Q E o s h).symm ▸ hq⟩

@[spec] theorem Spec.throwIllFormedM (what : String) :
    Triple (throwIllFormed what : M α) (fun _ s h => E.1 (.illFormed what) s h) Q E :=
  Spec.throwM Q E _

@[spec] theorem Spec.ubM (why : String) :
    Triple (ub why : M α) (fun _ s h => E.1 (.ub why) s h) Q E :=
  Spec.throwM Q E _

@[spec] theorem Spec.unsupportedM (what : String) :
    Triple (unsupported what : M α) (fun _ s h => E.1 (.unsupported what) s h) Q E :=
  Spec.throwM Q E _

@[spec] theorem Spec.throwTheM (e : Outcome) :
    Triple (throwThe Outcome e : M α) (fun _ s h => E.1 e s h) Q E :=
  Spec.throwM Q E e

/-- An `Except` result in `M`: `vcgen` splits the `match` into the success and the outcome. -/
@[spec] theorem Spec.liftExceptM (r : Except Outcome α) :
    Triple (liftExcept r)
      (wp (match r with | .ok a => pure a | .error e => throw e : M α) Q E) Q E :=
  triple_of_eq (by cases r <;> rfl) Q E

/-- A computation whose run is `ret [] (.ok a, s')` has `wp` the postcondition at `a, s'`. -/
theorem M.wp_of_run {x : M α} {o : Orc} {s s' : St} {a : α} (hr : x.run o s = .ret [] (.ok a, s'))
    (Q : α → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (h : List Event) :
    wp x Q E o s h = Q a o s' h := by
  obtain ⟨EU, D⟩ := E; rw [SemM.wp_eq, hr]; simp

@[spec] theorem Spec.getMemM (Q : Mem → SemM.Assn St Event) :
    Triple getMem (fun o s h => Q s.mem o s h) Q E :=
  ⟨fun o s h hq => (M.wp_of_run (x := getMem) (o := o) (s := s) rfl Q E h).symm ▸ hq⟩

@[spec] theorem Spec.getAddrsM (Q : Addrs → SemM.Assn St Event) :
    Triple getAddrs (fun o s h => Q s.addrs o s h) Q E :=
  ⟨fun o s h hq => (M.wp_of_run (x := getAddrs) (o := o) (s := s) rfl Q E h).symm ▸ hq⟩

@[spec] theorem Spec.setMemM (m : Mem) (Q : Unit → SemM.Assn St Event) :
    Triple (setMem m) (fun o s h => Q () o (s.setMem m) h) Q E :=
  ⟨fun o s h hq => (M.wp_of_run (x := setMem m) (o := o) (s := s) rfl Q E h).symm ▸ hq⟩

end Effects

/-! ## Content requests at `Mem` (`IR/Sem/HeapClass.lean`)

At `Mem` a content request is the memory operation of the site that makes it (`memAccess`): each
spec hands `vcgen` over to that operation's spec (`Spec.memReadM`, `Spec.memWriteM`,
`Spec.liftMemM`). -/

section Requests
variable (E : SemM.EPost Outcome St Event)

@[spec] theorem Spec.access_load (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) (ur : List Nat) (ao : Option Atomic)
    (Q : Val → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.load sp t p a ur ao))
      (wp (memRead fun mm => (mm.maskUnread p ur).loadViaU sp t p a) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_store (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) (ao : Option Atomic)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.store sp t p v a ao))
      (wp (memWrite (·.storeVia sp t p v a)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_rmw (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (Q : Val → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.rmw t p a f upd fail))
      (wp (liftMem (·.rmw t p a f)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_fence (at_ : Atomic)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.fence at_))
      (wp ((pure () : M Unit)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_copy (move : Prop) [Decidable move] (d s : PPtr) (n : Nat)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.copy move d s n))
      (wp (if move then memWrite (·.memmove d s n) else memWrite (·.memcpy d s n)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_memset (d : PPtr) (v : PVal 8) (n : Nat)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.memset d v n))
      (wp (memWrite (·.memset d v n)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_readCStr (p : PPtr) (max : Option Nat) (ur : List Nat)
    (Q : List UInt8 → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.readCStr p max ur))
      (wp (memRead fun mm => (mm.maskUnread p ur).readCStr p max) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_byvalBytes (p : PPtr) (n a : Nat) (ur : List Nat)
    (Q : List Byte → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.byvalBytes p n a ur))
      (wp (memRead fun mm => (mm.maskUnread p ur).byvalBytes p n a) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_calloc (k n : Nat) (ok : Bool) (c : Nat)
    (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.calloc k n ok c))
      (wp (liftMem (·.calloc k n ok c)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_realloc (p : PPtr) (n : Nat) (ok : Bool) (c : Nat)
    (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.realloc p n ok c))
      (wp (liftMem (·.realloc p n ok c)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_allocCopy (n a : Nat) (bs : List Byte) (c : Nat)
    (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.allocCopy n a bs c))
      (wp (liftMem (·.allocCopy n a bs c)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_lifetime (start : Bool) (p : PPtr)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.lifetime start p))
      (wp (memWrite (·.lifetime start p)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_initGlobal (b : BlockId) (t : Ty) (v : Val)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.initGlobal b t v))
      (wp (memWrite (·.initGlobal b t v)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_maskCopied (d s : PPtr) (ur : List Nat)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.maskCopied d s ur))
      (wp (memWrite fun mm => .ok (mm.maskCopied d s ur)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_storeBack (p : PPtr) (n : Nat) (ur : List Nat)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.storeBack p n ur))
      (wp (memWrite fun mm => .ok (mm.maskUnread p ur)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_poisonAt (b : BlockId) (size : Nat) (offs : List Nat)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.poisonAt b size offs))
      (wp (memWrite fun mm => .ok (offs.foldl (fun mm y =>
          if y < size then mm.writeBytes b y [Byte.poison] else mm) mm)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_poisonRun (b : BlockId) (o n : Nat)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.poisonRun b o n))
      (wp (memWrite fun mm => .ok (mm.writeBytes b o (Byte.poisons n))) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_finalize (pr : ParamShadow)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.finalize pr))
      (wp (memWrite fun mm => .ok (pr.finalize mm)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_poisonArg (n : Option Nat) (v : Val)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.poisonArg n v))
      (wp (memWrite fun mm => .ok (mm.poisonArg n v)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_poisonParam (pa : ParamAttrs) (unwind : Bool) (x : Option Val)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.poisonParam pa unwind x))
      (wp (memWrite fun mm => .ok (pa.poisonMem unwind x mm)) Q E) Q E :=
  triple_of_eq rfl Q E

/-! The record writes: each the memory operation it is at `Mem`. -/

@[spec] theorem Spec.access_alloca (size align : Nat) (d : Bool) (c : Nat)
    (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.alloca size align d c))
      (wp (liftMem (·.alloca size align d c)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_malloc (fam : Fam) (size align : Nat) (ok : Bool) (c : Nat)
    (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.malloc fam size align ok c))
      (wp (liftMem (·.malloc fam size align ok c)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_allocGlobal (size align : Nat) (ro : Bool) (c : Nat) (u : Bool) (sp : AddrSpace) (r : Region)
    (kept : Bool) (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.allocGlobal size align ro c u sp r kept))
      (wp (liftMem (·.allocGlobal size align ro c u sp r)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_allocFunc (c : Nat) (u l : Bool)
    (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.allocFunc c u l))
      (wp (liftMem (·.allocFunc c u l)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_free (fam : Fam) (p : PPtr)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.free fam p))
      (wp (memWrite (·.free fam p)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_freeCopy (v : Val)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.freeCopy v))
      (wp (memWrite fun mm => .ok (mm.freeCopy v)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_pushFrame (cfg : SemCfg) (f : Nat)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.pushFrame cfg f))
      (wp (memWrite (·.pushFrameB cfg f)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_popFrame
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.popFrame))
      (wp (memWrite Mem.popFrame) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_stacksave (c : Nat)
    (Q : Ptr → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.stacksave c))
      (wp (liftMem (·.stacksave c)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_stackrestore (tok : PPtr)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.stackrestore tok))
      (wp (memWrite (·.stackrestore tok)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_setHidden (b : BlockId) (h : Bool)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.setHidden b h))
      (wp (memWrite fun mm => .ok (mm.setHidden b h)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_setFrameHidden (h : Bool)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.setFrameHidden h))
      (wp (memWrite fun mm => .ok (mm.setFrameHidden h)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_setNoModRef (bs : List BlockId) (v : Bool)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.setNoModRef bs v))
      (wp (memWrite fun mm => .ok (mm.setNoModRef bs v)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.access_setRegion (b : BlockId) (r : Region)
    (Q : Unit → SemM.Assn St Event) :
    Triple (LHeap.access (H := Mem) w (.setRegion b r))
      (wp (memWrite fun mm => .ok (mm.setRegion b r)) Q E) Q E :=
  triple_of_eq rfl Q E

end Requests

/-! ## Operands and constants -/

section Operands
variable (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

/-- Reading a local: a `match` on the lookup, which `vcgen` splits and `simplifying_assumptions`
resolves on a literal environment. -/
@[spec] theorem Spec.opd_loc (ρ : Env) (lvl : Nat) :
    Triple (Opd.eval ρ (.loc lvl))
      (wp (match ρ[lvl]? with
        | some v => pure v
        | none => throwIllFormed "operand: level out of scope" : M Val) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.opd_const (ρ : Env) (c : Const) :
    Triple (Opd.eval ρ (.const c)) (wp c.eval Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.const_int (w : Nat) (k : BitVec w) :
    Triple (Const.eval (.int w k)) (Q (.int w (.val k))) Q E :=
  triple_of_eq_wp (Const.eval_int w k) fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `undef` at an integer type: poison (docs: readings of LangRef, "undef read as poison"). Clang
emits it for a `phi` input that no path reads, e.g. the return value of a loop before its first
iteration. -/
@[spec] theorem Spec.const_undef_int (w : Nat) :
    Triple (Const.eval (.undef (.int w))) (Q (.int w .poison)) Q E :=
  triple_of_eq_wp (y := (pure (.int w .poison) : M Val)) rfl fun o s h hq => by
    rw [M.wp_pure]; exact hq

@[spec] theorem Spec.const_poison_int (w : Nat) :
    Triple (Const.eval (.poison (.int w))) (Q (.int w .poison)) Q E :=
  triple_of_eq_wp (y := (pure (.int w .poison) : M Val)) rfl fun o s h hq => by
    rw [M.wp_pure]; exact hq

/-- The null pointer constant: a pointer into the null block (docs: memory, "Blocks"). -/
@[spec] theorem Spec.const_null :
    Triple (Const.eval .null) (Q (.ptr (.val Ptr.null))) Q E :=
  triple_of_eq_wp (y := (pure (.ptr (.val Ptr.null)) : M Val)) rfl fun o s h hq => by
    rw [M.wp_pure]; exact hq

/-- `@g` evaluates to the pointer the address table holds for global `g`, else `illFormed`. -/
theorem Const.eval_global (g : Nat) :
    Const.eval (.global g) = (do
      match (← getAddrs).globals[g]? with
      | some p => pure (.ptr (.val p))
      | none => throwIllFormed "constant: no address for global" : M Val) := by
  simp only [Const.eval]
  congr 1

/-- **A global variable's address** (`@g`, docs: modules and global values, "Globals, functions and
labels as blocks"; calls, "Function pointers and code blocks"): the pointer the address table
(`St.addrs`) holds for `g`; `illFormed` if the module has no such global (the checker rules it out).
`initModule` fills the table once and no instruction changes it: the pointer is at offset 0 of the
global's block (`Mem.newBlock`), whose bytes are the initialiser's (`Mem.initGlobal`), read-only for
a `constant` (`Mem.allocGlobal`). This spec gives the table entry only; those block facts are the
caller's precondition, established by a total state triple on `initModule` (`Spec/Run.lean`;
`TST.initModule_of_globals` without globals, B2's `Main.init_pre` for one). A `∀`-spec over the
entry, as for an integer load (`Spec.loadIntM`): the continuation sees a pointer constructor and the
fact `s.addrs.globals[g]? = some p`, which ties it to that precondition; the `none` branch is a VC,
which the precondition closes. Clang's default `-O1` passes a constant global array to a callee
(`@__const.main.a`, `main` calling `sum`), whose operand had no spec. -/
@[spec] theorem Spec.const_global (g : Nat) :
    Triple (Const.eval (.global g))
      ((fun o s h => ∀ p, s.addrs.globals[g]? = some p → Q (.ptr (.val p)) o s h) ⊓
        (fun _ s h => s.addrs.globals[g]? = none →
          E.1 (.illFormed "constant: no address for global") s h)) Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  have ht : Triple (Const.eval (.global g))
      (fun o s h => wp (match s.addrs.globals[g]? with
        | some p => pure (.ptr (.val p))
        | none => throwIllFormed "constant: no address for global" : M Val) Q E o s h) Q E := by
    rw [Const.eval_global]
    exact Triple.bind getAddrs _ _ (Spec.getAddrsM E fun a => wp (match a.globals[g]? with
        | some p => pure (.ptr (.val p))
        | none => throwIllFormed "constant: no address for global" : M Val) Q E)
      fun _ => ⟨PartialOrder.rel_refl⟩
  refine ht.le_wp o s h ?_
  show wp (match s.addrs.globals[g]? with
    | some p => pure (.ptr (.val p))
    | none => throwIllFormed "constant: no address for global" : M Val) Q E o s h
  split
  · rename_i p hg; rw [M.wp_pure]; exact hp.1 p hg
  · rename_i hg; exact (M.wp_throw _ Q E o s h).symm ▸ hp.2 hg

@[spec] theorem Spec.constEvalList_nil (Q : List Val → SemM.Assn St Event) :
    Triple (Const.evalList []) (Q []) Q E :=
  triple_of_eq_wp (y := (pure [] : M (List Val))) (by simp [Const.evalList]) fun o s h hq => by
    rw [M.wp_pure]; exact hq

@[spec] theorem Spec.constEvalList_cons (c : Const) (cs : List Const)
    (Q : List Val → SemM.Assn St Event) :
    Triple (Const.evalList (c :: cs))
      (wp (do let v ← c.eval; let vs ← Const.evalList cs; pure (v :: vs)) Q E) Q E :=
  triple_of_eq (by simp [Const.evalList]) Q E

/-- The indices of a constant `getelementptr` (`Const.eval`'s `mapM Val.asIdx`), by recursion on
the literal list. -/
def Val.asIdxs : List Val → M (List ((w : Nat) × PVal w))
  | [] => pure []
  | v :: vs => do
    let i ← v.asIdx
    let is ← Val.asIdxs vs
    pure (i :: is)

attribute [spec] Val.asIdxs

theorem Val.mapM_asIdx : ∀ vs : List Val, vs.mapM Val.asIdx = Val.asIdxs vs
  | [] => rfl
  | v :: vs => by rw [List.mapM_cons, Val.mapM_asIdx vs]; simp [Val.asIdxs]

@[spec] theorem Spec.asIdx_int (w : Nat) (x : PVal w)
    (Q : ((w : Nat) × PVal w) → SemM.Assn St Event) :
    Triple (Val.asIdx (.int w x) : M _) (Q ⟨w, x⟩) Q E :=
  triple_of_eq_wp (y := (pure ⟨w, x⟩ : M ((w : Nat) × PVal w))) rfl fun o s h hq => by
    rw [M.wp_pure]; exact hq

/-- **A constant `getelementptr`** without `inrange` (Clang's `-O1` form of a fixed offset into a
global, `getelementptr inbounds nuw (i8, ptr @g_arr, i64 16)`, as a call argument or a load's
operand): the base, the indices, then `gep`, as for the instruction (`Spec.exec_gep`); on a
pointer with provenance and one `i64` index, `Spec.gep_val64` (`Spec/Mem.lean`) gives the `Room`
VC. Keyed on the literal flags with no `inrange` window (`ConstGepFlags.inrange`, which Clang puts
on vtable addresses only and which tags the result, `Const.eval`). Without it, the walk would stop
at a constant `getelementptr`, or the user would unfold `Const.eval` by hand. -/
@[spec] theorem Spec.const_gep (fl : GepFlags) (t : Ty) (base : Const) (idxs : List Const) :
    Triple (Const.eval (.gep ⟨fl, none⟩ t base idxs))
      (wp (do
        let b ← (← base.eval).asPtr
        let is ← Val.asIdxs (← Const.evalList idxs)
        return Val.ptr (← LLVM2Lean.IR.gep fl t b is base.ty.ptrSpace)) Q E) Q E :=
  triple_of_eq (by rw [Const.eval]; simp only [Val.mapM_asIdx]) Q E

/-- Reading an integer of the declared width. -/
@[spec] theorem Spec.asInt_int {w : Nat} (x : PVal w) (Q : PVal w → SemM.Assn St Event) :
    Triple (Val.asInt w (.int w x) : M (PVal w)) (Q x) Q E :=
  triple_of_eq_wp (Val.asInt_int w x) fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.asPtr_ptr (p : PPtr) (Q : PPtr → SemM.Assn St Event) :
    Triple (Val.asPtr (.ptr p) : M PPtr) (Q p) Q E :=
  triple_of_eq_wp (Val.asPtr_ptr p) fun o s h hq => by rw [M.wp_pure]; exact hq

/-- A UB position (`br`/`switch` condition, `alloca` count): a `match` on poison. -/
@[spec] theorem Spec.getDefined {w : Nat} (why : String) (x : PVal w)
    (Q : BitVec w → SemM.Assn St Event) :
    Triple (PVal.getDefined why x : M (BitVec w))
      (wp (match x with | .val b => pure b | .poison => throw (.ub why) : M (BitVec w)) Q E) Q E :=
  triple_of_eq (by cases x <;> rfl) Q E

/-- A branch or `switch` condition: an integer of the width, poison is UB. -/
@[spec] theorem Spec.asCond (w : Nat) (why : String) (v : Val) (Q : BitVec w → SemM.Assn St Event) :
    Triple (Val.asCond w why v : M (BitVec w))
      (wp (do PVal.getDefined why (← v.asInt w) : M (BitVec w)) Q E) Q E :=
  triple_of_eq rfl Q E

end Operands

/-! ## Instructions -/

section Insts
variable (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (ρ : Env)
  {fp : FpCfg}

/-! ### Integer arithmetic -/

@[spec] theorem Spec.exec_bin {tgt : Target} (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Opd)
    (lanes : Option Nat) :
    Triple (Inst.exec ρ (.bin op fl w a b lanes) [] fp (tgt := tgt))
      (wp (do Val.binOp op fl w (← a.eval ρ) (← b.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- **`bin` on integers**: the UB check of LangRef's criterion (`IBinOp.ubDec`), then the value.
`vcgen` splits the `if`: the UB branch is the instruction's UB side condition. -/
@[spec] theorem Spec.binOp_int (op : IBinOp) (fl : IFlags) (w : Nat) (x y : PVal w) :
    Triple (Val.binOp op fl w (.int w x) (.int w y) : M Val)
      (wp (if op.ubDec x y then throw (.ub op.ubWhy) else pure (.int w (op.eval fl x y)) : M Val)
        Q E) Q E :=
  triple_of_eq (by
    rw [Val.binOp_int]; simp only [IBinOp.run]
    split <;> rfl) Q E

/-- **`bin` on vectors**: the lanes of both operands, then the lane-wise step (`Spec.runLanes`). -/
@[spec] theorem Spec.binOp_vec (op : IBinOp) (fl : IFlags) (w : Nat) (as bs : List Val) :
    Triple (Val.binOp op fl w (.vec as) (.vec bs) : M Val)
      (wp (do
          let xs ← (Val.vec as).asIntLanes w
          let ys ← (Val.vec bs).asIntLanes w
          if xs.length = ys.length then return Val.ofLanes w (← op.runLanes fl xs ys)
          else throwIllFormed "binop: lane count mismatch" : M Val) Q E) Q E :=
  triple_of_eq rfl Q E

/-- **The lane-wise step**: UB when a lane is (`IBinOp.ubDecLanes`), then the lanes' values.
`vcgen` splits the `if`: the UB branch is the instruction's UB side condition. -/
@[spec] theorem Spec.runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (xs ys : List (PVal w))
    (Q : List (PVal w) → SemM.Assn St Event) :
    Triple (op.runLanes fl xs ys : M (List (PVal w)))
      (wp (if op.ubDecLanes xs ys then throwThe Outcome (.ub op.ubWhy)
        else pure (op.evalLanes fl xs ys) : M (List (PVal w))) Q E) Q E :=
  triple_of_eq rfl Q E

/-! ### Floating point (`Sem/Float.lean`; the bit-level specs of the steps are separate) -/

@[spec] theorem Spec.exec_fbin {tgt : Target} (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Opd) :
    Triple (Inst.exec ρ (.fbin op fl f a b) [] fp (tgt := tgt))
      (wp (do fbinVal fp op fl f (← a.eval ρ) (← b.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.exec_fneg {tgt : Target} (fl : FFlags) (f : FTy) (a : Opd) :
    Triple (Inst.exec ρ (.fneg fl f a) [] fp (tgt := tgt))
      (wp (do fnegVal fp fl f (← a.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.exec_fcmp {tgt : Target} (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Opd) :
    Triple (Inst.exec ρ (.fcmp p fl f a b) [] fp (tgt := tgt))
      (wp (do fcmpVal p fl f (← a.eval ρ) (← b.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.exec_fcast {tgt : Target} (op : FCastOp) (fl : FFlags) (nn : Bool)
    (src dst : Ty) (a : Opd) :
    Triple (Inst.exec ρ (.fcast op fl nn src dst a) [] fp (tgt := tgt))
      (wp (do fcastVal fp op fl nn src dst (← a.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

/-! ### Comparisons and conversions -/

@[spec] theorem Spec.exec_icmp {tgt : Target} (p : ICmpPred) (ss : Bool) (t : Ty) (a b : Opd) :
    Triple (Inst.exec ρ (.icmp p ss t a b) [] fp (tgt := tgt))
      (wp (do icmpVal p ss t (← a.eval ρ) (← b.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- **`icmp` on integers**: the comparison as a term, no side condition. -/
@[spec] theorem Spec.icmpVal_int (p : ICmpPred) (ss : Bool) (w : Nat) (x y : PVal w) :
    Triple (icmpVal p ss (.int w) (.int w x) (.int w y)) (Q (.int 1 (p.eval ss x y))) Q E :=
  triple_of_eq_wp (y := (pure (.int 1 (p.eval ss x y)) : M Val)) (by simp [icmpVal])
    fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.exec_cast {tgt : Target} (op : CastOp) (fl : CastFlags) (src dst : Ty)
    (a : Opd) :
    Triple (Inst.exec ρ (.cast op fl src dst a) [] fp (tgt := tgt))
      (wp (do castVal op fl src dst (← a.eval ρ)) Q E) Q E :=
  triple_of_eq (by simp [Inst.exec]) Q E

/-- `trunc`, `zext`, `sext` on integers: the conversion as a term. -/
theorem castVal_int {op : CastOp} (hop : op = .trunc ∨ op = .zext ∨ op = .sext) (fl : CastFlags)
    {a b : Nat} (x : PVal a) :
    castVal op fl (.int a) (.int b) (.int a x) = pure (.int b (op.eval fl b x)) := by
  rcases hop with rfl | rfl | rfl <;> simp [castVal]

@[spec] theorem Spec.castVal_trunc (fl : CastFlags) (a b : Nat) (x : PVal a) :
    Triple (castVal .trunc fl (.int a) (.int b) (.int a x)) (Q (.int b (CastOp.trunc.eval fl b x)))
      Q E :=
  triple_of_eq_wp (castVal_int (.inl rfl) fl x) fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.castVal_zext (fl : CastFlags) (a b : Nat) (x : PVal a) :
    Triple (castVal .zext fl (.int a) (.int b) (.int a x)) (Q (.int b (CastOp.zext.eval fl b x)))
      Q E :=
  triple_of_eq_wp (castVal_int (.inr (.inl rfl)) fl x) fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.castVal_sext (fl : CastFlags) (a b : Nat) (x : PVal a) :
    Triple (castVal .sext fl (.int a) (.int b) (.int a x)) (Q (.int b (CastOp.sext.eval fl b x)))
      Q E :=
  triple_of_eq_wp (castVal_int (.inr (.inr rfl)) fl x) fun o s h hq => by rw [M.wp_pure]; exact hq

/-! ### `ptrtoint` -/

/-- Marking a block escaped (`StG.expose`) changes only its `escaped` flag: a block's address,
`unnamed_addr` and label flags stay. -/
theorem Mem.meta?_escape_map {β : Type} (m : Mem) (b b' : BlockId) (f : BlockMeta → β)
    (hf : ∀ k : BlockMeta, f { k with escaped := true } = f k) :
    ((m.escape b).meta? b').map f = (m.meta? b').map f := by
  simp only [Mem.escape]
  by_cases h : b = b'
  · subst h; simp only [Mem.meta?_modifyMeta_self, Option.map_map]
    cases m.meta? b <;> simp [hf]
  · rw [Mem.meta?_modifyMeta_ne _ _ h]

@[simp] theorem Mem.unnamedAt_escape (m : Mem) (b b' : BlockId) :
    (m.escape b).unnamedAt b' = m.unnamedAt b' := by
  simp only [Mem.unnamedAt, Mem.meta?_escape_map m b b' (·.unnamed) fun _ => rfl]

@[simp] theorem Mem.labelAt_escape (m : Mem) (b b' : BlockId) :
    (m.escape b).labelAt b' = m.labelAt b' := by
  simp only [Mem.labelAt, Mem.meta?_escape_map m b b' (·.label) fun _ => rfl]

/-- `ptrtoint` reads a block's address only: marking the block escaped (`StG.expose`) keeps it. -/
@[simp] theorem PPtr.toInt_escape (m : Mem) (b : BlockId) (w : Nat) (p : PPtr) :
    p.toInt (m.escape b) w = p.toInt m w := by
  cases p with
  | val q =>
    simp only [PPtr.toInt, PPtr.addr?_val, Mem.addrOf,
      Mem.meta?_escape_map m b q.blk (·.addr + q.off) fun _ => rfl]
  | noprov a => rfl
  | poison => rfl

/-- **The integer of a pointer whose block has an address** and that carries no `inrange` window
(`Ptr.inrFree`, every pointer a function receives or computes with a plain `getelementptr`): the
address, truncated or extended to `w` bits (`LangRef c46feed:13518`). -/
theorem PPtr.toInt_val_eq {m : Mem} {q : Ptr} {a : BitVec 64} (h : m.addrOf q = some a)
    (hi : q.inrFree = true) (w : Nat) : (PPtr.val q).toInt m w = .val (a.setWidth w) := by
  simp [PPtr.toInt, h, PPtr.inrFree, hi]

/-- **`ptrtoint` of a pointer with provenance to an integer** (Clang's `-O1` pointer difference
`e - s` is `ptrtoint` of both, then `sub`): one VC, that the block is neither an `unnamed_addr`
constant or function nor a label (`castVal` stops with `unsupported` there: the first has no
determined address, the second's bits may not be inspected, `LangRef c46feed:5623-5627`) and that no
live activation forbids capturing the pointer's address (`StG.addrCaptureBarred`, false for a
pointer without roots: `StG.addrCaptureBarred_nil`), then the
address as an integer (`PPtr.toInt`, at the memory before the conversion: the escape keeps
addresses, `PPtr.toInt_escape`) in the state `s.expose q`. The conversion "always captures address
and provenance" (`LangRef c46feed:13518`), so the block escapes and the environment holds a pointer
based on `q` (`StG.expose`); `St.writesOnlyR_expose`, `InCallW.expose` and `InCallWR.expose`
(`Spec/Modifies.lean`) carry a write set across that step. -/
@[spec] theorem Spec.castVal_ptrtoint (fl : CastFlags) (b : Nat) (q : Ptr) :
    Triple (castVal .ptrtoint fl .ptr (.int b) (.ptr (.val q)))
      ((fun _ s _ => s.mem.unnamedAt q.blk = false ∧ s.mem.labelAt q.blk = false ∧
          s.addrCaptureBarred q = false) ⊓
        fun o s h => Q (.int b ((PPtr.val q).toInt s.mem b)) o (s.expose q) h) Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hu, hl, hb⟩, hq⟩ := hp
  have hb : s.ptrAddrRefused (.val q) = false := by
    simp only [StG.ptrAddrRefused, hb, StG.addrUnseen_mem, Bool.or_false]
  have hm : ∀ s : St, (exposeR q : M Unit).run o s = .ret [] (.ok (), s.expose q) :=
    fun _ => rfl
  have hg : ∀ s : St, (get : M St).run o s = .ret [] (.ok s, s) := fun _ => rfl
  have hr : (castVal .ptrtoint fl .ptr (.int b) (.ptr (.val q))).run o s =
      .ret [] (.ok (.int b ((PPtr.val q).toInt s.mem b)), s.expose q) := by
    simp only [castVal, Val.asPtr, SemM.run_bind, hm, hg, hu, hb, Bool.false_eq_true,
      ↓reduceIte, pure_bind, T.ret_bind, PPtr.toIntR_run, run_access_fixedOf,
      Mem.unnamedOf_fixedOf, Mem.labelOf_fixedOf, hl]
    show T.ret [] (Except.ok (Val.int b ((PPtr.val q).toInt (s.mem.escape q.blk) b)), s.expose q) = _
    rw [PPtr.toInt_escape]
  rw [M.wp_of_run hr]; exact hq

/-! ### Defined operands, no flags: normalised values

The specs above give the value as an `eval` term. On defined operands without flags, these
higher-priority specs give `.val` of the `BitVec` term instead, so that later instructions, call
sites (whose specs are keyed on `.val`) and VCs see a normalised value. -/

/-- `add` without flags on defined operands: the value. -/
@[spec high] theorem Spec.binOp_add_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .add ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x + y)))) Q E :=
  triple_of_eq_wp (y := (pure (.int w (.val (x + y))) : M Val)) (by simp [IBinOp.run, IBinOp.ubDec,
    IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `sub` without flags on defined operands: the value. -/
@[spec high] theorem Spec.binOp_sub_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .sub ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x - y)))) Q E :=
  triple_of_eq_wp (y := (pure (.int w (.val (x - y))) : M Val)) (by simp [IBinOp.run, IBinOp.ubDec,
    IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `mul` without flags on defined operands: the value. -/
@[spec high] theorem Spec.binOp_mul_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .mul ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x * y)))) Q E :=
  triple_of_eq_wp (y := (pure (.int w (.val (x * y))) : M Val)) (by simp [IBinOp.run, IBinOp.ubDec,
    IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `and` without flags on defined operands: the value. -/
@[spec high] theorem Spec.binOp_and_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .and ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x &&& y)))) Q E :=
  triple_of_eq_wp (y := (pure (.int w (.val (x &&& y))) : M Val)) (by simp [IBinOp.run, IBinOp.ubDec,
    IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `or` without flags on defined operands: the value. -/
@[spec high] theorem Spec.binOp_or_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .or ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x ||| y)))) Q E :=
  triple_of_eq_wp (y := (pure (.int w (.val (x ||| y))) : M Val)) (by simp [IBinOp.run, IBinOp.ubDec,
    IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `xor` without flags on defined operands: the value. -/
@[spec high] theorem Spec.binOp_xor_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .xor ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (Q (.int w (.val (x ^^^ y)))) Q E :=
  triple_of_eq_wp (y := (pure (.int w (.val (x ^^^ y))) : M Val)) (by simp [IBinOp.run, IBinOp.ubDec,
    IBinOp.isDiv, IBinOp.isSDiv, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `udiv` without flags on defined operands: the UB condition, then the value. -/
@[spec high] theorem Spec.binOp_udiv_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .udiv ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (wp (if y = 0 then throw (.ub "udiv: divisor may be zero") else pure (.int w (.val (x.udiv y))) : M Val) Q E) Q E := by
  apply triple_of_eq
  simp only [Val.binOp_int, IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.ubWhy,
    PVal.mayBe_val, IBinOp.eval_val_val, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits]
  by_cases h : y = 0 <;> simp_all <;> rfl

/-- `urem` without flags on defined operands: the UB condition, then the value. -/
@[spec high] theorem Spec.binOp_urem_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .urem ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (wp (if y = 0 then throw (.ub "urem: divisor may be zero") else pure (.int w (.val (x.umod y))) : M Val) Q E) Q E := by
  apply triple_of_eq
  simp only [Val.binOp_int, IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.ubWhy,
    PVal.mayBe_val, IBinOp.eval_val_val, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits]
  by_cases h : y = 0 <;> simp_all <;> rfl

/-- `sdiv` without flags on defined operands: the UB condition, then the value. -/
@[spec high] theorem Spec.binOp_sdiv_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .sdiv ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (wp (if y = 0 ∨ (x = BitVec.intMin w ∧ y = -1) then throw (.ub "sdiv: divisor may be zero, or INT_MIN / -1") else pure (.int w (.val (x.sdiv y))) : M Val) Q E) Q E := by
  apply triple_of_eq
  simp only [Val.binOp_int, IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.ubWhy,
    PVal.mayBe_val, IBinOp.eval_val_val, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits]
  by_cases h1 : y = 0 <;> by_cases h2 : x = BitVec.intMin w <;> by_cases h3 : y = -1 <;>
    simp_all <;> rfl

/-- `srem` without flags on defined operands: the UB condition, then the value. -/
@[spec high] theorem Spec.binOp_srem_val (w : Nat) (x y : BitVec w) :
    Triple (Val.binOp .srem ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (wp (if y = 0 ∨ (x = BitVec.intMin w ∧ y = -1) then throw (.ub "srem: divisor may be zero, or INT_MIN % -1") else pure (.int w (.val (x.srem y))) : M Val) Q E) Q E := by
  apply triple_of_eq
  simp only [Val.binOp_int, IBinOp.run, IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.ubWhy,
    PVal.mayBe_val, IBinOp.eval_val_val, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits]
  by_cases h1 : y = 0 <;> by_cases h2 : x = BitVec.intMin w <;> by_cases h3 : y = -1 <;>
    simp_all <;> rfl

/-- `icmp` without `samesign` on defined integers: the comparison as a value. -/
@[spec high] theorem Spec.icmpVal_val (p : ICmpPred) (w : Nat) (x y : BitVec w) :
    Triple (icmpVal p false (.int w) (.int w (.val x)) (.int w (.val y)))
      (Q (.int 1 (.val (BitVec.ofBool (p.bits x y))))) Q E :=
  triple_of_eq_wp (y := (pure (.int 1 (.val (BitVec.ofBool (p.bits x y)))) : M Val))
    (by simp [icmpVal, ICmpPred.eval, ICmpPred.evalBits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `trunc` without flags on a defined integer: the value. -/
@[spec high] theorem Spec.castVal_trunc_val (a b : Nat) (x : BitVec a) :
    Triple (castVal .trunc ⟨false, false, false, false⟩ (.int a) (.int b) (.int a (.val x)))
      (Q (.int b (.val (x.setWidth b)))) Q E :=
  triple_of_eq_wp (y := (pure (.int b (.val (x.setWidth b))) : M Val))
    (by simp [castVal, CastOp.eval, CastOp.evalBits, CastOp.poisonCond, CastOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `zext` without flags on a defined integer: the value. -/
@[spec high] theorem Spec.castVal_zext_val (a b : Nat) (x : BitVec a) :
    Triple (castVal .zext ⟨false, false, false, false⟩ (.int a) (.int b) (.int a (.val x)))
      (Q (.int b (.val (x.setWidth b)))) Q E :=
  triple_of_eq_wp (y := (pure (.int b (.val (x.setWidth b))) : M Val))
    (by simp [castVal, CastOp.eval, CastOp.evalBits, CastOp.poisonCond, CastOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `sext` without flags on a defined integer: the value. -/
@[spec high] theorem Spec.castVal_sext_val (a b : Nat) (x : BitVec a) :
    Triple (castVal .sext ⟨false, false, false, false⟩ (.int a) (.int b) (.int a (.val x)))
      (Q (.int b (.val (x.signExtend b)))) Q E :=
  triple_of_eq_wp (y := (pure (.int b (.val (x.signExtend b))) : M Val))
    (by simp [castVal, CastOp.eval, CastOp.evalBits, CastOp.poisonCond, CastOp.bits])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-! ### Integer min/max intrinsics (`llvm.smax` and friends, Clang's `-O1` form of `a > m ? a : m`) -/

section MinMax
variable (w : Nat) (x y : PVal w) (ps : List Ty) (va : Bool) (cfg : SemCfg)

theorem Intrinsic.exec_smax :
    Intrinsic.exec .smax [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg =
      pure (.int w (IBinIntr.smax.eval x y)) := by
  simp [Intrinsic.exec, lanes2, intLanes, ofLanes, IBinIntr.ofIntrinsic]
theorem Intrinsic.exec_smin :
    Intrinsic.exec .smin [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg =
      pure (.int w (IBinIntr.smin.eval x y)) := by
  simp [Intrinsic.exec, lanes2, intLanes, ofLanes, IBinIntr.ofIntrinsic]
theorem Intrinsic.exec_umax :
    Intrinsic.exec .umax [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg =
      pure (.int w (IBinIntr.umax.eval x y)) := by
  simp [Intrinsic.exec, lanes2, intLanes, ofLanes, IBinIntr.ofIntrinsic]
theorem Intrinsic.exec_umin :
    Intrinsic.exec .umin [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg =
      pure (.int w (IBinIntr.umin.eval x y)) := by
  simp [Intrinsic.exec, lanes2, intLanes, ofLanes, IBinIntr.ofIntrinsic]

/-- **`llvm.smax.iN`** on scalars: the lane-wise `smax`, poison-propagating. -/
@[spec] theorem Spec.exec_smax :
    Triple (Intrinsic.exec .smax [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w (IBinIntr.smax.eval x y))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_smax w x y ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_smin :
    Triple (Intrinsic.exec .smin [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w (IBinIntr.smin.eval x y))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_smin w x y ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_umax :
    Triple (Intrinsic.exec .umax [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w (IBinIntr.umax.eval x y))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_umax w x y ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_umin :
    Triple (Intrinsic.exec .umin [.int w x, .int w y] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w (IBinIntr.umin.eval x y))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_umin w x y ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq

end MinMax

/-! ### Unary integer intrinsics (`llvm.abs`, Clang's `-O1` form of `abs(x)`; `ctlz`, `cttz`,
`ctpop`, `bswap`, `bitreverse`)

On scalars, the lane-wise `IUnIntr` operation, poison-propagating. `abs`, `ctlz` and `cttz` take
an `i1` immediate (`is_int_min_poison`, `is_zero_poison`, `LangRef c46feed:16488-16491`,
`:18826-18828`), read as `b == 1` (`immBool`). On a defined operand the LLVM simplification
set gives the value as `PVal.poisonIf` of its condition (`Logic.abs_val`, …). -/

section Unary
variable (w : Nat) (x : PVal w) (b : BitVec 1) (ps : List Ty) (va : Bool) (cfg : SemCfg)

theorem Intrinsic.exec_abs :
    Intrinsic.exec .abs [.int w x, .int 1 (.val b)] ⟨ps, .int w, va⟩ cfg =
      pure (.int w ((IUnIntr.abs (b == 1)).eval x)) := by
  simp [Intrinsic.exec, immBool, lanes1, intLanes, ofLanes]
theorem Intrinsic.exec_ctlz :
    Intrinsic.exec .ctlz [.int w x, .int 1 (.val b)] ⟨ps, .int w, va⟩ cfg =
      pure (.int w ((IUnIntr.ctlz (b == 1)).eval x)) := by
  simp [Intrinsic.exec, immBool, lanes1, intLanes, ofLanes]
theorem Intrinsic.exec_cttz :
    Intrinsic.exec .cttz [.int w x, .int 1 (.val b)] ⟨ps, .int w, va⟩ cfg =
      pure (.int w ((IUnIntr.cttz (b == 1)).eval x)) := by
  simp [Intrinsic.exec, immBool, lanes1, intLanes, ofLanes]
theorem Intrinsic.exec_ctpop :
    Intrinsic.exec .ctpop [.int w x] ⟨ps, .int w, va⟩ cfg =
      pure (.int w (IUnIntr.ctpop.eval x)) := by
  simp [Intrinsic.exec, lanes1, intLanes, ofLanes]
theorem Intrinsic.exec_bswap :
    Intrinsic.exec .bswap [.int w x] ⟨ps, .int w, va⟩ cfg =
      pure (.int w (IUnIntr.bswap.eval x)) := by
  simp [Intrinsic.exec, lanes1, intLanes, ofLanes]
theorem Intrinsic.exec_bitreverse :
    Intrinsic.exec .bitreverse [.int w x] ⟨ps, .int w, va⟩ cfg =
      pure (.int w (IUnIntr.bitreverse.eval x)) := by
  simp [Intrinsic.exec, lanes1, intLanes, ofLanes]

/-- **`llvm.abs.iN`** on scalars: the magnitude, poison on `INT_MIN` under `is_int_min_poison`
(`LangRef c46feed:16495-16498`). -/
@[spec] theorem Spec.exec_abs :
    Triple (Intrinsic.exec .abs [.int w x, .int 1 (.val b)] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w ((IUnIntr.abs (b == 1)).eval x))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_abs w x b ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_ctlz :
    Triple (Intrinsic.exec .ctlz [.int w x, .int 1 (.val b)] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w ((IUnIntr.ctlz (b == 1)).eval x))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_ctlz w x b ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_cttz :
    Triple (Intrinsic.exec .cttz [.int w x, .int 1 (.val b)] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w ((IUnIntr.cttz (b == 1)).eval x))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_cttz w x b ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_ctpop :
    Triple (Intrinsic.exec .ctpop [.int w x] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w (IUnIntr.ctpop.eval x))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_ctpop w x ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_bswap :
    Triple (Intrinsic.exec .bswap [.int w x] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w (IUnIntr.bswap.eval x))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_bswap w x ps va cfg)
    fun o s h hq => by rw [M.wp_pure]; exact hq
@[spec] theorem Spec.exec_bitreverse :
    Triple (Intrinsic.exec .bitreverse [.int w x] ⟨ps, .int w, va⟩ cfg)
      (Q (.int w (IUnIntr.bitreverse.eval x))) Q E :=
  triple_of_eq_wp (Intrinsic.exec_bitreverse w x ps va cfg) fun o s h hq => by
    rw [M.wp_pure]; exact hq

end Unary

/-! ### `select` and `freeze` -/

@[spec] theorem Spec.exec_select {tgt : Target} (ct t : Ty) (c a b : Opd) :
    Triple (Inst.exec ρ (.select ct t c a b) [] fp (tgt := tgt))
      (wp (do Val.select t (← c.eval ρ) (← a.eval ρ) (← b.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- **`select` on an `i1`**: the chosen arm, or the poison of `t` on a poison condition. -/
@[spec] theorem Spec.select_i1 (t : Ty) (c : PVal 1) (a b : Val) :
    Triple (Val.select t (.int 1 c) a b : M Val) (Q (PVal.selectWith (Val.poisonOf t) c a b)) Q E :=
  triple_of_eq_wp (y := (pure (PVal.selectWith (Val.poisonOf t) c a b) : M Val))
    (by simp [Val.select, Val.select1]) fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.exec_freeze {tgt : Target} (t : Ty) (a : Opd) :
    Triple (Inst.exec ρ (.freeze t a) [] fp (tgt := tgt))
      (wp (do freezeVal (← a.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- **`freeze` on an integer, a ∀-spec**: the result is the operand if defined, otherwise an
arbitrary value `c` of the internal oracle (docs: program logic, "Specifications and vcgen"): the
postcondition must hold for every `c`. The oracle counter advances. -/
@[spec] theorem Spec.freezeVal_int (w : Nat) (x : PVal w) :
    Triple (freezeVal (.int w x))
      (fun o s h => ∀ c : BitVec w,
        Q (.int w (.val (x.freezeWith c))) o (s.setTicks (s.ticks.bump .int)) h) Q E := by
  refine ⟨fun o s h hq => ?_⟩
  have hr : (freezeVal (.int w x)).run o s =
      .ret [] (.ok (.int w (.val (x.freezeWith (BitVec.ofNat w (o.int s.ticks.int))))),
        s.setTicks (s.ticks.bump .int)) := rfl
  rw [M.wp_of_run hr]
  exact hq _

/-! ### Memory -/

@[simp] theorem M.throw_bind {α β : Type} (e : Outcome) (f : α → M β) :
    ((throw e : M α) >>= f) = throw e := rfl

@[simp] theorem M.ub_bind {α β : Type} (why : String) (f : α → M β) :
    ((ub why : M α) >>= f) = ub why := rfl

@[simp] theorem M.throwIllFormed_bind {α β : Type} (what : String) (f : α → M β) :
    ((throwIllFormed what : M α) >>= f) = throwIllFormed what := rfl

@[simp] theorem M.map_throw {α β : Type} (f : α → β) (e : Outcome) :
    (f <$> (throw e : M α)) = throw e := rfl

@[simp] theorem M.map_throwIllFormed {α β : Type} (f : α → β) (what : String) :
    (f <$> (throwIllFormed what : M α)) = throwIllFormed what := rfl

@[simp] theorem M.map_ub {α β : Type} (f : α → β) (why : String) :
    (f <$> (ub why : M α)) = ub why := rfl

/-- Load metadata with no `!range`, `!nonnull` or `!align` on an integer: the value, UB on poison
under `!noundef`. (A loaded pointer reads its address, `PPtr.addr?`.) -/
theorem ValMd.apply_int (nu : Bool) {w : Nat} (x : PVal w) :
    ValMd.apply ⟨none, false, nu, none, none⟩ (.int w x) =
      (if nu && (Val.int w x).hasPoison then ub "!noundef: the loaded value is poison"
        else pure (.int w x)) := by
  cases x <;> cases nu <;> simp [ValMd.apply, ValMd.applyLeaf] <;> rfl

@[spec] theorem Spec.valMd_apply_int (nu : Bool) {w : Nat} (x : PVal w) :
    Triple (ValMd.apply ⟨none, false, nu, none, none⟩ (.int w x))
      (wp (if nu && (Val.int w x).hasPoison then ub "!noundef: the loaded value is poison"
        else pure (.int w x) : M Val) Q E) Q E :=
  triple_of_eq (ValMd.apply_int nu x) Q E

/-- Boundary attributes whose check on an integer is only `noundef` (field by field, so that it
evaluates on a literal): no unmodelled attribute, no `range`/`nonnull`/`align`/
`dereferenceable`/`initializes`/`nofpclass`. -/
def ParamAttrs.plain (a : ParamAttrs) : Bool :=
  a.byval.isNone && !a.writable && !(a.readonly || a.writeonly || a.readnone) &&
    !(a.nofree || a.nofreeobj) && a.captures == .all && !(a.deadOnUnwind || a.deadOnReturn) &&
    a.range.isNone && !a.rangeEmpty && !a.nonnull && a.align.isNone && a.deref == 0 &&
    a.derefOrNull == 0 && a.initializes.isEmpty && a.sret.isNone && a.nofpclass.isNone

theorem ParamAttrs.plain_mk (nu nn wr na ro wo rn nf nfo ret dou dor : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk nu nn wr na ro wo rn nf nfo ret dou dor al de dn cp cra r re sr by_ ini dbn ab
        nfc).plain =
      (by_.isNone && !wr && !(ro || wo || rn) && !(nf || nfo) && cp == .all && !(dou || dor) &&
        r.isNone && !re && !nn && al.isNone && de == 0 && dn == 0 && ini.isEmpty && sr.isNone &&
        nfc.isNone) :=
      rfl

theorem ParamAttrs.noundef_mk (nu nn wr na ro wo rn nf nfo ret dou dor : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk nu nn wr na ro wo rn nf nfo ret dou dor al de dn cp cra r re sr by_ ini dbn ab
        nfc).noundef =
      nu := rfl

/-- **Boundary attributes on an integer** (parameters, return values, call results), plain ones:
the value, UB on poison under `noundef`. -/
theorem checkAttrs_int_eq (what : String) {a : ParamAttrs} (ha : a.plain = true) {w : Nat}
    (x : PVal w) :
    checkAttrs what a (.int w x) =
      (if a.noundef && (Val.int w x).hasPoison then ub s!"{what} violates noundef"
        else pure (.int w x)) := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn,
    ab, nfc⟩ := a
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  simp only [checkAttrs, ParamAttrs.unchecked, Val.noFPClass_none]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self, ne_eq, Option.map_none]
  rw [show (Max.max 0 0 : Nat) = 0 from rfl]
  simp only [not_true_eq_false, ↓reduceIte]
  have hp : (({} : ValMd).applyPoison (Val.int w x) : M Val) = pure (.int w x) := by
    cases x <;> simp [ValMd.applyPoison, ValMd.applyLeaf]
  rw [show ({ range := none, nonnull := false, align := none } : ValMd) = {} from rfl, hp]
  cases nu <;> cases x <;> simp [Val.hasPoison] <;> rfl

/-- `checkAttrs` itself, for attributes that are not `plain` (no spec: `vcgen` stops there). -/
def checkAttrsFull [Who] (what : String) (a : ParamAttrs) (v : Val) : M Val := checkAttrs what a v

/-- **Boundary attributes on an integer**: on `plain` attributes (decided on a literal by
the LLVM simplification set), the value and the `noundef` check. -/
@[spec] theorem Spec.checkAttrs_int (what : String) (a : ParamAttrs) {w : Nat} (x : PVal w) :
    Triple (checkAttrs what a (.int w x))
      (wp (if a.plain then
          (if a.noundef && (Val.int w x).hasPoison then ub s!"{what} violates noundef"
            else pure (.int w x))
        else checkAttrsFull what a (.int w x) : M Val) Q E) Q E := by
  apply triple_of_eq
  by_cases ha : a.plain = true
  · rw [checkAttrs_int_eq what ha]; simp only [ha, ↓reduceIte]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **A boundary check of an integer under attributes that are `plain` but for a `range` that
holds of it** (Clang's `-O2` puts `range(i32 -1, -2147483648)` on a return value): the value passes
unchanged (a value outside the range would become poison, `LangRef c46feed:1945-1946`). -/
theorem checkAttrs_int_range (what : String) {a : ParamAttrs}
    (ha : ({ a with range := none } : ParamAttrs).plain = true) {w : Nat} (x : BitVec w)
    (hr : a.range.all (fun r => inRange x r.1 r.2) = true) :
    checkAttrs what a (.int w (.val x)) = pure (.int w (.val x)) := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn,
    ab, nfc⟩ := a
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  simp only [checkAttrs, ParamAttrs.unchecked, Val.noFPClass_none]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self, ne_eq]
  rw [show (Max.max 0 0 : Nat) = 0 from rfl]
  simp only [not_true_eq_false, ↓reduceIte]
  cases r with
  | none => simp [ValMd.applyPoison, ValMd.applyLeaf, Val.hasPoison]
  | some r =>
    simp only [Option.all_some] at hr
    simp [ValMd.applyPoison, ValMd.applyLeaf, Val.hasPoison, hr]

/-- **Boundary attributes on a defined integer that are not `plain`** (what `Spec.checkAttrs_int`
leaves to `checkAttrsFull`; the simplification set decides `plain` on a literal): one VC, that the
attributes are `plain` but for a `range` (`LangRef c46feed:1945-1946`), and that the value is in
the range; then the value. A record that is not `plain` for another reason has no spec that
applies. -/
@[spec] theorem Spec.checkAttrsFull_range (what : String) (a : ParamAttrs) {w : Nat} (x : BitVec w)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAttrsFull what a (.int w (.val x)))
      ((fun _ _ _ => ({ a with range := none } : ParamAttrs).plain = true ∧
        a.range.all (fun r => inRange x r.1 r.2) = true) ⊓ Q (.int w (.val x))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    rw [checkAttrsFull, checkAttrs_int_range what hp.1.1 x hp.1.2, M.wp_pure]
    exact hp.2⟩

/-- A memory read: the memory function on the current memory, which `vcgen` splits into the
loaded value and the UB outcome. -/
@[spec] theorem Spec.memReadM {α : Type} (f : Mem → Except Outcome α) (Q : α → SemM.Assn St Event) :
    Triple (memRead f) (fun o s h => wp (liftExcept (f s.mem)) Q E o s h) Q E :=
  Triple.bind getMem (fun m => liftExcept (f m)) _
    (Spec.getMemM E fun m => wp (liftExcept (f m)) Q E)
    fun _ => ⟨PartialOrder.rel_refl⟩

/-- A memory write: the memory function on the current memory, then the new memory. -/
@[spec] theorem Spec.memWriteM (f : Mem → Except Outcome Mem) (Q : Unit → SemM.Assn St Event) :
    Triple (memWrite f) (fun o s h => wp (liftExcept (f s.mem) >>= setMem) Q E o s h) Q E :=
  Triple.bind getMem (fun m => liftExcept (f m) >>= setMem) _
    (Spec.getMemM E fun m => wp (liftExcept (f m) >>= setMem) Q E)
    fun _ => ⟨PartialOrder.rel_refl⟩

/-- `alloca`'s stack charge on the thread's stack (`stackWrite`): at `Mem` the memory's charge
(`stackWrite_charge`), as `Spec.memWriteM` gives it. -/
@[spec] theorem Spec.stackWriteChargeM (B : Option Nat) (n : Nat) (Q : Unit → SemM.Assn St Event) :
    Triple (stackWrite (Stack.charge B n))
      (fun o s h => wp (liftExcept (s.mem.charge B n) >>= setMem) Q E o s h) Q E := by
  rw [stackWrite_charge]; exact Spec.memWriteM E _ Q

/-- A memory operation with a result (`alloca`): the result and the new memory. -/
@[spec] theorem Spec.liftMemM {α : Type} (f : Mem → Except Outcome (α × Mem))
    (Q : α → SemM.Assn St Event) :
    Triple (liftMem f)
      (fun o s h => wp (liftExcept (f s.mem) >>= fun p => setMem p.2 >>= fun _ => pure p.1) Q E
        o s h) Q E :=
  Triple.bind getMem (fun m => liftExcept (f m) >>= fun p => setMem p.2 >>= fun _ => pure p.1) _
    (Spec.getMemM E fun m =>
      wp (liftExcept (f m) >>= fun p => setMem p.2 >>= fun _ => pure p.1) Q E)
    fun _ => ⟨PartialOrder.rel_refl⟩

/-- **A pointer with provenance is its own resolution** (`PPtr.resolveR`, docs: pointers, "Resolving
a pointer made from an integer"): the pointer and the alignment unchanged. -/
@[spec high] theorem Spec.resolveR_val {Q' : PPtr × Nat → SemM.Assn St Event} (q : Ptr)
    (n al : Nat) (c : Bool) :
    Triple ((PPtr.val q).resolveR n al c : M (PPtr × Nat)) (Q' (PPtr.val q, al)) Q' E :=
  triple_of_eq_wp (y := (pure (.val q, al) : M (PPtr × Nat))) rfl
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- **An empty slice resolves nothing** (`provRes`): the value itself, as for every instruction and
constant conversion but an `inttoptr` (`Inst.i2pSlice`, `Const.i2pSliceCast`). -/
@[spec high] theorem Spec.provRes_empty {Q' : Val → SemM.Assn St Event} (ρ : Env) (v : Val) :
    Triple (provRes ρ {} v : M Val) (Q' v) Q' E :=
  triple_of_eq_wp (y := (pure v : M Val)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

/-- **The load the step runs** (`Inst.exec`): at a type whose leaves may read address bits
(`Ty.readsAddrBits`), `Mem.loadUB` with the pairs the live activations keep private
(`StG.addrBarSet`); otherwise `Mem.loadU`. -/
def loadStep (t : Ty) (q : PPtr) (a : Nat) : M Val :=
  if t.readsAddrBits then do
    let s ← get
    memRead (·.loadUB s.addrBarSet t q a)
  else memRead (·.loadU t q a)

/-- **`load`** (not volatile): the pointer, resolved at its use (`PPtr.resolveR`), the memory's
`Mem.loadU` (`Mem.load` with its refusal) at the alignment the resolution leaves, then the value
metadata. With
no byte masked (`Inst.exec`'s `ur = []`), what the effect check specs give on the paths `vcgen`
covers (`Spec.checkInstEffect_load`, `Spec.checkInstEffect_load_loc`). -/
@[spec] theorem Spec.exec_load {tgt : Target} (t : Ty) (p : Opd) (al : Nat) (md : ValMd) :
    Triple (Inst.exec ρ (.load t p al false md) [] fp (tgt := tgt))
      (wp (do
        let r ← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)
        let v ← loadStep t r.1 r.2
        md.apply v) Q E) Q E :=
  triple_of_eq (by cases h : t.readsAddrBits <;> simp [Inst.exec, loadStep, h]) Q E

/-- **An integer read of memory reads no address a live `captures` keeps private**: the load the
step runs (`Mem.loadUB` at the step's `StG.addrBarSet`) is `Mem.loadU`. An integer read of a
pointer's bytes reads its address (`LangRef c46feed:12485-12486`, `:13697-13698`), which a live
`captures` may keep private (`:3956-3957`; `Fixed.loadAddrBarred`), so every integer-load spec
carries it. Discharged by `IntReadOK.of_nil` (no live parameter keeps an address private) or
`IntReadOK.of_unbarred` (the bytes read hold no fragment of such a pointer). -/
def IntReadOK (s : St) (t : Ty) (q : PPtr) (a : Nat) : Prop :=
  s.mem.loadUB s.addrBarSet t q a = s.mem.loadU t q a

theorem IntReadOK.of_nil {s : St} {t : Ty} {q : PPtr} {a : Nat} (h : s.addrBarSet = []) :
    IntReadOK s t q a := by
  simp only [IntReadOK, h, Mem.loadUB_nil]

theorem IntReadOK.of_unbarred {s : St} {t : Ty} {q : PPtr} {a : Nat}
    (h : ∀ r k, Mem.deref q t.storeSize a = .ok r → s.mem.check r t.storeSize a .read = .ok k →
      Fixed.loadAddrBarred s.addrBarSet t (s.mem.bytesOf k r t.storeSize) = false) :
    IntReadOK s t q a := Mem.loadUB_of_unbarred h

/-- A load of an integer type, named so that `vcgen` keys its spec on it (`Spec.loadInt`): the
step's `Mem.loadUB` (`loadStep`). -/
def loadInt (w : Nat) (q : PPtr) (a : Nat) : M Val := do
  let s ← get
  memRead (·.loadUB s.addrBarSet (.int w) q a)

/-- A successful integer load is an integer (`decode` at `.int w`). -/
theorem load_int_ok {m : Mem} {w : Nat} {q : PPtr} {a : Nat} {v : Val}
    (h : m.load (.int w) q a = .ok v) : ∃ x, v = .int w x := by
  unfold Mem.load at h
  cases hd : Mem.deref q (Ty.int w).storeSize a with
  | error e => rw [hd] at h; cases h
  | ok q' =>
    cases hc : m.check q' (Ty.int w).storeSize a .read with
    | error e =>
      simp only [hd, hc, bind, Except.bind] at h
      split at h <;> simp_all [throw, throwThe, MonadExceptOf.throw]
    | ok k =>
      simp only [hd, hc, bind, Except.bind] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, h.symm⟩
      · simp_all [throw, throwThe, MonadExceptOf.throw]

/-- A successful integer load with its refusal is an integer (`load_int_ok`, `Mem.load_of_loadU`). -/
theorem loadU_int_ok {m : Mem} {w : Nat} {q : PPtr} {a : Nat} {v : Val}
    (h : m.loadU (.int w) q a = .ok v) : ∃ x, v = .int w x :=
  load_int_ok (Mem.load_of_loadU h)

/-- **An integer load** (`load iN`): for every value the memory's `Mem.loadU` returns, the
continuation; on failure, its outcome. Kept as a `∀` over the loaded value so that the next
instruction sees an integer constructor; the memory laws (`Mem.loadU_store_same`, …) pin the value
in the VC. -/
@[spec] theorem Spec.loadIntM (w : Nat) (q : PPtr) (a : Nat) :
    Triple (loadInt w q a)
      ((fun o s h => IntReadOK s (.int w) q a ∧
          ∀ x, s.mem.loadU (.int w) q a = .ok (.int w x) → Q (.int w x) o s h) ⊓
        (fun _ s h => IntReadOK s (.int w) q a →
          ∀ e, s.mem.loadU (.int w) q a = .error e → E.1 e s h)) Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hr, hok⟩, herr⟩ := hp
  have hT : Triple (loadInt w q a)
      (fun o s h => wp (memRead (·.loadUB s.addrBarSet (.int w) q a) : M Val) Q E o s h) Q E :=
    Triple.bind (get : M St) _ _
      ⟨fun o s h hq => (M.wp_of_run (x := (get : M St)) (o := o) (s := s) rfl _ E h).symm ▸ hq⟩
      fun _ => ⟨PartialOrder.rel_refl⟩
  refine hT.le_wp o s h ?_
  refine (Spec.memReadM E _ Q).le_wp o s h ?_
  show wp (liftExcept (s.mem.loadUB s.addrBarSet (.int w) q a)) Q E o s h
  rw [show s.mem.loadUB s.addrBarSet (.int w) q a = s.mem.loadU (.int w) q a from hr]
  cases hl : s.mem.loadU (.int w) q a with
  | ok v =>
    obtain ⟨x, rfl⟩ := loadU_int_ok hl
    rw [liftExcept_ok, M.wp_pure]; exact hok x hl
  | error e =>
    rw [liftExcept_error, M.wp_throw]; exact herr hr e hl

/-- **`load iN`** (not volatile): the integer load, then the value metadata. -/
@[spec high] theorem Spec.exec_load_int {tgt : Target} (w : Nat) (p : Opd) (al : Nat) (md : ValMd) :
    Triple (Inst.exec ρ (.load (.int w) p al false md) [] fp (tgt := tgt))
      (wp (do
        let r ← (← (← p.eval ρ).asPtr).resolveR (Ty.int w).storeSize (alignOr (.int w) al)
        let v ← loadInt w r.1 r.2
        md.apply v) Q E) Q E :=
  triple_of_eq (by simp [Inst.exec, loadInt]) Q E


/-- The indices of a `getelementptr`, read left to right with their widths (`Inst.exec`'s `mapM`),
by recursion on the literal index list. -/
def gepIdxs [Who] (ρ : Env) : List (Nat × Opd) → M (List ((w : Nat) × PVal w))
  | [] => pure []
  | (w, o) :: is => do
    let x ← (← o.eval ρ).asInt w
    let xs ← gepIdxs ρ is
    pure (⟨w, x⟩ :: xs)

attribute [spec] gepIdxs

theorem mapM_gepIdxs (ρ : Env) : ∀ is : List (Nat × Opd),
    (is.mapM fun (w, o) => do return (⟨w, ← (← o.eval ρ).asInt w⟩ : (w : Nat) × PVal w) : M _) =
      gepIdxs ρ is
  | [] => rfl
  | (w, o) :: is => by rw [List.mapM_cons, mapM_gepIdxs ρ is]; simp [gepIdxs]

/-- **`getelementptr`**: the base pointer, the indices, then `gep` (whose body `vcgen` unfolds:
`attribute [spec] LLVM2Lean.IR.gep`). -/
@[spec] theorem Spec.exec_gep {tgt : Target} (fl : GepFlags) (t : Ty) (base : Opd)
    (idxs : List (Nat × Opd))
    (as : AddrSpace) :
    Triple (Inst.exec ρ (.gep fl t base idxs as) [] fp (tgt := tgt))
      (wp (do
        let b ← (← base.eval ρ).asPtr
        let is ← gepIdxs ρ idxs
        return Val.ptr (← LLVM2Lean.IR.gep fl t b is as)) Q E) Q E :=
  triple_of_eq (by unfold Inst.exec; dsimp only; rw [mapM_gepIdxs]) Q E

/-- **`store`** (not volatile): the value, the pointer, then the memory's `Mem.store`. -/
@[spec] theorem Spec.exec_store {tgt : Target} (t : Ty) (v p : Opd) (al : Nat) :
    Triple (Inst.exec ρ (.store t v p al false) [] fp (tgt := tgt))
      (wp (do
        let x ← v.eval ρ
        let r ← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)
        memWrite (·.store t r.1 x r.2)
        return Val.unit) Q E) Q E :=
  triple_of_eq (by simp [Inst.exec]) Q E

/-! ### Atomics (docs: memory model and atomic orderings, "Atomic accesses on one thread")

On one thread an atomic `load` or `store` reads and writes as the plain access (`Inst.exec` ignores
its atomic part), so its spec hands over to the plain access's (`Spec.exec_load_int`,
`Spec.exec_load_ptr`, `Spec.exec_store`, …). `cmpxchg` and `atomicrmw` (not volatile) evaluate
their operands, draw their internal choice if any, then run the memory's `Mem.rmw` with their update
(`Spec.liftMemM` leaves it in the VC, for the laws of `IR/Memory/Atomic.lean`); a `fence` does
nothing. Their `nosync` check is at the end of their step (`nosyncLate`, `Spec.nosyncLateM`,
`IR/Spec/Block.lean`). -/

@[spec] theorem Spec.exec_load_atomic {tgt : Target} (t : Ty) (p : Opd) (al : Nat) (md : ValMd)
    (a : Atomic) :
    Triple (Inst.exec ρ (.load t p al false md (some a)) [] fp (tgt := tgt))
      (wp (Inst.exec ρ (.load t p al false md) [] fp (tgt := tgt)) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem Spec.exec_store_atomic {tgt : Target} (t : Ty) (v p : Opd) (al : Nat) (a : Atomic) :
    Triple (Inst.exec ρ (.store t v p al false (some a)) [] fp (tgt := tgt))
      (wp (Inst.exec ρ (.store t v p al false) [] fp (tgt := tgt)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- **`cmpxchg`** (not volatile): the pointer and the two values, a `weak` one's spurious failure
(`spuriousOf` of an internal choice), then `Mem.rmw` with `cmpxchgUpd` at `cmpxchgAlign`, then the
check of what a pointer comparison reads under `captures` (`cmpxchgCapture`, nothing at an integer
type). -/
@[spec] theorem Spec.exec_cmpxchg {tgt : Target} (t : Ty) (p c n : Opd) (al : Nat) (weak : Bool)
    (so fo : AtomicOrd) (sc : SyncScope) :
    Triple (Inst.exec ρ (.cmpxchg t p c n al weak false so fo sc) [] fp (tgt := tgt))
      (wp (do
        let r ← (← (← p.eval ρ).asPtr).resolveR t.storeSize (cmpxchgAlign t al)
        let c ← c.eval ρ
        let n ← n.eval ρ
        let spurious ← if weak then do pure (spuriousOf (← chooseInt)) else pure false
        let x ← liftMem (·.rmw t r.1 r.2 (cmpxchgUpd t c n spurious))
        cmpxchgCapture t c x
        return x) Q E) Q E :=
  triple_of_eq (by simp [Inst.exec]) Q E

/-- **`atomicrmw`** (not volatile) on an integer type: the pointer and the operand, then `Mem.rmw`
with `rmwIntUpd` (the floating-point `fadd`/`fsub` draw a NaN candidate first; not covered here). -/
@[spec] theorem Spec.exec_atomicrmw_int {tgt : Target} (op : RmwOp) (w : Nat) (p v : Opd) (al : Nat)
    (a : Atomic) :
    Triple (Inst.exec ρ (.atomicrmw op (.int w) p v al false a) [] fp (tgt := tgt))
      (wp (do
        let r ← (← (← p.eval ρ).asPtr).resolveR (Ty.int w).storeSize (alignOr (.int w) al)
        let x ← v.eval ρ
        liftMem (·.rmw (.int w) r.1 r.2 (rmwIntUpd op (.int w) x))) Q E) Q E :=
  triple_of_eq (by cases op <;> simp [Inst.exec]) Q E

/-- **`fence`**: nothing, on one thread. -/
@[spec] theorem Spec.exec_fence {tgt : Target} (a : Atomic) :
    Triple (Inst.exec ρ (.fence a) [] fp (tgt := tgt)) (wp (pure Val.unit : M Val) Q E) Q E :=
  triple_of_eq rfl Q E

end Insts

end LLVM2Lean.IR
