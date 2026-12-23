import LLVM2Lean.IR.CallKept.Logic
import LLVM2Lean.IR.CallKept.Local
import LLVM2Lean.Tests.IR.CallKept.Main

/-!
# Tests for `LLVM2Lean.IR.CallKept.Logic`

* **The worked example** (`store_after_call`): a caller owns a block's bytes and record
  (`blockPt`) and knows the access guard of a pointer into it; it calls an arbitrary function and
  then stores into the block (`store_localG`). The bytes and the record cross the call by the
  frame rule (the callee's contract frames them); the access guard crosses it by the call rule
  (`Module.call_rule_accessOK`); the store's rule then applies (`LTriple.memOpF`). The example is
  a program shape, not a caller's code.
* **At the caller** (`call_resume_store`): the callee's run, then `fnResume`'s continuation of the
  caller's frame (`ltripleL_fnResume_ret_callKept`, `IR/CallKept/Local.lean`) to the continued frame
  `resumedFrame fr v'` (`kt_fnResume_inst`), then the caller's store step at that frame, whose triple
  is the hypothesis `hstore`. The access policy's `LTriple.policedStore`
  (`IR/Spec/MemModel/Policy.lean`) gives a store's triple under a fact on the policy state, but no
  call rule carries such a fact across a call yet. The other hypotheses: the callee's contract, the
  resume's whole-state triple (its errors and divergence, any contract's), and `hplain` (the call's
  arguments end plainly).
* **The guards on a concrete run**: a caller with a pushed frame and an `alloca`'d block calls
  `@f` of `LLVM2Lean.Tests.IR.CallKept.Main` (which itself makes a `byval` call into a `tail` call); after
  it, the frames are not empty, the block is visible, and a store into it then a load give the
  stored value.
* The call rule's instances and the stable facts' closure; across a `tail` call, the caller's
  relation `CallerSusp` (`callStable_callerSusp`) carried by the call rule from the suspension
  through the callee, then `fnResume`'s reveal (`kt_fnResume_callKept`) giving `CallKept` back.
-/

namespace LLVM2Lean.Tests.IR.CallKept.Logic

open Std.WP

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.Frontend FVM.SemM
  FVM.Memory MemModel MProp
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The worked example -/

/-- **A store into the caller's block after a call.** The caller owns block `r.blk`'s accessed
bytes in full and its record (alive), and the access guard of `r` for a write holds of the global
part. The callee's contract is any local triple from `P` to `Q` (plain owned assertions) with
error assertion `QE`. After the call the caller stores `v` at `r`: it ends owning the bytes of `v`,
the callee's `Q`, and the access guard still holds. An error of the call keeps the caller's block
(the frame survives errors); the store has no failure. -/
theorem store_after_call {cfg : SemCfg} {m : Module} (c : CallTarget)
    (t : Ty) (r : Ptr) (v : Val) (a : Nat) (ht : t.storable = true) (hv : t.admits v = true)
    (q : Perm) (f : BlockId × Nat → Option Byte) (P Q : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hcallee : LTriple stL (Module.call cfg m c) (fun _ _ _ => P) (fun _ _ _ _ => Q) QE D) :
    LTriple stL (Module.call cfg m c >>= fun _ => memOp stL id (Op.store {} t (.val r) v a) : M Unit)
      (fun _ s _ res => (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive
          ∗ P) res ∧ AccessOK (globOf s.mem) r t.storeSize a .write)
      (fun _ _ s _ res => (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
          (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive ∗ Q) res ∧
        AccessOK (globOf s.mem) r t.storeSize a .write)
      (fun e s hi => blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive
          ∗ QE e s hi) D := by
  -- the call: the caller's block by the frame rule, the access guard by the call rule
  have hC := Module.call_rule_accessOK (hcallee.frame
    (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive))
    r t.storeSize a .write
  -- the store: its `LocalG`, the access guard kept (`glob` unchanged), the callee's `Q` framed
  have hS := (LTriple.memOpF (L := stL) (ι := id) (QE := fun _ _ _ _ => False) (D := D)
    (store_localG t r v a ht hv q f)
    (φ := fun g => AccessOK g r t.storeSize a .write)
    (ψ := fun _ g' => AccessOK g' r t.storeSize a .write)
    (F := fun _ _ _ => True) (fun _ _ _ _ h => h) (fun _ h => h)
    (fun _ _ _ h hg' => by rw [hg']; exact h) (fun _ h => h.elim)).frame Q
  refine LTriple.bind hC fun _ => hS.conseq ?_ ?_ ?_
  · rintro _ _ _ _ ⟨⟨r₁, r₂, hj, hB, hQ⟩, hA⟩
    exact ⟨r₂, r₁, hj.comm, hQ, ⟨hA, trivial⟩, hB⟩
  · rintro _ _ _ _ _ ⟨r₁, r₂, hj, hQ, ⟨hA, -⟩, hB⟩
    exact ⟨⟨r₂, r₁, hj.comm, hB, hQ⟩, hA⟩
  · rintro _ _ _ _ ⟨_, _, _, _, h⟩
    exact h.elim

/-! ## The guards on a concrete run -/

/-- Initialise the module of `LLVM2Lean.Tests.IR.CallKept.Main`, push a caller's frame, `alloca` an `i32`
slot, call `fname`, then store `9` into the slot and load it back: whether, before and after the
call, the frames are not empty and the slot's block is visible, and the value loaded. -/
def guardsAcross (src fname : String) (args : List Val := []) : Option (Bool × Bool × Option Val) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.funcs.findIdx? (·.name == fname) with
    | none => none
    | some fi =>
      let guards (s : St) (p : Ptr) : Bool :=
        !s.mem.frames.isEmpty &&
          match (globOf s.mem).blocks[p.blk]? with
          | some k => !k.hidden
          | none => false
      let x : M (Bool × Bool × Val) := do
        initModule m
        memWrite fun mm => .ok mm.pushFrame
        let p ← liftMem fun mm => mm.alloca 4 4 false 0
        let b₀ := guards (← get) p
        let _ ← Module.call {} m { code := .fn fi, args }
        let b₁ := guards (← get) p
        memWrite (·.store (.int 32) (.val p) (.int 32 (.val 9)) 4)
        let w ← memRead (·.load (.int 32) (.val p) 4)
        return (b₀, b₁, w)
      match (x.run Orc.zero { mem := Mem.empty } :
          T Event (Except Outcome (Bool × Bool × Val) × St)) with
      | .ret _ (.ok (b₀, b₁, w), _) => some (b₀, b₁, some w)
      | .ret _ (.error _, _) => some (false, false, none)
      | .div _ => none

-- Around `@f()` (a `byval` call into a `tail` call): the guards hold before and after, and the
-- store after the call is read back.
#guard match guardsAcross Tests.IR.CallKept.src "f" with
  | some (true, true, some (.int 32 (.val x))) => x.toNat == 9
  | _ => false

/-! ## The instances and the closure of stable facts -/

/-- `alloca`'s guard across a call, in the local triple. -/
example {cfg : SemCfg} {m : Module} (c : CallTarget)
    (P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (h : LTriple stL (Module.call cfg m c) P Q QE D) :
    LTriple stL (Module.call cfg m c) (fun o s hi r => P o s hi r ∧ s.mem.frames ≠ [])
      (fun v o s hi r => Q v o s hi r ∧ s.mem.frames ≠ []) QE D :=
  Module.call_rule_frames_ne_nil h

/-- Both guards, and the access guard of every pointer of a list, at once. -/
example {cfg : SemCfg} {m : Module} (c : CallTarget) (ps : List Ptr)
    (P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (h : LTriple stL (Module.call cfg m c) P Q QE D) :
    LTriple stL (Module.call cfg m c)
      (fun o s hi r => P o s hi r ∧
        (s.mem.frames ≠ [] ∧ ∀ p ∈ ps, AccessOK (globOf s.mem) p 8 8 .write))
      (fun v o s hi r => Q v o s hi r ∧
        (s.mem.frames ≠ [] ∧ ∀ p ∈ ps, AccessOK (globOf s.mem) p 8 8 .write)) QE D :=
  Module.call_rule (callStable_frames_ne_nil.and
    (CallStable.all fun p => CallStable.all fun (_ : p ∈ ps) =>
      callStable_accessOK p 8 8 .write)) h

/-- A `tail` call in the call rule: from the caller's relation `CallerSusp` at the suspension of
its frame `fr` (where the hide has run), through the callee's triple, then `fnResume`'s triple:
when `fnResume` continues the frame, `CallKept` from the caller's global part `g` before the call
instruction. -/
example {cfg : SemCfg} {m : Module} (t : CallTarget) (fr : FnFrame) (g : Glob)
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QR : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : CallFrame ⊕ Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hcallee : LTriple stL (Module.call cfg m t) P QR QE D)
    (hres : ∀ r, LTriple stL (fnResume m fr r) (QR r) Q QE D) :
    LTriple stL (Module.call cfg m t >>= fnResume m fr)
      (fun o s hi res => P o s hi res ∧ CallerSusp m fr g (globOf s.mem))
      (fun x o s hi res => Q x o s hi res ∧ ∀ cf, x = .inl cf → CallKept g (globOf s.mem))
      QE D :=
  LTriple.bind (Module.call_rule (callStable_callerSusp m fr g) hcallee) fun r =>
    (hres r).andTriple (D' := DivPost.partial) (kt_fnResume_callKept m fr r g)

/-- The state form: a call keeps a stable fact on every run that returns. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) (q : Ptr) :
    KT (fun s => AccessOK (globOf s.mem) q 4 4 .read) (Module.call cfg m c)
      (fun _ s => AccessOK (globOf s.mem) q 4 4 .read) :=
  Module.call_stable cfg m (callStable_accessOK q 4 4 .read) c

/-! ## The worked example at the caller: the call, its resume, the store

`store_after_call` above is a program shape. Here the caller's own steps around the call are
included: the callee's run (`Module.call`, by its contract), then `fnResume`'s continuation of the
caller's frame after a return (`ltripleL_fnResume_ret_callKept`, the call's arguments ending
plainly) to the frame it names, `resumedFrame fr v'` (a `call` instruction's site, `fr.k = .inst`:
`kt_fnResume_inst`), then the caller's next step at that frame, the store into its block. The block
crosses the call and the resume by the frame rule, and the caller's relation from the suspension
(`CallerSusp`) by the call rule, which the resume turns into `CallKept` from the caller's state
before the call. The store's triple at the continued frame is the hypothesis `hstore`: the access
policy's `LTriple.policedStore` needs a fact on the policy state that no call rule carries across a
call yet. The callee's contract is any local
triple that returns (an unwinding would resume at a landing pad or leave the caller's frame, which
this example does not take); its errors `QE` and divergence `D`, and the resume's errors `EΦ`, are
any contract's, so a contract without UB (`kindQE κ False`, `DivPost.total`) composes. -/

/-- The frame `fnResume` continues after a `call` instruction returned `v'` (`fr.k = .inst`). -/
def resumedFrame (fr : FnFrame) (v' : Val) : FnFrame :=
  { fr with pc := fr.pc + 1, env := fr.env.push v', tail := false, site := default,
            calleeRet := {}, callArgs := [], copyCharge := 0, calleeLate := {} }

/-- **The resume of a `call` instruction names the continued frame**: every run of
`fnResume … (.ret v)` that returns continues `resumedFrame fr v'` for the checked result `v'`. -/
theorem kt_fnResume_inst (m : Module) (fr : FnFrame) (v : Val) (hk : fr.k = .inst) :
    KT (fun _ => True) (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret))
      (fun x _ => ∃ v', x = .inl (.fn (resumedFrame fr v'))) := by
  unfold fnResume
  simp only [hk]
  repeat' (first
    | refine KT.any_bind fun v' => ?_
    | split)
  all_goals
    refine KT.pure _ fun _ _ => ⟨v', ?_⟩
    obtain ⟨⟩ := fr
    simp_all [resumedFrame]

/-- **A call, its resume and a store into the caller's block, at the caller.** The caller owns `B`
(its block) and, at the suspension of its frame `fr` on the call to `t`, holds `CallerSusp` from
its global part `g` before the call. The callee's contract returns a value `v` with `QV v`. After
the resume to the continued frame `resumedFrame fr v'`, the caller's step `k` (the store) runs from
`B ∗ QV v` and `CallKept g`; its triple at that frame is the hypothesis `hstore`. -/
theorem call_resume_store {cfg : SemCfg} {m : Module} (t : CallTarget) (fr : FnFrame) (g : Glob)
    (hplain : ∀ a ∈ fr.site.args, PlainEnd a.attrs) (B : LProp)
    (P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event) (QV : Val → LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hcallee : LTriple stL (Module.call cfg m t) P
      (fun r _ _ _ res => match r with | .ret v => QV v res | .unwind _ => False) QE D)
    (EΦ : Outcome → St → List Event → Prop)
    (hres : ∀ v, Triple (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) (fun _ _ _ => True)
      (fun x _ _ _ => ∃ v', x = .inl (.fn (resumedFrame fr v'))) (EΦ, D))
    {β : Type} (k : CallFrame ⊕ Ret → M β)
    (QS : β → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event)
    (hstore : ∀ v v', LTriple stL (k (.inl (.fn (resumedFrame fr v'))))
      (fun _ s _ res => (B ∗ QV v) res ∧ CallKept g (globOf s.mem)) QS
      (fun e s hi res => (B ∗ QE e s hi) res ∨ (EΦ e s hi ∧ ∃ v, (B ∗ QV v) res)) D) :
    LTriple stL (Module.call cfg m t >>= fun r => fnResume m fr r >>= k)
      (fun o s hi res => (B ∗ P o s hi) res ∧ CallerSusp m fr g (globOf s.mem)) QS
      (fun e s hi res => (B ∗ QE e s hi) res ∨ (EΦ e s hi ∧ ∃ v, (B ∗ QV v) res)) D := by
  -- the callee: the block by the frame rule, the caller's relation by the call rule
  have hC := (Module.call_rule (callStable_callerSusp m fr g) (hcallee.frame B)).conseq
    (QE' := fun e s hi res => (B ∗ QE e s hi) res ∨ (EΦ e s hi ∧ ∃ v, (B ∗ QV v) res))
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => .inl h)
  refine LTriple.bind hC fun r => ?_
  cases r with
  | unwind e =>
    -- the callee's contract does not unwind
    exact ltripleL_of_false fun _ _ _ _ ⟨⟨_, _, _, _, h⟩, _⟩ => h
  | ret v =>
    -- the resume to the continued frame, then the store there
    refine LTriple.bind (Q := fun x _ s _ res => (∃ v', x = .inl (.fn (resumedFrame fr v'))) ∧
        (B ∗ QV v) res ∧ ∀ cf, x = .inl cf → CallKept g (globOf s.mem)) ?_ fun x => ?_
    · exact (ltripleL_fnResume_ret_callKept m fr v g hplain (hres v) (B ∗ QV v)).conseq
        (fun _ _ _ _ ⟨h, hs⟩ => ⟨⟨trivial, h⟩, hs⟩) (fun _ _ _ _ _ ⟨⟨hx, h⟩, hk⟩ => ⟨hx, h, hk⟩)
        (fun _ _ _ _ ⟨he, h⟩ => .inr ⟨he, v, h⟩)
    · refine LTriple.pure_pre (φ := ∃ v', x = .inl (.fn (resumedFrame fr v'))) (fun ⟨v', hx⟩ => ?_)
        |>.pre fun _ _ _ _ ⟨hx, h⟩ => ⟨hx, h⟩
      subst hx
      exact (hstore v v').pre fun _ _ _ _ ⟨h, hk⟩ => ⟨h, hk _ rfl⟩

/-- The resume's whole-state triple of the example, for every error and partial divergence:
`kt_fnResume_inst` at a `call` instruction's site. -/
example (m : Module) (fr : FnFrame) (v : Val) (hk : fr.k = .inst) :
    Triple (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) (fun _ _ _ => True)
      (fun x _ _ _ => ∃ v', x = .inl (.fn (resumedFrame fr v'))) anyErr :=
  kt_fnResume_inst m fr v hk

end LLVM2Lean.Tests.IR.CallKept.Logic
