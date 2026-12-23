import FVM.Core.Memory.BodyWalk
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.LoadCheck
import LLVM2Lean.IR.Own.Arr
import LLVM2Lean.IR.Own.BodySpecs
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.Writers
import FVM.Core.Choice.Partial
import FVM.Core.Effects.Rets

/-!
# `llvm_bwalk`: the body walk on LLVM's blocks

The Core's body walk (`FVM/Core/Memory/BodyWalk.lean`) on a block of an LLVM function in body mode
(the body's state `Body stL R As Φ s`), with LLVM's literal set (`llvmNames`,
`logicNames`, the `using` facts). The block is walked over the block monad as it is written: its
structure (`fnBody`, `blockB`, `instsB`, `stepI`, `execK`, `execMemK`, `execCasK`, `termB`,
`leaveB`, `jumpB`, `Func.block?`) is in the unfold set, unfolded where the walk meets it, with no
flattening of the block's run beforehand; a block stated over its run (`runBM_one_body`'s form) is
first taken back to the block monad (`bw_toRun`). The memory-free steps go through the
`@[lspec_pres]` table (LLVM's whole-state per-instruction specifications); the memory steps through
the body forms of their local specifications (`IR/Own/BodySpecs.lean`, wrapped by `bodySpecAtLit`
or `bodySpec0`), given per block; the effect checks through the originals' guarded whole-state
specifications, and the charge of a call's `byval` copies through the whole-state specifications
keyed on the literal call (`@[bwalk_spec]`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory MemModel MemInst MProp

-- The closed unfold set of LLVM's steps: the definitions `attribute [spec]` gives `vcgen` to
-- unfold (`IR/Spec/Block.lean`, `IR/Spec/Inst.lean`), each unfolded one step where the walk meets
-- it. Two of `vcgen`'s are not here: `resumeI` (a call's resumption) is walked through
-- `triple_resumeI_ret` (`IR/Own/CallBody.lean`), for a callee that returns, when that module is
-- imported; `resumeInvoke` is neither unfolded nor specified, so a block that ends in `invoke`
-- stops with "no spec".
attribute [bwalk_unfold] gepIdxs Val.asIdxs poisonInits allocaStep allocaStatic exitParams
  poisonParam poisonArg freeCopy argAtExit poisonDead evalCallArgs checkCallArgs checkArg
  checkStoreBacks raiseRefused makeCopies
-- A `cmpxchg`'s capture check (`cmpxchgCapture`): nothing at an integer type, the walk unfolds it.
attribute [bwalk_unfold] cmpxchgCapture

-- The charge of a call's `byval` copies and its release, as `vcgen` takes them: keyed on the
-- literal call, the charge decided by whether an argument is `byval` (`anyByval`, which the literal
-- set evaluates), or on a zero charge (an intrinsic's arguments) (`IR/Spec/Block.lean`). The first
-- two are also `@[lspec_pres]` where `IR/Own/CallBody.lean` is imported; tagged here as well on
-- purpose, so that the glue alone walks a call's charge (a file importing both has each in the
-- tree twice; the second copy is tried only when the first did not apply, and fails the same way).
attribute [bwalk_spec] Spec.chargeCopies_call Spec.releaseCopies_call Spec.chargeCopies_zero
  Spec.releaseCopies_zero

-- The block structure (`IR/Spec/Block.lean`): the walk steps through a block's program of the
-- block monad as it is, each definition unfolded where it meets it.
attribute [bwalk_unfold] fnBody blockB instsB stepI execK execMemK execCasK termB leaveB jumpB
  Func.block?

-- The effect check of a plain `load` or `store` through a local, as the originals take it: guarded
-- by `EffectOK`, the state kept (`IR/Spec/Mem.lean`). `lvcgen` takes the policed local form.
attribute [bwalk_spec] Spec.checkInstEffect_load_ok Spec.checkInstEffect_store_ok

-- The module's `nosync` check after a plain `load` or `store`: nothing (`IR/Spec/Block.lean`).
attribute [bwalk_spec] Spec.nosyncLate_load Spec.nosyncLate_store

-- A plain `store`, as the originals walk it (`lvcgen` unfolds `Inst.exec` instead).
attribute [bwalk_spec] Spec.exec_store

-- A pointer with provenance, its own resolution at its use (`PPtr.resolveR`, docs: pointers,
-- "Resolving a pointer made from an integer").
attribute [bwalk_spec] Spec.resolveR_val

section
variable {w : Who}

/-- `body_loadInt32G_negIdx` (`IR/Own/BodySpecs.lean`) with its stride the literal the walk meets
(`4 : Int`, the gep's `allocSize` rewritten by the literal set), so that it matches at reducible
transparency. -/
theorem body_loadInt32G_negIdx' {m₀ : Mem} {e : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) (ptrBelow e (L * 4)) bs xs)
    (k : BitVec 64) (hk0 : 0 < k.toNat) (hk : k.toNat ≤ xs.length) (hL : xs.length = L)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val (ptrAddZ e ((0#64 - k).toInt * 4))) 4)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownStoredG m₀ 32 (ptrBelow e (L * 4)) π acc 4 L bs ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val (xs.getD (xs.length - k.toNat) 0)) ∧ Φ s) ∧
        (ownStoredG m₀ 32 (ptrBelow e (L * 4)) π acc 4 L bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  body_loadInt32G_negIdx Φ hK hR k hk0 hk hL D F

end

section
variable {w : Who}

/-- **The frame pop of a function that roots no argument, in body mode** (`ltripleL_popFrame_keptU`):
no atom touched, the facts `Φ` becoming `St.Kept s₀`. -/
theorem body_popFrame_keptU (s₀ : St) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → InCall s₀ s ∧ TopFrameEmpty s.mem) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ St.Kept s₀ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_popFrame_keptU s₀ Φ hΦ F (fun _ _ _ _ => False) D).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hF⟩ => ⟨hΦ, hF⟩) (fun _ _ _ _ _ ⟨hk, hF⟩ => ⟨⟨rfl, hk⟩, hF⟩)
    (fun _ _ _ _ h => h)

end

/-- **Inside a call from `s₀`, an innermost frame owning no block**: the facts of a body that
allocates nothing (`InCall s₀ s ∧ TopFrameEmpty s.mem`), which its `ret` turns into `St.Kept s₀`
(`body_popFrame_keptU`). -/
abbrev InBody (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

/-- The state entering a function from `s₀` is inside its call, its frame empty. -/
theorem inBody_enter (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s₀ : St) :
    InBody s₀ (enterSt cfg f a s₀) :=
  ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩

/-- The facts of a body pass an oracle draw (an environment answer, an internal choice): the
counter's tick changes neither the memory nor the activations. -/
theorem InBody.bump {s₀ s : St} (k : ChoiceKind) (h : InBody s₀ s) :
    InBody s₀ (HasTicks.bump s k) :=
  ⟨⟨h.1.frames, h.1.blocks, h.1.contents, h.1.acts, h.1.active, h.1.tagged, h.1.usedAt,
    h.1.errno⟩, h.2⟩

section
variable {w : Who}

/-- The values-owned array under a frame, its guards pulled out. -/
theorem sep_ownReadsG {m₀ : Mem} {wd : Nat} {q : Ptr} {π : Perm} {acc : Mem.Access} {al : Nat}
    {ys : List (BitVec wd)} {F : LProp} {r : Res BlockId (BlockId × Nat) (Option Byte) Live} :
    (ownReadsG m₀ wd q π acc al ys ∗ F) r ↔
      IntsOK m₀ wd q al ys.length acc ∧ (ownReads m₀ wd q π ys ∗ F) r :=
  ⟨fun ⟨a, b, hj, ⟨hok, ha⟩, hF⟩ => ⟨hok, a, b, hj, ha, hF⟩,
    fun ⟨hok, a, b, hj, ha, hF⟩ => ⟨a, b, hj, ⟨hok, ha⟩, hF⟩⟩

/-- **An in-place writer's load of element `j / 4`** (atom `ownReadsG`), in the body view's shape
(`ltripleL_loadInt32R`). -/
theorem body_loadInt32R {m₀ : Mem} {a : Ptr} {π : Perm} {acc : Mem.Access} (Φ : St → Prop)
    (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (ys : List (BitVec 32)) (j : Nat) (hj : j / 4 < ys.length) (hj4 : j % 4 = 0)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val (a.add j)) 4)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownReadsG m₀ 32 a π acc 4 ys ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val (ys.getD (j / 4) 0)) ∧ Φ s) ∧
        (ownReadsG m₀ 32 a π acc 4 ys ∗ F) r) (fun _ _ _ _ => False) D :=
  (ltripleL_loadInt32R (π := π) (acc := acc) Φ hB ys j F (fun _ _ _ _ => False) D hj hj4
    rfl).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownReadsG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hok, hr⟩ => ⟨⟨hv, hΦ⟩, sep_ownReadsG.2 ⟨hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

/-- **An in-place writer's store of element `j / 4`** (atom `ownReadsG`, its list updated at
`j / 4`), in the body view's shape (`ltripleL_storeInt32R`). -/
theorem body_storeInt32R {m₀ : Mem} {a : Ptr} (Φ : St → Prop)
    (hB : ∀ s, Φ s → (globOf s.mem).blocks = (globOf m₀).blocks)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (ys : List (BitVec 32)) (j : Nat) (v : Val) (hj : j / 4 < ys.length) (hj4 : j % 4 = 0)
    (hv : v = .int 32 (.val (i32D v))) (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val (a.add j)) v 4) : M Unit)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownReadsG m₀ 32 a Perm.full .write 4 ys ∗ F) r)
      (fun u _ s _ r => (u = () ∧ Φ s) ∧
        (ownReadsG m₀ 32 a Perm.full .write 4 (ys.set (j / 4) (i32D v)) ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_storeInt32R Φ hB hkeep ys j v F (fun _ _ _ _ => False) D hj hj4 rfl hv).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownReadsG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hΦ, hok, hr⟩ =>
      ⟨⟨rfl, hΦ⟩, sep_ownReadsG.2 ⟨by rw [List.length_set]; exact hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

end

section
variable {w : Who}

/-- **The load of element `0` at the array's own pointer** (atom the guarded stored bytes), in the
body view's shape (`ltripleL_loadIntG_ownArr_base` at `i32`, alignment 4). -/
theorem body_loadInt32G_stored_base {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 32)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsInts 32 (globOf s.mem) q bs xs)
    (h0 : 0 < xs.length) (hL : xs.length = L) (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val q) 4)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownStoredG m₀ 32 q π acc 4 L bs ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val (xs.getD 0 0)) ∧ Φ s) ∧
        (ownStoredG m₀ 32 q π acc 4 L bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadIntG_ownArr_base (wd := 32) (al := 4) (by decide) (m₀ := m₀) (π := π) (acc := acc)
    Φ hK hR F (fun _ _ _ _ => False) D h0 hL).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hr⟩ => let ⟨hok, hr⟩ := sep_ownStoredG.1 hr; ⟨hΦ, hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hok, hr⟩ => ⟨⟨hv, hΦ⟩, sep_ownStoredG.2 ⟨hok, hr⟩⟩)
    (fun _ _ _ _ h => h)

end

namespace Tactic

open Lean Meta Elab Tactic FVM.Memory.BodyWalk

/-- The element reads of a literal environment the walk meets after a read decided `some` (`ρ[i]` with
its bound): the LLVM simplification set states them on `ρ[i]?` only. -/
def bwalkNames : Array Name := #[``List.getElem_toArray, ``List.getElem_cons_zero,
  ``List.getElem_cons_succ]

/-- The reads of a literal environment (`ρ[i]?` on `[…] ++ […]`), the walk's first try on an operand
read's `match`. -/
def readNames : Array Name := #[``List.getElem?_toArray, ``List.getElem?_cons_zero,
  ``List.getElem?_cons_succ, ``List.cons_append, ``List.nil_append, ``List.append_nil]

/-- `llvm_bwalk [spec, …] using fact, …`: the body walk of an LLVM block in body mode (module doc). -/
syntax (name := llvmBwalk) "llvm_bwalk" (" [" term,* "]")? (" using " term,+)? : tactic

@[tactic llvmBwalk] def evalLlvmBwalk : Tactic := fun stx => do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  replaceMainGoal [← g.replaceTargetDefEq ty]
  -- a block stated over its run (`pushExcept`) is walked over the block monad
  if let some x := tripleProg? ty then
    if x.isAppOf ``ExceptT.run then
      evalTactic (← `(tactic| refine FVM.Memory.bw_toRun ?_))
  -- a block stated from its cut entry is opened first, so that the specifications and facts see
  -- the entry's variables
  replaceMainGoal [← openEntry (← getMainGoal)]
  let specs ← elabSpecs (if stx[1].isNone then #[] else stx[1][1].getSepArgs)
  let facts ← elabFacts (if stx[2].isNone then #[] else stx[2][1].getSepArgs)
  withMainContext do
    let t2 ← IO.monoNanosNow
    let cfg ← Config.make specs (llvmNames ++ logicNames ++ bwalkNames) facts #[] readNames
    let t3 ← IO.monoNanosNow
    let gs ← start cfg (← getMainGoal)
    let (a, b) ← cfg.steps.get
    trace[Meta.debug] "bwalk: {a} steps, {b} specs, {gs.length} VCs; Config.make {(t3 - t2) / 100000}e-4 s; {← cfg.report}"
    replaceMainGoal gs

/-- `llvm_bentry`: opens a block stated from its cut entry (`BodyWalk.openEntry`: the entry's
variables by their binders' names, its facts as hypotheses, the arguments substituted), so that a
script names the facts (`rename_i`) and derives from them before `llvm_bwalk`. -/
syntax (name := llvmBentry) "llvm_bentry" : tactic

@[tactic llvmBentry] def evalLlvmBentry : Tactic := fun _ => do
  replaceMainGoal [← openEntry (← getMainGoal)]

end Tactic

end LLVM2Lean.IR.Own
