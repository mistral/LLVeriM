import Equiv.Whole.UBFreeOracleIndepBInit
import Equiv.Whole.UBFreeOracleIndepBAddrs

/-!
# Oracle independence (B), share E: an environment frame's resume

`envResume_self` proves share E's resume half,
`EnvResumeStmt` (G's `UBFreeOracleIndepBRun`) for `CFAvoid m A`.
The statement is spelled out here, so this file does not import G; G's `EnvResumeStmt` for
`CFAvoid m A` is `envResume_self` itself. Resuming an environment frame with a
result that avoids the argv blocks `A` is blind to the layout under `MemJ A`, and what it returns
avoids `A`:

* the start frame (`EnvExit.main`) receiving a value: it sets the exit flag (a field other than the
  memory) and returns the frame with the same arguments; receiving an exception, it passes the
  exception on (`RetAvoid` from the hypothesis);
* a frame already in exit processing: returns itself (a value), or `trap` (an exception);
* a callback's result handed back to the environment (`exit = none`): the callee claims are read
  from the activations, not the memory; clearing them is a `modify` of a field other than the
  memory; `noteHeld` reads the block records only through whether a block has escaped
  (`recEscaped`), which renaming keeps (`noteHeld_blind`); escaping the result's blocks
  (`Mem.escapeVal`) commutes with renaming and keeps `MemJ` (`escapeVal_blind`), since it changes
  no address, size, alignment, liveness, content or frame. An exception from a callback is
  `unsupported`.

Neither DeclsBuiltin nor `handlers = []` is needed as a premise. The exit value is the second
conjunct of `CFAvoid m A (.env e)`; the start frame receiving `v` stores
`exit := some (.ret v)`, which avoids `A` by `RetAvoid`, and makes the third conjunct
(`exit = none → NotMallocD m e.decl`) vacuous. `MemJ.escape` carries `noHeap`
(the block kinds are unchanged).

At the frame level (`EnvResumeStmt` at `SelfB`, invariant `InvB A`),
`envResume_selfB` lifts the proof: `EnvFrame.resume` keeps the address table (`fixes_envResume`)
and `handlers = []` (`IR.envResume_noHandlers`).
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

/-! ## Escape under renaming -/

theorem blind_escape (m : Mem) (b : BlockId) : Mem.blind (m.escape b) = (Mem.blind m).escape b := by
  simp only [Mem.blind, Mem.escape, Mem.modifyMeta]
  congr 1
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split <;> cases (m.blocks[i]?) <;> rfl

theorem AddrRen.escape {m m' : Mem} (h : AddrRen m m') (b : BlockId) :
    AddrRen (m.escape b) (m'.escape b) := by
  unfold AddrRen at h ⊢
  rw [blind_escape, blind_escape, h]

theorem MemJ.escape {A : List BlockId} {m : Mem} (h : MemJ A m) (b : BlockId) :
    MemJ A (m.escape b) where
  inv :=
    { placed := h.inv.placed.modifyMeta b (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ hl => .inl hl)
      alive := by
        intro c k hk hc
        rw [Mem.escape, Mem.meta?_modifyMeta] at hk
        split at hk
        · obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk
          exact h.inv.alive c k₀ hk₀ hc
        · exact h.inv.alive c k hk hc }
  noFrag := h.noFrag
  noFrame := h.noFrame
  noHeap := by
    intro c k fam hk
    rw [Mem.escape, Mem.meta?_modifyMeta] at hk
    split at hk
    · obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact h.noHeap c k₀ fam hk₀
    · exact h.noHeap c k fam hk

theorem escapeVal_ren (v : Val) {A : List BlockId} :
    ∀ {m m' : Mem}, AddrRen m m' → MemJ A m → MemJ A m' →
      AddrRen (m.escapeVal v) (m'.escapeVal v) ∧ MemJ A (m.escapeVal v) ∧ MemJ A (m'.escapeVal v) := by
  unfold Mem.escapeVal
  generalize v.ptrBlocks = bs
  induction bs with
  | nil => intro m m' h hJ hJ'; exact ⟨h, hJ, hJ'⟩
  | cons b bs ih =>
    intro m m' h hJ hJ'
    simp only [List.foldl_cons]
    exact ih (h.escape b) (hJ.escape b) (hJ'.escape b)

/-- **Escaping a value's blocks is a blind write** under `MemJ A`. -/
theorem escapeVal_blind (A : List BlockId) (v : Val) :
    WriteBlind (MemJ A) (fun mm => (Except.ok (mm.escapeVal v) : Except Outcome Mem).map
      fun m1 => ((), m1)) := by
  intro m m' h hJ hJ'
  obtain ⟨h1, h2, h3⟩ := escapeVal_ren v h hJ hJ'
  exact .inr (.inr (.inr ⟨(), _, _, rfl, rfl, h1, h2, h3⟩))

/-! ## `noteHeld` reads the records only through escape -/

theorem recEscaped_blind (m : Mem) (b : BlockId) :
    recEscaped (Mem.blind m).meta? b = recEscaped m.meta? b := by
  simp only [recEscaped, Mem.blind, Mem.meta?, Array.getElem?_map]
  cases m.blocks[b]? <;> rfl

theorem noteHeld_congr (s : St) {rd rd' : BlockId → Option BlockMeta}
    (h : ∀ b, recEscaped rd b = recEscaped rd' b) (qs : List Ptr) :
    s.noteHeld rd qs = s.noteHeld rd' qs := by
  have h1 : ∀ held b, heldIn held rd b = heldIn held rd' b := by
    intro held b; simp only [heldIn, h]
  have h2 : ∀ held q, rootSetsIn held rd q = rootSetsIn held rd' q := by
    intro held q; simp only [rootSetsIn, h1]
  have h3 : ∀ named acts held b T, heldAdd named acts rd held b T = heldAdd named acts rd' held b T := by
    intros; simp only [heldAdd, h]
  simp only [StG.noteHeld, h2, h3]

/-- **`noteHeld` at the state's own records commutes with blinding the memory.** -/
theorem noteHeld_blind (qs : List Ptr) (s : St) :
    (St.blind s).noteHeld (HeapReg.recsOf (St.blind s).mem) qs =
      St.blind (s.noteHeld (HeapReg.recsOf s.mem) qs) := by
  show (St.blind s).noteHeld (Mem.blind s.mem).meta? qs = _
  rw [noteHeld_congr _ (recEscaped_blind s.mem)]
  rfl

/-! ## The resume -/

/-- **Share E, resume half** (`EnvResumeStmt`, for `CFAvoid m A`). -/
theorem envResume_self (m : Module) (A : List BlockId) (_ : Equiv.Corr.InF4L m) (_ : NoDynAllocL m)
    (e : EnvFrame) (r : Ret) (he : CFAvoid m A (.env e)) (hr : RetAvoid A r) :
    SelfA A (fun x : CallFrame ⊕ Ret => match x with
        | .inl f => CFAvoid m A f | .inr r => RetAvoid A r)
      (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  cases r with
  | ret v =>
    simp only [EnvFrame.resume]
    split
    · exact SelfA.bindR (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ =>
        SelfA.pure' ⟨he.1, fun w hw => by cases hw; exact hr, fun h => nomatch h⟩
    · exact SelfA.pure' he
    · simp only [wholeMem_mem]
      refine SelfA.get_bind (fun _ => rfl) fun s => ?_
      refine SelfA.bindR ?_ fun _ => ?_
      · split
        · exact SelfR.unsupported' _
        · exact SelfR.pure' _
      refine SelfA.bindR (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
      refine SelfA.bindR (SelfR.modify' (noteHeld_blind _) (fun _ => rfl)) fun _ => ?_
      exact SelfA.bindR (SelfR.memWrite' (escapeVal_blind A v)) fun _ => SelfA.pure' he
  | unwind _ =>
    simp only [EnvFrame.resume]
    split
    · exact SelfA.bindR (SelfR.emit' _) fun _ => RSI.throw _
    · exact RSI.throw _

/-- `EnvFrame.resume` keeps the address table. -/
theorem fixes_envResume (e : EnvFrame) (r : Ret) :
    Fixes StG.addrs (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  unfold EnvFrame.resume
  open Equiv.Ops.AddrsKeep in keeps
  all_goals (unfold memWrite getMem setMem; open Equiv.Ops.AddrsKeep in keeps)

/-- **`envResume_self` at the frame level** (`EnvResumeStmt` at `SelfB`): the
same, under `InvB A`, since `EnvFrame.resume` keeps the address table (`fixes_envResume`) and
`handlers = []` (`IR.envResume_noHandlers`). -/
theorem envResume_selfB [Who] (m : Module) (A : List BlockId) (hm : Equiv.Corr.InF4L m)
    (hd : NoDynAllocL m) (e : EnvFrame) (r : Ret) (he : CFAvoid m A (.env e)) (hr : RetAvoid A r) :
    SelfB A (fun x : CallFrame ⊕ Ret => match x with
        | .inl f => CFAvoid m A f | .inr r => RetAvoid A r)
      (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) :=
  SelfB.ofAA ((envResume_self m A hm hd e r he hr).toAA (fixes_envResume e r))
    (envResume_noHandlers e r)

end Equiv.Whole.UBFreeOracleIndepB
