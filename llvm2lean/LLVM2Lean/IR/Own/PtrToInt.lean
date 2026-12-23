import LLVM2Lean.IR.Own.Ret
import LLVM2Lean.IR.Own.Lift
import LLVM2Lean.IR.Spec.Inst
import LLVM2Lean.IR.Spec.Modifies

/-!
# `ptrtoint` over owned memory, and the facts its exposure keeps

**The step** (`castVal .ptrtoint`): the integer is the pointer's address (`PPtr.toInt`), and the
conversion "always captures address and provenance" (`LangRef c46feed:13518`): the block escapes
(`Mem.escape`) and the environment holds a pointer based on it (`StG.noteHeld`, `St.envHeld`), the
state `s.expose q` (`StG.expose`). The semantics stops with `unsupported` on an `unnamed_addr`
constant or function, on a label address and on a pointer whose address a live activation's
`captures` forbids capturing (`StG.addrCaptureBarred`), which the step's precondition excludes.

* **Over owned memory** (`ltripleL_ptrtoint`, a local specification for `llvm_lvcgen … specs`):
  the escape changes a block's `escaped` flag only, which no owned resource reads (a cell reads its
  block's size and the bytes, a record the block's lifecycle: `view_escape`, `keepsOwn_escape`), so
  every owned frame passes the step and `Mem.Wf` stays (`Mem.Wf.escape`). The caller's facts on
  the state are what the exposure keeps: a fact `Φ` before, a fact `Ψ` after with
  `Φ s → Ψ (s.expose q)`. The integer is given as the value `x` the address reads as.
* **What the exposure keeps** (`ExposeStable`, closed under conjunction: `ExposeStable.and`; a
  state predicate with these fields, such as `LLVM2Lean/Tests/IR/Logic/Specs2.lean`'s `PdSt`, passes the step
  field by field): the memory's blocks up to the flag, so a block's
  address, `unnamed_addr` and label flags, and the frames (`TopFrameEmpty`); the stack, the address
  table, the activations; a writing call's state (`InCallWR.expose`, for every write set: a
  reader whose body exposes a caller block leaves `InCallKept` for `InCallWR f []`,
  `InCallKept.expose`); and the pointers the environment held, which only grow
  (`St.envHeld_expose`). It does not keep what the exposure makes false: that the block has not
  escaped, `St.KeptR`'s block equality, a bound on what the environment holds. So no fact that
  hides the escape passes the step, and no UB that depends on it (an external call's access to the
  block, `checkEnvAccess`) is defined away.
* **An address-only pointer** (`.noprov a`, no provenance: nothing to expose):
  `Spec.castVal_ptrtoint_noprov`, a lift of the walk's table, the value `a.setWidth b` (`a` at
  `i64`) and the state kept.
* **The exit of a reader that exposed** (`ltripleL_popFrame_wr`, `IR/Own/Bridge.lean`, beside the
  other frame pops): the frame pop from `InCallWR f W s₀` and an empty top frame gives the caller
  `St.WritesOnlyR W s₀`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## The escape keeps the owned view -/

section
variable {w : Who}

/-- Marking a block escaped keeps every cell: a cell reads its block's size and the bytes. -/
theorem cellOf_escape (m : Mem) (b : BlockId) (l : BlockId × Nat) :
    cellOf (m.escape b) l = cellOf m l := by
  have h := Mem.meta?_escape_map m b l.1 (·.size) (fun _ => rfl)
  have hc : (m.escape b).contents = m.contents := rfl
  unfold cellOf
  cases h1 : (m.escape b).meta? l.1 <;> cases h2 : m.meta? l.1 <;> simp_all

/-- **Marking a block escaped keeps the owned view**: cells and records. -/
theorem view_escape (m : Mem) (b : BlockId) : FVM.Memory.view (m.escape b) = FVM.Memory.view m := by
  have hcell : (MemModel.cell? (m.escape b) : BlockId × Nat → Option (Option Byte)) =
      MemModel.cell? m := by
    funext l; simp only [cell?_eq]; exact cellOf_escape m b l
  have hinfo : (MemModel.info? (m.escape b) : BlockId → Option Live) = MemModel.info? m := by
    funext k; simp only [info?_eq, infoOf]; exact Mem.meta?_escape_map m b k (·.live) fun _ => rfl
  simp only [FVM.Memory.view, hcell, hinfo]

/-- **The escape of block `b` keeps every owned resource**, and `Mem.Wf`. -/
theorem keepsOwn_escape (b : BlockId) :
    KeepsOwn Mem BlockId (BlockId × Nat) (Option Byte) Live (fun _ => True)
      (fun m m' => m' = m.escape b) := by
  rintro m m' X hw - rfl ⟨c₁, c₂, hj, hX⟩
  refine ⟨hw.escape b, c₁, c₂, ?_, hX⟩
  show Res.Join c₂ c₁ (FVM.Memory.view (m.escape b))
  rw [view_escape]; exact hj

/-! ## The step -/

/-- **`ptrtoint` of a pointer with provenance, as a local triple** (`llvm_lvcgen … specs
[ltripleL_ptrtoint …]`): from a fact `Φ` on the state that excludes an `unnamed_addr` or label
block and a live activation that forbids capturing `q`'s address (`StG.addrCaptureBarred`) and reads
the address as `x`, the integer `x`; the state is `s.expose q` (the block escaped,
the environment holding a pointer based on `q`), where `Ψ` holds by `hΨ`; any owned frame passes. -/
theorem ltripleL_ptrtoint (fl : CastFlags) (b : Nat) (q : Ptr) (x : BitVec b) (Φ Ψ : St → Prop)
    (hok : ∀ s, Φ s → s.mem.unnamedAt q.blk = false ∧ s.mem.labelAt q.blk = false ∧
      s.addrCaptureBarred q = false ∧ (PPtr.val q).toInt s.mem b = .val x)
    (hΨ : ∀ s, Φ s → Ψ (s.expose q)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (castVal .ptrtoint fl .ptr (.int b) (.ptr (.val q)) : M Val)
      (fun _ s _ r => Φ s ∧ F r) (fun v _ s _ r => (v = .int b (.val x) ∧ Ψ s) ∧ F r) QE D := by
  have ht : Triple (castVal .ptrtoint fl .ptr (.int b) (.ptr (.val q)) : M Val)
      (fun _ s _ => Φ s) (fun v _ s _ => v = .int b (.val x) ∧ Ψ s) (fun _ _ _ => False, D) :=
    ⟨fun o s h hs => (Spec.castVal_ptrtoint (fl := fl) (b := b) (q := q)
      (Q := fun v _ s _ => v = .int b (.val x) ∧ Ψ s) (E := (fun _ _ _ => False, D))).le_wp o s h (by
      obtain ⟨hu, hl, hc, hx⟩ := hok s hs
      rw [meet_apply_3]
      exact ⟨⟨hu, hl, hc⟩, by rw [hx], hΨ s hs⟩)⟩
  have hrel : ∀ m₀, Triple (castVal .ptrtoint fl .ptr (.int b) (.ptr (.val q)) : M Val)
      (fun _ s _ => Φ s ∧ True ∧ Mem.Wf s.mem ∧ s.mem = m₀)
      (fun _ _ s _ => s.mem = m₀.escape q.blk)
      (fun _ s _ => s.mem = m₀.escape q.blk, fun _ => True) := fun m₀ =>
    ⟨fun o s h ⟨hs, _, _, hm⟩ => (Spec.castVal_ptrtoint (fl := fl) (b := b) (q := q)
      (Q := fun _ _ s _ => s.mem = m₀.escape q.blk)
      (E := (fun _ s _ => s.mem = m₀.escape q.blk, fun _ => True))).le_wp o s h (by
      obtain ⟨hu, hl, hc, -⟩ := hok s hs
      rw [meet_apply_3]
      exact ⟨⟨hu, hl, hc⟩, by rw [St.mem_expose, hm]⟩)⟩
  exact (ltripleL_of_relWf (G := fun _ => True) (keepsOwn_escape q.blk) ht hrel F).conseq
    (fun _ _ _ _ ⟨h, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1.elim)

/-- **`ptrtoint` of an address-only pointer** (`.noprov a`: no provenance, nothing to expose): the
address, the state kept. A lift of the walk's table. -/
@[lspec_pres] theorem Spec.castVal_ptrtoint_noprov (fl : CastFlags) (b : Nat) (a : BitVec 64)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (castVal .ptrtoint fl .ptr (.int b) (.ptr (.noprov a)) : M Val)
      (Q (.int b (.val (a.setWidth b)))) Q E := by
  have he : (castVal .ptrtoint fl .ptr (.int b) (.ptr (.noprov a)) : M Val) =
      (get : M St) >>= fun _ => pure (.int b (.val (a.setWidth b))) := by
    simp [castVal, PPtr.toIntR, PPtr.addrR, PPtr.intOfAddr, PPtr.inrFree, StG.ptrAddrRefused]
  exact triple_of_eq_wp he fun o s h hq => by rw [M.wp_get_bind, M.wp_pure]; exact hq

end

/-! ## What the exposure keeps -/

section
variable [Who]

/-- **A fact on the state that every exposure keeps.** -/
def ExposeStable (Φ : St → Prop) : Prop := ∀ s q, Φ s → Φ (s.expose q)

end

section
variable {w : Who}

/-- Two facts every exposure keeps: so does their conjunction. -/
theorem ExposeStable.and {Φ Ψ : St → Prop} (h₁ : ExposeStable Φ) (h₂ : ExposeStable Ψ) :
    ExposeStable (fun s => Φ s ∧ Ψ s) :=
  fun s q h => ⟨h₁ s q h.1, h₂ s q h.2⟩

@[simp] theorem St.frames_expose (s : St) (q : Ptr) : (s.expose q).mem.frames = s.mem.frames := rfl
@[simp] theorem St.addrs_expose (s : St) (q : Ptr) : (s.expose q).addrs = s.addrs := rfl
@[simp] theorem St.active_expose (s : St) (q : Ptr) : (s.expose q).active = s.active := rfl
@[simp] theorem St.acts_expose (s : St) (q : Ptr) : (s.expose q).acts = s.acts := rfl
@[simp] theorem St.nextAct_expose (s : St) (q : Ptr) : (s.expose q).nextAct = s.nextAct := rfl

/-- The escape keeps every block's address (beside `Mem.unnamedAt_escape`'s namespace; its
siblings are in `IR/Spec/Inst.lean`). -/
@[simp] theorem _root_.LLVM2Lean.IR.Mem.addrOf_escape (m : Mem) (b : BlockId) (p : Ptr) :
    (m.escape b).addrOf p = m.addrOf p :=
  Mem.meta?_escape_map m b p.blk (·.addr + p.off) fun _ => rfl

/-- **The block of the exposed pointer has escaped** after the step, when it exists. -/
theorem _root_.LLVM2Lean.IR.St.escaped_expose (s : St) (q : Ptr)
    (h : (s.mem.meta? q.blk).isSome = true) :
    (s.expose q).mem.isEscaped q.blk = true := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  simp only [St.mem_expose, Mem.isEscaped, Mem.escape, Mem.meta?_modifyMeta_self, hk,
    Option.map_some, Option.getD_some]

/-- `heldAdd` only adds entries. -/
theorem heldAdd_sub (named : List BlockId) (acts : List Act) (rd : BlockId → Option BlockMeta)
    (held : List (BlockId × List Root)) (b : BlockId) (tags : List Root) {e : BlockId × List Root}
    (he : e ∈ held) : e ∈ heldAdd named acts rd held b tags := by
  unfold heldAdd
  dsimp only
  repeat' split
  all_goals simp [he]

/-- **The pointers the environment held, it still holds after an exposure**: `St.envHeld` only
grows (`heldAdd_sub`), so a fact that some pointer is held passes the step. -/
theorem _root_.LLVM2Lean.IR.St.envHeld_expose (s : St) (q : Ptr) {e : BlockId × List Root}
    (he : e ∈ s.envHeld) :
    e ∈ (s.expose q).envHeld := by
  have hfold : ∀ (l : List (List Root)) (held : List (BlockId × List Root)), e ∈ held →
      e ∈ l.foldl (fun held T => heldAdd s.addrs.named s.liveActs (HeapReg.recsOf s.mem) held q.blk T)
        held := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons T l ih => exact fun held h => ih _ (heldAdd_sub _ _ _ _ _ _ h)
  show e ∈ (s.noteHeld (HeapReg.recsOf s.mem) [q]).envHeld
  unfold StG.noteHeld
  dsimp only [StG.setEnvHeld]
  split
  · exact he
  · simp only [List.partition, List.partition.loop, List.reverse_nil]
    split <;> simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil,
      List.foldl_cons, List.foldl_nil] <;> exact hfold _ _ he

theorem exposeStable_inCallWR {f : FnId} {W : WSet} (s₀ : St) :
    ExposeStable (InCallWR f W s₀) := fun _ q h => h.expose q

theorem exposeStable_topFrameEmpty : ExposeStable (fun s => TopFrameEmpty s.mem) :=
  fun _ _ h => h.of_frames rfl

theorem exposeStable_addrOf (p : Ptr) (a : BitVec 64) :
    ExposeStable (fun s => s.mem.addrOf p = some a) := fun s q h => by
  simpa [St.mem_expose] using h

theorem exposeStable_unnamedAt (b : BlockId) : ExposeStable (fun s => s.mem.unnamedAt b = false) :=
  fun s q h => by simpa [St.mem_expose] using h

theorem exposeStable_labelAt (b : BlockId) : ExposeStable (fun s => s.mem.labelAt b = false) :=
  fun s q h => by simpa [St.mem_expose] using h

theorem exposeStable_envHeld (e : BlockId × List Root) :
    ExposeStable (fun s => e ∈ s.envHeld) := fun s q h => St.envHeld_expose s q h

/-- **A reader that exposes a caller block** leaves `InCallKept` (block equality, the escape flag
included) for `InCallWR f []`, the state of a call that writes nothing (`InCallKept.inCallWR`). -/
theorem _root_.LLVM2Lean.IR.InCallKept.expose {f : FnId} {s₀ s : St} (h : InCallKept f s₀ s)
    (q : Ptr) : InCallWR f [] s₀ (s.expose q) :=
  (h.inCallWR []).expose q

end

end LLVM2Lean.IR.Own
