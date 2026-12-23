import LLVM2Lean.IR.Sound.Env

/-!
# Tests for `Mem.Wf` of the `byval`/`dead_on_*`, budgeted and environment operations

The per-operation lemmas added for `byval` copies and `dead_on_*` poisoning
(`Memory/Wf.lean`: `allocCopy`, `freeCopy`, `poisonFrom`, `poisonArg`, `setHidden`) and the
budgeted ones (`Sem/MemWf.lean`: `charge`, `allocaB`, `pushFrameB`, `escapeVal`), on the life of a
`byval` copy: made by the caller (`allocCopy`, owned by no frame, `allocCopy_not_owned`), hidden
during a `tail` call (`setHidden`), poisoned from an offset at the callee's exit (`poisonArg`,
`dead_on_return(2)`), escaped (`escapeVal`), ended (dead) when the call ends (`freeCopy`). Then the
environment's memory effects (`Sound/Mem.lean`: `ST.envEffects_wf`; `Sem/MemWf.lean`:
`Wf.havocBlock`).
-/

namespace LLVM2Lean.Tests.IR.Sound.Mem

open LLVM2Lean FVM LLVM2Lean.IR

/-- The life of an 8-byte `byval` copy holding `bs`, from memory `m`. -/
def copyLife (m : Mem) (bs : List Byte) (c : Nat) : Except Outcome Mem := do
  let (p, m) ← m.allocCopy 8 8 bs c
  let m := m.setHidden p.blk true
  let m := m.setHidden p.blk false
  let m := m.poisonArg (some 2) (.ptr (.val { p with off := 4 }))
  let m := m.escapeVal (.ptr (.val p))
  return m.freeCopy (.ptr (.val p))

/-- Every step of a copy's life keeps `Mem.Wf`. -/
theorem copyLife_wf {m m' : Mem} {bs : List Byte} {c : Nat} (hw : m.Wf) (hl : bs.length ≤ 8)
    (h : copyLife m bs c = .ok m') : m'.Wf := by
  unfold copyLife at h
  cases h1 : m.allocCopy 8 8 bs c with
  | error e => simp [h1, bind, Except.bind] at h
  | ok pm =>
    obtain ⟨p, m₁⟩ := pm
    simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hw₁ := hw.allocCopy hl h1
    exact ((((hw₁.setHidden (b := p.blk) (hid := true)).setHidden (b := p.blk)
      (hid := false)).poisonArg (n := some 2)).escapeVal).freeCopy

example {m m' : Mem} {c : Nat} {p : Ptr} (hw : m.Wf) (h : m.allocCopy 8 8 [] c = .ok (p, m')) :
    (m'.poisonFrom p.blk 0).Wf :=
  (hw.allocCopy (by simp) h).poisonFrom

-- The copy's life from a memory with one frame runs to the end: the copy is dead (ended, not
-- freed), and its bytes `[4, 6)` are gone (`dead_on_return(2)` at offset 4).
#guard match copyLife Mem.empty.pushFrame (List.replicate 8 (.bits 0x2a 0)) 0 with
  | .ok m => m.liveOf 1 == .dead && m.contents.contains (1, 3) && !m.contents.contains (1, 4) &&
      !m.contents.contains (1, 5) && m.contents.contains (1, 6)
  | .error _ => false

/-! ## The budgeted operations -/

example {m m' : Mem} {cfg : SemCfg} {c : Nat} {p : Ptr} (hw : m.Wf)
    (h : m.allocaB cfg true 16 8 false c = .ok (p, m')) : m'.Wf :=
  hw.allocaB h

example {m m' : Mem} {cfg : SemCfg} (hw : m.Wf) (h : m.pushFrameB cfg 0 = .ok m') : m'.Wf :=
  hw.pushFrameB h

example {m m' : Mem} (hw : m.Wf) (h : m.charge (some 64) 8 = .ok m') : m'.Wf := hw.charge h

/-! ## The environment's memory effects -/

/-- An environment step's memory effect keeps `Mem.Wf`, whatever its attributes and answers. -/
example (a : FnAttrs) (args held frags roots scan : List BlockId) (live : Nat → Bool)
    (lim : Option Nat) :
    Sound.ST (fun s => s.mem.Wf) (envEffects a args held frags roots scan live lim)
      (fun _ s => s.mem.Wf) :=
  Sound.ST.envEffects_wf

/-- Havoc of a 2-byte block with one answer per byte. -/
example {m : Mem} {b : BlockId} {k : BlockMeta} (hw : m.Wf) (hk : m.meta? b = some k)
    (hs : k.size = 2) (esc : BlockId → Bool) : (Mem.havocBlock esc b m 0 [1, 0]).Wf :=
  Mem.Wf.havocBlock hw hk (by simp [hs])

-- The escape step from a memory with a global the environment can name (a root): it escapes.
#guard match Mem.empty.allocGlobal 4 4 false 0 with
  | .ok (p, m) => match m.envEscape (fun _ => true) none [p.blk] [] with
    | .ok m' => m'.isEscaped p.blk
    | .error _ => false
  | .error _ => false

end LLVM2Lean.Tests.IR.Sound.Mem
