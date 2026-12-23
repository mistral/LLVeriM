import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Win
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Ctl
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.WinFollows
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAll
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Grp
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.RegPtrs
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.RegStores
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.AnsQuiet
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlStack
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.PtrKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlExitAddrs
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlInitK
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.NoRootKeep

/-!
# `¬LocMixed`, armed windows apart, and `NoLocUnsup`

The graph lemmas need no hypothesis on happens-before (`not_locViol_of_armedApart`), unlike
`noLocUnsup_of_winsApart`, whose hb ⊇ po and transitivity the chains, stated for every split model,
do not give. Two routes to `NoLocUnsup`: one thread per function (`ThreadWalk/Win.lean`, FVM's
births) and children with no armed read (Spinlock). `¬LocMixed` comes from one automaton
(`mixAuto`), which keeps per group of reads the groups of their bytes' last stores, so that it needs
no fact of the labels' shape; armed windows apart come from `FnsOneThread` (the
one-thread-per-function route) or from `armAuto` and `winAuto` read position by position (the
armed-children route, `armedApart_of_arm`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR

/-! ## Whole accesses, decided on the IR -/

/-- **The global an operand is the address of**, at offset `0`: a constant `@g`, nothing else. -/
def Opd.globalOf : Opd → Option GlobalId
  | .const (.global g _) => some g
  | _ => none

/-- **An operand that names no global's address**, not even inside a constant expression. -/
def Opd.noGlobal : Opd → Bool
  | .const c => !c.hasGlobal
  | .loc _ => true

/-- **An access of type `t` through pointer operand `p`, as `WholeAccesses` allows**: of a global
named as `@g` with the global's store size (so at offset `0`, all its bytes), or through an operand
that names no global; an atomic access (`atm`) only of a global. -/
def Module.wholeAcc (m : Module) (t : Ty) (p : Opd) (atm : Bool) : Bool :=
  match p.globalOf with
  | some g => match m.globals[g]? with
    | some gl => t.storeSize == gl.ty.storeSize
    | none => false
  | none => p.noGlobal && !atm

/-- **A call's argument naming a global**: only a constant global named as `@g` (`printf`'s
string), which no store reaches. -/
def Module.argOk (m : Module) (o : Opd) : Bool :=
  match o.globalOf with
  | some g => (m.globals[g]?.map (·.isConst)).getD false
  | none => o.noGlobal

/-- **An instruction as `WholeAccesses` allows it**: a `load`, `store`, `atomicrmw` or `cmpxchg`
whole of a global or of no global (`wholeAcc`), with no global's address among its values; a call
whose global arguments are constant globals; any other instruction with no global's address
among its operands (no global's address is cast, offset, selected or stored). -/
def Module.wholeInst (m : Module) : Inst → Bool
  | .load t p _ _ _ a _ => m.wholeAcc t p a.isSome
  | .store t v p _ _ a _ => v.noGlobal && m.wholeAcc t p a.isSome
  | .atomicrmw _ t p v .. => v.noGlobal && m.wholeAcc t p true
  | .cmpxchg t p c n .. => c.noGlobal && n.noGlobal && m.wholeAcc t p true
  | .call c => c.opdTys.all fun o => m.argOk o.1
  | i => i.opdTys.all fun o => o.1.noGlobal

/-- The jumps of a terminator, whose arguments are its successors' phi values. -/
def Term.jumpsOf : Term → List Jump
  | .br j => [j]
  | .condBr _ t f => [t, f]
  | .switch _ _ d cs => d :: cs.map (·.2)
  | .invoke _ n u => [n, u]
  | .indirectbr _ ts => ts
  | _ => []

/-- **A terminator with no global's address among its operands and phi values** (a global's
address returned or passed along an edge escapes). -/
def Module.wholeTerm (ret : Ty) (t : Term) : Bool :=
  (t.opdTys ret).all (fun o => o.1.noGlobal) && t.jumpsOf.all fun j => j.args.all Opd.noGlobal

/-- **Whole accesses** (`LocMixed`): every load, store, `atomicrmw` and `cmpxchg` of a global
names it as `@g`, at offset `0`, with the global's store size; no global's address is stored,
cast, offset, selected, returned, passed along an edge or held by a global's initializer, and only a
constant global's is passed to a call; an atomic access is of a global. So every store to a global
writes all its bytes in one group, and an atomic read reads all the bytes of one global
(`mixAuto_follows`). Every global named `__libc_single_threaded` has store size `1`, so the
library's one-byte read and clearing store of it (`pthread_create`, `sig_create`) are whole
accesses too. -/
def Module.WholeAccesses (m : Module) : Bool :=
  m.globals.toList.all
      (fun gl => !(gl.name == Start.singleThreadedName) || gl.ty.storeSize == 1) &&
    m.globals.toList.all (fun gl => !(gl.init.map Const.hasGlobal).getD false) &&
    m.funcs.toList.all fun fn => fn.blocks.toList.all fun b =>
      b.insts.all m.wholeInst && Module.wholeTerm fn.ty.ret b.term

end LLVM2Lean.IR

namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type}

variable (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O) (obs : Event → Option O)


/-! ## Reading a word with a deterministic step -/

section Generic
variable {α Q : Type} {A : ThreadAuto α Q}

/-- **A deterministic automaton's reading, position by position**: when every step from `q` on
`a` leads to `next q a`, a reading of `w` steps, at each position `j`, from the fold of `next` over
`w`'s first `j` letters to the fold over its first `j + 1`. -/
theorem reads_fold {next : Q → α → Q} (hd : ∀ q a q', A.step q a q' → q' = next q a) :
    ∀ {q q' : Q} {w : List α}, A.Reads q w q' → ∀ j (hj : j < w.length),
      A.step ((w.take j).foldl next q) w[j] ((w.take (j + 1)).foldl next q) := by
  intro q q' w h
  induction h with
  | nil => intro j hj; simp at hj
  | @cons q q₁ q₂ a w hs hr ih =>
    intro j hj
    have hq : q₁ = next q a := hd _ _ _ hs
    cases j with
    | zero => simpa [← hq] using hs
    | succ j => simpa [← hq] using ih j (by simpa using hj)

/-- Induction over the positions `a`, …, `B`. -/
theorem mix_range {P : Nat → Prop} {a B : Nat} (h0 : P a)
    (hs : ∀ j, a ≤ j → j < B → P j → P (j + 1)) : ∀ b, a ≤ b → b ≤ B → P b := by
  intro b hab hbB
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact h0
  | succ n ih =>
    rcases Nat.lt_or_ge n a with h | h
    · obtain rfl : a = n + 1 := by omega
      exact h0
    · exact hs n h (by omega) (ih h (by omega))

end Generic

/-! ## `mixAuto` -/

/-- **The automaton for `LocMixed`, its state**: whether the thread's first window has been
entered (the set-up's writes before it are not tracked: an armed read's own last store is in its
window), the group of each content byte's last store since then (`lastW`), and, for each group of
reads seen, a record (`grps`): the last-store group of its first read whose byte has one, whether a
later read of the group found another (mixed), and whether a read of the group was atomic. -/
structure MixQ where
  started : Bool := false
  lastW : List (ByteLoc × Nat) := []
  grps : List (Nat × Nat × Bool × Bool) := []

/-- The group of byte `c`'s last store, if it has one since `started`. -/
def MixQ.last (q : MixQ) (c : ByteLoc) : Option Nat := (q.lastW.find? (·.1 == c)).map Prod.snd

/-- Group `g`'s record: the first last-store group seen, mixed, atomic seen. -/
def MixQ.recOf (q : MixQ) (g : Nat) : Option (Nat × Bool × Bool) :=
  (q.grps.find? (·.1 == g)).map Prod.snd

/-- Group `g`'s record after a read whose byte's last store is in group `a` (`atm`: the read is
atomic). -/
def MixQ.note (q : MixQ) (g a : Nat) (atm : Bool) : Nat × Bool × Bool :=
  match q.recOf g with
  | none => (a, false, atm)
  | some (b, mx, am) => (b, mx || a != b, am || atm)

/-- A read of group `g` whose byte's last store is in group `a`: refused when its group's reads
found two last-store groups and one of them is atomic. -/
def MixQ.read (q : MixQ) (g a : Nat) (atm : Bool) : Option MixQ :=
  if (q.note g a atm).2.1 && (q.note g a atm).2.2 then none
  else some { q with grps := (g, q.note g a atm) :: q.grps }

/-- **One step of the `LocMixed` automaton** (`none`: refused). It keeps, per group, the
last-store groups its reads found, of every mode, and refuses as soon as one group has found two
and has an atomic read: so it needs no fact of the labels' shape (a group's labels contiguous on
their thread, one mode per group). An automaton that kept only the current atomic read (reset by a
read of another group, `.na` reads skipped) accepts a graph with `LocMixed`: winIn; `wr c` (group
1); `wr c'` (group 2); an atomic `rd c` (group 5); an atomic `rd c''` (group 6); `rd c'`
(group 5). -/
def mixNext (q : MixQ) : BLab O → Option MixQ
  | .fence md =>
    some (if (fnWinEntryOfLoc md.md md.acc).isSome then { q with started := true } else q)
  | .wr md c _ => some (if q.started = true ∧ c.2 < recBase then
      { q with lastW := (c, md.grp) :: q.lastW } else q)
  | .upd md c _ _ => some (if q.started = true ∧ c.2 < recBase then
      { q with lastW := (c, md.grp) :: q.lastW } else q)
  | .rd md c _ =>
    if c.2 < recBase then
      match q.last c with
      | none => some q
      | some a => q.read md.grp a (decide (md.md ≠ AccMode.na))
    else some q
  | _ => some q

/-- **The automaton for `LocMixed`** (`mixNext`), from the empty state. -/
def mixAuto : ThreadAuto (BLab O) MixQ where
  init _ q := q = {}
  step q l q' := mixNext q l = some q'

/-! ### Its steps -/

/-- A content access in a label: the byte, whether it writes (`contentAcc` on a label). -/
def mixAcc : BLab O → Option (ByteLoc × Bool)
  | .rd _ c _ => if c.2 < recBase then some (c, false) else none
  | .wr _ c _ => if c.2 < recBase then some (c, true) else none
  | .upd _ c _ _ => if c.2 < recBase then some (c, true) else none
  | _ => none

theorem contentAcc_eq_mixAcc (G : Graph ByteMode ByteLoc Byte O) (e : Eid) :
    contentAcc G e = (G.lab e).bind mixAcc := by
  unfold contentAcc
  cases G.lab e with
  | none => rfl
  | some l => cases l <;> rfl

/-- Records only grow: the first group kept, the flags never cleared. -/
def MixRecLe (x y : Nat × Bool × Bool) : Prop :=
  y.1 = x.1 ∧ (x.2.1 = true → y.2.1 = true) ∧ (x.2.2 = true → y.2.2 = true)

theorem MixRecLe.refl (x : Nat × Bool × Bool) : MixRecLe x x := ⟨rfl, id, id⟩

theorem MixRecLe.trans {x y z : Nat × Bool × Bool} (h : MixRecLe x y) (h' : MixRecLe y z) :
    MixRecLe x z := ⟨h'.1.trans h.1, fun a => h'.2.1 (h.2.1 a), fun a => h'.2.2 (h.2.2 a)⟩

theorem MixQ.rec_cons (q : MixQ) (g g' : Nat) (x : Nat × Bool × Bool) :
    ({ q with grps := (g', x) :: q.grps } : MixQ).recOf g =
      if g' = g then some x else q.recOf g := by
  unfold MixQ.recOf
  by_cases h : g' = g
  · subst h; simp
  · simp [h]

theorem MixQ.read_eq {q q' : MixQ} {g a : Nat} {atm : Bool} (h : q.read g a atm = some q') :
    q' = { q with grps := (g, q.note g a atm) :: q.grps } ∧
      ¬ ((q.note g a atm).2.1 = true ∧ (q.note g a atm).2.2 = true) := by
  unfold MixQ.read at h
  split at h
  · cases h
  · cases h; rename_i hn; exact ⟨rfl, by simpa using hn⟩

theorem MixQ.note_le {q : MixQ} {g a : Nat} {atm : Bool} {x : Nat × Bool × Bool}
    (hx : q.recOf g = some x) : MixRecLe x (q.note g a atm) := by
  obtain ⟨b, mx, am⟩ := x
  simp only [MixQ.note, hx]
  exact ⟨rfl, fun h => by simp at h; simp [h], fun h => by simp at h; simp [h]⟩

theorem mixNext_rec_mono {q q' : MixQ} {l : BLab O} (h : mixNext q l = some q') {g : Nat}
    {x : Nat × Bool × Bool} (hx : q.recOf g = some x) :
    ∃ y, q'.recOf g = some y ∧ MixRecLe x y := by
  cases l with
  | rd md c v =>
    simp only [mixNext] at h
    split at h
    · split at h
      · cases h; exact ⟨x, hx, .refl x⟩
      · obtain ⟨rfl, -⟩ := MixQ.read_eq h
        rw [MixQ.rec_cons]
        split
        · rename_i hg; subst hg; exact ⟨_, rfl, MixQ.note_le hx⟩
        · exact ⟨x, hx, .refl x⟩
    · cases h; exact ⟨x, hx, .refl x⟩
  | wr md c v =>
    simp only [mixNext, Option.some.injEq] at h; subst h
    split <;> exact ⟨x, hx, .refl x⟩
  | upd md c v v' =>
    simp only [mixNext, Option.some.injEq] at h; subst h
    split <;> exact ⟨x, hx, .refl x⟩
  | fence md =>
    simp only [mixNext, Option.some.injEq] at h; subst h
    split <;> exact ⟨x, hx, .refl x⟩
  | _ => simp only [mixNext, Option.some.injEq] at h; subst h; exact ⟨x, hx, .refl x⟩

theorem mixNext_started {q q' : MixQ} {l : BLab O} (h : mixNext q l = some q')
    (hs : q.started = true) : q'.started = true := by
  cases l with
  | rd md c v =>
    simp only [mixNext] at h
    split at h
    · split at h
      · cases h; exact hs
      · obtain ⟨rfl, -⟩ := MixQ.read_eq h; exact hs
    · cases h; exact hs
  | wr md c v =>
    simp only [mixNext, Option.some.injEq] at h; subst h; split <;> exact hs
  | upd md c v v' =>
    simp only [mixNext, Option.some.injEq] at h; subst h; split <;> exact hs
  | fence md =>
    simp only [mixNext, Option.some.injEq] at h; subst h; split <;> first | rfl | exact hs
  | _ => simp only [mixNext, Option.some.injEq] at h; subst h; exact hs

theorem mixNext_started_entry {q q' : MixQ} {md : ByteMode} {p : Nat × FnId}
    (hp : fnWinEntryOfLoc md.md md.acc = some p) (h : mixNext q (.fence md : BLab O) = some q') :
    q'.started = true := by
  simp only [mixNext, hp, Option.isSome_some, ite_true, Option.some.injEq] at h
  subst h; rfl

/-- The group of an access or a fence (`grpOfEv` on a label). -/
def mixGrp : BLab O → Option Nat
  | .rd md _ _ | .wr md _ _ | .upd md _ _ _ | .fence md => some md.grp
  | _ => none

theorem grpOfEv_eq_mixGrp (G : Graph ByteMode ByteLoc Byte O) (e : Eid) :
    grpOfEv G e = (G.lab e).bind mixGrp := by
  unfold grpOfEv
  cases G.lab e with
  | none => rfl
  | some l => cases l <;> rfl

theorem mixNext_store {q q' : MixQ} {l : BLab O} (h : mixNext q l = some q') {c : ByteLoc}
    {g : Nat} (hl : mixAcc l = some (c, true)) (hg : mixGrp l = some g) (hs : q.started = true) :
    q'.last c = some g := by
  cases l with
  | wr md c' v =>
    simp only [mixAcc] at hl; split at hl
    · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, -⟩ := hl
      simp only [mixGrp, Option.some.injEq] at hg; subst hg
      simp only [mixNext, hs, hc, and_self, ite_true, Option.some.injEq] at h; subst h
      simp [MixQ.last]
    · cases hl
  | upd md c' v v' =>
    simp only [mixAcc] at hl; split at hl
    · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, -⟩ := hl
      simp only [mixGrp, Option.some.injEq] at hg; subst hg
      simp only [mixNext, hs, hc, and_self, ite_true, Option.some.injEq] at h; subst h
      simp [MixQ.last]
    · cases hl
  | rd md c' v => simp only [mixAcc] at hl; split at hl <;> simp at hl
  | _ => simp [mixAcc] at hl

theorem mixNext_last {q q' : MixQ} {l : BLab O} (h : mixNext q l = some q') {c : ByteLoc}
    (hl : mixAcc l ≠ some (c, true)) : q'.last c = q.last c := by
  cases l with
  | rd md c' v =>
    simp only [mixNext] at h
    split at h
    · split at h
      · cases h; rfl
      · obtain ⟨rfl, -⟩ := MixQ.read_eq h; rfl
    · cases h; rfl
  | wr md c' v =>
    simp only [mixNext, Option.some.injEq] at h; subst h
    split
    · rename_i hc
      have hne : c' ≠ c := fun he => hl (by subst he; simp [mixAcc, hc.2])
      simp [MixQ.last, hne]
    · rfl
  | upd md c' v v' =>
    simp only [mixNext, Option.some.injEq] at h; subst h
    split
    · rename_i hc
      have hne : c' ≠ c := fun he => hl (by subst he; simp [mixAcc, hc.2])
      simp [MixQ.last, hne]
    · rfl
  | fence md =>
    simp only [mixNext, Option.some.injEq] at h; subst h; split <;> rfl
  | _ => simp only [mixNext, Option.some.injEq] at h; subst h; rfl

theorem MixQ.note_spec (q : MixQ) (g a : Nat) (atm : Bool) :
    (a ≠ (q.note g a atm).1 → (q.note g a atm).2.1 = true) ∧
      (atm = true → (q.note g a atm).2.2 = true) := by
  unfold MixQ.note; split <;> simp_all

/-- The window entry a label marks (`fnWinEntryOf` on a label). -/
def mixEntry : BLab O → Option (Nat × FnId)
  | .fence md => fnWinEntryOfLoc md.md md.acc
  | _ => none

theorem fnWinEntryOf_eq_mixEntry (G : Graph ByteMode ByteLoc Byte O) (e : Eid) :
    fnWinEntryOf G e = (G.lab e).bind mixEntry := by
  unfold fnWinEntryOf fenceAt
  cases G.lab e with
  | none => rfl
  | some l => cases l <;> rfl

theorem mixNext_started_of_entry {q q' : MixQ} {l : BLab O} (h : mixNext q l = some q')
    {p : Nat × FnId} (hl : mixEntry l = some p) : q'.started = true := by
  cases l with
  | fence md => exact mixNext_started_entry hl h
  | _ => simp [mixEntry] at hl

theorem rdByte_lab {G : Graph ByteMode ByteLoc Byte O} {e : Eid} {c : ByteLoc}
    (h : rdByte G e = some c) : ∃ md v, G.lab e = some (.rd md c v) ∧ c.2 < recBase := by
  unfold rdByte at h
  split at h
  · rename_i md c' v hl
    split at h
    · cases h; exact ⟨md, v, hl, ‹_›⟩
    · cases h
  · cases h

/-- **Two reads of one group whose bytes' last stores are in two groups, one of them atomic, are
refused** at the later one: the earlier leaves the group's record, which only grows. -/
theorem mix_two {labs : List (BLab O)} {S : Nat → MixQ}
    (hstep : ∀ j l, labs[j]? = some l → mixNext (S j) l = some (S (j + 1)))
    {R₁ R₂ : Nat} (hlt : R₁ < R₂) {md₁ md₂ : ByteMode} {c₁ c₂ : ByteLoc} {v₁ v₂ : Byte}
    {a₁ a₂ : Nat} (hl₁ : labs[R₁]? = some (.rd md₁ c₁ v₁)) (hl₂ : labs[R₂]? = some (.rd md₂ c₂ v₂))
    (hc₁ : c₁.2 < recBase) (hc₂ : c₂.2 < recBase) (hg : md₁.grp = md₂.grp)
    (ha₁ : (S R₁).last c₁ = some a₁) (ha₂ : (S R₂).last c₂ = some a₂) (hne : a₁ ≠ a₂)
    (hat : md₁.md ≠ AccMode.na ∨ md₂.md ≠ AccMode.na) : False := by
  have h₁ := hstep _ _ hl₁
  simp only [mixNext, hc₁, ite_true, ha₁] at h₁
  obtain ⟨hS₁, -⟩ := MixQ.read_eq h₁
  have hr₁ : (S (R₁ + 1)).recOf md₁.grp =
      some ((S R₁).note md₁.grp a₁ (decide (md₁.md ≠ AccMode.na))) := by
    simp only [hS₁, MixQ.rec_cons, ↓reduceIte]
  have hlen : R₂ < labs.length := (List.getElem?_eq_some_iff.mp hl₂).1
  obtain ⟨y, hy, hle⟩ := mix_range
    (P := fun j => ∃ y, (S j).recOf md₁.grp = some y ∧
      MixRecLe ((S R₁).note md₁.grp a₁ (decide (md₁.md ≠ AccMode.na))) y)
    ⟨_, hr₁, .refl _⟩
    (fun j _ hj ⟨y, hy, hle⟩ => by
      obtain ⟨z, hz, hle'⟩ := mixNext_rec_mono (hstep j _ (List.getElem?_eq_getElem (by omega))) hy
      exact ⟨z, hz, hle.trans hle'⟩) R₂ hlt (Nat.le_refl _)
  have h₂ := hstep _ _ hl₂
  simp only [mixNext, hc₂, ite_true, ha₂] at h₂
  obtain ⟨-, hno⟩ := MixQ.read_eq h₂
  rw [← hg] at hno
  obtain ⟨hs₁, hs₂⟩ := MixQ.note_spec (S R₁) md₁.grp a₁ (decide (md₁.md ≠ AccMode.na))
  obtain ⟨b, mx, am⟩ := y
  obtain ⟨hb, hmx, ham⟩ := hle
  simp only [MixQ.note, hy] at hno
  apply hno
  simp only at hb hmx ham ⊢
  constructor
  · by_cases h : a₁ = ((S R₁).note md₁.grp a₁ (decide (md₁.md ≠ AccMode.na))).1
    · have : a₂ ≠ b := by rw [hb, ← h]; exact Ne.symm hne
      simp [this]
    · simp [hmx (hs₁ h)]
  · rcases hat with h | h
    · simp [ham (hs₂ (by simpa using h))]
    · simp [h]

/-! ### On the graph -/

section Graph

theorem mix_eid {e : Eid} {k : Nat} (h : e.tid = k) : e = ⟨k, e.idx⟩ := by
  cases e; subst h; rfl

/-- **A thread's positions up to one of its events are events, labelled by `labsOf`**: a thread's
events are a prefix of its positions. -/
theorem mix_lab_at {L : List (Ev Event BAcc)} {e : Eid}
    (he : e ∈ ((llvmBinding sm race obs).graph L).events) {t : Tid}
    (ht : e.tid = (llvmBinding sm race obs).thr t) {j : Nat} (hj : j ≤ e.idx) :
    (⟨e.tid, j⟩ : Eid) ∈ ((llvmBinding sm race obs).graph L).events ∧
      ((llvmBinding sm race obs).graph L).lab ⟨e.tid, j⟩ = (labsOf sm race obs L t)[j]? := by
  have hm : (⟨e.tid, j⟩ : Eid) ∈ ((llvmBinding sm race obs).graph L).events := by
    rw [Graph.mem_events, Graph.mem_iff] at he ⊢
    exact Nat.lt_of_le_of_lt hj he
  refine ⟨hm, ?_⟩
  obtain ⟨t', ht', hl⟩ := graph_lab_of_mem sm race obs L hm
  have : t' = t := thr_inj sm race obs (ht'.symm.trans ht)
  subst this; exact hl

/-- **An armed read's byte's last store, read by `mixAuto`**: the read's window was entered, so
`started`, before the store that arms it, at or before its own last store; so the state at the
read holds that store's group as its byte's. -/
theorem mix_last_of_armed {L : List (Ev Event BAcc)} {t : Tid} {S : Nat → MixQ}
    (hstep : ∀ j l, (labsOf sm race obs L t)[j]? = some l → mixNext (S j) l = some (S (j + 1)))
    {r wx : Eid} (hr : r ∈ ((llvmBinding sm race obs).graph L).events)
    (ht : r.tid = (llvmBinding sm race obs).thr t) {c : ByteLoc}
    (hc : rdByte ((llvmBinding sm race obs).graph L) r = some c)
    (harm : Armed ((llvmBinding sm race obs).graph L) r)
    (hown : OwnLast ((llvmBinding sm race obs).graph L) r wx) :
    ∃ a, grpOfEv ((llvmBinding sm race obs).graph L) wx = some a ∧ (S r.idx).last c = some a := by
  obtain ⟨n, hn, hai⟩ := harm
  unfold ArmedIn at hai
  rw [hc] at hai
  rcases hw : fnWinEntryOf ((llvmBinding sm race obs).graph L) n with _ | ⟨w, f⟩ <;> rw [hw] at hai
  · exact hai.elim
  obtain ⟨⟨hrt, hnr, hrx⟩, e, he, ⟨het, hne, -⟩, hwe, hfirst⟩ := hai
  unfold OwnLast at hown
  rw [hc] at hown
  obtain ⟨hwt, hxr, hwc, hlast⟩ := hown
  have hrc := rdByte_contentAcc _ hc
  have hec := wrByte_contentAcc _ hwe
  have her : e.idx < r.idx := by
    rcases Nat.lt_trichotomy e.idx r.idx with h | h | h
    · exact h
    · exfalso
      have : e = r := by
        cases e; cases r; simp only [Eid.mk.injEq]; exact ⟨het.trans hrt.symm, h⟩
      subst this; rw [hrc] at hec; simp at hec
    · exact absurd (hfirst r hr ⟨hrt, hnr, hrx⟩ h) (by simp [hrc])
  have hex : e.idx ≤ wx.idx := by
    refine Nat.le_of_not_lt fun h => ?_
    exact hlast e he (het.trans hrt.symm) h her hec
  have hmem : ∀ j, j ≤ r.idx → (⟨r.tid, j⟩ : Eid) ∈ ((llvmBinding sm race obs).graph L).events :=
    fun j hj => (mix_lab_at sm race obs hr ht hj).1
  have hlabE : ∀ e : Eid, e.tid = r.tid → e.idx ≤ r.idx →
      ∃ l, (labsOf sm race obs L t)[e.idx]? = some l ∧
        ((llvmBinding sm race obs).graph L).lab e = some l := by
    intro e het hj
    obtain ⟨hm, hl⟩ := mix_lab_at sm race obs hr ht hj
    have : (((llvmBinding sm race obs).graph L).lab ⟨r.tid, e.idx⟩).isSome = true :=
      (Graph.mem_events _).mp hm
    obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.mp this
    exact ⟨l, by rw [← hl]; exact hl', by rw [mix_eid het]; exact hl'⟩
  -- the window's entry starts the reading's tracking
  obtain ⟨ln, hlnL, hlnG⟩ := hlabE n hrt.symm (Nat.le_of_lt hnr)
  have hent : mixEntry ln = some (w, f) := by
    rw [fnWinEntryOf_eq_mixEntry, hlnG] at hw; exact hw
  have hst0 : (S (n.idx + 1)).started = true := mixNext_started_of_entry (hstep _ _ hlnL) hent
  have hstX : (S wx.idx).started = true :=
    mix_range (P := fun j => (S j).started = true) hst0
      (fun j _ hjX hj => by
        obtain ⟨l, hl, -⟩ := hlabE ⟨r.tid, j⟩ rfl (by simp only; omega)
        exact mixNext_started (hstep _ _ hl) hj)
      wx.idx (by omega) (Nat.le_refl _)
  -- the last store
  obtain ⟨lx, hlxL, hlxG⟩ := hlabE wx hwt (Nat.le_of_lt hxr)
  have hacc : mixAcc lx = some (c, true) := by
    rw [contentAcc_eq_mixAcc, hlxG] at hwc; exact hwc
  obtain ⟨a, ha⟩ : ∃ a, mixGrp lx = some a := by
    cases lx <;> first | exact ⟨_, rfl⟩ | simp [mixAcc] at hacc
  refine ⟨a, by rw [grpOfEv_eq_mixGrp, hlxG]; exact ha, ?_⟩
  have hX1 : (S (wx.idx + 1)).last c = some a := mixNext_store (hstep _ _ hlxL) hacc ha hstX
  exact mix_range (P := fun j => (S j).last c = some a) hX1
    (fun j hj hjR hl' => by
      obtain ⟨l, hl, hlG⟩ := hlabE ⟨r.tid, j⟩ rfl (by simp only; omega)
      rw [mixNext_last (hstep _ _ hl) (fun hacc' => hlast ⟨r.tid, j⟩ (hmem j (Nat.le_of_lt hjR)) rfl
        (by simp only; omega) hjR (by rw [contentAcc_eq_mixAcc, hlG]; exact hacc'))]
      exact hl')
    r.idx (by omega) (Nat.le_refl _)

/-- **Accepted threads give a graph with no `LocMixed`** (`mixAuto`, every thread). -/
theorem not_locMixed_of_mix (L : List (Ev Event BAcc))
    (h : ∀ t, labsOf sm race obs L t = [] ∨ (mixAuto (O := O)).Accepts t (labsOf sm race obs L t)) :
    ¬ LocMixed ((llvmBinding sm race obs).graph L) := by
  rintro ⟨r, hr, r', hr', wx, -, wx', -, hrt, hgrp, hat, harm, harm', hown, hown', hgne⟩
  obtain ⟨t, ht, -⟩ := graph_lab_of_mem sm race obs L hr
  have ht' : r'.tid = (llvmBinding sm race obs).thr t := hrt ▸ ht
  have hc : ∃ c, rdByte ((llvmBinding sm race obs).graph L) r = some c := by
    unfold OwnLast at hown; split at hown
    · exact ⟨_, ‹_›⟩
    · exact hown.elim
  have hc' : ∃ c, rdByte ((llvmBinding sm race obs).graph L) r' = some c := by
    unfold OwnLast at hown'; split at hown'
    · exact ⟨_, ‹_›⟩
    · exact hown'.elim
  obtain ⟨c, hc⟩ := hc
  obtain ⟨c', hc'⟩ := hc'
  obtain ⟨md, v, hlr, hcr⟩ := rdByte_lab hc
  obtain ⟨md', v', hlr', hcr'⟩ := rdByte_lab hc'
  have hL : (labsOf sm race obs L t)[r.idx]? = some (.rd md c v) := by
    rw [← (mix_lab_at sm race obs hr ht (Nat.le_refl _)).2]; exact hlr
  have hL' : (labsOf sm race obs L t)[r'.idx]? = some (.rd md' c' v') := by
    rw [← (mix_lab_at sm race obs hr' ht' (Nat.le_refl _)).2]; exact hlr'
  rcases h t with h0 | ⟨q₀, q, hq₀, hrd⟩
  · rw [h0] at hL; simp at hL
  change q₀ = {} at hq₀
  subst hq₀
  have hstep : ∀ j l, (labsOf sm race obs L t)[j]? = some l →
      mixNext (((labsOf sm race obs L t).take j).foldl (fun q a => (mixNext q a).getD q) {}) l =
        some (((labsOf sm race obs L t).take (j + 1)).foldl
          (fun q a => (mixNext q a).getD q) {}) := by
    intro j l hl
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    exact reads_fold (A := mixAuto (O := O)) (next := fun q a => (mixNext q a).getD q)
      (fun q a q' (hs : mixNext q a = some q') => by simp [hs]) hrd j hj
  obtain ⟨a, hga, hla⟩ := mix_last_of_armed sm race obs hstep hr ht hc harm hown
  obtain ⟨a', hga', hla'⟩ := mix_last_of_armed sm race obs hstep hr' ht' hc' harm' hown'
  have hne : a ≠ a' := fun he => hgne (by rw [hga, hga', he])
  have hg : md.grp = md'.grp := by
    have h1 : grpOfEv ((llvmBinding sm race obs).graph L) r = some md.grp := by
      rw [grpOfEv_eq_mixGrp, hlr]; rfl
    have h2 : grpOfEv ((llvmBinding sm race obs).graph L) r' = some md'.grp := by
      rw [grpOfEv_eq_mixGrp, hlr']; rfl
    rw [h1, h2] at hgrp; exact Option.some.inj hgrp
  have hatm : md.md ≠ AccMode.na := by
    unfold atomicRd at hat; rw [hlr] at hat; exact hat
  rcases Nat.lt_trichotomy r.idx r'.idx with hlt | heq | hlt
  · exact mix_two hstep hlt hL hL' hcr hcr' hg hla hla' hne (.inl hatm)
  · have : r = r' := by
      cases r; cases r'; simp only [Eid.mk.injEq]; exact ⟨hrt, heq⟩
    subst this
    rw [hc] at hc'; cases hc'
    rw [hla] at hla'; exact hne (Option.some.inj hla')
  · exact mix_two hstep hlt hL' hL hcr' hcr hg.symm hla' hla (Ne.symm hne) (.inr hatm)

end Graph

/-! ## On the graph: armed windows apart -/

section GraphApart
variable (G : Graph ByteMode ByteLoc Byte O)

/-- **An armed read's window is of a function no other thread enters.** Weaker than
`FnsOneThread`: Spinlock's `@worker` runs on two threads, with no armed read. -/
def ArmedApart : Prop :=
  ∀ n ∈ G.events, ∀ r ∈ G.events, ArmedIn G n r → ∀ n' ∈ G.events, ∀ w w' f,
    fnWinEntryOf G n = some (w, f) → fnWinEntryOf G n' = some (w', f) → n'.tid = n.tid

theorem armedApart_of_fnsOneThread (h : FnsOneThread G) : ArmedApart G :=
  fun n hn _ _ _ n' hn' w w' f hw hw' => (h n hn n' hn' w w' f hw hw').symm

/-- **No `LocViol` under any happens-before** when armed windows are apart and no armed atomic
read mixes own stores: `LocPair` asks a window of the same function on another thread. -/
theorem not_locViol_of_armedApart (hb : Rel) (h : ArmedApart G) (hmix : ¬ LocMixed G) :
    ¬ LocViol G hb := by
  rintro (⟨n, hn, n', hn', r, hr, x, -, hp⟩ | hm)
  · unfold LocPair at hp
    rcases hw : fnWinEntryOf G n with _ | ⟨w, f⟩ <;>
      rcases hw' : fnWinEntryOf G n' with _ | ⟨w', f'⟩ <;>
      rcases hc : rdByte G r with _ | c <;> simp only [hw, hw', hc] at hp
    obtain ⟨rfl, hne, hrX, hA, -⟩ := hp
    have hai : ArmedIn G n r := by unfold ArmedIn; rw [hw, hc]; exact ⟨hrX, hA⟩
    exact hne (h n hn r hr hai n' hn' w w' f' hw hw')
  · exact hmix hm

end GraphApart

/-! ## `mixAuto` follows the moves

A move is read through its signature (`movSig`, the views modulo `misc`): `mixAuto` reads a label
as its view (`mixV`), and a `misc` view as no step. What each move must give (`MixMoves`): its
signature is one `MixSig` allows (no content view; the set-up's plain writes; or one access of
group `grpAt i th 1`, whole of a global or of a block no global has, an atomic one of a global),
and its new entry keeps the address table (after the set-up) and passes the group counter
(`MixPost`). The per-kind view lemmas (`sig_*`) give the signatures (`mixMoves_of_whole`). -/

/-- **What `mixAuto` reads of a label's view** (`mixNext` through `LView.of`). -/
def mixV (q : MixQ) : LView → Option MixQ
  | .content c false _ md g => match q.last c with
    | none => some q
    | some a => q.read g a (decide (md ≠ AccMode.na))
  | .content c true _ _ g =>
    some (if q.started = true then { q with lastW := (c, g) :: q.lastW } else q)
  | .winIn _ _ => some { q with started := true }
  | _ => some q

/-- `mixAuto` over views. -/
def mixAutoV : ThreadAuto LView MixQ where
  init _ q := q = {}
  step q v q' := mixV q v = some q'

theorem mixV_ite (q : MixQ) (p : Prop) [Decidable p] :
    mixV q (if p then .xmark else .misc) = some q := by
  split <;> rfl

theorem mixNext_eq_mixV (q : MixQ) (l : BLab O) : mixNext q l = mixV q (LView.of l) := by
  cases l with
  | rd md c v => by_cases hc : c.2 < recBase <;> simp [mixNext, LView.of, mixV, hc]
  | wr md c v => by_cases hc : c.2 < recBase <;> simp [mixNext, LView.of, mixV, hc]
  | upd md c v v' => by_cases hc : c.2 < recBase <;> simp [mixNext, LView.of, mixV, hc]
  | fence md =>
    rcases he : fnWinEntryOfLoc md.md md.acc with _ | ⟨w, f⟩ <;>
      rcases hx : fnWinExitOfLoc md.md md.acc with _ | w' <;>
      simp only [mixNext, LView.of, he, hx, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte] <;>
      first | rfl | exact (mixV_ite _ _).symm
  | _ => rfl

theorem LView.eq_misc {v : LView} (h : v.isMisc = true) : v = .misc := by
  cases v <;> simp_all [LView.isMisc]

/-- **An automaton over labels that reads each label as its view, a `misc` one as no step, reads a
move's events when its view automaton reads the move's signature.** -/
theorem liftA_reads_of_movSig {Q : Type} {A : ThreadAuto (BLab O) Q} {V : ThreadAuto LView Q}
    (hst : ∀ q l q', V.step q (LView.of l) q' → A.step q l q') (hmisc : ∀ q, V.step q .misc q)
    {q q' : Q} {l : List (Ev Event BAcc)} (h : V.Reads q (movSig sm race obs l) q') :
    (A.comap (llvmBinding sm race obs).plab).Reads q (l.map Prod.snd) q' := by
  rw [ThreadAuto.reads_comap]
  unfold movSig movLabs at h
  generalize (l.map Prod.snd).filterMap (llvmBinding sm race obs).plab = labs at h ⊢
  induction labs generalizing q with
  | nil => cases h; exact .nil _
  | cons a labs ih =>
    simp only [List.map_cons, List.filter_cons] at h
    by_cases hm : (LView.of a).isMisc = true
    · rw [ite_eq_right (by simp [hm])] at h
      exact .cons (hst _ _ _ (by rw [LView.eq_misc hm]; exact hmisc q)) (ih h)
    · rw [ite_eq_left (by simpa using hm)] at h
      cases h with
      | cons hs hr => exact .cons (hst _ _ _ hs) (ih hr)

theorem movSig_sublist {l₁ l₂ : List (Ev Event BAcc)} (h : List.Sublist l₁ l₂) :
    List.Sublist (movSig sm race obs l₁) (movSig sm race obs l₂) :=
  (((h.map Prod.snd).filterMap _).map _).filter _

/-- **The judge keeps a sublist of a faulting move's events.** -/
theorem ju_sublist {pick : Pick} {m : Module} {po : POrc}
    {k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {i : Tid} {f : Fault Outcome} {l' l'' : List (Ev Event BAcc)} (h : JU pick m po k i f l' l'') :
    List.Sublist l'' l' := by
  rcases h with rfl | rfl | ⟨-, rfl⟩
  · exact List.Sublist.refl _
  · exact List.filter_sublist
  · exact List.filter_sublist

/-- A content view. -/
def LView.isContent : LView → Bool
  | .content .. => true
  | _ => false

/-- A content read's view. -/
def LView.isRead : LView → Bool
  | .content _ false .. => true
  | _ => false

/-- **The signatures `mixAuto` reads** (of thread `i` from entry `th`): no content view; the
set-up's plain writes (`sig_init`); or one access of `n` bytes at `q` in group `grpAt i th 1`
(`sig_load`, `sig_store`, `sig_rmw`, `sig_created`, `sig_failed`, `sig_joined`): a plain read of
any block, or a write of a block no global has, or an access of a whole global (`q` its address,
`n` its store size, no other global in its block); a write in the call's second group, of a block
no global has; or `pthread_create`'s plain read of `__libc_single_threaded` in a group `grpAt i th
k`, alone, before views with no content (a spawn), or before its clearing write in a later group,
the flag a 1-byte global alone in its block (`sig_create`). `WholeAccesses` makes every atomic
access, and every access through `@g`, of a whole global. -/
def MixSig (pick : Pick) (m : Module) (i : Tid) (th : ThrG pick) (vs : List LView) : Prop :=
  (∀ v ∈ vs, v.isContent = false) ∨
  ((∃ s, th.status = .run (.init s)) ∧ ∀ v ∈ vs, ∃ c g, v = .content c true false .na g) ∨
  (∃ (q : Ptr) (n : Nat) (wr upd : Bool) (md : AccMode),
    vs = accViews q n wr upd md (grpAt i th 1) ∧
    ((wr = false ∧ md = .na) ∨
      (wr = true ∧ ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk) ∨
      ∃ (g : GlobalId) (gl : Global), th.st.addrs.globals[g]? = some q ∧ m.globals[g]? = some gl ∧
        n = gl.ty.storeSize ∧ ∀ (g' : GlobalId) (p' : Ptr), th.st.addrs.globals[g']? = some p' →
          p'.blk = q.blk → g' = g)) ∨
  (∃ (q : Ptr) (n : Nat) (md : AccMode), vs = accViews q n true false md (grpAt i th 2) ∧
    ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk) ∨
  ∃ (q : Ptr) (k : Nat), 1 ≤ k ∧
    ((∃ rest : List LView, (∀ v ∈ rest, v.isContent = false) ∧
        vs = accViews q 1 false false .na (grpAt i th k) ++ rest) ∨
      ∃ (k' : Nat) (g : GlobalId) (gl : Global), k < k' ∧
        th.st.addrs.globals[g]? = some q ∧ m.globals[g]? = some gl ∧ gl.ty.storeSize = 1 ∧
        (∀ (g' : GlobalId) (p' : Ptr), th.st.addrs.globals[g']? = some p' → p'.blk = q.blk →
          g' = g) ∧
        vs = accViews q 1 false false .na (grpAt i th k) ++
          accViews q 1 true false .na (grpAt i th k'))

/-- **What a move without a fault leaves of the entry**: the group counter past the move's read
group (`grpAt i th 1`), the address table kept after the set-up, no thread back at a set-up, and
each content view in a group of thread `i` the move passed (`GrpMove`). -/
def MixPost {pick : Pick} (i : Tid) (th th' : ThrG pick) (vs : List LView) : Prop :=
  th.st.mem.mem.grp + (if vs.any LView.isRead then 1 else 0) ≤ th'.st.mem.mem.grp ∧
  ((∀ s, th.status ≠ .run (.init s)) → th'.st.addrs.globals = th.st.addrs.globals) ∧
  (∀ s, th'.status ≠ .run (.init s)) ∧
  ∀ c wr upd md g, LView.content c wr upd md g ∈ vs →
    ∃ n, grp₀ th ≤ n ∧ n < grp₀ th' ∧ g = grpOf (Tid.enc i) n

/-- **The new state's facts a step gives `mixAuto`** (the `StepCtl` form; the address table
kept after the set-up is `ctl_addrs`): the address table kept unless the step is the
set-up, and no end at a set-up. -/
def MixCtl {pick : Pick} (th : ThrG pick) (nx : NxG pick) (s₁ : StG (GMem pick)) : Prop :=
  ((∀ s, th.status ≠ .run (.init s)) → s₁.addrs.globals = th.st.addrs.globals) ∧
  ∀ s, nx.status th.next ≠ .run (.init s)

/-- **The group counter past a move's read group** (`GrpMove.post`, `Bind/ThreadWalk/Grp.lean`),
and each content view in a group the move passed (`GrpMove`). -/
def MixGrp {pick : Pick} (i : Tid) (th th' : ThrG pick) (vs : List LView) : Prop :=
  th.st.mem.mem.grp + (if vs.any LView.isRead then 1 else 0) ≤ th'.st.mem.mem.grp ∧
  ∀ c wr upd md g, LView.content c wr upd md g ∈ vs →
    ∃ n, grp₀ th ≤ n ∧ n < grp₀ th' ∧ g = grpOf (Tid.enc i) n

/-- `MixMoves` at one thread entry. -/
abbrev MixMovesAt (pick : Pick) (m : Module) (J : Tid → ThrG pick → Prop) (i : Tid)
    (th : ThrG pick) : Prop :=
    (∀ c, th.status = .run c →
      MoveSigP sm race obs pick m i th (MixSig pick m i th) ∧
      StepCtl pick m i c th.st (MixCtl th) ∧
      ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
        ∀ th', k'.get i = some th' → MixGrp i th th' (movSig sm race obs l)) ∧
    ((∀ c, th.status ≠ .run c) → MoveSigP sm race obs pick m i th (MixSig pick m i th) ∧
      ∀ po k k' l th', k.get i = some th → MoveOk (Pg pick m) po k i l k' → k'.get i = some th' →
        MixPost i th th' (movSig sm race obs l)) ∧
    ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      (∀ th', k'.get i = some th' → J i th'.own) ∧
      ∀ t u, k.get t = none → k'.get t = some u → J t u.own

/-- **What `mixAuto_follows` needs of the moves**, in the forms the per-move lemmas give, for a
thread invariant `J` chosen by the caller (`RegPtrs`, say), of a thread whose own part `J` holds of:
* running at `c`: every move has a signature `MixSig` allows (`sig_*`, `MoveSigP`), and every run of
  its step ends at a state `MixCtl` admits (`StepCtl`, read on the move's run by `moveOk_ctl`); and
  each move leaves the group counter past its read group (`MixGrp`: `move_grp`, on `MoveOk` at the
  same move, its `CtlGrp` side condition supplied by the caller);
* not running (a join's wake-up): a signature `MixSig` allows (`MoveSigP`, `sig_wake`) and
  `MixPost` of the new entry (`ctl_wake`: the state kept);
* every move: `J` kept, and `J` of every thread it creates. -/
def MixMoves (pick : Pick) (m : Module) (J : Tid → ThrG pick → Prop) : Prop :=
  ∀ (i : Tid) (th : ThrG pick), J i th.own → MixMovesAt sm race obs pick m J i th

/-- **The `LocMixed` invariant**: at the set-up no window was entered and no store is kept; the
bytes of each global, below its store size, have one last-store group or none (`q.last`; a whole
store writes them all in one group); every group recorded of the thread's reads is one of its
groups so far (`grpOf (Tid.enc t) n`, `n` at most its counter), so a move's access, in the group
after the counter, finds no record. -/
def MixInv (pick : Pick) (m : Module) (t : Tid) (th : ThrG pick) (q : MixQ) : Prop :=
  ((∃ s, th.status = .run (.init s)) → q.started = false ∧ q.lastW = []) ∧
  (∀ (g : GlobalId) (p : Ptr) (gl : Global), th.st.addrs.globals[g]? = some p →
    m.globals[g]? = some gl → ∀ o o', o < gl.ty.storeSize → o' < gl.ty.storeSize →
      q.last (p.blk, p.off.toNat + o) = q.last (p.blk, p.off.toNat + o')) ∧
  ∀ x ∈ q.grps, ∃ n ≤ th.st.mem.mem.grp, x.1 = grpOf (Tid.enc t) n

theorem mixInv_empty (pick : Pick) (m : Module) (t : Tid) (th : ThrG pick) :
    MixInv pick m t th {} :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ hx => by simp at hx⟩

theorem MixQ.last_nil {q : MixQ} (h : q.lastW = []) (c : ByteLoc) : q.last c = none := by
  simp [MixQ.last, h]

theorem MixQ.last_cons (q : MixQ) (c c' : ByteLoc) (g : Nat) :
    ({ q with lastW := (c, g) :: q.lastW } : MixQ).last c' =
      if c = c' then some g else q.last c' := by
  by_cases h : c = c' <;> simp [MixQ.last, h]

theorem MixQ.note_none {q : MixQ} {g a : Nat} {atm : Bool} (h : q.recOf g = none) :
    q.note g a atm = (a, false, atm) := by
  unfold MixQ.note; rw [h]

theorem MixQ.note_some {q : MixQ} {g a : Nat} {atm : Bool} {b : Nat} {mx am : Bool}
    (h : q.recOf g = some (b, mx, am)) : q.note g a atm = (b, mx || a != b, am || atm) := by
  unfold MixQ.note; rw [h]

theorem MixQ.read_ok {q : MixQ} {g a : Nat} {atm : Bool}
    (h : (q.note g a atm).2.1 = false ∨ (q.note g a atm).2.2 = false) :
    q.read g a atm = some { q with grps := (g, q.note g a atm) :: q.grps } := by
  unfold MixQ.read; rcases h with h | h <;> simp [h]

/-- **A move's read group has no record yet**: every recorded group is at most the counter. -/
theorem mix_fresh {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {q : MixQ}
    (hI : MixInv pick m i th q) : q.recOf (grpAt i th 1) = none := by
  unfold MixQ.recOf
  cases hf : q.grps.find? (·.1 == grpAt i th 1) with
  | none => rfl
  | some y =>
    exfalso
    obtain ⟨n, hn, hy⟩ := hI.2.2 y (List.mem_of_find?_eq_some hf)
    have hg := List.find?_some hf
    simp only [beq_iff_eq] at hg
    rw [hg] at hy
    have := (grpOf_inj hy).2; simp only [grp₀] at this
    omega

/-- **A group of a move past the counter has no record yet** (`mix_fresh`, for group
`grpAt i th k`, `1 ≤ k`). -/
theorem mix_fresh' {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {q : MixQ} {k : Nat}
    (hI : MixInv pick m i th q) (hk : 1 ≤ k) : q.recOf (grpAt i th k) = none := by
  unfold MixQ.recOf
  cases hf : q.grps.find? (·.1 == grpAt i th k) with
  | none => rfl
  | some y =>
    exfalso
    obtain ⟨n, hn, hy⟩ := hI.2.2 y (List.mem_of_find?_eq_some hf)
    have hg := List.find?_some hf
    simp only [beq_iff_eq] at hg
    rw [hg] at hy
    have := (grpOf_inj hy).2; simp only [grp₀] at this
    omega

/-- **Reads compose.** -/
theorem mixReads_append {q q' q'' : MixQ} {as bs : List LView}
    (h1 : mixAutoV.Reads q as q') (h2 : mixAutoV.Reads q' bs q'') :
    mixAutoV.Reads q (as ++ bs) q'' := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- **A view that is no content read is never refused**, and changes no record. -/
theorem mixV_of_not_read (q : MixQ) {v : LView} (h : v.isRead = false) :
    ∃ q', mixV q v = some q' ∧ q'.grps = q.grps ∧
      (v.isContent = false → q'.lastW = q.lastW) := by
  cases v with
  | content c wr upd md g =>
    cases wr
    · simp [LView.isRead] at h
    · exact ⟨_, rfl, by split <;> rfl, by simp [LView.isContent]⟩
  | winIn w f => exact ⟨_, rfl, rfl, fun _ => rfl⟩
  | _ => exact ⟨_, rfl, rfl, fun _ => rfl⟩

/-- **The plain reads of one access**, of group `G`: never refused (the group's record stays not
atomic), keeping the windows and the stores, adding records of `G` only. -/
theorem mix_reads_na {q : MixQ} {ws : List LView} {G : Nat}
    (hws : ∀ v ∈ ws, ∃ c u, v = .content c false u .na G) (hG : q.recOf G = none) :
    ∃ q', mixAutoV.Reads q ws q' ∧ q'.started = q.started ∧ q'.lastW = q.lastW ∧
      ∀ y ∈ q'.grps, y ∈ q.grps ∨ y.1 = G := by
  have hs : ∀ q₁ : MixQ, (q₁.started = q.started ∧ q₁.lastW = q.lastW ∧
      (∀ y ∈ q₁.grps, y ∈ q.grps ∨ y.1 = G) ∧
      (q₁.recOf G = none ∨ ∃ b mx, q₁.recOf G = some (b, mx, false))) → ∀ v ∈ ws,
      ∃ q₂, mixAutoV.step q₁ v q₂ ∧ (q₂.started = q.started ∧ q₂.lastW = q.lastW ∧
        (∀ y ∈ q₂.grps, y ∈ q.grps ∨ y.1 = G) ∧
        (q₂.recOf G = none ∨ ∃ b mx, q₂.recOf G = some (b, mx, false))) := by
    rintro q₁ ⟨h1, h2, h3, h4⟩ v hv
    obtain ⟨c, u, rfl⟩ := hws v hv
    show ∃ q', mixV q₁ _ = some q' ∧ _
    simp only [mixV]
    cases q₁.last c with
    | none => exact ⟨q₁, rfl, h1, h2, h3, h4⟩
    | some a =>
      have hn : (q₁.note G a (decide (AccMode.na ≠ AccMode.na))).2.2 = false := by
        rcases h4 with h | ⟨b, mx, h⟩
        · rw [MixQ.note_none h]; simp
        · rw [MixQ.note_some h]; simp
      refine ⟨_, MixQ.read_ok (.inr hn), h1, h2, ?_, .inr ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr rfl
        · exact h3 y hy
      · refine ⟨(q₁.note G a (decide (AccMode.na ≠ AccMode.na))).1,
          (q₁.note G a (decide (AccMode.na ≠ AccMode.na))).2.1, ?_⟩
        rw [MixQ.rec_cons, ite_eq_left rfl, ← hn]
  obtain ⟨q', hr, h1, h2, h3, -⟩ :=
    ThreadAuto.Reads.of_inv hs ⟨rfl, rfl, fun y hy => .inl hy, .inl hG⟩
  exact ⟨q', hr, h1, h2, h3⟩

/-- **The atomic reads of one access**, of group `G` with no record yet, of bytes whose last stores
are in one group `x`: never refused (the group's record stays not mixed). -/
theorem mix_reads_at {q : MixQ} {ws : List LView} {md : AccMode} {G : Nat} {x : Option Nat}
    (hws : ∀ v ∈ ws, ∃ c u, v = .content c false u md G ∧ q.last c = x) (hG : q.recOf G = none) :
    ∃ q', mixAutoV.Reads q ws q' ∧ q'.started = q.started ∧ q'.lastW = q.lastW ∧
      ∀ y ∈ q'.grps, y ∈ q.grps ∨ y.1 = G := by
  have hs : ∀ q₁ : MixQ, (q₁.started = q.started ∧ q₁.lastW = q.lastW ∧
      (∀ y ∈ q₁.grps, y ∈ q.grps ∨ y.1 = G) ∧
      (q₁.recOf G = none ∨ ∃ b am, x = some b ∧ q₁.recOf G = some (b, false, am))) → ∀ v ∈ ws,
      ∃ q₂, mixAutoV.step q₁ v q₂ ∧ (q₂.started = q.started ∧ q₂.lastW = q.lastW ∧
        (∀ y ∈ q₂.grps, y ∈ q.grps ∨ y.1 = G) ∧
        (q₂.recOf G = none ∨ ∃ b am, x = some b ∧ q₂.recOf G = some (b, false, am))) := by
    rintro q₁ ⟨h1, h2, h3, h4⟩ v hv
    obtain ⟨c, u, rfl, hx⟩ := hws v hv
    have hl : q₁.last c = x := by rw [← hx]; simp only [MixQ.last, h2]
    show ∃ q', mixV q₁ _ = some q' ∧ _
    simp only [mixV, hl]
    cases x with
    | none => exact ⟨q₁, rfl, h1, h2, h3, h4⟩
    | some a =>
      have hn : (q₁.note G a (decide (md ≠ AccMode.na))).2.1 = false ∧
          (q₁.note G a (decide (md ≠ AccMode.na))).1 = a := by
        rcases h4 with h | ⟨b, am, hb, h⟩
        · rw [MixQ.note_none h]; simp
        · cases hb; rw [MixQ.note_some h]; simp
      refine ⟨_, MixQ.read_ok (.inl hn.1), h1, h2, ?_, .inr ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr rfl
        · exact h3 y hy
      · refine ⟨a, (q₁.note G a (decide (md ≠ AccMode.na))).2.2, rfl, ?_⟩
        rw [MixQ.rec_cons, ite_eq_left rfl]
        generalize q₁.note G a (decide (md ≠ AccMode.na)) = x at hn ⊢
        obtain ⟨x1, x2, x3⟩ := x
        obtain ⟨h21, h22⟩ := hn
        simp only at h21 h22
        subst h21 h22
        rfl
  obtain ⟨q', hr, h1, h2, h3, -⟩ :=
    ThreadAuto.Reads.of_inv hs ⟨rfl, rfl, fun y hy => .inl hy, .inl hG⟩
  exact ⟨q', hr, h1, h2, h3⟩

/-- **The writes of one access**, once a window was entered: each byte's last store is the
access's group. -/
theorem mix_writes {q : MixQ} {ws : List LView} {G : Nat} (hst : q.started = true)
    (hws : ∀ v ∈ ws, ∃ c u md, v = .content c true u md G) :
    ∃ q', mixAutoV.Reads q ws q' ∧ q'.started = true ∧ q'.grps = q.grps ∧
      (∀ c, (∃ u md, LView.content c true u md G ∈ ws) → q'.last c = some G) ∧
      (∀ c, (∀ u md, LView.content c true u md G ∉ ws) → q'.last c = q.last c) := by
  induction ws generalizing q with
  | nil =>
    refine ⟨q, .nil q, hst, rfl, ?_, fun _ _ => rfl⟩
    rintro c ⟨_, _, h⟩; simp at h
  | cons v ws ih =>
    obtain ⟨c, u, md, rfl⟩ := hws _ List.mem_cons_self
    obtain ⟨q', hr, h1, h2, h3, h4⟩ := ih (q := { q with lastW := (c, G) :: q.lastW }) hst
      (fun v hv => hws v (List.mem_cons_of_mem _ hv))
    refine ⟨q', .cons (show mixV q _ = some _ by simp [mixV, hst]) hr, h1, h2, fun c' hc' => ?_,
      fun c' hc' => ?_⟩
    · by_cases hin : ∃ u md, LView.content c' true u md G ∈ ws
      · exact h3 c' hin
      · obtain ⟨u', md', hm⟩ := hc'
        rcases List.mem_cons.mp hm with he | hm
        · have hcc : c' = c := by simp only [LView.content.injEq] at he; exact he.1
          rw [h4 c' (fun u md h => hin ⟨u, md, h⟩), MixQ.last_cons, ite_eq_left hcc.symm]
        · exact absurd ⟨u', md', hm⟩ hin
    · rw [h4 c' (fun u md h => hc' u md (List.mem_cons_of_mem _ h)), MixQ.last_cons, ite_eq_right]
      rintro rfl; exact hc' u md List.mem_cons_self

theorem mem_accViews {q : Ptr} {n : Nat} {wr upd : Bool} {md : AccMode} {g : Nat} {v : LView} :
    v ∈ accViews q n wr upd md g ↔ ∃ j < n, v = .content (q.blk, q.off.toNat + j) wr upd md g := by
  simp only [accViews, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- **After a move, the invariant**, from what the reading kept: the stores (or none at a set-up),
the records (old ones, or the move's read group's). -/
theorem mix_post {pick : Pick} {m : Module} {i : Tid} {th th' : ThrG pick} {q q' : MixQ}
    {vs : List LView} (hI : MixInv pick m i th q)
    (hU₀ : (∃ s, th.status = .run (.init s)) → q'.lastW = [])
    (hU : (∀ s, th.status ≠ .run (.init s)) → ∀ (g : GlobalId) (p : Ptr) (gl : Global),
      th.st.addrs.globals[g]? = some p → m.globals[g]? = some gl → ∀ o o', o < gl.ty.storeSize →
        o' < gl.ty.storeSize → q'.last (p.blk, p.off.toNat + o) = q'.last (p.blk, p.off.toNat + o'))
    (hg : ∀ y ∈ q'.grps, y ∈ q.grps ∨ ∃ c u md, LView.content c false u md y.1 ∈ vs)
    (hP : MixPost i th th' vs) : MixInv pick m i th' q' := by
  obtain ⟨hc, ha, hn, hv⟩ := hP
  refine ⟨fun ⟨s, hs⟩ => absurd hs (hn s), fun g p gl hp hgl o o' ho ho' => ?_, fun y hy => ?_⟩
  · by_cases h0 : ∃ s, th.status = .run (.init s)
    · rw [MixQ.last_nil (hU₀ h0), MixQ.last_nil (hU₀ h0)]
    · have h0' : ∀ s, th.status ≠ .run (.init s) := fun s hs => h0 ⟨s, hs⟩
      rw [ha h0'] at hp
      exact hU h0' g p gl hp hgl o o' ho ho'
  · rcases hg y hy with hy | ⟨c, u, md, hr⟩
    · obtain ⟨n, hn', he⟩ := hI.2.2 y hy
      split at hc <;> exact ⟨n, by omega, he⟩
    · obtain ⟨n, -, hn', he⟩ := hv _ false _ _ _ hr
      exact ⟨n, Nat.le_of_lt hn', he⟩

/-- **A move's signature `MixSig` allows is read, and keeps `MixInv`** under `MixPost`. -/
theorem mix_sig_step {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {q : MixQ}
    {vs : List LView} (hI : MixInv pick m i th q) (hS : MixSig pick m i th vs) :
    ∃ q', mixAutoV.Reads q vs q' ∧
      ∀ th' : ThrG pick, MixPost i th th' vs → MixInv pick m i th' q' := by
  -- a reading that keeps the stores and the records
  have hkeep : ∀ q', mixAutoV.Reads q vs q' → q'.lastW = q.lastW → q'.grps = q.grps →
      ∃ q', mixAutoV.Reads q vs q' ∧
        ∀ th' : ThrG pick, MixPost i th th' vs → MixInv pick m i th' q' :=
    fun q' hr hl hg => ⟨q', hr, fun th' hP => mix_post hI (fun h0 => hl ▸ (hI.1 h0).2)
      (fun _ g p gl hp hgl o o' ho ho' => by
        simp only [MixQ.last, hl]; exact hI.2.1 g p gl hp hgl o o' ho ho')
      (fun y hy => .inl (hg ▸ hy)) hP⟩
  rcases hS with hA | ⟨⟨s, hs⟩, hB⟩ | ⟨p, n, wr, upd, md, rfl, hC⟩ | ⟨p, n, md, rfl, hD⟩ |
    ⟨p, k, hk, hE⟩
  · -- no content view
    obtain ⟨q', hr, hl, hg⟩ := ThreadAuto.Reads.of_inv (A := mixAutoV) (w := vs)
      (P := fun q₁ => q₁.lastW = q.lastW ∧ q₁.grps = q.grps) (fun q₁ ⟨hl, hg⟩ v hv => by
        have hc := hA v hv
        have hrd : v.isRead = false := by cases v <;> simp_all [LView.isContent, LView.isRead]
        obtain ⟨q₂, h2, hg2, hl2⟩ := mixV_of_not_read q₁ hrd
        exact ⟨q₂, h2, (hl2 hc).trans hl, hg2.trans hg⟩) ⟨rfl, rfl⟩
    exact hkeep q' hr hl hg
  · -- the set-up's writes, before any window
    have hst := (hI.1 ⟨s, hs⟩).1
    obtain ⟨q', hr, hq⟩ := ThreadAuto.Reads.of_inv (A := mixAutoV) (w := vs) (P := fun q₁ => q₁ = q)
      (fun q₁ h₁ v hv => by
        subst h₁
        obtain ⟨c, g, rfl⟩ := hB v hv
        exact ⟨q₁, show mixV q₁ _ = some q₁ by simp [mixV, hst], rfl⟩) rfl
    rw [hq] at hr; exact hkeep q hr rfl rfl
  · -- one access
    by_cases hn0 : n = 0
    · subst hn0; exact hkeep q (.nil q) rfl rfl
    cases wr with
    | true =>
      by_cases hst : q.started = true
      · obtain ⟨q', hr, h1, h2, h3, h4⟩ := mix_writes (G := grpAt i th 1) hst
          (ws := accViews p n true upd md (grpAt i th 1)) (fun v hv => by
            obtain ⟨j, -, rfl⟩ := mem_accViews.1 hv; exact ⟨_, _, _, rfl⟩)
        refine ⟨q', hr, fun th' hP => mix_post hI (fun h0 => by
          rw [(hI.1 h0).1] at hst; cases hst) (fun _ g' p' gl' hp' hgl' o o' ho ho' => ?_)
          (fun y hy => .inl (h2 ▸ hy)) hP⟩
        -- the bytes of a global: all written (its own whole store) or none (another block)
        have hout : ∀ o, p'.blk ≠ p.blk →
            q'.last (p'.blk, p'.off.toNat + o) = q.last (p'.blk, p'.off.toNat + o) := by
          intro o hne
          refine h4 _ fun u md' hm => ?_
          obtain ⟨j, -, he⟩ := mem_accViews.1 hm
          simp only [LView.content.injEq, Prod.mk.injEq] at he
          exact hne he.1.1
        rcases hC with ⟨hw, -⟩ | ⟨-, hfor⟩ | ⟨g, gl, hg, hgl, rfl, hap⟩
        · cases hw
        · rw [hout o (hfor g' p' hp'), hout o' (hfor g' p' hp')]
          exact hI.2.1 g' p' gl' hp' hgl' o o' ho ho'
        · by_cases hbl : p'.blk = p.blk
          · obtain rfl := hap g' p' hp' hbl
            rw [hp'] at hg; cases hg; rw [hgl'] at hgl; cases hgl
            rw [h3 _ ⟨upd, md, mem_accViews.2 ⟨o, ho, rfl⟩⟩,
              h3 _ ⟨upd, md, mem_accViews.2 ⟨o', ho', rfl⟩⟩]
          · rw [hout o hbl, hout o' hbl]
            exact hI.2.1 g' p' gl' hp' hgl' o o' ho ho'
      · -- no window entered yet: the writes are not kept
        obtain ⟨q', hr, hq⟩ := ThreadAuto.Reads.of_inv (A := mixAutoV)
          (w := accViews p n true upd md (grpAt i th 1)) (P := fun q₁ => q₁ = q)
          (fun q₁ h₁ v hv => by
            subst h₁
            obtain ⟨j, -, rfl⟩ := mem_accViews.1 hv
            exact ⟨q₁, show mixV q₁ _ = some q₁ by simp [mixV, hst], rfl⟩) rfl
        rw [hq] at hr; exact hkeep q hr rfl rfl
    | false =>
      have hfr := mix_fresh hI
      have hvs : ∀ v ∈ accViews p n false upd md (grpAt i th 1),
          ∃ j < n, v = .content (p.blk, p.off.toNat + j) false upd md (grpAt i th 1) :=
        fun v hv => mem_accViews.1 hv
      obtain ⟨q', hr, h1, h2, h3⟩ :
          ∃ q', mixAutoV.Reads q (accViews p n false upd md (grpAt i th 1)) q' ∧
          q'.started = q.started ∧ q'.lastW = q.lastW ∧
          ∀ y ∈ q'.grps, y ∈ q.grps ∨ y.1 = grpAt i th 1 := by
        by_cases hmd : md = .na
        · subst hmd
          exact mix_reads_na (fun v hv => by
            obtain ⟨j, -, rfl⟩ := hvs v hv; exact ⟨_, _, rfl⟩) hfr
        · rcases hC with ⟨-, hna⟩ | ⟨hw, -⟩ | ⟨g, gl, hg, hgl, rfl, -⟩
          · exact absurd hna hmd
          · cases hw
          · refine mix_reads_at (md := md) (x := q.last (p.blk, p.off.toNat + 0))
              (fun v hv => ?_) hfr
            obtain ⟨j, hj, rfl⟩ := hvs v hv
            exact ⟨_, _, rfl, hI.2.1 g p gl hg hgl j 0 hj (Nat.pos_of_ne_zero hn0)⟩
      refine ⟨q', hr, fun th' hP => mix_post hI (fun h0 => h2 ▸ (hI.1 h0).2)
        (fun _ g p gl hp hgl o o' ho ho' => by
          simp only [MixQ.last, h2]; exact hI.2.1 g p gl hp hgl o o' ho ho')
        (fun y hy => (h3 y hy).imp_right fun h => ⟨_, upd, md, by
          rw [h]; exact mem_accViews.2 ⟨0, Nat.pos_of_ne_zero hn0, rfl⟩⟩) hP⟩
  · -- a write in the call's second group (a `nofree` call's answer), of a block no global has
    by_cases hst : q.started = true
    · obtain ⟨q', hr, h1, h2, h3, h4⟩ := mix_writes (G := grpAt i th 2) hst
          (ws := accViews p n true false md (grpAt i th 2)) (fun v hv => by
            obtain ⟨j, -, rfl⟩ := mem_accViews.1 hv; exact ⟨_, _, _, rfl⟩)
      refine ⟨q', hr, fun th' hP => mix_post hI (fun h0 => by
        rw [(hI.1 h0).1] at hst; cases hst) (fun _ g' p' gl' hp' hgl' o o' ho ho' => ?_)
        (fun y hy => .inl (h2 ▸ hy)) hP⟩
      have hout : ∀ o, p'.blk ≠ p.blk →
          q'.last (p'.blk, p'.off.toNat + o) = q.last (p'.blk, p'.off.toNat + o) := by
        intro o hne
        refine h4 _ fun u md' hm => ?_
        obtain ⟨j, -, he⟩ := mem_accViews.1 hm
        simp only [LView.content.injEq, Prod.mk.injEq] at he
        exact hne he.1.1
      rw [hout o (hD g' p' hp'), hout o' (hD g' p' hp')]
      exact hI.2.1 g' p' gl' hp' hgl' o o' ho ho'
    · obtain ⟨q', hr, hq⟩ := ThreadAuto.Reads.of_inv (A := mixAutoV)
        (w := accViews p n true false md (grpAt i th 2)) (P := fun q₁ => q₁ = q)
        (fun q₁ h₁ v hv => by
          subst h₁
          obtain ⟨j, -, rfl⟩ := mem_accViews.1 hv
          exact ⟨q₁, show mixV q₁ _ = some q₁ by simp [mixV, hst], rfl⟩) rfl
      rw [hq] at hr; exact hkeep q hr rfl rfl
  · -- `__libc_single_threaded`'s plain read in group `grpAt i th k`, then views with no content
    -- or the clearing write, of a 1-byte global alone in its block
    obtain ⟨q₁, hr₁, h1, h2, h3⟩ := mix_reads_na (q := q) (G := grpAt i th k)
      (ws := accViews p 1 false false .na (grpAt i th k)) (fun v hv => by
        obtain ⟨j, -, rfl⟩ := mem_accViews.1 hv; exact ⟨_, _, rfl⟩) (mix_fresh' hI hk)
    have hg₁ : ∀ ws, ∀ y ∈ q₁.grps, y ∈ q.grps ∨
        ∃ c u md, LView.content c false u md y.1 ∈ accViews p 1 false false .na (grpAt i th k) ++ ws :=
      fun ws y hy => (h3 y hy).imp_right fun h => ⟨_, false, .na, by
        rw [h]; exact List.mem_append_left _ (mem_accViews.2 ⟨0, Nat.one_pos, rfl⟩)⟩
    have hU₁ : ∀ (q' : MixQ), q'.lastW = q₁.lastW → ∀ (g : GlobalId) (p : Ptr) (gl : Global),
        th.st.addrs.globals[g]? = some p → m.globals[g]? = some gl → ∀ o o', o < gl.ty.storeSize →
          o' < gl.ty.storeSize → q'.last (p.blk, p.off.toNat + o) = q'.last (p.blk, p.off.toNat + o') :=
      fun q' hl g p gl hp hgl o o' ho ho' => by
        simp only [MixQ.last, hl, h2]; exact hI.2.1 g p gl hp hgl o o' ho ho'
    -- the views after the read, when they keep the stores and records
    have hrest : ∀ ws q', mixAutoV.Reads q₁ ws q' → q'.lastW = q₁.lastW → q'.grps = q₁.grps →
        ∃ q', mixAutoV.Reads q (accViews p 1 false false .na (grpAt i th k) ++ ws) q' ∧
          ∀ th' : ThrG pick, MixPost i th th' (accViews p 1 false false .na (grpAt i th k) ++ ws) →
            MixInv pick m i th' q' :=
      fun ws q' hr hl hg => ⟨q', mixReads_append hr₁ hr, fun th' hP => mix_post hI
        (fun h0 => by rw [hl, h2]; exact (hI.1 h0).2) (fun _ => hU₁ q' hl)
        (fun y hy => hg₁ ws y (hg ▸ hy)) hP⟩
    rcases hE with ⟨rest, hrc, rfl⟩ | ⟨k', g, gl, -, hg, hgl, hsz, hap, rfl⟩
    · obtain ⟨q', hr, hl, hgs⟩ := ThreadAuto.Reads.of_inv (A := mixAutoV) (w := rest)
        (P := fun q₂ => q₂.lastW = q₁.lastW ∧ q₂.grps = q₁.grps) (fun q₂ ⟨hl, hg⟩ v hv => by
          have hc := hrc v hv
          have hrd : v.isRead = false := by cases v <;> simp_all [LView.isContent, LView.isRead]
          obtain ⟨q₃, h3', hg3, hl3⟩ := mixV_of_not_read q₂ hrd
          exact ⟨q₃, h3', (hl3 hc).trans hl, hg3.trans hg⟩) ⟨rfl, rfl⟩
      exact hrest rest q' hr hl hgs
    · by_cases hst : q₁.started = true
      · obtain ⟨q', hr, -, hg2, h3', h4'⟩ := mix_writes (G := grpAt i th k') hst
          (ws := accViews p 1 true false .na (grpAt i th k')) (fun v hv => by
            obtain ⟨j, -, rfl⟩ := mem_accViews.1 hv; exact ⟨_, _, _, rfl⟩)
        refine ⟨q', mixReads_append hr₁ hr, fun th' hP => mix_post hI (fun h0 => by
          rw [h1, (hI.1 h0).1] at hst; cases hst) (fun _ g' p' gl' hp' hgl' o o' ho ho' => ?_)
          (fun y hy => hg₁ _ y (hg2 ▸ hy)) hP⟩
        by_cases hbl : p'.blk = p.blk
        · obtain rfl := hap g' p' hp' hbl
          rw [hp'] at hg; cases hg; rw [hgl'] at hgl; cases hgl
          have ho0 : o = 0 := by omega
          have ho0' : o' = 0 := by omega
          subst ho0 ho0'
          rfl
        · have hout : ∀ o, q'.last (p'.blk, p'.off.toNat + o) = q.last (p'.blk, p'.off.toNat + o) :=
            fun o => by
              rw [h4' _ fun u md' hm => ?_]
              · simp only [MixQ.last, h2]
              · obtain ⟨j, -, he⟩ := mem_accViews.1 hm
                simp only [LView.content.injEq, Prod.mk.injEq] at he
                exact hbl he.1.1
          rw [hout o, hout o']
          exact hI.2.1 g' p' gl' hp' hgl' o o' ho ho'
      · obtain ⟨q', hr, hq⟩ := ThreadAuto.Reads.of_inv (A := mixAutoV)
          (w := accViews p 1 true false .na (grpAt i th k')) (P := fun q₂ => q₂ = q₁)
          (fun q₂ h₂ v hv => by
            subst h₂
            obtain ⟨j, -, rfl⟩ := mem_accViews.1 hv
            exact ⟨q₂, show mixV q₂ _ = some q₂ by simp [mixV, hst], rfl⟩) rfl
        rw [hq] at hr; exact hrest _ q₁ hr rfl rfl

/-- **A thread's events, read by an automaton lifted from labels, are its labels read**
(`ThreadAuto.accepts_comap`). -/
theorem accepts_labsOf {Q : Type} {A : ThreadAuto (BLab O) Q} {L : List (Ev Event BAcc)} {t : Tid}
    (h : L.filterMap (selThr t) = [] ∨
      (A.comap (llvmBinding sm race obs).plab).Accepts t (L.filterMap (selThr t))) :
    labsOf sm race obs L t = [] ∨ A.Accepts t (labsOf sm race obs L t) := by
  rcases h with h | h
  · left; unfold labsOf; rw [h]; rfl
  · exact .inr (ThreadAuto.accepts_comap.mp h)

/-- **Every sublist of a signature `MixSig` allows is read** (a faulting move's judged events). -/
theorem mix_sig_sub {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {q : MixQ}
    {vs ws : List LView} (hI : MixInv pick m i th q) (hS : MixSig pick m i th vs)
    (hws : List.Sublist ws vs) :
    ∃ q', mixAutoV.Reads q ws q' := by
  have hnr : (∀ v ∈ ws, v.isRead = false) → ∃ q', mixAutoV.Reads q ws q' := fun h => by
    obtain ⟨q', hr, -⟩ := ThreadAuto.Reads.of_inv (A := mixAutoV) (w := ws) (P := fun _ => True)
      (fun q₁ _ v hv => by
        obtain ⟨q₂, h2, -⟩ := mixV_of_not_read q₁ (h v hv); exact ⟨q₂, h2, trivial⟩) trivial
    exact ⟨q', hr⟩
  rcases hS with hA | ⟨-, hB⟩ | ⟨p, n, wr, upd, md, rfl, hC⟩ | ⟨p, n, md, rfl, hD⟩ |
    ⟨p, k, hk, hE⟩
  · exact hnr fun v hv => by
      have := hA v (hws.subset hv); cases v <;> simp_all [LView.isContent, LView.isRead]
  · exact hnr fun v hv => by obtain ⟨c, g, rfl⟩ := hB v (hws.subset hv); rfl
  · have hvs : ∀ v ∈ ws, ∃ j < n, v = .content (p.blk, p.off.toNat + j) wr upd md (grpAt i th 1) :=
      fun v hv => mem_accViews.1 (hws.subset hv)
    cases wr with
    | true => exact hnr fun v hv => by obtain ⟨j, -, rfl⟩ := hvs v hv; rfl
    | false =>
      by_cases hmd : md = .na
      · subst hmd
        obtain ⟨q', hr, -⟩ := mix_reads_na (fun v hv => by
          obtain ⟨j, -, rfl⟩ := hvs v hv; exact ⟨_, _, rfl⟩) (mix_fresh hI)
        exact ⟨q', hr⟩
      · rcases hC with ⟨-, hna⟩ | ⟨hw, -⟩ | ⟨g, gl, hg, hgl, hn, -⟩
        · exact absurd hna hmd
        · cases hw
        · by_cases hn0 : n = 0
          · subst hn0
            refine ⟨q, ?_⟩
            obtain rfl : ws = [] := List.eq_nil_of_sublist_nil (by simpa [accViews] using hws)
            exact .nil q
          obtain ⟨q', hr, -⟩ := mix_reads_at (md := md) (x := q.last (p.blk, p.off.toNat + 0))
            (fun v hv => by
              obtain ⟨j, hj, rfl⟩ := hvs v hv
              exact ⟨_, _, rfl, hI.2.1 g p gl hg hgl j 0 (hn ▸ hj) (hn ▸ Nat.pos_of_ne_zero hn0)⟩)
            (mix_fresh hI)
          exact ⟨q', hr⟩
  · exact hnr fun v hv => by obtain ⟨j, -, rfl⟩ := mem_accViews.1 (hws.subset hv); rfl
  · -- the flag's plain read (fresh group), then views that are no content read
    have hW : ∀ r₁ r₂ : List LView,
        List.Sublist r₁ (accViews p 1 false false .na (grpAt i th k)) →
        (∀ v ∈ r₂, v.isRead = false) → ∃ q', mixAutoV.Reads q (r₁ ++ r₂) q' := by
      intro r₁ r₂ h₁ h₂
      obtain ⟨q₁, hr₁, -⟩ := mix_reads_na (q := q) (G := grpAt i th k) (ws := r₁)
        (fun v hv => by
          obtain ⟨j, -, rfl⟩ := mem_accViews.1 (h₁.subset hv); exact ⟨_, _, rfl⟩)
        (mix_fresh' hI hk)
      obtain ⟨q', hr₂, -⟩ : ∃ q', mixAutoV.Reads q₁ r₂ q' ∧ True :=
        ThreadAuto.Reads.of_inv (A := mixAutoV) (w := r₂) (P := fun _ => True)
          (fun q₂ _ v hv => by
            obtain ⟨q₃, h3, -⟩ := mixV_of_not_read q₂ (h₂ v hv); exact ⟨q₃, h3, trivial⟩) trivial
      exact ⟨q', mixReads_append hr₁ hr₂⟩
    rcases hE with ⟨rest, hrc, rfl⟩ | ⟨k', -, -, -, -, -, -, -, rfl⟩
    · obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 hws
      exact hW r₁ r₂ h₁ fun v hv => by
        have := hrc v (h₂.subset hv); cases v <;> simp_all [LView.isContent, LView.isRead]
    · obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 hws
      exact hW r₁ r₂ h₁ fun v hv => by
        obtain ⟨j, -, rfl⟩ := mem_accViews.1 (h₂.subset hv); rfl

section Follows
variable {m : Module} {f₀ : FnId} {pick : Pick}

/-- **A running thread's move, read on one run of its step** (`moveOk_and_ctl` with
`Cfg.get_after`): the views `P nx (movSig l)`, the control facts `Q nx s₁`, and the thread's new
entry at state `s₁` and status `nx.status th.next`. -/
theorem moveOk_entry {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)}
    {P : NxG pick → List LView → Prop} {Q : NxG pick → StG (GMem pick) → Prop}
    (hat : th.status = .run c) (h : StepSigQ sm race obs pick m i c th.st th.next P)
    (hc : StepCtl pick m i c th.st Q) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ nx s₁, P nx (movSig sm race obs l) ∧ Q nx s₁ ∧
      ∀ th', k'.get i = some th' → th'.st = s₁ ∧ th'.status = nx.status th.next := by
  obtain ⟨l₀, nx, s₁, -, hP, hQ, rfl⟩ := moveOk_and_ctl sm race obs hat h hc hk hmv
  refine ⟨nx, s₁, hP, hQ, fun th' h' => ?_⟩
  rw [Cfg.get_after _ _ hk, ite_eq_left rfl] at h'
  cases h'
  exact ⟨rfl, rfl⟩

/-- **A running thread's move, its new entry from one run of its step** (`moveOk_step`
with `Cfg.get_after`): the control facts `Q nx s₁` of the run's end, and the thread's new entry at
state `s₁` and status `nx.status th.next`. -/
theorem moveOk_ctl {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)}
    {Q : NxG pick → StG (GMem pick) → Prop} (hat : th.status = .run c)
    (hc : StepCtl pick m i c th.st Q) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ nx s₁, Q nx s₁ ∧
      ∀ th', k'.get i = some th' → th'.st = s₁ ∧ th'.status = nx.status th.next := by
  obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hat hmv
  refine ⟨nx, s₁, hc _ _ _ _ _ hr, fun th' h' => ?_⟩
  rw [Cfg.get_after _ _ hk, ite_eq_left rfl] at h'
  cases h'
  exact ⟨rfl, rfl⟩

/-- **`MixMoves` at the move level**: a signature `MixSig` allows, `MixPost` and `J` of the new
entry, `J` of the threads a move creates. -/
theorem mixMoves_move {J : Tid → ThrG pick → Prop} (hmv : MixMoves sm race obs pick m J) {i : Tid}
    {th : ThrG pick} (hJ : J i th.own) :
    MoveSigP sm race obs pick m i th (MixSig pick m i th) ∧
    ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      (∀ th', k'.get i = some th' → MixPost i th th' (movSig sm race obs l) ∧ J i th'.own) ∧
      ∀ t u, k.get t = none → k'.get t = some u → J t u.own := by
  obtain ⟨hrun, hnot, hmove⟩ := hmv i th hJ
  by_cases hr : ∃ c, th.status = .run c
  · obtain ⟨c, hc⟩ := hr
    obtain ⟨hS, hC, hG⟩ := hrun c hc
    refine ⟨hS, fun po k k' l hk hm => ⟨fun th' hk' => ?_, (hmove po k k' l hk hm).2⟩⟩
    · obtain ⟨nx, s₁, ⟨ha, hn⟩, hth⟩ := moveOk_ctl hc hC hk hm
      obtain ⟨hst, hstat⟩ := hth th' hk'
      have hg := hG po k k' l hk hm th' hk'
      have hJ' := (hmove po k k' l hk hm).1 th' hk'
      refine ⟨⟨hg.1, fun hni => by rw [hst]; exact ha hni, fun s => by rw [hstat]; exact hn s,
        hg.2⟩, hJ'⟩
  · obtain ⟨hsig, hpost⟩ := hnot fun c h => hr ⟨c, h⟩
    exact ⟨hsig, fun po k k' l hk hm => ⟨fun th' hk' => ⟨hpost po k k' l th' hk hm hk',
      (hmove po k k' l hk hm).1 th' hk'⟩, (hmove po k k' l hk hm).2⟩⟩

/-- **`LocMixed` from the moves' signatures** (`MixMoves`, with a thread invariant `J`): `mixAuto`
follows the moves with `MixInv` and `J`. -/
theorem mixAuto_follows_of (J : Tid → ThrG pick → Prop) (hmv : MixMoves sm race obs pick m J)
    (po : POrc) :
    ((mixAuto (O := O)).comap (llvmBinding sm race obs).plab).Follows (JU pick m po) (Pg pick m) po
      (fun t th q => MixInv pick m t th q ∧ J t th) (fun _ _ _ => True) where
  step := by
    intro k k' i th q l hk ⟨hI, hJ⟩ hm
    obtain ⟨⟨hok, -⟩, hpost⟩ := mixMoves_move sm race obs hmv hJ
    obtain ⟨q', hr, hI'⟩ := mix_sig_step (th := th) hI (hok po k k' l hk hm)
    refine ⟨q', liftA_reads_of_movSig sm race obs (fun q l q' h => by
      show mixNext q l = some q'; rw [mixNext_eq_mixV]; exact h) (fun _ => rfl) hr,
      fun th' hk' => ⟨hI' th' ((hpost po k k' l hk hm).1 th' hk').1,
        ((hpost po k k' l hk hm).1 th' hk').2⟩⟩
  spawn := by
    rintro k k' i t th u q l hk ⟨-, hJ⟩ hm hkt hku
    exact ⟨{}, rfl, mixInv_empty pick m t u.own,
      ((mixMoves_move sm race obs hmv hJ).2 po k k' l hk hm).2 t u hkt hku⟩
  fault := by
    intro k k' i th q f l' l'' hk ⟨hI, hJ⟩ hmf hj
    obtain ⟨vs, hS, hpre⟩ := (mixMoves_move sm race obs hmv hJ).1.2 po k k' l' f hk hmf
    obtain ⟨q', hr⟩ := mix_sig_sub (th := th) hI hS
      ((movSig_sublist sm race obs (ju_sublist hj)).trans hpre.sublist)
    exact ⟨q', liftA_reads_of_movSig sm race obs (fun q l q' h => by
      show mixNext q l = some q'; rw [mixNext_eq_mixV]; exact h) (fun _ => rfl) hr, trivial⟩

/-- **`mixAuto`'s start**: the empty state, at which `MixInv` holds of any thread (no last store,
no record), with `J` of the start. -/
theorem mixAuto_init (J : Tid → ThrG pick → Prop) (args : List Val)
    (hJ : ∀ t th, (K0 pick m f₀ args).get t = some th → J t th.own) :
    ∀ t th, (K0 pick m f₀ args).get t = some th →
      ∃ q₀, (mixAuto (O := O)).init t q₀ ∧ (MixInv pick m t th.own q₀ ∧ J t th.own) :=
  fun t th h => ⟨{}, rfl, mixInv_empty pick m t th.own, hJ t th h⟩

/-! ### The per-move link for `mixAuto` (`mixMoves_of_whole`)

The thread invariant `MixJ` (`ThrWfS`, `NoRoot`, the register pointers), and per move: the
views (`mix_views_access` for the accesses, `mix_views_run` for the rest, `mix_still` for a thread
that is not running), the state (`mix_ctl`), the group counter (`mix_grp`, from `move_grp`), and
`MixJ` kept (`mixJ_keep`, `mixJ_init`). -/

/-- **An instruction that accesses memory through a pointer operand.** -/
def _root_.LLVM2Lean.IR.Inst.isAccess : Inst → Bool
  | .load .. | .store .. | .atomicrmw .. | .cmpxchg .. => true
  | _ => false

/-- **What `MixJ` holds after the set-up**: no global's block `null` or a stack block
(`GlobalsKind`), every pointer the thread holds `null`, a stack block or poison (`RegPtrsK`, kept
by `Bind/ThreadWalk/RegPtrs.lean`); every global of the module in the table; no two globals in one
block (`ctl_init_globals`); every frame pointer-free where its registers' types are
(`ctlNoPtr`, `FnFrame.NoPtrOk`). -/
abbrev MixJPost (pick : Pick) (m : Module) (th : ThrG pick) : Prop :=
  (GlobalsKind th.st.addrs.globals ∧ RegPtrsK m th) ∧
  (∀ g < m.globals.size, (th.st.addrs.globals[g]?).isSome) ∧
  (∀ (g g' : GlobalId) (p p' : Ptr), th.st.addrs.globals[g]? = some p →
    th.st.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g') ∧
  StatusAll (ctlNoPtr m) th.status

/-- **The set-up's arguments are pointer-free** (the root's entry call then holds no pointer,
`init_ptrs`). -/
def InitArgsOk (m : Module) (i : Tid) (th : ThrG pick) : Prop :=
  ∀ su, th.status = .run (.init su) →
    (i = Tid.root ∧ ∃ f args, su = entrySetup m f args ∧ ∀ v ∈ args, v.noPtr = true) ∨
      (i ≠ Tid.root ∧ ∃ ct : CallTarget, su = pure ct ∧
        PtrInv (pick := pick) m (.mach (.call ct [])) ∧ MixJPost pick m th)

/-- **The thread invariant of the `mixAuto` link**: a well-formed thread (`ThrWfS`), no rooted
activation or window (`NoRoot`), only the root at a set-up, no join resuming at a set-up
(`WakeNoInit`), no exit handler registered (`atexit`, `ctl_atexit_keep`), and after the
set-up `MixJPost`: globals' blocks apart from every pointer the thread holds (block kinds),
every global of the module in the table, no two globals in one block; an environment frame only at
the bottom of the root's stack (`ThrStackOk`); the set-up's arguments pointer-free; no `errno`
object the link's global or one of its own (`ErrnoObjOk`). -/
def MixJ (pick : Pick) (m : Module) (i : Tid) (th : ThrG pick) : Prop :=
  ThrWfS m th ∧ NoRoot th.st ∧ InitOk m i th ∧
  WakeNoInit th ∧
  ((∀ su, th.status ≠ .run (.init su)) → MixJPost pick m th) ∧
  th.st.atexit.handlers = [] ∧ ThrStackOk i th ∧ InitArgsOk m i th ∧ ErrnoObjOk i th

/-- `MixJ`'s thread's `errno` object (`ErrnoObjOk`). -/
theorem MixJ.errno {i : Tid} {th : ThrG pick} (h : MixJ pick m i th) : ErrnoObjOk i th :=
  h.2.2.2.2.2.2.2.2

/-- **The root at its start frame's exit processing** (its entry function returned:
`ThrExit`, which is no `ThrWfS`), with no rooted activation, what `MixJ` keeps after the set-up,
no exit handler, nothing below the start frame, and no `errno` block of its own. -/
def MixExitJ (pick : Pick) (m : Module) (i : Tid) (th : ThrG pick) : Prop :=
  ThrExit m th ∧ NoRoot th.st ∧ MixJPost pick m th ∧ th.st.atexit.handlers = [] ∧
  i = Tid.root ∧ (∀ e st, th.status = .run (.mach (.exec (.env e) st)) → st = []) ∧
  ErrnoObjOk i th

/-- **The thread invariant of the `mixAuto` link**, every thread: `MixJ`, or the root's exit
processing. -/
def MixJE (pick : Pick) (m : Module) (i : Tid) (th : ThrG pick) : Prop :=
  MixJ pick m i th ∨ MixExitJ pick m i th

/-- **A `MixJ` thread's call into module code has no argument at its `errno` object**
(`CallApart`). Such an argument is `null`, a stack block or poison (`RegPtrsK`). The object's
block is neither `null` nor a stack block: the root's is a global's (`GlobalsKind`), another
thread's is so by `ErrnoObjOk`. -/
theorem callApart_of_mixJ {i : Tid} {th : ThrG pick} (h : MixJ pick m i th) : CallApart th := by
  intro ct st f hst hf
  obtain ⟨⟨hG, hR⟩, -⟩ := h.2.2.2.2.1 fun su hs => by rw [hst] at hs; cases hs
  have hargs : ∀ pp, Val.ptr pp ∈ ct.args → pp.In StackBlk := by
    unfold RegPtrsK at hR
    rw [hst] at hR
    exact hR.1 f hf
  unfold StG.errnoArg
  cases he : th.st.addrs.errno with
  | none => rfl
  | some p =>
    have hp : p.blk ≠ 0 ∧ p.blk.fixed.kind ≠ .stack := by
      have hE := h.errno.2 p he
      by_cases hi : i = Tid.root
      · obtain ⟨g, hg⟩ := hE.1 hi
        exact hG g p hg
      · exact (hE.2 hi).2
    simp only [List.any_eq_false]
    intro x hx hx'
    split at hx'
    · rename_i q
      have hq : StackBlk q.blk := hargs (.val q) hx
      rw [beq_iff_eq.mp hx'] at hq
      rcases hq with h0 | hk
      · exact hp.1 h0
      · exact hp.2 hk
    · cases hx'

/-- **`MixExitJ`'s thread is at no call** (`CallApart`): it runs the start frame's exit. -/
theorem callApart_of_mixExitJ {i : Tid} {th : ThrG pick} (h : MixExitJ pick m i th) :
    CallApart th := by
  intro ct st f hst _
  have hx := h.1
  unfold ThrExit at hx
  rw [hst] at hx
  exact (show False from hx).elim

/-- **A `MixJE` thread's call into module code has no argument at its `errno` object**
(`callApart_of_mixJ`, `callApart_of_mixExitJ`). -/
theorem callApart_of_mixJE {i : Tid} {th : ThrG pick} (h : MixJE pick m i th) : CallApart th :=
  h.elim callApart_of_mixJ callApart_of_mixExitJ

end Follows

section AccLink
variable {m : Module} {f₀ : FnId} {pick : Pick}

/-- An instruction of a module of the fragment with whole accesses is in the fragment and as
`WholeAccesses` allows it. -/
theorem inst_frag_whole {fr : FnFrame} {ins : Inst} (hw : m.WholeAccesses = true)
    (hfr : m.SumFrag = true) (hi : InstAt m fr ins) :
    ins.inFrag = true ∧ m.wholeInst ins = true := by
  obtain ⟨fn, bk, hfn, hbk, hins⟩ := hi
  have hfnm : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
  have hbkm : bk ∈ fn.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hbk)
  have hinm : ins ∈ bk.insts := List.mem_of_getElem? hins
  unfold Module.SumFrag at hfr
  unfold Module.WholeAccesses at hw
  simp only [Bool.and_eq_true, List.all_eq_true] at hfr hw
  exact ⟨((hfr.1 fn hfnm).2 bk hbkm).1 ins hinm, ((hw.2 fn hfnm) bk hbkm).1 ins hinm⟩

/-- An operand naming global `g` is `@g`. -/
theorem Opd.eq_of_globalOf {p : Opd} {g : GlobalId} (h : p.globalOf = some g) :
    ∃ as, p = .const (.global g as) := by
  unfold Opd.globalOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- A whole access through `@g`: of the global's store size. -/
theorem wholeAcc_global {t : Ty} {p : Opd} {atm : Bool} {g : GlobalId}
    (hw : m.wholeAcc t p atm = true) (hg : p.globalOf = some g) :
    ∃ gl, m.globals[g]? = some gl ∧ t.storeSize = gl.ty.storeSize := by
  unfold Module.wholeAcc at hw
  rw [hg] at hw
  dsimp only at hw
  cases hgl : m.globals[g]? with
  | none => rw [hgl] at hw; cases hw
  | some gl => rw [hgl] at hw; exact ⟨gl, rfl, by simpa using hw⟩

/-- A whole access through an operand naming no global: not atomic, and no global inside. -/
theorem wholeAcc_none {t : Ty} {p : Opd} {atm : Bool} (hw : m.wholeAcc t p atm = true)
    (hg : p.globalOf = none) : p.noGlobal = true ∧ atm = false := by
  unfold Module.wholeAcc at hw
  rw [hg] at hw
  simpa using hw

/-- The globals' table places every global of the module. -/
theorem tab_ptr {th : ThrG pick} {g : GlobalId} {gl : Global}
    (htab : ∀ g < m.globals.size, (th.st.addrs.globals[g]?).isSome)
    (hgl : m.globals[g]? = some gl) :
    ∃ q, th.st.addrs.globals[g]? = some q := by
  have hlt : g < m.globals.size := by
    rcases Nat.lt_or_ge g m.globals.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hgl; cases hgl
  exact Option.isSome_iff_exists.mp (htab g hlt)

/-- `MixSig`'s whole case. -/
theorem mixSig_whole {i : Tid} {th : ThrG pick} {g : GlobalId} {gl : Global} {q : Ptr} {n : Nat}
    (wr upd : Bool) (md : AccMode)
    (hdist : ∀ (g g' : GlobalId) (p p' : Ptr), th.st.addrs.globals[g]? = some p →
      th.st.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g')
    (hq : th.st.addrs.globals[g]? = some q) (hgl : m.globals[g]? = some gl)
    (hn : n = gl.ty.storeSize) :
    MixSig pick m i th (accViews q n wr upd md (grpAt i th 1)) :=
  .inr (.inr (.inl ⟨q, n, wr, upd, md, rfl,
    .inr (.inr ⟨g, gl, hq, hgl, hn, fun g' p' hp' hb => hdist g' g p' q hp' hq hb⟩)⟩))

/-- **An access's signature is one `MixSig` allows** (`load`, `store`, `atomicrmw`;
`sig_load`, `sig_store`, `sig_rmw` with `WholeAccesses` and the register pointers). Three facts are
hypotheses:
* `htab`, `hdist`: the globals' table after the set-up places every global of the
  module, at pairwise distinct blocks;
* `hreg`: a store through a register writes nothing, or a block no global has;
* `hcst` (with `hreg`): a store through a constant naming no global (`null`, an
  `inttoptr` constant, whose pointer `PPtr.resolveR` may resolve to an exposed block) writes
  nothing, or a block no global has. -/
theorem mix_views_access (hw : m.WholeAccesses = true) (_hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) {i : Tid} {th : ThrG pick} {fr : FnFrame}
    {st : List CallFrame} {ins : Inst} (_hJ : MixJ pick m i th.own) (hat : AtFrame th fr st)
    (hi : InstAt m fr ins) (hacc : ins.isAccess = true)
    (htab : ∀ g < m.globals.size, (th.st.addrs.globals[g]?).isSome)
    (hdist : ∀ (g g' : GlobalId) (p p' : Ptr), th.st.addrs.globals[g]? = some p →
      th.st.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g')
    (hreg : ∀ (fr : FnFrame) (st : List CallFrame) (t : Ty) (v : Opd) (l : Nat) (al : Nat)
      (ao : Option Atomic) (sp : AccSpace), AtFrame th fr st →
      InstAt m fr (.store t v (.loc l) al false ao sp) → t.storeSize ≤ 2 ^ 64 →
      MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧
        ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk)
    (hcst : ∀ (fr : FnFrame) (st : List CallFrame) (t : Ty) (v : Opd) (c : Const) (al : Nat)
      (ao : Option Atomic) (sp : AccSpace), AtFrame th fr st →
      InstAt m fr (.store t v (.const c) al false ao sp) → c.hasGlobal = false →
      t.storeSize ≤ 2 ^ 64 →
      MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧
        ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk) :
    MoveSigP sm race obs pick m i th (MixSig pick m i th) := by
  obtain ⟨hif, hwi⟩ := inst_frag_whole hw hfr hi
  -- a write of a block no global has
  have hwr : ∀ (n : Nat) (md : AccMode) vs, (vs = [] ∨ ∃ q,
      vs = accViews q n true false md (grpAt i th 1) ∧
      ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk) →
      MixSig pick m i th vs := by
    rintro n md vs (rfl | ⟨q, rfl, hb⟩)
    · exact .inl (by simp)
    · exact .inr (.inr (.inl ⟨q, n, true, false, md, rfl, .inr (.inl ⟨rfl, hb⟩)⟩))
  cases ins <;> simp only [Inst.isAccess, Bool.false_eq_true] at hacc
  case load t p al vol md ao sp =>
    simp only [Inst.inFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hif
    obtain ⟨rfl, hn⟩ := hif
    simp only [Module.wholeInst] at hwi
    cases hg : p.globalOf with
    | some g =>
      obtain ⟨as, rfl⟩ := Opd.eq_of_globalOf hg
      obtain ⟨gl, hgl, hsz⟩ := wholeAcc_global hwi hg
      obtain ⟨q, hq⟩ := tab_ptr htab hgl
      refine MoveSigP.mono sm race obs
        (sig_load sm race obs hsp hat hi hn (.inl ⟨g, as, rfl, hq⟩)) fun vs hv => ?_
      rw [List.mem_singleton.1 hv]
      exact mixSig_whole _ _ _ hdist hq hgl hsz
    | none =>
      obtain ⟨-, hao⟩ := wholeAcc_none hwi hg
      have hna : AccMode.ofAtomic ao = .na := by
        cases ao
        · rfl
        · cases hao
      refine MoveSigP.mono sm race obs (sig_load_any sm race obs hsp hat hi hn) ?_
      rintro vs (rfl | ⟨q, rfl⟩)
      · exact .inl (by simp)
      · exact .inr (.inr (.inl ⟨q, _, false, false, _, rfl, .inl ⟨rfl, hna⟩⟩))
  case store t v p al vol ao sp =>
    simp only [Inst.inFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hif
    obtain ⟨rfl, hn⟩ := hif
    simp only [Module.wholeInst, Bool.and_eq_true] at hwi
    cases hg : p.globalOf with
    | some g =>
      obtain ⟨as, rfl⟩ := Opd.eq_of_globalOf hg
      obtain ⟨gl, hgl, hsz⟩ := wholeAcc_global hwi.2 hg
      obtain ⟨q, hq⟩ := tab_ptr htab hgl
      refine MoveSigP.mono sm race obs
        (sig_store sm race obs hsp hat hi hn (.inl ⟨g, as, rfl, hq⟩)) fun vs hv => ?_
      rw [List.mem_singleton.1 hv]
      exact mixSig_whole _ _ _ hdist hq hgl hsz
    | none =>
      obtain ⟨hng, -⟩ := wholeAcc_none hwi.2 hg
      cases p with
      | loc l => exact MoveSigP.mono sm race obs (hreg fr st t v l al ao sp hat hi hn) (hwr _ _)
      | const c =>
        have hc : c.hasGlobal = false := by simpa [Opd.noGlobal] using hng
        exact MoveSigP.mono sm race obs (hcst fr st t v c al ao sp hat hi hc hn) (hwr _ _)
  case atomicrmw op t p v al vol a sp =>
    simp only [Inst.inFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hif
    obtain ⟨rfl, hn⟩ := hif
    simp only [Module.wholeInst, Bool.and_eq_true] at hwi
    cases hg : p.globalOf with
    | some g =>
      obtain ⟨as, rfl⟩ := Opd.eq_of_globalOf hg
      obtain ⟨gl, hgl, hsz⟩ := wholeAcc_global hwi.2 hg
      obtain ⟨q, hq⟩ := tab_ptr htab hgl
      refine MoveSigP.mono sm race obs
        (sig_rmw sm race obs hsp hat hi hn (.inl ⟨g, as, rfl, hq⟩)) fun vs hv => ?_
      rcases List.mem_cons.1 hv with rfl | hv
      · exact mixSig_whole _ _ _ hdist hq hgl hsz
      · rw [List.mem_singleton.1 hv]
        exact mixSig_whole _ _ _ hdist hq hgl hsz
    | none =>
      obtain ⟨-, h⟩ := wholeAcc_none hwi.2 hg
      cases h
  case cmpxchg =>
    simp [Inst.inFrag] at hif


end AccLink

section Rest
variable {m : Module} {f₀ : FnId} {pick : Pick}

/-- **An answer's store in either group of its call** (`grpAt i th 1`, or `2` for a `nofree`
call, after `gEnter`'s entry fence), of a block no global has, is one `MixSig` allows. -/
theorem mixSig_ans {i : Tid} {th : ThrG pick} {nf : Bool} {q : Ptr}
    (hq : ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk) :
    MixSig pick m i th (accViews q 8 true false .na (grpAt i th (if nf then 2 else 1))) := by
  cases nf
  · exact .inr (.inr (.inl ⟨q, 8, true, false, .na, rfl, .inr (.inl ⟨rfl, hq⟩)⟩))
  · exact .inr (.inr (.inr (.inl ⟨q, 8, .na, rfl, hq⟩)))


/-! ### Facts taken as hypotheses, each by the theorem that needs it -/




/-! ### Helpers -/

/-! `pthread_exit` keeps the address table (`ctl_exit_addrs'`, the `hexa` hypothesis of
`ctl_addrs_of`): `freeThreadStack`'s requests fix it. -/
theorem fa_checkStackFree' {pick : Pick} (bs : Stack → List BlockId) (nt : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (checkStackFree (H := GMem pick) bs nt) :=
  fa_of_ops fun _ => CS.checkStackFree_ops _ _

attribute [local semwalk] fa_checkStackFree' Fixes.forIn_list

theorem fa_freeThreadStack' {pick : Pick} [Who] :
    Fixes (StG.addrs (H := GMem pick)) (freeThreadStack (H := GMem pick)) := by
  unfold freeThreadStack; fa_walk

attribute [local semwalk] fa_freeThreadStack'

theorem fa_threadCall_exit' {pick : Pick} [Who] (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) :
    Fixes (StG.addrs (H := GMem pick)) (threadCall (H := GMem pick) m t .exit dc e st) := by
  unfold threadCall
  refine Fixes.bind (fa_of_nonHeap (fixes_threadPrelude _ _ _)) fun args => ?_
  rcases args with _ | ⟨v, _ | ⟨v2, rest⟩⟩ <;> dsimp only <;> fa_walk

theorem ctl_exit_addrs' {pick : Pick} {m : Module} {i : Tid} {e : EnvFrame} {dc : Decl}
    {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hf : threadCallAt? m (.exec (.env e) st) = some (.exit, dc, e, st)) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  refine stepCtl_fa ?_
  unfold tstep
  split
  · letI : Who := Who.ofTid i
    refine Fixes.bind ?_ fun _ => fa_raiseDeferred _
    unfold tstepT
    refine Fixes.bind (Fixes.modify' fun _ => rfl) fun _ => ?_
    dsimp only
    rw [hf]
    exact fa_threadCall_exit' _ _ _ _ _
  · letI : Who := Who.main
    refine Fixes.map ?_
    unfold sstep
    dsimp only
    rw [hf]
    exact Fixes.bind (fa_threadCall_exit' _ _ _ _ _) fun _ => fa_oneThreadNext _

theorem mixSig_of_quiet {i : Tid} {th : ThrG pick} {vss : List (List LView)}
    (h : MoveSig sm race obs pick m i th vss) (hq : ∀ vs ∈ vss, ∀ v ∈ vs, v.isContent = false) :
    MoveSigP sm race obs pick m i th (MixSig pick m i th) :=
  MoveSigP.mono sm race obs h fun vs hv => .inl (hq vs hv)

theorem mixJ_wf {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)} (hJ : MixJ pick m i th.own)
    (hat : th.status = .run c) : CtlWfS m c ∧ EntryOk m c := by
  have hw := hJ.1
  simp only [ThrWfS, Thr.own, hat] at hw
  exact hw

/-- **Every running step but the set-up keeps the address table** (the fragment's kinds:
`ctl_answer_addrs`, `ctl_enter_fn_state`, `ctl_keep_*`, `ctl_inst_addrs`, `ctl_join_addrs`,
`ctl_create_args`, `ctl_exit_addrs'`). -/
theorem mix_addrs (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    {i : Tid} {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)} (hc : CtlWf m c)
    (hi : ∀ su, c ≠ .init su) :
    StepCtl pick m i c st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  have hk := ctlKind_of_wf hfr hc
  cases c with
  | init su => exact absurd rfl (hi su)
  | answer a e st => exact ctl_answer_addrs
  | sync _ _ _ => exact hc.elim
  | wait _ _ => exact hc.elim
  | mach ms =>
    cases ms with
    | call ct st =>
      obtain ⟨hcode, -⟩ := hc
      rcases hcode with ⟨f, fn, hcf, -⟩ | ⟨d, dc, hcd, -⟩
      · exact fun o x l nx s₁ hr =>
          (ctl_enter_fn_state hsp hcf (fun _ h => SumFrag.varargs hfr h) o x l nx s₁ hr).1
      · exact StepCtl.mono (ctl_keep_decl hsp hcd) fun _ _ h => h.1
    | ret r st =>
      obtain ⟨v, rfl⟩ := hc
      cases st with
      | nil => exact StepCtl.mono (ctl_keep_end hsp) fun _ _ h => h.1
      | cons f st =>
        cases f with
        | fn fr => exact StepCtl.mono (ctl_keep_resume hsp) fun _ _ h => h.1
        | env e => exact StepCtl.mono (ctl_keep_resume_env hsp) fun _ _ h => h.1
    | exec cf st =>
      cases cf with
      | fn fr =>
        rcases hk with ⟨ins, hia, hin⟩ | ⟨tm, ht, htm⟩
        · by_cases hb : ∃ op fl w a b ln, ins = .bin op fl w a b ln
          · obtain ⟨op, fl, w, a, b, ln, rfl⟩ := hb
            exact StepCtl.mono (ctl_keep_bin hsp hia) fun _ _ h => h.1
          by_cases hic : ∃ pr ss t a b, ins = .icmp pr ss t a b
          · obtain ⟨pr, ss, t, a, b, rfl⟩ := hic
            exact StepCtl.mono (ctl_keep_icmp hsp hia) fun _ _ h => h.1
          exact ctl_inst_addrs hia hin (fun op fl w a b ln h => hb ⟨op, fl, w, a, b, ln, h⟩)
            (fun pr ss t a b h => hic ⟨pr, ss, t, a, b, h⟩)
        · cases htk : tm <;> rw [htk] at htm <;> simp only [Term.inFrag] at htm <;> rw [htk] at ht
          all_goals try (exact absurd htm (by decide))
          · exact StepCtl.mono (ctl_keep_br hsp ht (.inl ⟨_, rfl⟩)) fun _ _ h => h.1
          · exact StepCtl.mono (ctl_keep_br hsp ht (.inr ⟨_, _, _, rfl⟩)) fun _ _ h => h.1
          · exact fun o' x l nx s₁ hr => (ctl_ret_state hsp ht o' x l nx s₁ hr).1
      | env e =>
        obtain ⟨⟨dc, hdcd⟩, hsd, hex⟩ := hc
        have hif : dc.inFrag = true := decl_inFrag hfr hdcd
        have htc : threadCallAt? m (.exec (.env e) st) =
            dc.threadFn?.map fun f => (f, dc, e, st) := by
          simp [threadCallAt?, hex, hsd, hdcd]
        cases htf : dc.threadFn? with
        | none =>
          have hn : threadCallAt? m (.exec (.env e) st) = none := by rw [htc, htf]; rfl
          exact StepCtl.mono (ctl_keep_env hsp hdcd hif hn) fun _ _ h => h.1
        | some f =>
          rw [htf] at htc
          simp only [Option.map_some] at htc
          cases f
          case exit => exact ctl_exit_addrs' htc
          case join => exact ctl_join_addrs htc
          case create =>
            exact StepCtl.mono (ctl_create_args hsp htc) fun _ _ h => h.1
          all_goals simp [Decl.inFrag, htf] at hif

/-! ### The three theorems -/

/-- **The state a running move leaves** (`MixCtl`): the address table kept unless the control
is the set-up (`mix_addrs`), and no end at a set-up (`ctlWfS_keep`'s `NxWf`). -/
theorem mix_ctl (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true) {i : Tid} {th : ThrG pick}
    {c : TCtlG (GMem pick)} (hJ : MixJ pick m i th.own) (hat : th.status = .run c) :
    StepCtl pick m i c th.st (MixCtl th) := by
  obtain ⟨hwfs, hent⟩ := mixJ_wf hJ hat
  have hnx := ctlWfS_keep (i := i) (st₀ := th.st) hsp hfr hrt hen hent hwfs
  intro o x l nx s₁ hr
  refine ⟨fun hni => ?_, fun su h => ?_⟩
  · have hi : ∀ su, c ≠ .init su := fun su h => by subst h; exact hni su hat
    exact congrArg Addrs.globals (mix_addrs hfr hsp hwfs.1 hi o x l nx s₁ hr)
  · have hw := hnx o x l nx s₁ hr
    cases nx with
    | cont c' =>
      simp only [Next.status] at h
      injection h with h
      exact hw.2 su h
    | done r => simp [Next.status] at h
    | spawn c₀ s₀ kk kd =>
      simp only [Next.status] at h
      injection h with h
      exact (hw.2 th.next).2 su h
    | block w => simp [Next.status] at h

/-- **A move of a thread that is not running** (a join's wake-up: `sig_wake`, `ctl_wake`; a
done thread does not move). Assumes `WakeNoInit` (a part of `MixJ`). -/
theorem mix_still (_hfr : m.SumFrag = true) (hsp : m.spawns = true) {i : Tid} {th : ThrG pick}
    (hJ : MixJ pick m i th.own) (hnr : ∀ c, th.status ≠ .run c) (hwk : WakeNoInit th) :
    MoveSigP sm race obs pick m i th (MixSig pick m i th) ∧
    ∀ po k k' l th', k.get i = some th → MoveOk (Pg pick m) po k i l k' → k'.get i = some th' →
      MixPost i th th' (movSig sm race obs l) := by
  have hw := hJ.1
  cases hs : th.status with
  | run c => exact absurd hs (hnr c)
  | done r =>
    have hno : ∀ po (k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret),
        k.get i = some th → FVM.Concurrency.move (Pg pick m) po k i = none := by
      intro po k hk
      unfold FVM.Concurrency.move
      rw [hk]
      simp only [hs]
    refine ⟨⟨fun po k k' l hk hmv => ?_, fun po k k' l f hk hmv => ?_⟩,
      fun po k k' l th' hk hmv _ => ?_⟩
    · unfold MoveOk at hmv; rw [hno po k hk] at hmv; cases hmv
    · unfold MoveFault at hmv; rw [hno po k hk] at hmv; cases hmv
    · unfold MoveOk at hmv; rw [hno po k hk] at hmv; cases hmv
  | blocked w =>
    cases w
    case join u kr =>
      have hsig := sig_wake sm race obs (i := i) hsp hs
      refine ⟨mixSig_of_quiet sm race obs hsig ?_, ?_⟩
      · intro vs hv v hv'
        rw [List.mem_singleton] at hv; subst hv
        rw [List.mem_singleton] at hv'; subst hv'
        rfl
      · intro po k k' l th' hk hmv hk'
        obtain ⟨r, th'', hk'', hst'', hss⟩ := ctl_wake hk hs hmv
        rw [hk'] at hk''
        cases hk''
        have hv : movSig sm race obs l ∈ [[LView.join ((llvmBinding sm race obs).thr u)]] :=
          hsig.1 po k k' l hk hmv
        rw [List.mem_singleton] at hv
        refine ⟨?_, fun _ => by rw [hss], fun su h => ?_, fun c wr upd md g hm => ?_⟩
        · rw [hv, hss]; simp [LView.isRead]
        · rw [hst''] at h
          injection h with h
          exact hwk u kr hs r su h
        · rw [hv] at hm; simp at hm
    all_goals simp only [ThrWfS, Thr.own, hs] at hw

/-- **A set-up that yields its call registers no exit handler** (`ctl_atexit_keep`'s set-up case,
for `.init (pure ct)`: `errnoNew` and `errnoInit` register none). -/
theorem ctl_atexit_pure {i : Tid} {ct : CallTarget} {st₀ : StG (GMem pick)} (hsp : m.spawns = true)
    (hat : st₀.atexit.handlers = []) :
    StepCtl pick m i (.init (pure ct)) st₀ fun _ s₁ => s₁.atexit.handlers = [] := by
  letI : Who := Who.ofTid i
  refine stepCtl_hh hsp ?_ hat
  unfold tstepT
  refine HT.bind HT.modify' fun _ =>
    HT.pre (P' := fun s : StG (GMem pick) => s.atexit.handlers = []) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  refine ht_of_ax (Fixes.map ?_)
  by_cases hi : ‹Who›.tid = .root
  · rw [initStep_eq _ hi]
    exact Fixes.bind (Fixes.pure' _) fun _ => Fixes.pure' _
  · rw [initStep_eq_child _ hi]
    refine Fixes.bind ?_ fun p => Fixes.bind (Fixes.pure' _)
      fun _ => Fixes.bind ?_ fun _ => Fixes.pure' _
    · unfold errnoNew; semwalk (disch := first | rfl | trivial)
    · unfold errnoInit; semwalk (disch := first | rfl | trivial)

/-- **Under `WholeAccesses`, `__libc_single_threaded`'s address is a 1-byte global's**
(`singleThreadedAt?`: the first global of that name). -/
theorem singleThreadedAt_whole (hw : m.WholeAccesses = true) {a : Addrs} {p : Ptr}
    (h : singleThreadedAt? m a = some p) :
    ∃ (g : Nat) (gl : Global), a.globals[g]? = some p ∧ m.globals[g]? = some gl ∧
      gl.ty.storeSize = 1 := by
  unfold singleThreadedAt? at h
  rcases hg : m.globals.findIdx? (·.name == Start.singleThreadedName) with _ | g
  · simp [hg] at h
  · simp [hg] at h
    obtain ⟨hlt, hname, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hg
    refine ⟨g, m.globals[g], h.2, Array.getElem?_eq_getElem hlt, ?_⟩
    unfold Module.WholeAccesses at hw
    simp only [Bool.and_eq_true, List.all_eq_true] at hw
    have hf := hw.1.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
    simp only [hname, Bool.not_true, Bool.false_or, beq_iff_eq] at hf
    exact hf

/-- **`pthread_create`'s flag outcomes are signatures `MixSig` allows** (`sig_create`): the
plain read of `__libc_single_threaded` alone, before a view with no content (the spawn), or before
its clearing write, the flag a 1-byte global alone in its block. -/
theorem mixSig_flag {i : Tid} {th : ThrG pick} {vs : List LView} {p : Ptr} {k : Nat} {w : LView}
    (hw : w.isContent = false) (hk : 1 ≤ k)
    (hsz : ∃ (g : Nat) (gl : Global), th.st.addrs.globals[g]? = some p ∧
      m.globals[g]? = some gl ∧ gl.ty.storeSize = 1)
    (hd : ∀ (g g' : GlobalId) (p p' : Ptr), th.st.addrs.globals[g]? = some p →
      th.st.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g')
    (h : vs = accViews p 1 false false .na (grpAt i th k) ∨
      vs = accViews p 1 false false .na (grpAt i th k) ++ [w] ∨
      ∃ k', k < k' ∧ vs = accViews p 1 false false .na (grpAt i th k) ++
        accViews p 1 true false .na (grpAt i th k')) :
    MixSig pick m i th vs := by
  refine .inr (.inr (.inr (.inr ⟨p, k, hk, ?_⟩)))
  rcases h with rfl | rfl | ⟨k', hk', rfl⟩
  · refine .inl ⟨[], And.intro (fun v hv => ?_) (List.append_nil _).symm⟩
    cases hv
  · refine .inl ⟨[w], And.intro (fun v hv => ?_) rfl⟩
    rw [List.mem_singleton.1 hv]; exact hw
  · obtain ⟨g, gl, hg, hgl, hs⟩ := hsz
    exact .inr ⟨k', g, gl, And.intro hk' (And.intro hg (And.intro hgl (And.intro hs
      (And.intro (fun g' p' hp' hb => hd g' g p' p hp' hg hb) rfl))))⟩

/-- **Every other running move's signature is one `MixSig` allows**: no content view, but the
set-up's plain writes (`sig_init`) and the thread library's answers' stores (`sig_created`,
`sig_failed`, `sig_joined`). Assumes `AnsStoresApart` (`ThreadWalk/RegStores.lean`) and
`AnsOtherQuiet` (`ThreadWalk/AnsQuiet.lean`). -/
theorem mix_views_run (hw : m.WholeAccesses = true) (_hp : m.PtrsFromAlloca f₀ = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (_hen : m.entryBlocks = true)
 {i : Tid}
    {th : ThrG pick} {c : TCtlG (GMem pick)} (hJ : MixJ pick m i th.own)
    (hat : th.status = .run c)
    (hna : ∀ fr st ins, c = .mach (.exec (.fn fr) st) → InstAt m fr ins → ins.isAccess = false)
    (hst : AnsStoresApart th)
    (hbad : AnsOtherQuiet sm race obs pick m i th) :
    MoveSigP sm race obs pick m i th (MixSig pick m i th) := by
  obtain ⟨⟨hwf, -⟩, -⟩ := mixJ_wf hJ hat
  have hnr : NoRoot th.st := hJ.2.1
  have hq0 : ∀ vs ∈ [([] : List LView)], ∀ v ∈ vs, v.isContent = false := by
    intro vs hv v hv'; rw [List.mem_singleton] at hv; subst hv; cases hv'
  cases c with
  | init su =>
    rcases hJ.2.2.2.2.2.2.2.1 su hat with ⟨hr, f, args, rfl, -⟩ | ⟨-, ct, rfl, -⟩
    · exact MoveSigP.mono sm race obs (sig_init sm race obs hsp hr hat rfl)
        fun vs hv => .inr (.inl ⟨⟨_, hat⟩, hv⟩)
    · exact MoveSigP.mono sm race obs (sig_init_pure sm race obs hsp hat)
        fun vs hv => .inr (.inl ⟨⟨_, hat⟩, hv⟩)
  | sync _ _ _ => exact hwf.elim
  | wait _ _ => exact hwf.elim
  | answer a e st =>
    cases a with
    | created n =>
      by_cases hs : ∃ q rest, e.args = .ptr (.val q) :: rest
      · obtain ⟨q, rest, ha⟩ := hs
        have h1 := sig_created sm race obs (i := i) hsp hat ha
        refine MoveSigP.mono sm race obs h1 fun vs hv => ?_
        rw [List.mem_singleton] at hv; subst hv
        exact mixSig_ans (hst _ e st q hat (.inl ⟨.inl ⟨n, rfl⟩, rest, ha⟩))
      · exact mixSig_of_quiet sm race obs (hbad _ e st hat (fun _ q rest h => hs ⟨q, rest, h⟩)
          (fun h => by obtain ⟨r, h⟩ := h; cases h)) hq0
    | failed =>
      by_cases hs : ∃ q rest, e.args = .ptr (.val q) :: rest
      · obtain ⟨q, rest, ha⟩ := hs
        have h1 := sig_failed sm race obs (i := i) hsp hat ha
        refine MoveSigP.mono sm race obs h1 fun vs hv => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact .inl fun v hv => by cases hv
        · exact mixSig_ans (hst _ e st q hat (.inl ⟨.inr rfl, rest, ha⟩))
      · exact mixSig_of_quiet sm race obs (hbad _ e st hat (fun _ q rest h => hs ⟨q, rest, h⟩)
          (fun h => by obtain ⟨r, h⟩ := h; cases h)) hq0
    | joined r =>
      by_cases hs : ∃ t₀ q, e.args = [t₀, .ptr (.val q)]
      · obtain ⟨t₀, q, ha⟩ := hs
        have h1 := sig_joined sm race obs (i := i) hsp hat ha
        by_cases hq : q = Ptr.null
        · simp only [hq, ↓reduceIte] at h1
          exact mixSig_of_quiet sm race obs h1 hq0
        · simp only [hq, ↓reduceIte] at h1
          refine MoveSigP.mono sm race obs h1 fun vs hv => ?_
          rw [List.mem_singleton] at hv; subst hv
          exact mixSig_ans (hst _ e st q hat (.inr ⟨⟨r, rfl⟩, ⟨t₀, ha⟩, hq⟩))
      · exact mixSig_of_quiet sm race obs (hbad _ e st hat
          (fun h => by rcases h with ⟨n, h⟩ | h <;> cases h) (fun _ t₀ q h => hs ⟨t₀, q, h⟩)) hq0
  | mach ms =>
    cases ms with
    | call ct st =>
      obtain ⟨hcode, hks⟩ := hwf
      rcases hcode with ⟨f, fn, hcf, -⟩ | ⟨d, dc, hcd, -⟩
      · refine mixSig_of_quiet sm race obs
          (sig_enter sm race obs hsp hrt (fun _ h => SumFrag.varargs hfr h) hat hcf hks
            (callApart_of_mixJ hJ ct st f hat hcf)) ?_
        intro vs hv v hv'
        rw [List.mem_singleton] at hv; subst hv
        rw [List.mem_singleton] at hv'; subst hv'
        rfl
      · exact mixSig_of_quiet sm race obs (sig_enter_decl sm race obs hsp hat hcd) hq0
    | ret r st =>
      obtain ⟨v, rfl⟩ := hwf
      exact mixSig_of_quiet sm race obs (sig_resume sm race obs hsp hat (fun e h => by cases h)) hq0
    | exec cf st =>
      cases cf with
      | fn fr =>
        have hatf : AtFrame th fr st := hat
        rcases ctlKind_of_wf hfr hwf with ⟨ins, hins, hif⟩ | ⟨tm, htm, htf⟩
        · have hacc := hna fr st ins rfl hins
          cases ins
          case alloca =>
            exact mixSig_of_quiet sm race obs (sig_alloca sm race obs hsp hatf hins) hq0
          case bin => exact mixSig_of_quiet sm race obs (sig_bin sm race obs hsp hatf hins) hq0
          case icmp => exact mixSig_of_quiet sm race obs (sig_icmp sm race obs hsp hatf hins) hq0
          case call cl =>
            simp only [Inst.inFrag] at hif
            unfold Call.inFrag at hif
            simp only [Bool.and_eq_true, List.all_eq_true] at hif
            obtain ⟨⟨hcl, hc⟩, -⟩ := hif
            have hc' : ∀ a ∈ cl.args, a.attrs.byval = none ∧ a.attrs.writable = false := by
              intro a ha
              have := hc a ha
              simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none,
                Bool.not_eq_true'] at this
              exact this
            refine mixSig_of_quiet sm race obs (sig_call sm race obs hsp hatf hins hc'
              (fun j hj => ?_) (SumFrag.params hfr)) hq0
            rw [hj] at hcl
            cases hcl
          all_goals simp [Inst.inFrag, Inst.isAccess] at hif hacc
        · cases tm
          case br j => exact mixSig_of_quiet sm race obs (sig_br sm race obs hsp hatf htm) hq0
          case condBr => exact mixSig_of_quiet sm race obs (sig_condBr sm race obs hsp hatf htm) hq0
          case ret o =>
            have hw : th.st.mem.mem.wins.headD 0 = 0 := by
              cases h : th.st.mem.mem.wins with
              | nil => rfl
              | cons w ws => exact hnr.2 w (by rw [h]; exact List.mem_cons_self)
            refine MoveSigP.mono sm race obs (sig_ret sm race obs hsp hatf htm hrt hw)
              fun vs hv => .inl ?_
            rw [List.mem_singleton] at hv; subst hv
            split
            · intro v hv; cases hv
            · intro v hv; rw [List.mem_singleton] at hv; subst hv; rfl
          all_goals simp [Term.inFrag] at htf
      | env e =>
        obtain ⟨⟨dc, hdcd⟩, hsd, hex⟩ := hwf
        have hif : dc.inFrag = true := decl_inFrag hfr hdcd
        have htc : threadCallAt? m (.exec (.env e) st) =
            dc.threadFn?.map fun f => (f, dc, e, st) := by
          simp [threadCallAt?, hex, hsd, hdcd]
        cases htf : dc.threadFn? with
        | none =>
          have hb : dc.builtin? = some .printf := by simpa [Decl.inFrag, htf] using hif
          exact mixSig_of_quiet sm race obs (sig_printf sm race obs hsp hat hdcd hb hex) hq0
        | some f =>
          rw [htf] at htc
          simp only [Option.map_some] at htc
          cases f
          case exit =>
            refine mixSig_of_quiet sm race obs (sig_exit sm race obs hsp hat htc hnr.2) ?_
            intro vs hv v hv'
            rw [List.mem_singleton] at hv; subst hv
            simp only [List.mem_map] at hv'
            obtain ⟨w, -, rfl⟩ := hv'
            rfl
          case join => exact mixSig_of_quiet sm race obs (sig_join sm race obs hsp hat htc) hq0
          case create =>
            refine MoveSigP.mono sm race obs (sig_create sm race obs hsp hat htc) fun vs hv => ?_
            rcases hv with hv | ⟨p, k, hfl, hk, hv⟩
            · refine .inl fun v hv' => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · cases hv'
              · rw [List.mem_singleton] at hv'; subst hv'; rfl
            · have hP : MixJPost pick m th.own := hJ.2.2.2.2.1 fun su h => by
                have h' : th.status = .run (.init su) := h
                rw [hat] at h'; cases h'
              exact mixSig_flag (by rfl) hk (singleThreadedAt_whole hw hfl) hP.2.2.1 hv
          all_goals simp [Decl.inFrag, htf] at hif

end Rest

section Follows
variable {m : Module} {f₀ : FnId} {pick : Pick}

/-- **The group counter past a running move's read group** (`move_grp`, `ThreadWalk/Grp.lean`). -/
theorem mix_grp (hsp : m.spawns = true) {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)}
    (hJ : MixJ pick m i th.own) (hat : th.status = .run c) :
    ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      ∀ th', k'.get i = some th' → MixGrp i th th' (movSig sm race obs l) := by
  intro po k k' l hk hm th' hk'
  have hinit : InitGrp i c := by
    by_cases h : ∃ su, c = .init su
    · obtain ⟨su, rfl⟩ := h
      have hpure : ∀ ct : CallTarget, InitGrp (pick := pick) i (.init (pure ct)) :=
          fun ct su' h s => by
        cases h
        exact GrpAt.pure ct
      rcases hJ.2.2.1 su hat with hr | ⟨-, ct, rfl, -⟩
      · subst hr
        have hw := hJ.1
        simp only [ThrWfS, Thr.own, hat] at hw
        rcases hw.1.1 with ⟨f, args, rfl⟩ | ⟨ct, rfl, -⟩
        · exact initGrp_entrySetup f args
        · exact hpure ct
      · exact hpure ct
    · exact initGrp_of_ne fun su hc => h ⟨su, hc⟩
  have hG := move_grp sm race obs hsp hat hinit hk hm hk'
  refine ⟨?_, hG.2⟩
  exact hG.post (·.any LView.isRead) fun hr => by
    obtain ⟨v, hv, hrv⟩ := List.any_eq_true.mp hr
    cases v with
    | content c wr upd md g => exact ⟨c, wr, upd, md, g, hv⟩
    | _ => simp [LView.isRead] at hrv



/-- `MixJPost` of a thread whose table is `A` and whose controls are `PtrInv`. -/
theorem mixJPost_of {th' : ThrG pick} {A : Array Ptr} (hA : th'.st.addrs.globals = A)
    (hG : GlobalsKind A) (hc : ∀ g < m.globals.size, (A[g]?).isSome)
    (hd : ∀ (g g' : GlobalId) (p p' : Ptr), A[g]? = some p → A[g']? = some p' → p.blk = p'.blk →
      g = g')
    (hP : StatusAll (PtrInv m) th'.status) : MixJPost pick m th' := by
  subst hA
  exact ⟨⟨hG, StatusAll.mono (fun _ h => h.1) hP⟩, hc, hd, StatusAll.mono (fun _ h => h.2) hP⟩

/-- **A step's end at `PtrInv`** (`NxPtrs`, `NxWf`) gives `PtrInv` of every control the thread's
new status resumes at. -/
theorem statusAll_nx {nx : NxC pick} (h1 : NxPtrs m nx) (h2 : NxWf m nx) (n : Tid) :
    StatusAll (PtrInv m) (nx.status n) := by
  cases nx with
  | cont c => exact h1
  | done r => trivial
  | spawn c₀ s₀ kk kd => exact h1.2.2 _
  | block w =>
    cases w with
    | join u kr => exact h1
    | _ => exact h2.elim

/-- **A running move's end and state, as `MixJPost` needs them** (`NxPtrs`, `NxWf`, the table
facts): from the entry set-up (`init_ptrs`, `ctl_init_globalsK`), a spawned thread's set-up
(`ctl_init_pure`, `ctl_init_child`, `InitArgsOk`), or any other control (`ctlPtrs_keep`,
`mix_addrs`). -/
theorem mix_stepQ (hwf : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true) {i : Tid}
    {th : ThrG pick} (hJ : MixJ pick m i th.own) {c : TCtlG (GMem pick)}
    (hs : th.status = .run c) :
    StepCtl pick m i c th.st fun nx s₁ => NxPtrs m nx ∧ NxWf m nx ∧
      GlobalsKind s₁.addrs.globals ∧ (∀ g < m.globals.size, (s₁.addrs.globals[g]?).isSome) ∧
      (∀ (g g' : GlobalId) (p p' : Ptr), s₁.addrs.globals[g]? = some p →
        s₁.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g') := by
  obtain ⟨hw, -, -, -, hpost, -, -, hia, -⟩ := hJ
  have hwc : CtlWfS m c ∧ EntryOk m c := by
    simp only [ThrWfS, Thr.own, hs] at hw
    exact hw
  by_cases hi : ∃ su, c = .init su
  · obtain ⟨su, rfl⟩ := hi
    rcases hia su hs with ⟨hr, f, args, rfl, hargs⟩ | ⟨hi, ct, rfl, hpi, hP⟩
    · exact (StepCtl.and' (StepCtl.and' (init_ptrs hsp hargs)
        (ctlWfS_keep hsp hfr hrt hen hwc.2 hwc.1))
        (ctl_init_globalsK hsp hr)).mono
        fun nx s h => ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩
    · obtain ⟨⟨hG, -⟩, hc, hd, -⟩ := hP
      exact (StepCtl.and' (StepCtl.and' (ctl_init_pure (ct := ct) hsp)
        (ctlWfS_keep hsp hfr hrt hen hwc.2 hwc.1))
        (StepCtl.mono (R := fun _ s₁ => s₁.addrs.globals = th.st.addrs.globals)
          (ctl_init_child (st₀ := th.st) hsp hi) fun _ _ hh => by
            obtain ⟨_, h, -⟩ := hh; simp [h])).mono
        fun nx s h => ⟨by rw [h.1.1]; simp only [hi, ↓reduceIte]; exact hpi, h.1.2, by rw [h.2]; exact hG,
          by rw [h.2]; exact hc, by rw [h.2]; exact hd⟩
  · have hni : ∀ su, c ≠ .init su := fun su h => hi ⟨su, h⟩
    have hP : MixJPost pick m th.own := hpost fun su h => by
      have h' : th.status = .run (.init su) := h
      rw [hs] at h'
      injection h' with h'
      exact hni su h'
    obtain ⟨⟨hG, hR⟩, hc, hd, hN⟩ := hP
    have hR' : StatusAll (ctlPtrs m StackBlk) th.status := hR
    have hN' : StatusAll (ctlNoPtr m) th.status := hN
    rw [hs] at hR' hN'
    exact (StepCtl.and' (StepCtl.and'
      (ctlPtrs_keep hwf hp hsp hfr hrt hen (.inl hwc) hni ⟨hR', hN'⟩)
      (ctlWfS_keep hsp hfr hrt hen hwc.2 hwc.1))
      (mix_addrs hfr hsp hwc.1.1 hni)).mono
      fun nx s h => ⟨h.1.1, h.1.2, by rw [h.2]; exact hG, by rw [h.2]; exact hc,
        by rw [h.2]; exact hd⟩

/-- **What `MixJ` holds after the set-up, kept by a move and given to the threads it creates**:
the set-up's table (`ctl_init_globalsK`) and its entry call
(`init_ptrs`); after it, the table kept (`mix_addrs`, a join's wake-up keeps the state, `ctl_wake`)
and a child's its parent's (`child_addrs`); every control `PtrInv` (`ctlPtrs_keep`,
`Bind/ThreadWalk/PtrKeep.lean`). -/
theorem mixJPost_keep' (hwf : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true)
 {i : Tid}
    {th : ThrG pick} (hJ : MixJ pick m i th.own) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hm : MoveOk (Pg pick m) po k i l k') :
    ∀ t th', k'.get t = some th' → (t = i ∨ k.get t = none) → MixJPost pick m th'.own := by
  intro t th' ht hnew
  have hJ' := hJ
  obtain ⟨hw, -, -, -, hpost, -, -, -, -⟩ := hJ
  cases hs : th.status with
  | done r =>
    exfalso
    unfold MoveOk FVM.Concurrency.move at hm
    rw [hk] at hm
    simp [hs] at hm
  | blocked w =>
    cases w with
    | join u kr =>
      have hP : MixJPost pick m th.own := hpost fun su h => by
        have h' : th.status = .run (.init su) := h
        rw [hs] at h'
        cases h'
      rcases hnew with rfl | hn
      · obtain ⟨r, th'', hk'', hss, hst⟩ := ctl_wake hk hs hm
        rw [ht] at hk''
        cases hk''
        obtain ⟨⟨hG, hR⟩, hc, hd, hN⟩ := hP
        have hR' : StatusAll (ctlPtrs m StackBlk) th.status := hR
        have hN' : StatusAll (ctlNoPtr m) th.status := hN
        rw [hs] at hR' hN'
        refine mixJPost_of (th' := th') (A := th.st.addrs.globals) (by rw [hst]) hG hc hd ?_
        rw [hss]
        exact ⟨hR' r, hN' r⟩
      · rw [wake_no_new hk hs hm hn] at ht
        cases ht
    | cond _ _ => simp only [ThrWfS, Thr.own, hs] at hw
    | bar _ => simp only [ThrWfS, Thr.own, hs] at hw
    | detach _ _ => simp only [ThrWfS, Thr.own, hs] at hw
  | run c =>
    have hQ := mix_stepQ hwf hp hfr hsp hrt hen hJ' hs
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hs hm
    have hq := hQ _ _ _ _ _ hr
    rcases hnew with rfl | hn
    · rw [Cfg.get_after _ _ hk, ite_eq_left rfl] at ht
      cases ht
      exact mixJPost_of (A := s₁.addrs.globals) rfl hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
        (statusAll_nx hq.1 hq.2.1 _)
    · obtain ⟨c₀, s₀, kk, kd, hnx, hus⟩ := cfgAfter_new hk hn ht
      subst hnx
      obtain ⟨th'', hk'', hadr, -, -⟩ :=
        child_addrs (th := th) hfr hsp hw hk hm hn ht
      rw [Cfg.get_after _ _ hk, ite_eq_left rfl] at hk''
      cases hk''
      refine mixJPost_of (th' := th') (A := s₁.addrs.globals) (by rw [hadr]) hq.2.2.1 hq.2.2.2.1
        hq.2.2.2.2 ?_
      rw [hus]
      exact hq.1.1

/-- **What `MixJ` holds after the set-up, kept by a move and given to the threads it creates**:
the set-up's table (`ctl_init_globalsK`) and its entry call
(`init_ptrs`); after it, the table kept (`mix_addrs`, a join's wake-up keeps the state, `ctl_wake`)
and a child's its parent's (`child_addrs`); every control `PtrInv` (`ctlPtrs_keep`,
`Bind/ThreadWalk/PtrKeep.lean`). -/
theorem mixJPost_keep (hwf : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true)
 {i : Tid}
    {th : ThrG pick} (hJ : MixJ pick m i th.own) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hm : MoveOk (Pg pick m) po k i l k') :
    ∀ t th', k'.get t = some th' → (t = i ∨ k.get t = none) →
      (∀ su, th'.status ≠ .run (.init su)) → MixJPost pick m th'.own :=
  fun t th' ht hnew _ => mixJPost_keep' hwf hp hfr hsp hrt hen hJ hk hm t th' ht hnew

/-- **A thread a move creates, at its set-up**: not the root, at its start call's set-up, that
call `PtrInv` (`NxPtrs`, from `keep_create`), and its table its parent's (`mixJPost_keep'`). -/
theorem mix_child_init (hwf : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true) {i : Tid} {th : ThrG pick} (hJ : MixJ pick m i th.own) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick}
    (hn : k.get t = none) (ht : k'.get t = some th') {su : MG (GMem pick) CallTarget}
    (hsu : th'.status = .run (.init su)) :
    t ≠ Tid.root ∧ ∃ ct : CallTarget, su = pure ct ∧ PtrInv (pick := pick) m (.mach (.call ct [])) ∧
      MixJPost pick m th'.own := by
  have hP := mixJPost_keep' hwf hp hfr hsp hrt hen hJ hk hm t th' ht (.inr hn)
  have hw := hJ.1
  cases hs : th.status with
  | run c =>
    have hQ := mix_stepQ hwf hp hfr hsp hrt hen hJ hs
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hs hm
    obtain ⟨c₀, s₀, kk, kd, rfl, htn, -, hus⟩ := after_get_new hk hn ht
    have hq := hQ _ _ _ _ _ hr
    rw [hus] at hsu
    injection hsu with hsu
    obtain ⟨ct, hct, hpi⟩ := hq.1.2.1 su hsu
    exact ⟨by rw [htn]; exact Tid.child_ne_root _ _, ct, hct, hpi, hP⟩
  | blocked w =>
    cases w with
    | join u kr => rw [wake_no_new hk hs hm hn] at ht; cases ht
    | cond _ _ => simp only [ThrWfS, Thr.own, hs] at hw
    | bar _ => simp only [ThrWfS, Thr.own, hs] at hw
    | detach _ _ => simp only [ThrWfS, Thr.own, hs] at hw
  | done r =>
    exfalso
    unfold MoveOk FVM.Concurrency.move at hm
    rw [hk] at hm
    simp [hs] at hm

/-- A well-formed thread's controls are `CtlWfE` (`noRootKeep_of`'s premise). -/
theorem statusAll_wfE {th : ThrG pick} (h : ThrWfS m th) : StatusAll (CtlWfE m) th.status := by
  unfold ThrWfS at h
  cases hst : th.status with
  | run c => rw [hst] at h; exact .inl h.1
  | blocked w =>
    rw [hst] at h
    cases w with
    | join u kr => exact fun r => .inl (h r).1
    | cond _ _ => exact h.elim
    | bar _ => exact h.elim
    | detach _ _ => exact h.elim
  | done r => trivial

/-- **No exit handler is registered by a move of a `MixJ` thread** (`ctl_atexit_keep`; a
join's wake-up keeps the state, `ctl_wake`; a created thread's, `child_atexit`). -/
theorem mixJ_atexit (hfr : m.SumFrag = true) (hsp : m.spawns = true) {i : Tid} {th : ThrG pick}
    (hJ : MixJ pick m i th.own) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick}
    (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) :
    th'.st.atexit.handlers = [] := by
  have hat0 : th.st.atexit.handlers = [] := hJ.2.2.2.2.2.1
  rcases hnew with rfl | hn
  · have hwf := hJ.1
    unfold ThrWfS at hwf
    cases hst : th.status with
    | run c =>
      have hwf' : CtlWfS m c ∧ EntryOk m c := by
        have h := hwf; simp only [Thr.own] at h; rw [hst] at h; exact h
      have hkind : CtlKind m c := ctlKind_of_wf hfr hwf'.1.1
      have hctl : StepCtl pick m t c th.st fun _ s₁ => s₁.atexit.handlers = [] := by
        by_cases hpu : ∃ ct : CallTarget, c = .init (pure ct)
        · obtain ⟨ct, rfl⟩ := hpu
          exact ctl_atexit_pure hsp hat0
        · refine ctl_atexit_keep (i := t) (st₀ := th.st) hsp hfr hkind (fun su h => ?_) hat0
          subst h
          rcases hwf'.1.1 with h | ⟨ct, rfl, -⟩
          · exact h
          · exact absurd ⟨ct, rfl⟩ hpu
      obtain ⟨nx, s₁, hs₁, hth⟩ := moveOk_ctl hst hctl hk hm
      rw [(hth th' ht).1]; exact hs₁
    | blocked w =>
      cases w with
      | join u kr =>
        obtain ⟨r, th'', hk'', -, hss⟩ := ctl_wake hk hst hm
        rw [ht] at hk''; cases hk''
        rw [hss]; exact hat0
      | cond _ _ => simp only [Thr.own, hst] at hwf
      | bar _ => simp only [Thr.own, hst] at hwf
      | detach _ _ => simp only [Thr.own, hst] at hwf
    | done r =>
      exfalso
      unfold MoveOk FVM.Concurrency.move at hm
      rw [hk] at hm
      simp [hst] at hm
  · exact child_atexit (th := th) hfr hsp hJ.1 hat0 hk hm hn ht

/-- **`MixJ` kept by a move, and given to the threads it creates** (`thrWfS_keep`,
`ctlWfS_keep`, `ctl_wake_new`, `noRootKeep_of`; `mixJPost_keep`); the root may reach its exit
processing (`MixExitJ`). -/
theorem mixJ_keep (hmwf : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true)
 {i : Tid}
    {th : ThrG pick} (hJ : MixJ pick m i th.own) :
    ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      (∀ th', k'.get i = some th' → MixJE pick m i th'.own) ∧
      ∀ t u, k.get t = none → k'.get t = some u → MixJE pick m t u.own := by
  intro po k k' l hk hm
  have hwf : ThrWfS m th := hJ.1
  have hnr : NoRoot th.st := hJ.2.1
  have hEo : ErrnoOk m i th := ⟨hJ.errno, hJ.2.2.1, hJ.2.2.2.1⟩
  have hni : ∀ t th', k'.get t = some th' → (t = i ∨ k.get t = none) →
      (∀ su, th'.status ≠ .run (.init su) ∨ (t ≠ i ∧ ∃ ct, su = pure ct ∧ ChildCall m ct)) ∧
        WakeNoInit th' := by
    intro t th' ht hnew
    have hwf' := hwf
    unfold ThrWfS at hwf'
    cases hst : th.status with
    | run c =>
      rw [hst] at hwf'
      exact thr_after_noInit hk hst hm (ctlWfS_keep hsp hfr hrt hen hwf'.2 hwf'.1) ht hnew
    | blocked w =>
      cases w with
      | join u kr =>
        obtain ⟨r, hr⟩ := ctl_wake_new hk hst hm
        have h' := hr t th' ht hnew
        refine ⟨fun su => .inl fun h => hJ.2.2.2.1 u kr hst r su ?_, fun u' kr' h => ?_⟩
        · rw [h'] at h; injection h
        · rw [h'] at h; cases h
      | cond _ _ => rw [hst] at hwf'; exact hwf'.elim
      | bar _ => rw [hst] at hwf'; exact hwf'.elim
      | detach _ _ => rw [hst] at hwf'; exact hwf'.elim
    | done r =>
      exfalso
      unfold MoveOk FVM.Concurrency.move at hm
      rw [hk] at hm
      simp [hst] at hm
  have key : ∀ t th', k'.get t = some th' → (t = i ∨ k.get t = none) → MixJE pick m t th'.own := by
    intro t th' ht hnew
    obtain ⟨hn, hw⟩ := hni t th' ht hnew
    have hP : (∀ su, th'.status ≠ .run (.init su)) → MixJPost pick m th'.own :=
      mixJPost_keep hmwf hp hfr hsp hrt hen hJ hk hm t th' ht hnew
    have hnr' : NoRoot th'.st :=
      noRootKeep_of hrt hfr hsp hen (statusAll_wfE hwf) hnr (callApart_of_mixJ hJ) hk hm ht hnew
    have hax := mixJ_atexit hfr hsp hJ hk hm ht hnew
    have hso := thrStackOk_keep (th := th) hfr hsp (.inl hJ.1) hJ.2.2.2.2.2.1 hJ.2.2.2.2.2.2.1 hk hm
      ht hnew
    have hE := errnoOk_keep hfr hsp hrt hen hwf hEo hk hm ht hnew
    have hia : InitArgsOk m t th'.own := by
      intro su hsu
      rcases hn su with h | ⟨hti, -⟩
      · exact absurd hsu h
      · rcases hnew with rfl | hnk
        · exact absurd rfl hti
        · exact .inr (mix_child_init hmwf hp hfr hsp hrt hen hJ hk hm hnk ht hsu)
    rcases thrWfS_keep hfr hsp hen hrt hwf hk hm ht hnew with hw' | hx'
    · exact .inl ⟨hw', hnr', hE.2.1, hw, hP, hax, hso, hia, hE.1⟩
    · obtain ⟨hr, hs⟩ := exit_root_shape (th := th) hfr hsp hwf hJ.2.2.2.2.2.2.1 hk hm ht hnew hx'
      have hni' : ∀ su, th'.status ≠ .run (.init su) := fun su h => by
        have hx2 : ThrExit m th'.own := hx'
        have h' : th'.own.status = .run (.init su) := h
        unfold ThrExit at hx2
        rw [h'] at hx2
        exact hx2
      exact .inr ⟨hx', hnr', hP hni', hax, hr, hs, hE.1⟩
  exact ⟨fun th' ht => key i th' ht (.inl rfl), fun t u hn hu => key t u hu (.inr hn)⟩

/-- **A control at the start frame's exit processing** is an environment frame's, exiting `main`
or returning a value. -/
theorem ctlExit_cases {c : TCtlG (GMem pick)} (h : CtlExit m c) :
    ∃ e st, c = .mach (.exec (.env e) st) ∧
      (e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)) := by
  unfold CtlExit at h
  split at h
  · exact ⟨_, _, rfl, h.1⟩
  · exact h.elim

/-- **A thread at the start frame's exit processing** runs an environment frame's exit. -/
theorem thrExit_cases {th : ThrG pick} (h : ThrExit m th) :
    ∃ e st, th.status = .run (.mach (.exec (.env e) st)) ∧
      (e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)) := by
  unfold ThrExit at h
  split at h
  · rename_i c hc
    obtain ⟨e, st, rfl, he⟩ := ctlExit_cases h
    exact ⟨e, st, hc, he⟩
  · exact h.elim

/-- **The start frame's exit, with no `atexit` handler**: `main`'s never steps, a returned value's
returns it below (`ctl_exitMain_none`, `ctl_exitRet`); the globals' addresses
(`ctl_exitFrame_addrs`), the `errno` object and no exit handler (`ctl_exit_hh`) are kept. -/
theorem mixExit_ctl (hsp : m.spawns = true) {i : Tid} {st₀ : StG (GMem pick)} {e : EnvFrame}
    (hex : e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)) (hat0 : st₀.atexit.handlers = []) :
    StepCtl pick m i (.mach (.exec (.env e) [])) st₀ fun nx s₁ =>
      (∃ v, nx = .cont (.mach (.ret (.ret v) []))) ∧
        s₁.addrs.globals = st₀.addrs.globals ∧ s₁.atexit.handlers = [] ∧
        s₁.addrs.errno = st₀.addrs.errno := by
  have hne : e.exit ≠ none := by rcases hex with h | ⟨v, h⟩ <;> simp [h]
  obtain ⟨how, hhow⟩ := Option.ne_none_iff_exists'.mp hne
  refine (StepCtl.and' (StepCtl.and' ?_ ((ctl_exitFrame_addrs (st₀ := st₀) hsp hex hat0).mono
    fun _ _ h => h.1))
    (ctl_exit_hh (st₀ := st₀) hsp hhow hat0)).mono fun nx s h =>
      ⟨h.1.1, congrArg Addrs.globals h.1.2, h.2, congrArg Addrs.errno h.1.2⟩
  rcases hex with h | ⟨v, h⟩
  · exact (ctl_exitMain_none hsp h).mono fun _ _ h => h.elim
  · exact (ctl_exitRet (st₀ := st₀) hsp h hat0).mono fun nx _ h => ⟨v, h⟩

/-- **`MixExitJ` kept by a move**: the start frame's exit (`mixExit_ctl`) ends at a return with an
empty stack, a `MixJ` thread (`noRootKeep_of`: no call, so `CallApart`); it creates no thread
(`exit_no_new`). -/
theorem mixExitJ_keep (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true) {i : Tid} {th : ThrG pick}
    (hE : MixExitJ pick m i th.own) :
    ∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      (∀ th', k'.get i = some th' → MixJE pick m i th'.own) ∧
      ∀ t u, k.get t = none → k'.get t = some u → MixJE pick m t u.own := by
  intro po k k' l hk hm
  obtain ⟨hx, hnr, hP, hat0, hroot, hst0, hee⟩ := hE
  obtain ⟨e, st, hs, hex⟩ := thrExit_cases (th := th) hx
  have hst : st = [] := hst0 e st hs
  subst hst
  have hne : e.exit ≠ none := by rcases hex with h | ⟨v, h⟩ <;> simp [h]
  obtain ⟨nx, s₁, ⟨⟨v, rfl⟩, hg, hh, herr⟩, hth⟩ :=
    moveOk_ctl hs (mixExit_ctl (st₀ := th.st) hsp hex hat0) hk hm
  refine ⟨fun th' ht => ?_, fun t u hn hu => ?_⟩
  · obtain ⟨hst', hss⟩ := hth th' ht
    have hss' : th'.own.status = .run (.mach (.ret (.ret v) [])) := hss
    have hst'' : th'.own.st = s₁ := hst'
    have hwfE : StatusAll (CtlWfE m) th.status := by
      rw [hs]; exact .inr (.inl ⟨e, rfl, hne⟩)
    have hwf' : ThrWfS m th'.own := by
      rcases thrExit_keep (th := th) hsp hx hat0 hk hm ht (.inl rfl) with h | h
      · exact h
      · exfalso
        have h' : ThrExit m th'.own := h
        unfold ThrExit at h'
        rw [hss'] at h'
        exact h'
    have hgl : th'.own.st.addrs.globals = th.st.addrs.globals := by rw [hst'']; exact hg
    have hnr' : NoRoot th'.st := noRootKeep_of hrt hfr hsp hen hwfE hnr
      (fun _ _ _ h _ => by rw [hs] at h; cases h) hk hm ht (.inl rfl)
    obtain ⟨⟨hGK, -⟩, hcomp, hdist, -⟩ := hP
    refine .inl ⟨hwf', hnr',
      fun _ _ => .inl hroot, fun u kr h => ?_, fun _ => ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩,
      by rw [hst'']; exact hh, ?_, ?_⟩
    · rw [hss'] at h; cases h
    · show GlobalsKind th'.own.st.addrs.globals
      rw [hgl]; exact hGK
    · show StatusAll (ctlPtrs m StackBlk) th'.own.status
      rw [hss']
      exact fun f hf => by cases hf
    · rw [hgl]; exact hcomp
    · rw [hgl]; exact hdist
    · rw [hss']
      exact ⟨fun v' fr st' _ h => (by cases h), trivial, fun f hf => by cases hf⟩
    · unfold ThrStackOk
      rw [hss']
      exact .inl (by simp [ctlStack])
    · constructor
      · intro su h
        rw [hss'] at h
        cases h
      · refine ⟨?_, fun p hp => ?_⟩
        · rw [hst'', hg]; exact hee.1
        · rw [hst'', herr] at hp
          rw [hst'', hg]
          exact hee.2 p hp
  · rw [exit_no_new (th := th) hsp hx hat0 hk hm hn] at hu
    cases hu

/-- **The root's exit processing** (`MixExitJ`): its move (`mixExit_ctl`) has no view
(`sig_exitFrame`) and keeps `MixJE` (`mixExitJ_keep`). -/
theorem mix_exit_moves (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true) {i : Tid} {th : ThrG pick}
    (hE : MixExitJ pick m i th.own) : MixMovesAt sm race obs pick m (MixJE pick m) i th := by
  have hkeep := mixExitJ_keep hfr hsp hrt hen hE
  obtain ⟨hx, -, -, hat0, -, hst0, -⟩ := hE
  obtain ⟨e, st, hs, hex⟩ := thrExit_cases (th := th) hx
  have hst : st = [] := hst0 e st hs
  subst hst
  have hne : e.exit ≠ none := by rcases hex with h | ⟨v, h⟩ <;> simp [h]
  have hQ := mixExit_ctl (m := m) (i := i) (st₀ := th.st) hsp hex hat0
  refine ⟨fun c hc => ?_, fun hnr' => absurd hs (hnr' _), hkeep⟩
  · rw [hs] at hc
    injection hc with hc
    subst hc
    refine ⟨?_, hQ.mono fun nx s₁ h => ⟨fun _ => h.2.1, fun su hsu => ?_⟩, ?_⟩
    · exact MoveSigP.mono sm race obs (sig_exitFrame sm race obs hsp hs hne) fun vs hv =>
        .inl fun v hv' => by rw [List.mem_singleton.mp hv] at hv'; cases hv'
    · obtain ⟨v, rfl⟩ := h.1
      simp [Next.status] at hsu
    · intro po k k' l hk hm th' hk'
      have hG := move_grp sm race obs hsp hs (initGrp_of_ne fun su h => by cases h) hk hm hk'
      refine ⟨?_, hG.2⟩
      exact hG.post (·.any LView.isRead) fun hr => by
          obtain ⟨v, hv, hrv⟩ := List.any_eq_true.mp hr
          cases v with
          | content c wr upd md g => exact ⟨c, wr, upd, md, g, hv⟩
          | _ => simp [LView.isRead] at hrv

/-- **`MixJ` at the start**: the root alone, at its set-up. -/
theorem mixJ_init (hmain : (m.funcs[f₀]?).isSome = true) (args : List Val)
    (hargs : ∀ v ∈ args, v.noPtr = true) :
    ∀ t th, (K0 pick m f₀ args).get t = some th → MixJ pick m t th.own := by
  intro t th h
  obtain ⟨rfl, hst, hs⟩ := k0_get h
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp hmain
  have hst' : th.own.status = .run (.init (entrySetup m f₀ args)) := hst
  refine ⟨?_, ?_, fun _ _ => .inl rfl, fun u kr h' => ?_, fun h' => absurd hst' (h' _),
    show th.st.atexit.handlers = [] by rw [hs], ?_, fun su h => .inl ⟨rfl, f₀, args, ?_, hargs⟩,
    ⟨⟨0, fun g p hg => ?_⟩, fun p hp => ?_⟩⟩
  · show ThrWfS m th.own
    unfold ThrWfS
    rw [hst']
    exact ⟨⟨.inl ⟨f₀, args, rfl⟩, fun f hf => by simp [ctlStack] at hf⟩,
      .inl ⟨f₀, args, fn, rfl, hfn⟩⟩
  · show NoRoot th.st
    rw [hs]
    exact ⟨fun a ha => by simp at ha, fun w hw => by simp [GMem.empty] at hw⟩
  · rw [hst'] at h'; cases h'
  · show ThrStackOk Tid.root th.own
    unfold ThrStackOk
    rw [hst']
    exact .inl (by simp [ctlStack])
  · rw [hst'] at h
    injection h with h
    injection h with h
    exact h.symm
  · have hg' : th.st.addrs.globals[g]? = some p := hg
    rw [hs] at hg'
    simp at hg'
  · have hp' : th.st.addrs.errno = some p := hp
    rw [hs] at hp'
    cases hp'

/-- **`MixJE` at the start** (`mixJ_init`). -/
theorem mixJE_init (hmain : (m.funcs[f₀]?).isSome = true) (args : List Val)
    (hargs : ∀ v ∈ args, v.noPtr = true) :
    ∀ t th, (K0 pick m f₀ args).get t = some th → MixJE pick m t th.own :=
  fun t th h => .inl (mixJ_init hmain args hargs t th h)

/-- **`MixJE` is an `ApartInv`**, for `winAuto`'s and `markAuto`'s follows: every move keeps it
(`mixJ_keep`, `mixExitJ_keep`), and it gives `CallApart` (`callApart_of_mixJE`). -/
theorem mixJE_apartInv (hmwf : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true) : ApartInv pick m (MixJE pick m) where
  keep hk hX hm := hX.elim (fun hJ => mixJ_keep hmwf hp hfr hsp hrt hen hJ _ _ _ _ hk hm)
    fun hE => mixExitJ_keep hfr hsp hrt hen hE _ _ _ _ hk hm
  apart _ _ := callApart_of_mixJE

/-- **The per-move link for `mixAuto`**: `MixJ`, true at the start, under which every move has a
signature `MixSig` allows and leaves `MixPost`. -/
theorem mixMoves_of_whole (hw : m.WholeAccesses = true) (hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true) (hmain : (m.funcs[f₀]?).isSome = true)
    (hwf : m.wf = .ok ()) (args : List Val)
    (hargs : ∀ v ∈ args, v.noPtr = true) :
    ∃ J : Tid → ThrG pick → Prop, MixMoves sm race obs pick m J ∧
      ∀ t th, (K0 pick m f₀ args).get t = some th → J t th.own := by
  refine ⟨MixJE pick m, fun i th hJE => hJE.elim (fun hJ => ?_)
    (fun hE => mix_exit_moves sm race obs hfr hsp hrt hen hE),
    fun t th h => .inl (mixJ_init hmain args hargs t th h)⟩
  refine ⟨fun c hc => ⟨?_, mix_ctl hfr hsp hrt hen hJ hc,
    mix_grp sm race obs hsp hJ hc⟩, fun hnr => mix_still sm race obs hfr hsp hJ hnr hJ.2.2.2.1,
    mixJ_keep (f₀ := f₀) hwf hp hfr hsp hrt hen hJ⟩
  by_cases hacc : ∃ fr st ins, c = .mach (.exec (.fn fr) st) ∧ InstAt m fr ins ∧
      ins.isAccess = true
  · obtain ⟨fr, st, ins, rfl, hi, ha⟩ := hacc
    have hpost := hJ.2.2.2.2.1 fun su h => by
      have h' : th.status = .run (.init su) := h
      rw [hc] at h'; cases h'
    obtain ⟨hG, hR⟩ := hpost.1
    exact mix_views_access sm race obs hw hp hfr hsp hJ hc hi ha hpost.2.1 hpost.2.2.1
      (regStore_apartK sm race obs hsp hG hR) (cstStore_apartK sm race obs hsp hp hG)
  · have hAns : AnsStoresApart th := by
      intro a e st q hat
      have hpost := hJ.2.2.2.2.1 fun su h => by
        have h' : th.status = .run (.init su) := h
        rw [hat] at h'; cases h'
      exact ansStores_apartK hpost.1.1 hpost.1.2 a e st q hat
    refine mix_views_run sm race obs hw hp hfr hsp hrt hen hJ hc (fun fr st ins h hi => ?_)
      hAns (ansOther_quiet sm race obs hsp)
    cases hb : ins.isAccess
    · rfl
    · exact absurd ⟨fr, st, ins, h, hi, hb⟩ hacc

/-- **`LocMixed`**: under `WholeAccesses`, every thread of every run is read by `mixAuto`
(`RunJ.accepts` through `mixAuto_follows_of` and the per-move link `mixMoves_of_whole`). -/
theorem mixAuto_accepts (hw : m.WholeAccesses = true) (hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true) (hmain : (m.funcs[f₀]?).isSome = true)
    (hwf : m.wf = .ok ()) (args : List Val)
    (hargs : ∀ v ∈ args, v.noPtr = true)
    {po : POrc} {L : List (Ev Event BAcc)} {A : List (Tid × Fault Outcome)}
    (hrun : RunJ (JU pick m po) (Pg pick m) po (K0 pick m f₀ args) L A) (t : Tid) :
    labsOf sm race obs L t = [] ∨ (mixAuto (O := O)).Accepts t (labsOf sm race obs L t) := by
  obtain ⟨J, hmv, hJ⟩ :=
    mixMoves_of_whole (O := O) sm race obs (f₀ := f₀) hw hp hfr hsp hrt hen hmain hwf args
      hargs
  exact accepts_labsOf sm race obs (hrun.accepts
    (Judge.ubAlways_sub Binding.notWrite Binding.notAccess (Pg pick m) po).ofThread
    (mixAuto_follows_of sm race obs J hmv po) (mixAuto_init (O := O) J args hJ) t)

end Follows

/-! ## `armAuto` and `winAuto`, read position by position -/

/-- `armAuto`'s step as a function, its guard aside. -/
def armNext (q : ArmQ) : BLab O → ArmQ
  | .fence md => match fnWinEntryOfLoc md.md md.acc, fnWinExitOfLoc md.md md.acc with
    | some (w, _), _ => { q with wins := (w, []) :: q.wins }
    | none, some w => { q with wins := q.wins.filter (·.1 ≠ w) }
    | none, none => q
  | .rd _ c _ => if c.2 < recBase then q.touch c false else q
  | .wr _ c _ => if c.2 < recBase then q.touch c true else q
  | .upd _ c _ _ => if c.2 < recBase then q.touch c false else q
  | _ => q

theorem armAuto_det {q q' : ArmQ} {l : BLab O} (h : (armAuto (O := O)).step q l q') :
    q' = armNext q l := by
  cases l <;> simp only [armAuto, armNext] at h ⊢
  all_goals first | exact h | exact h.2 | (split at h <;> simp_all)

theorem armNext_child (q : ArmQ) (l : BLab O) : (armNext q l).child = q.child := by
  cases l <;> simp only [armNext] <;> (try split) <;> rfl

theorem foldl_armNext_child (w : List (BLab O)) (q : ArmQ) :
    (w.foldl armNext q).child = q.child := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => rw [List.foldl_cons, ih, armNext_child]

/-- An open window `w` that has not seen byte `c`. -/
def ArmQ.Unseen (q : ArmQ) (w : Nat) (c : ByteLoc) : Prop :=
  ∃ x ∈ q.wins, x.1 = w ∧ ∀ y ∈ x.2, y.1 ≠ c

/-- An open window `w` whose first access to byte `c` was a store. -/
def ArmQ.Stored (q : ArmQ) (w : Nat) (c : ByteLoc) : Prop := ∃ x ∈ q.wins, x.1 = w ∧ (c, true) ∈ x.2

theorem ArmQ.touch_stored {q : ArmQ} {w : Nat} {c : ByteLoc} (h : q.Stored w c) (c' : ByteLoc)
    (wr : Bool) : (q.touch c' wr).Stored w c := by
  obtain ⟨x, hx, rfl, hc⟩ := h
  refine ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ?_, ?_⟩ <;> split <;> simp [hc]

theorem ArmQ.touch_unseen {q : ArmQ} {w : Nat} {c c' : ByteLoc} (h : q.Unseen w c) (hne : c' ≠ c)
    (wr : Bool) : (q.touch c' wr).Unseen w c := by
  obtain ⟨x, hx, rfl, hc⟩ := h
  refine ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ?_, ?_⟩
  · split <;> rfl
  · split
    · exact hc
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hne
      · exact hc y hy

theorem ArmQ.touch_store {q : ArmQ} {w : Nat} {c : ByteLoc} (h : q.Unseen w c) :
    (q.touch c true).Stored w c := by
  obtain ⟨x, hx, rfl, hc⟩ := h
  have hany : (x.2.any (·.1 == c)) = false := by
    rw [List.any_eq_false]; intro y hy; simpa using hc y hy
  refine ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ?_, ?_⟩ <;> simp [hany]

theorem armNext_stored {q : ArmQ} {w : Nat} {c : ByteLoc} {l : BLab O}
    (hx : ∀ md, l = .fence md → fnWinExitOfLoc md.md md.acc ≠ some w) (h : q.Stored w c) :
    (armNext q l).Stored w c := by
  cases l with
  | fence md =>
    have hx := hx md rfl
    simp only [armNext]
    split
    · obtain ⟨x, hm, hx1, hc⟩ := h; exact ⟨x, List.mem_cons_of_mem _ hm, hx1, hc⟩
    · rename_i w' _ hex
      obtain ⟨x, hm, hx1, hc⟩ := h
      refine ⟨x, List.mem_filter.2 ⟨hm, ?_⟩, hx1, hc⟩
      simp only [decide_eq_true_eq]; rintro rfl; exact hx (hx1 ▸ hex)
    · exact h
  | rd _ c' _ => simp only [armNext]; split <;> first | exact ArmQ.touch_stored h _ _ | exact h
  | wr _ c' _ => simp only [armNext]; split <;> first | exact ArmQ.touch_stored h _ _ | exact h
  | upd _ c' _ _ => simp only [armNext]; split <;> first | exact ArmQ.touch_stored h _ _ | exact h
  | _ => exact h

theorem armNext_unseen {q : ArmQ} {w : Nat} {c : ByteLoc} {l : BLab O}
    (hx : ∀ md, l = .fence md → fnWinExitOfLoc md.md md.acc ≠ some w)
    (hc : ∀ p, mixAcc l = some p → p.1 ≠ c) (h : q.Unseen w c) : (armNext q l).Unseen w c := by
  cases l with
  | fence md =>
    have hx := hx md rfl
    simp only [armNext]
    split
    · obtain ⟨x, hm, hx1, hc⟩ := h; exact ⟨x, List.mem_cons_of_mem _ hm, hx1, hc⟩
    · rename_i w' _ hex
      obtain ⟨x, hm, hx1, hc⟩ := h
      refine ⟨x, List.mem_filter.2 ⟨hm, ?_⟩, hx1, hc⟩
      simp only [decide_eq_true_eq]; rintro rfl; exact hx (hx1 ▸ hex)
    · exact h
  | rd _ c' _ =>
    simp only [armNext]; split
    · exact ArmQ.touch_unseen h (hc (c', false) (by simp [mixAcc, *])) _
    · exact h
  | wr _ c' _ =>
    simp only [armNext]; split
    · exact ArmQ.touch_unseen h (hc (c', true) (by simp [mixAcc, *])) _
    · exact h
  | upd _ c' _ _ =>
    simp only [armNext]; split
    · exact ArmQ.touch_unseen h (hc (c', true) (by simp [mixAcc, *])) _
    · exact h
  | _ => exact h

theorem armNext_push {q : ArmQ} {w : Nat} {f : FnId} {c : ByteLoc} {l : BLab O}
    (hl : mixEntry l = some (w, f)) : (armNext q l).Unseen w c := by
  cases l with
  | fence md =>
    simp only [mixEntry] at hl
    simp only [armNext, hl]
    exact ⟨(w, []), List.mem_cons_self, rfl, by simp⟩
  | _ => simp [mixEntry] at hl

theorem wrByte_lab {G : Graph ByteMode ByteLoc Byte O} {e : Eid} {c : ByteLoc}
    (h : wrByte G e = some c) : ∃ md v, G.lab e = some (.wr md c v) ∧ c.2 < recBase := by
  unfold wrByte at h
  split at h
  · rename_i md c' v hl
    split at h
    · cases h; exact ⟨md, v, hl, ‹_›⟩
    · cases h
  · cases h

/-- **A child's armed read is refused** (`armAuto`): the window it is armed in was pushed at its
entry, saw the read's byte first at the arming store and was not exited before the read, so the
read finds the byte stored first in an open window. -/
theorem arm_root {L : List (Ev Event BAcc)} {n r : Eid} {t : Tid}
    (hr : r ∈ ((llvmBinding sm race obs).graph L).events)
    (ht : n.tid = (llvmBinding sm race obs).thr t)
    (harm : labsOf sm race obs L t = [] ∨ (armAuto (O := O)).Accepts t (labsOf sm race obs L t))
    (hA : ArmedIn ((llvmBinding sm race obs).graph L) n r) : t = Tid.root := by
  by_cases hne : t = Tid.root
  · exact hne
  exfalso
  unfold ArmedIn at hA
  rcases hw : fnWinEntryOf ((llvmBinding sm race obs).graph L) n with _ | ⟨w, f⟩ <;>
    rcases hc : rdByte ((llvmBinding sm race obs).graph L) r with _ | c <;>
    simp only [hw, hc] at hA
  obtain ⟨hrX, e, he, heX, hec, hfa⟩ := hA
  have hrt : r.tid = (llvmBinding sm race obs).thr t := hrX.1.trans ht
  have hlab := fun j (hj : j ≤ r.idx) => mix_lab_at sm race obs hr hrt hj
  have hwe := wrByte_contentAcc _ hec
  have hrc := rdByte_contentAcc _ hc
  have her : e.idx < r.idx := by
    rcases Nat.lt_trichotomy e.idx r.idx with h | h | h
    · exact h
    · exfalso
      have : e = r := by
        cases e; cases r; simp only [Eid.mk.injEq]; exact ⟨heX.1.trans hrX.1.symm, h⟩
      subst this; rw [hrc] at hwe; simp at hwe
    · exact absurd (hfa r hr hrX h) (by simp [hrc])
  have hne' : n.idx < e.idx := heX.2.1
  -- the labels of `n`, `e`, `r` in the thread's labels
  have hnr : n = ⟨r.tid, n.idx⟩ := mix_eid (hrX.1.symm)
  have her' : e = ⟨r.tid, e.idx⟩ := mix_eid (heX.1.trans hrX.1.symm)
  obtain ⟨mdr, vr, hlr, hcr⟩ := rdByte_lab hc
  obtain ⟨mde, ve, hle, hce⟩ := wrByte_lab hec
  have hLr : (labsOf sm race obs L t)[r.idx]? = some (.rd mdr c vr) := by
    rw [← (hlab r.idx (Nat.le_refl _)).2, ← mix_eid rfl]; exact hlr
  have hLe : (labsOf sm race obs L t)[e.idx]? = some (.wr mde c ve) := by
    rw [← (hlab e.idx (Nat.le_of_lt her)).2, ← her']; exact hle
  obtain ⟨ln, hLn, hln⟩ : ∃ ln, (labsOf sm race obs L t)[n.idx]? = some ln ∧
      mixEntry ln = some (w, f) := by
    rw [fnWinEntryOf_eq_mixEntry, hnr, (hlab n.idx (Nat.le_of_lt (Nat.lt_trans hne' her))).2] at hw
    cases hx : (labsOf sm race obs L t)[n.idx]? with
    | none => rw [hx] at hw; cases hw
    | some ln => rw [hx] at hw; exact ⟨ln, rfl, hw⟩
  -- the positions strictly inside the window, before the read
  have hpos : ∀ j, n.idx < j → j < r.idx → ∃ l, (labsOf sm race obs L t)[j]? = some l ∧
      (∀ md, l = .fence md → fnWinExitOfLoc md.md md.acc ≠ some w) ∧
      (j < e.idx → ∀ p, mixAcc l = some p → p.1 ≠ c) := by
    intro j hnj hjr
    obtain ⟨hxm, hxl⟩ := hlab j (Nat.le_of_lt hjr)
    have hin : InWin ((llvmBinding sm race obs).graph L) n w ⟨r.tid, j⟩ :=
      ⟨hrX.1, hnj, fun y hy hyt hyw => Nat.lt_trans hjr (hrX.2.2 y hy hyt hyw)⟩
    obtain ⟨l, hl⟩ : ∃ l, ((llvmBinding sm race obs).graph L).lab ⟨r.tid, j⟩ = some l := by
      rw [Graph.mem_events] at hxm; exact Option.isSome_iff_exists.mp hxm
    refine ⟨l, hxl ▸ hl, fun md hmd hex => ?_, fun hje p hp hpc => ?_⟩
    · subst hmd
      have : fnWinExitOf ((llvmBinding sm race obs).graph L) ⟨r.tid, j⟩ = some w := by
        simp only [fnWinExitOf, fenceAt, hl, Option.bind_some, hex]
      exact absurd (hrX.2.2 _ hxm hrX.1 this) (by simp; omega)
    · have := hfa _ hxm hin hje
      rw [contentAcc_eq_mixAcc, hl, Option.bind_some, hp] at this
      exact this (by rw [← hpc]; rfl)
  -- the reading, position by position
  rcases harm with h0 | ⟨q₀, q, hq₀, hrd⟩
  · rw [h0] at hLr; simp at hLr
  have hchild : q₀.child = true := hq₀.2.mpr hne
  let S := fun j => ((labsOf sm race obs L t).take j).foldl armNext q₀
  have hS : ∀ j l, (labsOf sm race obs L t)[j]? = some l →
      (armAuto (O := O)).step (S j) l (S (j + 1)) ∧ S (j + 1) = armNext (S j) l := by
    intro j l hl
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    have hst := reads_fold (A := armAuto (O := O)) (next := armNext)
      (fun _ _ _ hs => armAuto_det hs) hrd j hj
    exact ⟨hst, armAuto_det hst⟩
  have hU : ∀ j, n.idx + 1 ≤ j → j ≤ e.idx → (S j).Unseen w c := by
    refine mix_range (P := fun j => (S j).Unseen w c) ?_ ?_
    · rw [(hS _ _ hLn).2]; exact armNext_push hln
    · intro j hj hje hu
      obtain ⟨l, hl, hx, hc'⟩ := hpos j (by omega) (by omega)
      rw [(hS _ _ hl).2]; exact armNext_unseen hx (hc' hje) hu
  have hT : ∀ j, e.idx + 1 ≤ j → j ≤ r.idx → (S j).Stored w c := by
    refine mix_range (P := fun j => (S j).Stored w c) ?_ ?_
    · rw [(hS _ _ hLe).2]
      have hu := hU e.idx (by omega) (Nat.le_refl _)
      simp only [armNext, hce, ite_true]; exact ArmQ.touch_store hu
    · intro j hj hjr ht'
      obtain ⟨l, hl, hx, -⟩ := hpos j (by omega) hjr
      rw [(hS _ _ hl).2]; exact armNext_stored hx ht'
  obtain ⟨x, hx, -, hxc⟩ := hT r.idx (by omega) (Nat.le_refl _)
  have hst := (hS _ _ hLr).1
  simp only [armAuto] at hst
  have hch : (S r.idx).child = true := by
    show (List.foldl armNext q₀ _).child = true; rw [foldl_armNext_child]; exact hchild
  exact hst.1 hcr hch x hx hxc

/-- **`winAuto`'s reading keeps its start**, and its `root` unset or the start. -/
theorem winAuto_step_keep {m : Module} {f₀ : FnId} {once : Bool} {s : Option FnId}
    {q q' : WinQ} {l : BLab O} (h : (winAuto (O := O) m f₀ once).step q l q')
    (hP : q.start = s ∧ (q.root = none ∨ q.root = s)) :
    q'.start = s ∧ (q'.root = none ∨ q'.root = s) := by
  obtain ⟨hs, hr⟩ := hP
  cases l <;> simp only [winAuto] at h
  all_goals try (subst h; exact ⟨hs, hr⟩)
  · split at h
    · split at h
      · obtain ⟨h1, rfl⟩ := h; exact ⟨hs, .inr (h1 ▸ hs ▸ rfl)⟩
      · obtain ⟨-, rfl⟩ := h; exact ⟨hs, hr⟩
    · subst h; exact ⟨hs, hr⟩
  · obtain ⟨-, _, _, -, rfl⟩ := h; exact ⟨hs, hr⟩

/-- **A window entry `winAuto` reads** is of the thread's start or in its closure. -/
theorem winAuto_entry {m : Module} {f₀ : FnId} {once : Bool} {s : FnId} {q q' : WinQ}
    {l : BLab O} {w : Nat} {f : FnId} (h : (winAuto (O := O) m f₀ once).step q l q')
    (hl : mixEntry l = some (w, f)) (hs : q.start = some s) (hr : q.root = none ∨ q.root = some s) :
    f = s ∨ f ∈ m.fnClosure s := by
  cases l with
  | fence md =>
    simp only [mixEntry] at hl
    simp only [winAuto, hl] at h
    rcases hr with hr | hr <;> rw [hr] at h
    · exact .inl (Option.some.inj (h.1.symm.trans hs))
    · exact .inr h.1
  | _ => simp [mixEntry] at hl

/-- **Each window a thread enters is of its start's closure** (`winAuto`): the root's of `f₀`'s,
a child's of a start routine's. -/
theorem win_fn {m : Module} {f₀ : FnId} {L : List (Ev Event BAcc)} {n : Eid} {t : Tid} {w : Nat}
    {f : FnId} (hn : n ∈ ((llvmBinding sm race obs).graph L).events)
    (ht : n.tid = (llvmBinding sm race obs).thr t)
    (hwin : labsOf sm race obs L t = [] ∨
      (winAuto (O := O) m f₀ false).Accepts t (labsOf sm race obs L t))
    (hw : fnWinEntryOf ((llvmBinding sm race obs).graph L) n = some (w, f)) :
    ∃ s, (t = Tid.root → s = f₀) ∧ (t ≠ Tid.root → s ∈ m.startRoutines) ∧
      (f = s ∨ f ∈ m.fnClosure s) := by
  obtain ⟨ln, hLn, hln⟩ : ∃ ln, (labsOf sm race obs L t)[n.idx]? = some ln ∧
      mixEntry ln = some (w, f) := by
    have hl : ((llvmBinding sm race obs).graph L).lab n = (labsOf sm race obs L t)[n.idx]? :=
      (mix_lab_at sm race obs hn ht (Nat.le_refl _)).2
    rw [fnWinEntryOf_eq_mixEntry, hl] at hw
    cases hx : (labsOf sm race obs L t)[n.idx]? with
    | none => rw [hx] at hw; cases hw
    | some ln => rw [hx] at hw; exact ⟨ln, rfl, hw⟩
  rcases hwin with h0 | ⟨q₀, q, hq₀, hrd⟩
  · rw [h0] at hLn; simp at hLn
  obtain ⟨hroot, -, h₀, h₁⟩ := hq₀
  obtain ⟨s, hs, hst⟩ : ∃ s, (t = Tid.root → s = f₀) ∧ (t ≠ Tid.root → s ∈ m.startRoutines) ∧
      q₀.start = some s := by
    by_cases htr : t = Tid.root
    · exact ⟨f₀, fun _ => rfl, fun h => absurd htr h, h₀ htr⟩
    · obtain ⟨s, hs, hst⟩ := h₁ htr
      exact ⟨s, fun h => absurd h htr, fun _ => hs, hst⟩
  obtain ⟨qa, qb, hra, hstep, -⟩ := ThreadAuto.Reads.split hrd hLn
  have hkeep := ThreadAuto.Reads.inv (A := winAuto (O := O) m f₀ false)
    (P := fun q => q.start = some s ∧ (q.root = none ∨ q.root = some s))
    (fun _ _ _ h hp => winAuto_step_keep h hp) hra ⟨hst.2, .inl hroot⟩
  exact ⟨s, hs, hst.1, winAuto_entry hstep hln hkeep.1 hkeep.2⟩

/-! ## From the threads' readings to the graph -/

section Composite
variable {m : Module} {f₀ : FnId} {args : List Val}

/-- **Children with no armed read, and the root's functions apart, give `ArmedApart`**: by
`armAuto` on every thread and `winAuto`'s per-thread part (no births: the root's closure meets no
start routine's). -/
theorem armedApart_of_arm (h : m.RootApart f₀ = true) (L : List (Ev Event BAcc))
    (harm : ∀ t, labsOf sm race obs L t = [] ∨
      (armAuto (O := O)).Accepts t (labsOf sm race obs L t))
    (hwin : ∀ t, labsOf sm race obs L t = [] ∨
      (winAuto (O := O) m f₀ false).Accepts t (labsOf sm race obs L t)) :
    ArmedApart ((llvmBinding sm race obs).graph L) := by
  intro n hn r hr hA n' hn' w w' f hw hw'
  obtain ⟨t, ht, -⟩ := graph_lab_of_mem sm race obs L hn
  obtain ⟨t', ht', -⟩ := graph_lab_of_mem sm race obs L hn'
  have hroot := arm_root sm race obs hr ht (harm t) hA
  subst hroot
  obtain ⟨s, hs0, -, hfs⟩ := win_fn sm race obs hn ht (hwin _) hw
  rw [hs0 rfl] at hfs
  by_cases ht'r : t' = Tid.root
  · subst ht'r; rw [ht, ht']
  · obtain ⟨s', -, hs', hfs'⟩ := win_fn sm race obs hn' ht' (hwin t') hw'
    exact (Module.RootApart.apart h (hs' ht'r) hfs hfs').elim

/-- **The start has the root alone.** -/
theorem K0_get_none {pick : Pick} {t : Tid} (ht : t ≠ Tid.root) :
    (K0 pick m f₀ args).get t = none := by
  simp only [K0, gThreadsInit, Cfg.init, Cfg.get, List.find?]
  split
  · rename_i h; exact absurd (beq_iff_eq.mp h).symm ht
  · rfl


/-- **The one-thread-per-function route (Peterson, CreateJoin, EndToEnd, WriteOnlyRace)**: one
thread per function (`winAuto` through FVM's `RunJ.births`) and whole accesses (`mixAuto` through
`RunJ.accepts`). The case studies' `NoLocLink` and `XxNoLocUnsup` unfold to this statement. Its scope covers modules with the start link's `errno` object, whose spawned
threads set up one of their own (`childCtl`), and with `__libc_single_threaded`, which the first
`pthread_create` clears (`singleClear`). -/
theorem noLocLink_of_oneThreadFns (h : m.OneThreadFns f₀ = true)
    (hw : m.WholeAccesses = true) (hp : m.PtrsFromAlloca f₀ = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true)
    (hmain : (m.funcs[f₀]?).isSome = true) (hwf : m.wf = .ok ())
    (hargs : ∀ v ∈ args, v.noPtr = true) (pick : Pick) :
    NoLocUnsup sm race obs (Pg pick m) (K0 pick m f₀ args) := by
  intro po L A hrun _
  unfold llvmLocViol
  have hJ := (Judge.ubAlways_sub Binding.notWrite Binding.notAccess (Pg pick m) po).ofThread
    (p := Pg pick m) (po := po)
  have hmix := fun t =>
    mixAuto_accepts sm race obs hw hp hfr hsp hrt hen hmain hwf args hargs hrun t
  obtain ⟨W, hWa, -, hWb⟩ := RunJ.births hJ
    (winAuto_followsB sm race obs (winSigs_of hfr) (noRootKeep_of hrt hfr hsp hen)
      (mixJE_apartInv hwf hp hfr hsp hrt hen) h hfr hsp hrt hen po)
    (winAuto_init (O := O) h args (mixJE_init hmain args hargs)) hrun
  have hfns : FnsOneThread ((llvmBinding sm race obs).graph L) := by
    refine fnsOneThread_of_win sm race obs h L W (fun t => ?_) (fun t htr hne => ?_)
    · rcases hWa t with h0 | ⟨hi, hr⟩
      · left; unfold labsOf; rw [h0]; rfl
      · exact .inr ⟨hi, ThreadAuto.reads_comap.mp hr⟩
    · have hne' : L.filterMap (selThr t) ≠ [] := fun h0 => hne (by unfold labsOf; rw [h0]; rfl)
      obtain ⟨i, c, kd, -, ⟨hi, hr⟩, -, hg, ht⟩ := hWb t (K0_get_none htr) hne'
      exact ⟨i, c, hg, ht, hi, ThreadAuto.reads_comap.mp hr⟩
  exact fun hv => not_locViol_of_armedApart _ _ (armedApart_of_fnsOneThread _ hfns)
    (not_locMixed_of_mix sm race obs L hmix) hv.toLocViol

/-- **The armed-children route (Spinlock)**: the root's functions apart (`winAuto`, `RunJ.accepts`
alone), children with no armed read (`armAuto` through `RunJ.accepts`, its `Follows` the case's:
`ArmInv`), whole accesses. Its scope covers modules with the start link's `errno` object, whose spawned
threads set up one of their own (`childCtl`), and with `__libc_single_threaded`, which the first
`pthread_create` clears (`singleClear`). -/
theorem noLocLink_of_armedChildren (h : m.RootApart f₀ = true) (hw : m.WholeAccesses = true)
    (hp : m.PtrsFromAlloca f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true) (hmain : (m.funcs[f₀]?).isSome = true)
    (hwf : m.wf = .ok ())
    (hargs : ∀ v ∈ args, v.noPtr = true) (pick : Pick)
    (ArmInv : Tid → ThrG pick → ArmQ → Prop)
    (harm : ∀ po, ((armAuto (O := O)).comap (llvmBinding sm race obs).plab).Follows
      (JU pick m po) (Pg pick m) po
      ArmInv (fun _ _ _ => True))
    (harmI : ∀ t th, (K0 pick m f₀ args).get t = some th →
      ∃ q₀, (armAuto (O := O)).init t q₀ ∧ ArmInv t th.own q₀) :
    NoLocUnsup sm race obs (Pg pick m) (K0 pick m f₀ args) := by
  intro po L A hrun _
  unfold llvmLocViol
  have hJ := (Judge.ubAlways_sub Binding.notWrite Binding.notAccess (Pg pick m) po).ofThread
    (p := Pg pick m) (po := po)
  have hmix := fun t =>
    mixAuto_accepts sm race obs hw hp hfr hsp hrt hen hmain hwf args hargs hrun t
  have harm' := fun t => accepts_labsOf sm race obs (hrun.accepts hJ (harm po) harmI t)
  have hwin' := fun t => accepts_labsOf sm race obs
    (hrun.accepts hJ (winAuto_follows_apart sm race obs (winSigs_of hfr)
      (noRootKeep_of hrt hfr hsp hen) (mixJE_apartInv hwf hp hfr hsp hrt hen) h hfr hsp hrt hen
      po)
      (winAuto_init_apart (O := O) h args (mixJE_init hmain args hargs)) t)
  exact fun hv => not_locViol_of_armedApart _ _ (armedApart_of_arm sm race obs h L harm' hwin')
    (not_locMixed_of_mix sm race obs L hmix) hv.toLocViol

end Composite

end LLVM2Lean.IR.ThreadWalk
