import Equiv.Ops.MemInvInitF4L
import Equiv.Whole.RelF6Defs
import Equiv.Whole.F6Oracle

/-!
# `AddrAgree` and `LiveAgree` at `@main`'s entry

At F6's witness oracle (`oracleOf6`), LLVM2Lean's `initModule` places every global at Vellvm's
address: its first answers are `initAns6`, Vellvm's addresses of the globals in module order, and
`¬ BadPlaceInit` (`AddrAdmissible`'s first clause) says each of them is admissible against the
globals placed before it, so `Mem.place` keeps it (`Layout.decode_complete`).

* `OKT o P x Q`: a state triple at one fixed oracle `o` (`KT` quantifies over the oracles, so it
  cannot say which answer a `chooseInt` read). `OKT.chooseInt` keeps the answer.
* `GChainO oi t m gs ps m'`: `GChain` with global `j`'s answer `oi (t + j)`.
* `initModule_oracle`: a returning run of `initModule` from `s0` at `o` is a `GChainO o.int
  (tick s0 .int)`, then code blocks (`FChain`) and the initialisers (`IChain`).
* `GChainO.placed`, `admissible_of_not_bad`: admissible answers place the globals there, and
  `¬ BadPlaceInit` makes Vellvm's addresses admissible.
* `initModule_places`: at an oracle starting with `initAns6`, global `j` is block `1 + j`, alive, at
  Vellvm's address.
* `addrLive_entry`: `AddrAgree` and `LiveAgree` for a map of the globals at their blocks.
-/

namespace Equiv.Whole.RelF6Entry

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Ops.MemInvInitF4

/-! ## A state triple at one oracle -/

section OKT
variable {α β : Type}

/-- **A state triple at oracle `o`**: from a state satisfying `P`, a run at `o` that returns `a`
ends in a state satisfying `Q a`. -/
def OKT (o : Orc) (P : St → Prop) (x : M α) (Q : α → St → Prop) : Prop :=
  ∀ s, P s → match x.run o s with
    | .ret _ (.ok a, s') => Q a s'
    | .ret _ (.error _, _) => True
    | .div _ => True

theorem OKT.of_KT {o : Orc} {P : St → Prop} {x : M α} {Q : α → St → Prop} (h : KT P x Q) :
    OKT o P x Q := fun _ hs => h.run hs

theorem OKT.conseq {o : Orc} {P P' : St → Prop} {x : M α} {Q Q' : α → St → Prop}
    (h : OKT o P x Q) (hp : ∀ s, P' s → P s) (hq : ∀ a s, Q a s → Q' a s) : OKT o P' x Q' := by
  intro s hs
  have := h s (hp s hs)
  revert this
  rcases x.run o s with ⟨l, ⟨r, s'⟩⟩ | t
  · cases r with
    | ok a => exact hq a s'
    | error e => exact id
  · exact id

theorem OKT.pure {o : Orc} {P : St → Prop} {Q : α → St → Prop} (a : α) (h : ∀ s, P s → Q a s) :
    OKT o P (Pure.pure a : M α) Q := fun s hs => by rw [SemM.run_pure]; exact h s hs

theorem OKT.bind {o : Orc} {P : St → Prop} {x : M α} {f : α → M β} {R : α → St → Prop}
    {Q : β → St → Prop} (hx : OKT o P x R) (hf : ∀ a, OKT o (R a) (f a) Q) :
    OKT o P (x >>= f) Q := by
  intro s hs
  have h1 := hx s hs
  rw [SemM.run_bind]
  cases hr : x.run o s with
  | div t => simp
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    rw [hr] at h1
    cases r with
    | error e => simp
    | ok a =>
      have h2 := hf a s' h1
      simp only [T.ret_bind]
      cases hr2 : (f a).run o s' with
      | div t => simp
      | ret l' p' =>
        obtain ⟨r', s''⟩ := p'
        rw [hr2] at h2
        cases r' <;> simp_all

/-- **`chooseInt` at a fixed oracle**: the answer is `o.int` at the counter. -/
theorem OKT.chooseInt {o : Orc} {P : St → Prop} :
    OKT o P (FVM.chooseInt : M Nat)
      (fun c s => ∃ s₀, P s₀ ∧ s = HasTicks.bump s₀ .int ∧ c = o.int (HasTicks.tick s₀ .int)) :=
  fun s hs => ⟨s, hs, rfl, rfl⟩

/-- A prefix-indexed `forIn` rule for `OKT` (`KT.forIn_prefix`). -/
theorem OKT.forIn_prefix {o : Orc} {γ : Type} {f : γ → β → M (ForInStep β)}
    (I : List γ → β → St → Prop)
    (hf : ∀ pre x b, OKT o (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), OKT o (I pre b) (forIn xs b f) (I (pre ++ xs))
  | [], pre, b => by
    rw [List.forIn_nil, List.append_nil]; exact OKT.pure b fun _ h => h
  | x :: xs, pre, b => by
    rw [List.forIn_cons]
    refine (hf pre x b).bind fun r => ?_
    cases r with
    | done b' => exact fun s ⟨_, h, _⟩ => by cases h
    | yield b' =>
      refine (OKT.forIn_prefix I hf xs (pre ++ [x]) b').conseq (fun s ⟨b'', h, hs⟩ => ?_)
        fun _ _ h => by simpa using h
      cases h; exact hs

end OKT

/-! ## The globals' allocations at known answers -/

/-- `GChain`, global `j`'s answer being `oi (t + j)`. -/
inductive GChainO (oi : Nat → Nat) : Nat → Mem → List Global → List Ptr → Mem → Prop
  | nil (t : Nat) (m : Mem) : GChainO oi t m [] [] m
  | cons {t : Nat} {m m1 m' : Mem} {g : Global} {gs ps} {p : Ptr}
      (h : m.allocGlobal g.ty.allocSize g.blockAlign g.isConst (oi t) (g.isConst && g.unnamedAddr)
        g.space .all = .ok (p, m1))
      (tl : GChainO oi (t + 1) m1 gs ps m') : GChainO oi t m (g :: gs) (p :: ps) m'

theorem GChainO.toGChain {oi : Nat → Nat} {t : Nat} {m m' : Mem} {gs : List Global}
    {ps : List Ptr} (h : GChainO oi t m gs ps m') : GChain m gs ps m' := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons _ e ih

theorem GChainO.snoc {oi : Nat → Nat} {t : Nat} {m m1 m2 : Mem} {gs : List Global}
    {ps : List Ptr} {g : Global} {p : Ptr} (h : GChainO oi t m gs ps m1)
    (e : m1.allocGlobal g.ty.allocSize g.blockAlign g.isConst (oi (t + gs.length))
      (g.isConst && g.unnamedAddr) g.space .all = .ok (p, m2)) :
    GChainO oi t m (gs ++ [g]) (ps ++ [p]) m2 := by
  induction h with
  | nil => exact .cons (by simpa using e) (.nil _ _)
  | cons e' _ ih =>
    refine .cons e' (ih ?_)
    simpa [Nat.add_assoc, Nat.add_comm 1] using e

theorem GChainO.length {oi : Nat → Nat} {t : Nat} {m m' : Mem} {gs : List Global}
    {ps : List Ptr} (h : GChainO oi t m gs ps m') : gs.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ## `initModule` at a fixed oracle -/

section Init
variable [Who]

/-- **`initModule` at oracle `o`**: `initModule_inv`, with the globals' answers kept. -/
theorem initModule_oracle {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → ∃ v, (Const.eval c : M Val) = pure v)
    (o : Orc) (s0 : St) :
    OKT o (fun s => s = s0) (IR.initModule m : M Unit) (fun _ s => ∃ ps mG mC,
      GChainO o.int (HasTicks.tick s0 .int) s0.mem m.globals.toList ps mG ∧ FChain mG mC ∧
      s.addrs.globals.toList = ps ∧ IChain mC (m.globals.toList.zip ps) s.mem) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact OKT.of_KT (KT.unsupported _)
  let t0 := HasTicks.tick s0 .int
  -- the globals' blocks, at their answers
  refine OKT.bind (R := fun gs s => GChainO o.int t0 s0.mem m.globals.toList gs.toList s.mem) ?_
    fun gs => OKT.of_KT ?_
  · refine (OKT.forIn_prefix
      (fun pre gs s => GChainO o.int t0 s0.mem pre gs.toList s.mem ∧
        HasTicks.tick s .int = t0 + pre.length) (fun pre g gs => ?_)
      m.globals.toList [] #[]).conseq
      (fun s hs => by subst hs; exact ⟨.nil _ _, rfl⟩) fun _ _ h => by simpa using h.1
    refine OKT.chooseInt.bind fun c => ?_
    refine (OKT.of_KT (KT.liftMem (Q := fun p s => GChainO o.int t0 s0.mem (pre ++ [g])
        (gs.toList ++ [p]) s.mem ∧ HasTicks.tick s .int = t0 + (pre ++ [g]).length)
      fun s hs p mm e => ?_)).bind fun p => OKT.pure _ fun s h => ⟨_, rfl, by simpa using h⟩
    obtain ⟨s₀, ⟨h₀, ht⟩, rfl, rfl⟩ := hs
    refine ⟨?_, ?_⟩
    · rw [ht] at e
      exact h₀.snoc e
    · show HasTicks.tick (HasTicks.bump s₀ .int) .int = _
      rw [HasTicks.tick_bump_self, ht]; simp; omega
  -- the rest, as in `initModule_inv`
  let G : Mem → Prop := fun mG => GChainO o.int t0 s0.mem m.globals.toList gs.toList mG
  let J : St → Prop := fun s => ∃ mG, G mG ∧ FChain mG s.mem
  have hb : ∀ s k, J s → J (HasTicks.bump s k) := fun _ _ h => h
  have ha : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm) :=
    fun _ _ _ _ _ _ ⟨mG, h1, h2⟩ e => ⟨mG, h1, h2.snoc e⟩
  refine (KT.conseq (P' := fun s => G s.mem) (kt_allocCode J hb ha _ _)
    (fun s h => ⟨s.mem, h, .refl _⟩) fun _ _ h => h).bind fun funcs => ?_
  refine (kt_allocCode J hb ha _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ => J) fun s hs a mm e => ?_).bind fun p =>
      KT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    exact ha _ _ _ _ _ _ (hb _ _ h₀) e
  refine (KT.modify (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
      G mG ∧ FChain mG mC ∧ IChain mC [] s.mem)
    fun s ⟨mG, h1, h2⟩ => ⟨rfl, mG, s.mem, h1, h2, .nil _⟩).bind fun _ => ?_
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList)
    (fun pre _ s => s.addrs.globals = gs ∧ ∃ mG mC, G mG ∧ FChain mG mC ∧ IChain mC pre s.mem)
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ =>
      KT.pure () fun s ⟨h1, mG, mC, h2, h3, h4⟩ => ⟨gs.toList, mG, mC, h2, h3, by rw [h1], h4⟩
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    obtain ⟨v, hv⟩ := heval g hx c hc
    rw [hv, pure_bind]
    refine (KT.memWrite (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
        G mG ∧ FChain mG mC ∧ IChain mC (pre ++ [(g, p)]) s.mem)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_some c v hc hv e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩
  · -- `init = none`: the environment's bytes (`chooseEnvs`, `Val.ofEnv`; LLVM2Lean
    -- `IR/Sem/Run.lean`)
    rename_i hc
    have hn : g.init = none := hc
    refine (KT.chooseEnvs' (fun _ h => h) g.ty.allocSize).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
        G mG ∧ FChain mG mC ∧ IChain mC (pre ++ [(g, p)]) s.mem)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_none hn ks e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩

end Init

/-! ## Admissible answers place the globals there -/

/-- The ranges of the globals of a `GChainO` from answer index `t`, at their answers. -/
def globRanges (oi : Nat → Nat) : Nat → List Global → List Layout.Range
  | _, [] => []
  | t, g :: gs => ⟨oi t, g.ty.allocSize⟩ :: globRanges oi (t + 1) gs

/-- **The globals land at their answers**: when each answer is admissible against the alive
ranges before it (`m`'s and the earlier globals'), `Mem.place` keeps it (`place_eq_decode`,
`Layout.decode_complete`), so global `j` is block `m.blocks.size + j` at address `oi (t + j)`,
alive, of its `allocSize`. -/
theorem GChainO.placed {oi : Nat → Nat} {t : Nat} {m m' : Mem} {gs : List Global}
    {ps : List Ptr} (h : GChainO oi t m gs ps m') (hw : m.Wf)
    (hA : ∀ j (hj : j < gs.length), Layout.Admissible Mem.layout
      (m.occupied ++ (globRanges oi t gs).take j) gs[j].ty.allocSize (max gs[j].blockAlign 1)
      (oi (t + j))) :
    m'.Wf ∧ m'.occupied = m.occupied ++ globRanges oi t gs ∧
      ∀ j (hj : j < gs.length), ∃ k, m'.meta? (m.blocks.size + j) = some k ∧
        k.addr = BitVec.ofNat 64 (oi (t + j)) ∧ k.size = gs[j].ty.allocSize ∧ k.live = .alive := by
  induction h with
  | nil => exact ⟨hw, by simp [globRanges], fun j hj => by simp at hj⟩
  | @cons t m m1 m' g gs ps p e tl ih =>
    have e' := e
    unfold Mem.allocGlobal at e'
    obtain ⟨x, hx, -, hm1⟩ := Mem.alloc_eq_ok e'
    have h0 := hA 0 (by simp)
    simp only [List.take_zero, List.append_nil, Nat.add_zero, List.getElem_cons_zero] at h0
    rw [Mem.place_eq_decode hw.placed.marked, Mem.rivals, ite_eq_left rfl,
      Layout.decode_complete h0] at hx
    cases hx
    have hw1 := Mem.Wf.alloc hw e'
    have hfit : oi t < 2 ^ 64 := by
      have := h0.fits; change _ + _ < 2 ^ 47 at this; omega
    have hocc : m1.occupied = m.occupied ++ [⟨oi t, g.ty.allocSize⟩] := by
      rw [hm1, Equiv.Sim.L.occupied_push, ite_eq_left rfl]
      simp [BlockMeta.range, Nat.mod_eq_of_lt hfit]
    obtain ⟨ihw, ihocc, ihk⟩ := ih hw1 fun j hj => by
      have := hA (j + 1) (by simpa using hj)
      rw [hocc, List.append_assoc]
      simpa [globRanges, Nat.add_assoc, Nat.add_comm 1 j] using this
    refine ⟨ihw, by rw [ihocc, hocc]; simp [globRanges], fun j hj => ?_⟩
    obtain ⟨-, -, hold, -⟩ := tl.toGChain.blocks
    cases j with
    | zero =>
      rw [Nat.add_zero, hold _ (by rw [hm1]; simp), hm1, Mem.meta?_push, ite_eq_left rfl]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    | succ j =>
      obtain ⟨k, hk, ha, hs, hl⟩ := ihk j (by simpa using hj)
      refine ⟨k, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using ha, by simpa using hs, hl⟩
      have hs1 : m1.blocks.size = m.blocks.size + 1 := by rw [hm1]; simp
      rw [hs1] at hk
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hk

/-! ## `¬ BadPlaceInit` gives admissible answers -/

section Vellvm
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Whole.F6 (BadPlaceInit globalAlignL argvLow initAns6)
open Equiv.Whole.RunHypF3 (ptrOf)
open Vellvm.Syntax.CFG
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV


theorem globRanges_take (oi : Nat → Nat) (t : Nat) (gs : List Global) (j : Nat) :
    (globRanges oi t gs).take j = globRanges oi t (gs.take j) := by
  induction gs generalizing t j with
  | nil => simp [globRanges]
  | cons g gs ih => cases j <;> simp [globRanges, ih]

/-- The ranges `BadPlaceInit` reads for the globals before `g` are `globRanges`. -/
theorem filterMap_globRanges {m : Module} {env : FusedS} {oi : Nat → Nat} :
    ∀ {t : Nat} {qs : List (global dtyp)} {gs : List Global},
    Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) qs gs →
    (∀ i (hi : i < qs.length), ∃ (a : Z) (aid : N),
      Maps.lookup qs[i].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      oi (t + i) = a.toInt.toNat) →
    (qs.filterMap fun h => do
        let th ← Equiv.Bridge.toTy? h.g_typ
        let hv ← Maps.lookup h.g_ident env.2.2
        let (hc, _) ← ptrOf hv
        pure (⟨hc.toInt.toNat, th.allocSize⟩ : Layout.Range)) = globRanges oi t gs := by
  intro t qs gs h hl
  induction h generalizing t with
  | nil => rfl
  | @cons q gl qs gs hr _ ih =>
    obtain ⟨a, aid, hlk, ho⟩ := hl 0 (by simp)
    have ht := Equiv.Bridge.toTy?_complete hr.2.1
    simp only [List.getElem_cons_zero, Nat.add_zero] at hlk ho
    rw [List.filterMap_cons, ht, globRanges, ← ih (t := t + 1) fun i hi => by
      obtain ⟨a', aid', h1, h2⟩ := hl (i + 1) (by simpa using hi)
      refine ⟨a', aid', by simpa using h1, ?_⟩
      rw [← h2]; congr 1; omega]
    simp [hlk, ho, Equiv.Ops.vptr, ptrOf, Equiv.Bridge.VPtr.aid?]

/-- F6's alignment of a global is LLVM2Lean's block alignment (`GlobalRel`: an initialiser, not
`odr`, in no section). -/
theorem globalAlignL_eq {m : Module} {g : global dtyp} {gl : Global}
    (h : Equiv.Corr.GlobalRel m g gl) : globalAlignL g gl.ty = gl.blockAlign := by
  obtain ⟨_, _, _, _, _, ⟨e, c, _, hc, _⟩, _, hal, _, _, _, hsec, hodr⟩ := h
  unfold globalAlignL Global.blockAlign
  simp only [g_align] at *
  split at hal
  · rename_i x hx
    obtain ⟨a, ha, hlit⟩ := hal
    rw [hx, ha]
    simp only [hc, hodr, hsec, Option.isSome_some, Bool.not_false, Bool.and_self, ↓reduceIte]
    congr 1
    simp only [Equiv.Corr.litInt] at hlit
    simp [Vellvm.Semantics.Attributes.denote_int_syntax, hlit]
  · rename_i hx
    rw [hx, hal]
    simp [hc, hodr]

theorem empty_occupied : Mem.empty.occupied = [⟨0, 0⟩] := by decide


theorem forall2_take {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β} (j : Nat),
    Equiv.Corr.Forall2 R as bs → Equiv.Corr.Forall2 R (as.take j) (bs.take j)
  | _, _, 0, _ => by simpa using Equiv.Corr.Forall2.nil
  | _, _, _ + 1, .nil => .nil
  | _, _, j + 1, .cons h t => .cons h (forall2_take j t)

/-- **`¬ BadPlaceInit` makes every global's answer admissible** in LLVM2Lean's `initModule` from
`Mem.empty`: with `oi (t + i)` Vellvm's address of global `i`, the hypothesis of
`GChainO.placed`. -/
theorem admissible_of_not_bad {q : mcfg dtyp} {m : Module} {env : FusedS}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) {oi : Nat → Nat} {t : Nat}
    (hpin : ∀ i (hi : i < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[i].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      oi (t + i) = a.toInt.toNat) :
    ∀ j (hj : j < m.globals.toList.length), Layout.Admissible Mem.layout
      (Mem.empty.occupied ++ (globRanges oi t m.globals.toList).take j)
      m.globals.toList[j].ty.allocSize (max m.globals.toList[j].blockAlign 1) (oi (t + j)) := by
  intro j hj
  have hlen := Equiv.Ops.MemInvInitF4.forall2_length hR
  have hjq : j < q.m_globals.length := hlen ▸ hj
  have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hjq)
    (List.getElem?_eq_getElem hj)
  obtain ⟨a, aid, hlk, ho⟩ := hpin j hjq
  have ht := Equiv.Bridge.toTy?_complete hr.2.1
  have hsplit : q.m_globals = q.m_globals.take j ++ q.m_globals[j] :: q.m_globals.drop (j + 1) := by
    simp
  have hpre := filterMap_globRanges (env := env) (oi := oi) (t := t) (forall2_take j hR)
    fun i hi => by
      have hi' : i < j := by simp at hi; omega
      obtain ⟨a', aid', h1, h2⟩ := hpin i (by omega)
      exact ⟨a', aid', by simpa using h1, h2⟩
  have hA : Layout.Admissible Mem.layout (globRanges oi t (m.globals.toList.take j))
      m.globals.toList[j].ty.allocSize (globalAlignL q.m_globals[j] m.globals.toList[j].ty)
      a.toInt.toNat := by
    apply Classical.byContradiction; intro hn
    refine hbad (.inl ⟨_, _, _, _, _, a, aid, hsplit, ht, hlk, by simp [ptrOf,
      Equiv.Bridge.VPtr.aid?], .inr (.inr ?_)⟩)
    rwa [hpre]
  rw [globalAlignL_eq hr] at hA
  rw [ho, globRanges_take]
  refine ⟨⟨hA.nonnull, ?_, hA.fits⟩, fun r hr' => ?_⟩
  · have := hA.aligned
    rcases Nat.eq_zero_or_pos m.globals.toList[j].blockAlign with h0 | h0
    · rw [h0]; exact Nat.mod_one _
    · rwa [Nat.max_eq_left h0]
  · rcases List.mem_append.1 hr' with h | h
    · rw [empty_occupied] at h
      simp at h; subst h
      exact .inr (.inl rfl)
    · exact hA.disjoint r h

/-- `initAns6`'s answer for global `i` is Vellvm's address of the global of the same name. -/
theorem initAns6_glob {m : Module} {env : FusedS} {g : global dtyp} {gl : Global} {i : Nat}
    {a : Z} {aid : N}
    (hn : g.g_ident = .Name (string.ofString gl.name)) (hgl : m.globals.toList[i]? = some gl)
    (hl : Maps.lookup g.g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid]))) :
    (initAns6 m env)[i]? = some a.toInt.toNat := by
  have hi : i < m.globals.toList.length := (List.getElem?_eq_some_iff.1 hgl).1
  unfold initAns6
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, hgl]
  rw [hn] at hl
  simp [hl, Equiv.Ops.vptr, ptrOf, Equiv.Bridge.VPtr.aid?]

/-- **The F6 witness oracle places every global at Vellvm's address**: a returning `initModule`
run from `St.init`, at an oracle whose first answers are `initAns6` (`oracleFrom6_oracleOf6`),
leaves global `j` at block `1 + j`, alive, at address `BitVec.ofInt 64 a.toInt` where `a` is
Vellvm's address of global `j` (`GenvPin`, `¬ BadPlaceInit` through `admissible_of_not_bad`,
`GChainO.placed`). -/
theorem initModule_places {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL)) :
    ∀ j (hj : j < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      0 < a.toInt ∧ ∃ k, sL.mem.meta? (1 + j) = some k ∧ k.addr = BitVec.ofInt 64 a.toInt ∧
        k.live = .alive := by
  letI : Who := Who.main
  have hO := initModule_oracle heval o St.init St.init rfl
  rw [hrun] at hO
  obtain ⟨ps, mG, mC, hgc, hfc, -, hic⟩ := hO
  have ht0 : HasTicks.tick St.init .int = 0 := rfl
  rw [ht0] at hgc
  have hlen := Equiv.Ops.MemInvInitF4.forall2_length hR
  have hpin : ∀ i (hi : i < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[i].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      0 < a.toInt ∧ o.int (0 + i) = a.toInt.toNat := by
    intro i hi
    obtain ⟨a, aid, hlk, hpos, -⟩ := hG _ (List.getElem_mem hi)
    have hi' : i < m.globals.toList.length := hlen ▸ hi
    have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    have hA := initAns6_glob hr.1 (List.getElem?_eq_getElem hi') hlk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hA
    exact ⟨a, aid, hlk, hpos, by rw [Nat.zero_add, ho i hlt, heq]⟩
  have hadm := admissible_of_not_bad hR hbad (oi := o.int) (t := 0)
    fun i hi => by obtain ⟨a, aid, h1, -, h2⟩ := hpin i hi; exact ⟨a, aid, h1, h2⟩
  obtain ⟨-, -, hk⟩ := hgc.placed Mem.Wf.empty hadm
  obtain ⟨-, hsz, -, -⟩ := hgc.toGChain.blocks
  obtain ⟨-, hold⟩ := hfc.meta?_old
  intro j hj
  obtain ⟨a, aid, hlk, hpos, hoa⟩ := hpin j hj
  have hj' : j < m.globals.toList.length := hlen ▸ hj
  obtain ⟨k, hmk, hka, -, hkl⟩ := hk j hj'
  have he1 : St.init.mem.blocks.size = 1 := by decide
  rw [he1] at hmk hsz
  refine ⟨a, aid, hlk, hpos, k, ?_, ?_, hkl⟩
  · rw [IChain.meta? hic, hold _ (by rw [hsz]; omega), hmk]
  · rw [hka, hoa, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]

/-- **`AddrAgree` and `LiveAgree` at `@main`'s entry**: at a memory `mem` whose blocks are those
of the end state of `initModule` (`hmeta`, e.g. after `pushFrame`), any map `μ` related to
Vellvm's `σ` (`MemRel`) that maps only globals, global `j` at block `j + 1` with Vellvm's address
as base (`hmap`, `GlobalsBlk`'s shape), with positive sizes (`hsz`), agrees on addresses and
liveness. -/
theorem addrLive_entry {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem}
    (hmeta : ∀ b, mem.meta? b = sL.mem.meta? b) (hrel : Equiv.Bridge.MemRel μ σ mem)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j, ∃ hj : j < q.m_globals.length,
      b = j + 1 ∧ Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (base, some [aid])))
    (hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid) :
    Equiv.Whole.RelF6.AddrAgree μ.ι mem ∧ Equiv.Whole.RelF6.LiveAgree μ.ι σ mem := by
  have hP := initModule_places hR hbad hG ho heval hrun
  have key : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k ∧
      k.addr = BitVec.ofInt 64 base.toInt ∧ k.live = .alive := by
    intro aid b base hb
    obtain ⟨j, hj, rfl, hl⟩ := hmap aid b base hb
    obtain ⟨a, aid', hl', -, k, hk, hka, hkl⟩ := hP j hj
    rw [hl] at hl'
    cases hl'
    exact ⟨k, by rw [hmeta, Nat.add_comm]; exact hk, hka, hkl⟩
  refine ⟨fun aid b base k hb hk => ?_, fun aid b base hb => ⟨fun _ => ?_, fun ⟨k, hk, hkl⟩ => ?_⟩⟩
  · obtain ⟨k', hk', hka, -⟩ := key aid b base hb
    rw [hk] at hk'; cases hk'; exact hka
  · obtain ⟨k, hk, -, hkl⟩ := key aid b base hb
    exact ⟨k, hk, hkl⟩
  · obtain ⟨mb, hmb⟩ := hrel.bytesL aid b base k 0 hb hk hkl (hsz aid _ hb)
    exact ⟨_, mb, hmb⟩

/-- **`addrLive_entry` with excluded allocations** (the `argc` entry): a map `μ` may also map
allocations `A aid` (`argv`'s ids 1 and 2 of
`build_main_args`) to any alive block of `mem`. `AddrAgree` then holds for every allocation outside
`A` (the form `MemF6.addr` takes with `A := ArgvAid`), and `LiveAgree` for all of them: an `A` block
is alive on both sides (`hA`, `MemRel.bytesL` with `hsz`). `addrLive_entry` is the case `A := False`. -/
theorem addrLive_entry_excl {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    (A : N → Prop) {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem}
    (hmeta : ∀ b, b < sL.mem.blocks.size → mem.meta? b = sL.mem.meta? b)
    (hrel : Equiv.Bridge.MemRel μ σ mem)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, ∃ hj : j < q.m_globals.length, b = j + 1 ∧
        Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (base, some [aid]))) ∨
      (A aid ∧ ∃ k, mem.meta? b = some k ∧ k.live = .alive))
    (hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid) :
    (∀ aid b base k, ¬ A aid → μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      k.addr = BitVec.ofInt 64 base.toInt) ∧ Equiv.Whole.RelF6.LiveAgree μ.ι σ mem := by
  have hP := initModule_places hR hbad hG ho heval hrun
  have keyG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ¬ A aid → ∃ k, mem.meta? b = some k ∧
      k.addr = BitVec.ofInt 64 base.toInt ∧ k.live = .alive := by
    intro aid b base hb hA
    rcases hmap aid b base hb with ⟨j, hj, rfl, hl⟩ | ⟨hA', -⟩
    · obtain ⟨a, aid', hl', -, k, hk, hka, hkl⟩ := hP j hj
      rw [hl] at hl'
      cases hl'
      rw [Nat.add_comm] at hk
      exact ⟨k, by rw [hmeta _ (Mem.meta?_lt hk)]; exact hk, hka, hkl⟩
    · exact absurd hA' hA
  have keyL : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k ∧
      k.live = .alive := by
    intro aid b base hb
    by_cases hA : A aid
    · rcases hmap aid b base hb with ⟨j, hj, rfl, hl⟩ | ⟨-, hk⟩
      · obtain ⟨a, aid', hl', -, k, hk, -, hkl⟩ := hP j hj
        rw [Nat.add_comm] at hk
        exact ⟨k, by rw [hmeta _ (Mem.meta?_lt hk)]; exact hk, hkl⟩
      · exact hk
    · obtain ⟨k, hk, -, hkl⟩ := keyG aid b base hb hA
      exact ⟨k, hk, hkl⟩
  refine ⟨fun aid b base k hA hb hk => ?_, fun aid b base hb => ⟨fun _ => keyL aid b base hb,
    fun ⟨k, hk, hkl⟩ => ?_⟩⟩
  · obtain ⟨k', hk', hka, -⟩ := keyG aid b base hb hA
    rw [hk] at hk'; cases hk'; exact hka
  · obtain ⟨mb, hmb⟩ := hrel.bytesL aid b base k 0 hb hk hkl (hsz aid _ hb)
    exact ⟨_, mb, hmb⟩

/-- **`MemF6.addr`/`.live` at the `argc` entry**: `addrLive_entry_excl` at `A := ArgvAid`, whose first
conclusion is `AddrAgreeNoArgv` unfolded (`RelF6Defs`). -/
theorem addrLive_entry_argv {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {sL : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem}
    (hmeta : ∀ b, b < sL.mem.blocks.size → mem.meta? b = sL.mem.meta? b)
    (hrel : Equiv.Bridge.MemRel μ σ mem)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, ∃ hj : j < q.m_globals.length, b = j + 1 ∧
        Maps.lookup q.m_globals[j].g_ident env.2.2 = some (Equiv.Ops.vptr (base, some [aid]))) ∨
      (Equiv.Whole.RelF6.ArgvAid aid ∧ ∃ k, mem.meta? b = some k ∧ k.live = .alive))
    (hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid) :
    Equiv.Whole.RelF6.AddrAgreeNoArgv μ.ι mem ∧ Equiv.Whole.RelF6.LiveAgree μ.ι σ mem :=
  addrLive_entry_excl hR hbad hG ho heval hrun Equiv.Whole.RelF6.ArgvAid hmeta hrel hmap hsz

end Vellvm

end Equiv.Whole.RelF6Entry
