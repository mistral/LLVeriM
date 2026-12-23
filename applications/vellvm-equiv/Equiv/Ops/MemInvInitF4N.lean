import Equiv.Ops.MemInvInitF4Defs

/-!
# LLVM2Lean's memory after `initModule`: side facts

* `global_init`: global `j`'s initialiser on both sides: LLVM2Lean's constant evaluates to `w`,
  related at any `ι` to Vellvm's initial value `(iniOf g).1`, at a `Good` type, admitted;
* `side_L`: after the globals (`GChain`), code blocks (`FChain`) and initialisers (`IChain`), no
  alive `byval` copy, no stack block, and no byte is a pointer fragment (byte-sized types only).
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV


/-! ## Helpers -/

section Det
variable {E : Type → Type} {A : Type}
open Equiv.Sim.VInstr (TauTo)

theorem tau_ne_ret' (t : itree E A) (a : A) : Tau t ≠ Ret a := fun h => by
  have := congrArg observe h; simp at this

theorem ret_inj'' {a b : A} (h : (Ret a : itree E A) = Ret b) : a = b := by
  have := congrArg observe h; simpa using this

theorem tau_inj'' {t u : itree E A} (h : Tau t = Tau u) : t = u := by
  have := congrArg observe h; simpa using this

theorem TauTo_tau_inv' {x t v : itree E A} (h : TauTo x v) (hx : x = Tau t) : v = Tau t ∨ TauTo t v := by
  cases h with
  | refl => exact .inl hx
  | tau h' => exact .inr (tau_inj'' hx ▸ h')

theorem TauTo_det' {t u v : itree E A} (h1 : TauTo t u) (h2 : TauTo t v)
    (hu : ∀ w, u ≠ Tau w) (hv : ∀ w, v ≠ Tau w) : u = v := by
  induction h1 with
  | refl t => cases h2 with
    | refl => rfl
    | tau _ => exact absurd rfl (hu _)
  | tau _ ih =>
    rcases TauTo_tau_inv' h2 rfl with e | h
    · exact absurd e (hv _)
    · exact ih h hu

theorem TauTo_ret_det' {t : itree E A} {a b : A} (h1 : TauTo t (Ret a)) (h2 : TauTo t (Ret b)) :
    a = b :=
  ret_inj'' (TauTo_det' h1 h2 (fun w h => tau_ne_ret' _ _ h.symm) (fun w h => tau_ne_ret' _ _ h.symm))
end Det

/-- `GInit` determines the value. -/
theorem ginit_det {g : global dtyp} {v v' : dvalue}
    {bs bs' : List Vellvm.Semantics.MemoryBytes.memory_byte} (h : GInit g v bs) (h' : GInit g v' bs') :
    v = v' := by
  obtain ⟨e, he, hr, -⟩ := h
  obtain ⟨e', he', hr', -⟩ := h'
  rw [he] at he'; cases he'
  let s : FusedS := (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
  have := TauTo_ret_det' (hr s) (hr' s)
  exact (Prod.mk.inj this).2

theorem iniOf_spec {g : global dtyp} {v : dvalue} {bs : List Vellvm.Semantics.MemoryBytes.memory_byte}
    (h : GInit g v bs) : (GInitF4.iniOf g).1 = v := by
  have hex : ∃ p : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte, GInit g p.1 p.2 := ⟨(v, bs), h⟩
  unfold GInitF4.iniOf
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact ginit_det (Classical.choose_spec hex) h

theorem forall2_getElem? {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    Equiv.Corr.Forall2 R as bs → ∀ {j : Nat} {a : α} {b : β}, as[j]? = some a → bs[j]? = some b → R a b
  | _, _, .nil, _, _, _, ha, _ => by simp at ha
  | _, _, .cons hr _, 0, _, _, ha, hb => by
    simp at ha hb; subst ha; subst hb; exact hr
  | _, _, .cons _ hrs, j + 1, _, _, ha, hb => by
    simp at ha hb; exact forall2_getElem? hrs ha hb

/-- **Global `j`'s initialiser on both sides** (module docstring). -/
theorem global_init {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) (ι : PtrMap) {j : Nat}
    {g : global dtyp} {gl : Global} (hg : q.m_globals[j]? = some g)
    (hgl : m.globals.toList[j]? = some gl) :
    ∃ c w, gl.init = some c ∧ (letI : Who := Who.main; (Const.eval c : M Val)) = pure w ∧
      ValRel ι g.g_typ (GInitF4.iniOf g).1 w ∧ LayoutMemTy.Good g.g_typ gl.ty ∧
      gl.ty.admits w = true := by
  have hgr := forall2_getElem? hM.globals hg hgl
  obtain ⟨-, hty, -, -, -, ⟨e, c, he, hc, hcr⟩, -⟩ := hgr
  have hmem : g ∈ q.m_globals := List.mem_of_getElem? hg
  letI : Who := Who.main
  obtain ⟨v, bs, w, t, hgi, hev, hvr, hgood, -⟩ :
      ∃ (v : Vellvm.Semantics.DynamicValues.dvalue) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
        (w : Val) (t : Ty), GInit g v bs ∧ (Const.eval c : MG Mem Val) = pure w ∧
        ValRel ι g.g_typ v w ∧ LayoutMemTy.Good g.g_typ t ∧ BytesRel ι bs (encode t w) := by
    rcases hM.ok g hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact GInitF4.ginit_of_const (H := Mem) ι g e c he hcr (ha e he) hb
    · exact GInitF5.ginit_of_const5 (H := Mem) ι g e c he hcr (ha e he) hb
  have ht : t = gl.ty := TyRel.unique (toTy?_eq_some_iff.mp hgood.1) hty
  subst ht
  refine ⟨c, w, hc, hev, by rw [iniOf_spec hgi]; exact hvr, hgood, ?_⟩
  obtain ⟨t', ht', hw⟩ := ValRel.hasTy hvr
  have := TyRel.unique ht' hty
  subst this
  exact LLVM2Lean.IR.Sound.admits_of_hasTy _ _ hw


/-! ## Encodings of byte-sized types carry no pointer fragments (adapted from `InstrF3`) -/
section Bits
open LLVM2Lean.IR (Ty Val Byte encode encodeFields)

mutual
/-- `t` has no `ptr` and no byte type, so its encoding has data and poison bytes only. -/
def BitsTy : Ty → Prop
  | .int _ | .fp _ | .void => True
  | .vec _ t | .arr _ t => BitsTy t
  | .struct _ ts => BitsTyL ts
  | _ => False
def BitsTyL : List Ty → Prop
  | [] => True
  | t :: ts => BitsTy t ∧ BitsTyL ts
end

theorem ofRaw_bits : ∀ (k v pm : Nat), ∀ x ∈ LLVM2Lean.IR.Bytes.ofRaw k v pm, ∃ a b, x = .bits a b
  | 0, _, _, x, hx => by simp [LLVM2Lean.IR.Bytes.ofRaw] at hx
  | k + 1, v, pm, x, hx => by
    simp only [LLVM2Lean.IR.Bytes.ofRaw, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, _, rfl⟩
    · exact ofRaw_bits k _ _ x hx

theorem poisons_bits {n : Nat} : ∀ x ∈ Byte.poisons n, ∃ a b, x = .bits a b := by
  intro x hx
  have : x = Byte.poison := (by simpa [Byte.poisons] using hx : _ ∧ _).2
  rw [this]; exact ⟨_, _, rfl⟩

theorem pval_bits {w : Nat} (v : LLVM2Lean.IR.PVal w) : ∀ x ∈ v.encode, ∃ a b, x = .bits a b := by
  cases v <;> simp only [LLVM2Lean.IR.PVal.encode]
  · exact ofRaw_bits _ _ _
  · exact poisons_bits

mutual
theorem encode_bits : ∀ (t : Ty), BitsTy t → ∀ (w : Val), ∀ x ∈ encode t w, ∃ a b, x = .bits a b
  | .void, _, w, x, hx => by cases w <;> simp only [encode] at hx <;> exact poisons_bits x hx
  | .int n, _, w, x, hx => by
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · exact pval_bits _ x hx
    · exact poisons_bits x hx
  | .fp f, _, w, x, hx => by
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · exact pval_bits _ x hx
    · exact poisons_bits x hx
  | .vec n t, h, w, x, hx => by
    simp only [BitsTy] at h
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · split at hx
      · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
        exact encode_bits t h v x hxl
      · split at hx
        · exact ofRaw_bits _ _ _ x hx
        · exact poisons_bits x hx
    · exact poisons_bits x hx
  | .arr n t, h, w, x, hx => by
    simp only [BitsTy] at h
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
      rcases List.mem_append.mp hxl with hxl | hxl
      · exact encode_bits t h v x hxl
      · exact poisons_bits x hxl
    · exact poisons_bits x hx
  | .struct p ts, h, w, x, hx => by
    simp only [BitsTy] at h
    cases w <;> simp only [encode] at hx <;> try exact poisons_bits x hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact encodeFields_bits p ts h _ _ x hx
      · exact poisons_bits x hx
    · exact poisons_bits x hx
  | .ptr _, h, _, _, _ => by simp [BitsTy] at h
  | .byte _, h, _, _, _ => by simp [BitsTy] at h
theorem encodeFields_bits (p : Bool) : ∀ (ts : List Ty), BitsTyL ts → ∀ (vs : List Val) (off : Nat),
    ∀ x ∈ encodeFields p ts vs off, ∃ a b, x = .bits a b
  | [], _, _, _, x, hx => by simp [encodeFields] at hx
  | t :: ts, h, vs, off, x, hx => by
    simp only [BitsTyL] at h
    simp only [encodeFields, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact poisons_bits x hx
    · exact encode_bits t h.1 _ x hx
    · exact poisons_bits x hx
    · exact encodeFields_bits p ts h.2 _ _ x hx
end

open Equiv.Ops.LayoutMemTy (byteTy byteTyL) in
mutual
theorem bitsTy_of_byteTy : ∀ {dt : dtyp} {t : Ty}, TyRel dt t → byteTy dt = true → BitsTy t
  | _, _, .int _, _ => trivial
  | _, _, .arr _ _ _ h, hd => by
    simp only [byteTy] at hd; simp only [BitsTy]; exact bitsTy_of_byteTy h hd
  | _, _, .vec _ dt _ h, hd => by
    cases h with
    | int => trivial
    | _ => simp [byteTy] at hd
  | _, _, .struct false _ _ h, hd => by
    simp only [byteTy] at hd; simp only [BitsTy]; exact bitsTyL_of_byteTyL h hd
  | _, _, .struct true _ _ _, hd => by simp [byteTy] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by simp [byteTy] at hd
theorem bitsTyL_of_byteTyL : ∀ {dts : List dtyp} {ts : List Ty}, Equiv.Bridge.TyRelList dts ts →
    byteTyL dts = true → BitsTyL ts
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, hd => by
    simp only [byteTyL, Bool.and_eq_true] at hd
    exact ⟨bitsTy_of_byteTy h hd.1, bitsTyL_of_byteTyL hs hd.2⟩
end

open Equiv.Corr (memTyD5 memTyD5L) in
mutual
/-- **An F5 memory type's `TyRel` image has no `ptr` and no byte type** (`bitsTy_of_byteTy` at
F5's clause of `ModF4.ok`; `Sim.MemF5Helpers.bitsTy_of_memTyD5` for this file's `BitsTy`). -/
theorem bitsTy_of_memTyD5 : ∀ {dt : dtyp} {t : Ty}, TyRel dt t → memTyD5 dt = true → BitsTy t
  | _, _, .int _, _ => trivial
  | _, _, .fp _ _ _, _ => trivial
  | _, _, .arr _ _ _ h, hd => by
    simp only [memTyD5] at hd; simp only [BitsTy]
    exact bitsTy_of_memTyD5 h (Bool.and_eq_true _ _ ▸ hd).2
  | _, _, .vec _ dt _ h, hd => by
    cases h with
    | int => trivial
    | _ => simp [memTyD5] at hd
  | _, _, .struct false _ _ h, hd => by
    simp only [memTyD5] at hd; simp only [BitsTy]
    exact bitsTyL_of_memTyD5L h (Bool.and_eq_true _ _ ▸ hd).2
  | _, _, .struct true _ _ _, hd => by simp [memTyD5] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd => by simp [memTyD5] at hd
/-- `bitsTy_of_memTyD5` on every field. -/
theorem bitsTyL_of_memTyD5L : ∀ {dts : List dtyp} {ts : List Ty}, Equiv.Bridge.TyRelList dts ts →
    memTyD5L dts = true → BitsTyL ts
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, hd => by
    simp only [memTyD5L, Bool.and_eq_true] at hd
    exact ⟨bitsTy_of_memTyD5 h hd.1, bitsTyL_of_memTyD5L hs hd.2⟩
end

theorem encodeInit_bits {t : Ty} (ht : BitsTy t) (w : Val) (n : Nat) :
    ∀ x ∈ LLVM2Lean.IR.encodeInit t w n, ∃ a b, x = .bits a b := by
  intro x hx
  unfold LLVM2Lean.IR.encodeInit at hx
  split at hx
  · exact poisons_bits x hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
      split
      · exact ⟨_, _, rfl⟩
      · exact encode_bits t ht w _ (List.getElem_mem _)
    · rw [List.eq_of_mem_replicate hx]; exact ⟨_, _, rfl⟩
end Bits

/-! ## The chains keep the side facts -/

theorem noFrag_empty : NoFrag Mem.empty := by
  intro b o q j as h
  simp [Mem.byteAt, Mem.empty, Byte.poison] at h

theorem NoFrag.alloc {m m' : Mem} (h : NoFrag m) {size al c : Nat} {kind : Kind} {live : Live}
    {u l : Bool} {sp r} {cp : Bool} {q : Ptr}
    (hL : m.alloc size al kind live c u l sp r cp = .ok (q, m')) : NoFrag m' := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hL
  exact h

theorem GChain.side {m m' : Mem} {gs : List Global} {ps : List Ptr} (hc : GChain m gs ps m') :
    NoCopy m ∧ NoStack m ∧ NoFrag m → NoCopy m' ∧ NoStack m' ∧ NoFrag m' := by
  induction hc with
  | nil => exact id
  | cons c e _ ih =>
    intro ⟨h1, h2, h3⟩
    apply ih
    unfold Mem.allocGlobal at e
    exact ⟨NoCopy.alloc h1 e, NoStack.alloc h2 (by split <;> decide) e, NoFrag.alloc h3 e⟩

theorem FChain.side {m m' : Mem} (hc : FChain m m') :
    NoCopy m ∧ NoStack m ∧ NoFrag m → NoCopy m' ∧ NoStack m' ∧ NoFrag m' := by
  induction hc with
  | refl => exact id
  | step c u l p e _ ih =>
    intro ⟨h1, h2, h3⟩
    exact ih ⟨NoCopy.allocFunc h1 e, NoStack.allocFunc h2 e,
      by unfold Mem.allocFunc at e; exact NoFrag.alloc h3 e⟩

theorem NoFrag.initGlobal {m m' : Mem} (h : NoFrag m) {b : BlockId} {t : Ty} {v : Val}
    (ht : BitsTy t) (hw : m.initGlobal b t v = .ok m') : NoFrag m' := by
  unfold Mem.initGlobal at hw
  split at hw
  · cases hw
  split at hw
  · split at hw
    · cases hw
      intro b' o q j as hb
      rw [Mem.byteAt_writeBytes] at hb
      split at hb
      · obtain ⟨x, y, hxy⟩ := encodeInit_bits ht v _ _ (List.getElem_mem _)
        rw [hxy] at hb; cases hb
      · exact h b' o q j as hb
    · cases hw
  · cases hw

theorem IChain.side [Who] {m m' : Mem} {gps : List (Global × Ptr)} (hc : IChain m gps m')
    (hb : ∀ gp ∈ gps, BitsTy gp.1.ty) :
    NoCopy m ∧ NoStack m ∧ NoFrag m → NoCopy m' ∧ NoStack m' ∧ NoFrag m' := by
  induction hc with
  | nil => exact id
  | @none m m1 m' g p rest _ ks hw _ ih =>
    -- `init = none`: environment bytes at `[allocSize x i8]` (LLVM2Lean
    -- `IR/Sem/Run.lean`), data bytes only
    intro ⟨h1, h2, h3⟩
    have hbs := initGlobal_blocks hw
    refine ih (fun gp hgp => hb gp (List.mem_cons_of_mem _ hgp)) ⟨?_, ?_, ?_⟩
    · intro b k hk; simp only [Mem.meta?, hbs] at hk; exact h1 b k hk
    · intro b k hk; simp only [Mem.meta?, hbs] at hk; exact h2 b k hk
    · exact NoFrag.initGlobal h3 (by simp [BitsTy]) hw
  | @some m m1 m' g p rest c v _ _ hw _ ih =>
    intro ⟨h1, h2, h3⟩
    have hbs := initGlobal_blocks hw
    refine ih (fun gp hgp => hb gp (List.mem_cons_of_mem _ hgp)) ⟨?_, ?_, ?_⟩
    · intro b k hk; simp only [Mem.meta?, hbs] at hk; exact h1 b k hk
    · intro b k hk; simp only [Mem.meta?, hbs] at hk; exact h2 b k hk
    · exact NoFrag.initGlobal h3 (hb (g, p) List.mem_cons_self) hw

/-- **The side facts of LLVM2Lean's memory after `initModule`** (module docstring). -/
theorem side_L {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
    NoCopy mI ∧ NoStack mI ∧ NoFrag mI := by
  have hbits : ∀ gl ∈ m.globals.toList, BitsTy gl.ty := by
    intro gl hgl
    obtain ⟨g, hg, hr⟩ := Equiv.Corr.Forall2.exists_left hM.globals hgl
    rcases hM.ok g hg with h | h
    · exact bitsTy_of_byteTy hr.2.1 h.2
    · exact bitsTy_of_memTyD5 hr.2.1 h.2
  letI : Who := Who.main
  refine hI.side (fun gp hgp => hbits _ (List.of_mem_zip hgp).1) (hF.side (hG.side ?_))
  exact ⟨noCopy_empty, noStack_empty, noFrag_empty⟩

end Equiv.Ops.MemInvInitF4
