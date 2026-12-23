import LLVM2Lean.IR.Value.Refine

/-!
# Value refinement through a block injection (docs: refinement, "Block injections")

Program refinement relates a source run to a target run whose memories differ: the source may own
blocks the target never allocated (malloc elision), and blocks the two sides share may carry
different identifiers. CompCert's answer (`meminj`, `common/Values.v:2327`; Leroy and Blazy, JAR
2008, §5.4) is a partial map from source blocks to target blocks; a source pointer is refined by
the target pointer into the image block, at the same offset. Blocks outside the domain are those
the target eliminated: no target value can point to them, so a source pointer into them is refined
only by being poison.

* `Inj`: the partial map `BlockId → Option BlockId`. There is no offset shift (CompCert's `delta`):
  no optimisation refined here merges blocks, and LLVM blocks are separately allocated objects.
* `PPtr.InjRefines j`: poison below everything; a provenance pointer by its image at the same
  offset; an address without provenance (`inttoptr`) by itself.
* `Val.InjRefines j`: `Val.Refines` with pointers through `j`. Under the identity injection it is
  `Val.Refines` (`Val.injRefines_id_iff`), so the value layer's monotonicity lemmas are the
  `j = Inj.id` instance.

Integer leaves are refined as a whole: `PVal` carries poison per value, not per bit (`IR.Basic`).
Per-bit poison lives in bytes, of memory and of values of a byte type, refined by
`Byte.InjRefines` (below; memory in `Refine.Mem`).

Results of instruction steps relate by `ExRefines (Val.InjRefines j)` (`IR.Value.Refine`), which is
generic in the relation; the value layer's step lemmas (`IBinOp.run_refines`, …) are the
`Inj.id` instance, transported by `Val.injRefines_id_iff`.
-/

namespace LLVM2Lean.IR
open FVM

open PVal

/-- A block injection: the target block a source block is mapped to, or `none` when the target
has no counterpart (CompCert's `meminj` with a zero offset). -/
abbrev Inj := BlockId → Option BlockId

namespace Inj

/-- The identity injection: same blocks on both sides. -/
def id : Inj := some

/-- `j'` extends `j`: every mapping of `j` is kept (CompCert `inject_incr`). -/
def Incr (j j' : Inj) : Prop := ∀ b b', j b = some b' → j' b = some b'

/-- Composition: `b` maps through `j` then `k`. -/
def comp (j k : Inj) : Inj := fun b => (j b).bind k

/-- `j` is injective on its domain: no two source blocks share a target block. -/
def Injective (j : Inj) : Prop := ∀ b₁ b₂ b', j b₁ = some b' → j b₂ = some b' → b₁ = b₂

/-- Extend `j` with `b ↦ b'`. -/
def set (j : Inj) (b b' : BlockId) : Inj := fun x => if x = b then some b' else j x

/-- Remove `b` from the domain of `j`. -/
def erase (j : Inj) (b : BlockId) : Inj := fun x => if x = b then none else j x

theorem Incr.refl (j : Inj) : Incr j j := fun _ _ h => h

theorem Incr.trans {j k l : Inj} (h₁ : Incr j k) (h₂ : Incr k l) : Incr j l :=
  fun _ _ h => h₂ _ _ (h₁ _ _ h)

@[simp] theorem id_apply (b : BlockId) : Inj.id b = some b := rfl

@[simp] theorem set_apply (j : Inj) (b b' x : BlockId) :
    j.set b b' x = if x = b then some b' else j x := rfl

@[simp] theorem erase_apply (j : Inj) (b x : BlockId) :
    j.erase b x = if x = b then none else j x := rfl

theorem id_injective : Injective Inj.id := by
  intro b₁ b₂ b' h₁ h₂; simp only [id_apply, Option.some.injEq] at h₁ h₂; exact h₁.trans h₂.symm

/-- Extending with a fresh source block keeps every mapping. -/
theorem incr_set {j : Inj} {b b' : BlockId} (hb : j b = none) : Incr j (j.set b b') := by
  intro x y h
  simp only [set_apply]
  split
  · subst_vars; rw [hb] at h; cases h
  · exact h

/-- Erasing a block outside the domain changes nothing. -/
theorem erase_of_none {j : Inj} {b : BlockId} (hb : j b = none) : j.erase b = j := by
  funext x; simp only [erase_apply]; split <;> simp_all

theorem comp_id (j : Inj) : j.comp Inj.id = j := by
  funext b; simp only [comp]; cases j b <;> rfl

theorem id_comp (j : Inj) : Inj.id.comp j = j := by
  funext b; rfl

end Inj

/-! ## Bytes -/

/-- Byte refinement through `j`, bit by bit: a fully poison byte is refined by anything; a data
byte by a data byte with fewer poison bits and the same defined bits; a pointer fragment by the
same fragment, at the same space, of the injected pointer. CompCert's `memval_inject` (`common/Memdata.v:813`) with
per-bit poison in place of a whole-byte `Undef`. -/
inductive Byte.InjRefines (j : Inj) : Byte → Byte → Prop
  | poison (v : BitVec 8) (b : Byte) : Byte.InjRefines j (.bits v 0xFF) b
  | bits {v pm v' pm' : BitVec 8} : pm' &&& ~~~pm = 0 → (v ^^^ v') &&& ~~~pm = 0 →
      Byte.InjRefines j (.bits v pm) (.bits v' pm')
  | frag {p q : Ptr} (i : Fin 8) (as : AddrSpace) : j p.blk = some q.blk → p.off = q.off →
      p.tags = q.tags → Byte.InjRefines j (.frag p i as) (.frag q i as)
  /-- An unspecified byte is below itself only (`Byte.Refines`). -/
  | unspec : Byte.InjRefines j .unspec .unspec

namespace Byte.InjRefines

variable {j k : Inj}

theorem refl_bits (v pm : BitVec 8) : Byte.InjRefines j (.bits v pm) (.bits v pm) :=
  .bits (by ext i; simp) (by ext i; simp)

theorem refl_id : ∀ b : Byte, Byte.InjRefines Inj.id b b
  | .bits v pm => refl_bits v pm
  | .frag _ i as => .frag i as rfl rfl rfl
  | .unspec => .unspec

theorem mono (hj : Inj.Incr j k) {b b' : Byte} : Byte.InjRefines j b b' → Byte.InjRefines k b b'
  | .poison v b => .poison v b
  | .bits h₁ h₂ => .bits h₁ h₂
  | .frag i as hb ho ht => .frag i as (hj _ _ hb) ho ht
  | .unspec => .unspec

theorem poison_left (b : Byte) : Byte.InjRefines j Byte.poison b := .poison 0 b

/-- A fully defined source byte is kept as is. -/
theorem eq_of_defined {v : BitVec 8} {b : Byte} (h : Byte.InjRefines j (.bits v 0) b) :
    b = .bits v 0 := by
  cases h with
  | @bits _ _ v' pm' h₁ h₂ =>
    rw [show ~~~(0 : BitVec 8) = BitVec.allOnes 8 by decide, BitVec.and_allOnes] at h₁ h₂
    have hv' : v = v' := by
      have := congrArg (· ^^^ v') h₂
      simpa [BitVec.xor_assoc] using this
    rw [h₁, hv']

end Byte.InjRefines

/-- The value layer's byte refinement (`Byte.Refines`, bit by bit) on two data bytes, as the
bit-mask equations of `Byte.InjRefines.bits`. -/
theorem Byte.refines_bits_iff {v pm v' pm' : BitVec 8} :
    Byte.Refines (.bits v pm) (.bits v' pm') ↔ (pm' &&& ~~~pm = 0 ∧ (v ^^^ v') &&& ~~~pm = 0) := by
  simp only [Byte.Refines]
  constructor
  · intro h
    constructor <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rcases h ⟨i, hi⟩ with a | ⟨a, b⟩ <;> simp_all
  · rintro ⟨h1, h2⟩ i
    have a := congrArg (·.getLsbD i) h1
    have b := congrArg (·.getLsbD i) h2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
      i.isLt, decide_true, Bool.true_and] at a b
    revert a b
    cases pm.getLsbD i <;> cases pm'.getLsbD i <;> cases v.getLsbD i <;> cases v'.getLsbD i <;>
      simp

namespace Byte.InjRefines

variable {j k : Inj}

/-- Refinements of bytes compose, along the composed injection. -/
theorem comp {a b c : Byte} : Byte.InjRefines j a b → Byte.InjRefines k b c →
    Byte.InjRefines (j.comp k) a c
  | .poison v _, _ => .poison v _
  | .bits h₁ h₂, .poison _ _ => by
    rename_i v pm v'
    have : pm = 0xFF := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have a := congrArg (·.getLsbD i) h₁
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
        Bool.true_and] at a
      rw [Byte.getLsbD_ff ⟨i, hi⟩] at a ⊢
      simpa using a
    subst this; exact .poison v _
  | .bits h₁ h₂, .bits h₃ h₄ => by
    rename_i v pm v' pm' v'' pm''
    refine .bits ?_ ?_ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have a := congrArg (·.getLsbD i) h₁
      have b := congrArg (·.getLsbD i) h₂
      have c := congrArg (·.getLsbD i) h₃
      have d := congrArg (·.getLsbD i) h₄
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
        hi, decide_true, Bool.true_and] at a b c d ⊢
      revert a b c d
      cases pm.getLsbD i <;> cases pm'.getLsbD i <;> cases pm''.getLsbD i <;>
        cases v.getLsbD i <;> cases v'.getLsbD i <;> cases v''.getLsbD i <;> simp
  | .frag i as hb ho ht, .frag _ _ hb' ho' ht' =>
    .frag i as (by simp only [Inj.comp, hb, Option.bind_some, hb']) (ho.trans ho') (ht.trans ht')
  | .unspec, .unspec => .unspec

/-- The identity-injection instance is the value layer's byte refinement. -/
theorem id_iff {a b : Byte} : Byte.InjRefines Inj.id a b ↔ a.Refines b := by
  constructor
  · rintro (⟨v, b⟩ | ⟨h₁, h₂⟩ | ⟨i, as, hb, ho, ht⟩ | _)
    · cases b with
      | bits => exact fun i => Or.inl (Byte.getLsbD_ff i)
      | frag | unspec => rfl
    · exact Byte.refines_bits_iff.2 ⟨h₁, h₂⟩
    · rename_i p q
      simp only [Inj.id_apply, Option.some.injEq] at hb
      have : p = q := by cases p; cases q; simp_all
      subst this; rfl
    · rfl
  · intro h
    cases a with
    | bits v pm =>
      cases b with
      | bits v' pm' => exact .bits (Byte.refines_bits_iff.1 h).1 (Byte.refines_bits_iff.1 h).2
      | frag p i as => simp only [Byte.Refines] at h; subst h; exact .poison v _
      | unspec => simp only [Byte.Refines] at h; subst h; exact .poison v _
    | frag p i as => simp only [Byte.Refines] at h; subst h; exact refl_id _
    | unspec => simp only [Byte.Refines] at h; subst h; exact .unspec

/-- Poison weakening on the source side. -/
theorem of_refines {a b c : Byte} (h : a.Refines b) (h' : Byte.InjRefines j b c) :
    Byte.InjRefines j a c := by
  have := comp (id_iff.2 h) h'
  rwa [Inj.id_comp] at this

theorem compList : ∀ {as bs cs : List Byte}, ListRel (Byte.InjRefines j) as bs →
    ListRel (Byte.InjRefines k) bs cs → ListRel (Byte.InjRefines (j.comp k)) as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (h.comp h') (compList hs hs')

theorem of_refinesList : ∀ {as bs cs : List Byte}, ListRel Byte.Refines as bs →
    ListRel (Byte.InjRefines j) bs cs → ListRel (Byte.InjRefines j) as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (of_refines h h') (of_refinesList hs hs')

end Byte.InjRefines

/-- Two pointers with provenance related through `j`: the image block, the same offset and the
same roots (`PPtr.InjRefines.val`'s premises). -/
def Ptr.InjRel (j : Inj) (p q : Ptr) : Prop := j p.blk = some q.blk ∧ p.off = q.off ∧ p.tags = q.tags

theorem Ptr.InjRel.mono_opt {j k : Inj} (hj : Inj.Incr j k) {r r' : Option Ptr}
    (h : Option.Rel (Ptr.InjRel j) r r') : Option.Rel (Ptr.InjRel k) r r' := by
  cases h with
  | none => exact .none
  | some h => exact .some ⟨hj _ _ h.1, h.2.1, h.2.2⟩

theorem Ptr.InjRel.comp_opt {j k : Inj} {r r' r'' : Option Ptr}
    (h : Option.Rel (Ptr.InjRel j) r r') (h' : Option.Rel (Ptr.InjRel k) r' r'') :
    Option.Rel (Ptr.InjRel (j.comp k)) r r'' := by
  cases h with
  | none => cases h'; exact .none
  | some h =>
    cases h' with
    | some h' =>
      exact .some ⟨by simp only [Inj.comp, h.1, Option.bind_some, h'.1], h.2.1.trans h'.2.1,
        h.2.2.trans h'.2.2⟩

theorem Ptr.InjRel.refl_opt (r : Option Ptr) : Option.Rel (Ptr.InjRel Inj.id) r r := by
  cases r with
  | none => exact .none
  | some p => exact .some ⟨rfl, rfl, rfl⟩

theorem Ptr.InjRel.id_opt {r r' : Option Ptr} (h : Option.Rel (Ptr.InjRel Inj.id) r r') :
    r = r' := by
  cases h with
  | none => rfl
  | some h =>
    rename_i p q
    obtain ⟨hb, ho, ht⟩ := h
    simp only [Inj.id_apply, Option.some.injEq] at hb
    cases p; cases q; simp_all

/-- **Stamp refinement through `j`** (`PPtr.noprov`'s `st`): the same cast address, and the blocks
exposed at the cast mapped through `j`, in order. -/
def I2PStamp.InjRel (j : Inj) (t u : I2PStamp) : Prop :=
  t.addr = u.addr ∧ ListRel (fun b c => j b = some c) t.exposed u.exposed

theorem I2PStamp.listRel_mono {j k : Inj} (hj : Inj.Incr j k) : ∀ {l l' : List BlockId},
    ListRel (fun b c => j b = some c) l l' → ListRel (fun b c => k b = some c) l l'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hj _ _ h) (I2PStamp.listRel_mono hj hs)

theorem I2PStamp.InjRel.mono_opt {j k : Inj} (hj : Inj.Incr j k) {t u : Option I2PStamp}
    (h : Option.Rel (I2PStamp.InjRel j) t u) : Option.Rel (I2PStamp.InjRel k) t u := by
  cases h with
  | none => exact .none
  | some h => exact .some ⟨h.1, I2PStamp.listRel_mono hj h.2⟩

theorem I2PStamp.listRel_comp {j k : Inj} : ∀ {l₁ l₂ l₃ : List BlockId},
    ListRel (fun b c => j b = some c) l₁ l₂ → ListRel (fun b c => k b = some c) l₂ l₃ →
    ListRel (fun b c => j.comp k b = some c) l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' =>
    .cons (by simp only [Inj.comp, h, Option.bind_some, h']) (I2PStamp.listRel_comp hs hs')

theorem I2PStamp.InjRel.comp_opt {j k : Inj} {t u v : Option I2PStamp}
    (h : Option.Rel (I2PStamp.InjRel j) t u) (h' : Option.Rel (I2PStamp.InjRel k) u v) :
    Option.Rel (I2PStamp.InjRel (j.comp k)) t v := by
  cases h with
  | none => cases h'; exact .none
  | some h =>
    cases h' with
    | some h' => exact .some ⟨h.1.trans h'.1, I2PStamp.listRel_comp h.2 h'.2⟩

theorem I2PStamp.listRel_id : ∀ l : List BlockId, ListRel (fun b c => Inj.id b = some c) l l
  | [] => .nil
  | _ :: l => .cons (by simp only [Inj.id_apply]) (I2PStamp.listRel_id l)

theorem I2PStamp.listRel_id_eq : ∀ {l l' : List BlockId},
    ListRel (fun b c => Inj.id b = some c) l l' → l = l'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    simp only [Inj.id_apply, Option.some.injEq] at h
    rw [h, I2PStamp.listRel_id_eq hs]

theorem I2PStamp.InjRel.refl_opt (t : Option I2PStamp) : Option.Rel (I2PStamp.InjRel Inj.id) t t := by
  cases t with
  | none => exact .none
  | some t => exact .some ⟨rfl, I2PStamp.listRel_id t.exposed⟩

theorem I2PStamp.InjRel.id_opt {t u : Option I2PStamp} (h : Option.Rel (I2PStamp.InjRel Inj.id) t u) :
    t = u := by
  cases h with
  | none => rfl
  | @some t u h =>
    obtain ⟨te, ta⟩ := t
    obtain ⟨ue, ua⟩ := u
    obtain ⟨h1, h2⟩ := h
    have h3 := I2PStamp.listRel_id_eq h2
    simp only at h1 h3
    subst h1 h3
    rfl

/-- Pointer refinement through `j`: poison is refined by anything; a pointer with provenance by
the pointer into its image block at the same offset with the same "based on" roots (activation
identities are not injected: the lock-step proofs keep them equal); an address without provenance
by the same address, its resolved contributor (`PPtr.noprov`'s `res`) mapped through `j` as a
pointer with provenance is (`Ptr.InjRel`), the same `sole`, and its stamp's blocks mapped through
`j` (`I2PStamp.InjRel`). -/
inductive PPtr.InjRefines (j : Inj) : PPtr → PPtr → Prop
  | poison (q : PPtr) : PPtr.InjRefines j .poison q
  | val {p q : Ptr} : j p.blk = some q.blk → p.off = q.off → p.tags = q.tags →
      PPtr.InjRefines j (.val p) (.val q)
  | noprov (a : BitVec 64) {r r' : Option Ptr} (s : Bool) {st st' : Option I2PStamp} :
      Option.Rel (Ptr.InjRel j) r r' → Option.Rel (I2PStamp.InjRel j) st st' →
      PPtr.InjRefines j (.noprov a r s st) (.noprov a r' s st')

/-- Value refinement through `j`: `Val.Refines` with pointers related by `PPtr.InjRefines j`, and the
bytes of a byte value by `Byte.InjRefines j` (CompCert's `Val.inject`, `common/Values.v:2334`,
without the offset shift). -/
inductive Val.InjRefines (j : Inj) : Val → Val → Prop
  | int {w : Nat} {a b : PVal w} : a ⊑ b → Val.InjRefines j (.int w a) (.int w b)
  | ptr {p q : PPtr} : PPtr.InjRefines j p q → Val.InjRefines j (.ptr p) (.ptr q)
  | byte {as bs : List Byte} : ListRel (Byte.InjRefines j) as bs →
      Val.InjRefines j (.byte as) (.byte bs)
  | vec {as bs : List Val} : ListRel (Val.InjRefines j) as bs → Val.InjRefines j (.vec as) (.vec bs)
  | agg {as bs : List Val} : ListRel (Val.InjRefines j) as bs → Val.InjRefines j (.agg as) (.agg bs)
  | unit : Val.InjRefines j .unit .unit


namespace PPtr.InjRefines

variable {j k : Inj}

theorem mono (hj : Inj.Incr j k) {p q : PPtr} : PPtr.InjRefines j p q → PPtr.InjRefines k p q
  | .poison q => .poison q
  | .val hb ho ht => .val (hj _ _ hb) ho ht
  | .noprov a s hr ht => .noprov a s (Ptr.InjRel.mono_opt hj hr) (I2PStamp.InjRel.mono_opt hj ht)

theorem comp {p q r : PPtr} : PPtr.InjRefines j p q → PPtr.InjRefines k q r →
    PPtr.InjRefines (j.comp k) p r
  | .poison _, _ => .poison _
  | .val hb ho ht, .val hb' ho' ht' =>
      .val (by simp only [Inj.comp, hb, Option.bind_some, hb']) (ho.trans ho') (ht.trans ht')
  | .noprov _ _ hr ht, .noprov _ _ hr' ht' =>
      .noprov _ _ (Ptr.InjRel.comp_opt hr hr') (I2PStamp.InjRel.comp_opt ht ht')

theorem id_iff {p q : PPtr} : PPtr.InjRefines Inj.id p q ↔ p.Refines q := by
  constructor
  · rintro (_ | ⟨hb, ho, ht⟩ | ⟨a, s, hr, hs⟩)
    · exact Or.inl rfl
    · rename_i p q
      simp only [Inj.id_apply, Option.some.injEq] at hb
      exact Or.inr (by cases p; cases q; simp_all)
    · exact Or.inr (by rw [Ptr.InjRel.id_opt hr, I2PStamp.InjRel.id_opt hs])
  · rintro (rfl | rfl)
    · exact .poison _
    · cases p with
      | val p => exact .val rfl rfl rfl
      | noprov a r s st => exact .noprov a s (Ptr.InjRel.refl_opt r) (I2PStamp.InjRel.refl_opt st)
      | poison => exact .poison _

/-- Poison weakening on the source side. -/
theorem of_refines {p q r : PPtr} (h : p.Refines q) (h' : PPtr.InjRefines j q r) :
    PPtr.InjRefines j p r := by
  rcases h with rfl | rfl
  · exact .poison _
  · exact h'

end PPtr.InjRefines

namespace Val.InjRefines

variable {j k : Inj}

theorem mono (hj : Inj.Incr j k) : ∀ {a b : Val}, Val.InjRefines j a b → Val.InjRefines k a b
  | _, _, .int h => .int h
  | _, _, .ptr h => .ptr (h.mono hj)
  | _, _, .byte h => .byte (h.weaken fun _ _ h => h.mono hj)
  | _, _, .vec h => .vec (go h)
  | _, _, .agg h => .agg (go h)
  | _, _, .unit => .unit
where go : ∀ {as bs}, ListRel (Val.InjRefines j) as bs → ListRel (Val.InjRefines k) as bs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (mono hj h) (go hs)

/-- Refinements compose, along the composed injection. -/
theorem comp : ∀ {a b c : Val}, Val.InjRefines j a b → Val.InjRefines k b c →
    Val.InjRefines (j.comp k) a c
  | _, _, _, .int h, .int h' => .int (refines_trans h h')
  | _, _, _, .ptr h, .ptr h' => .ptr (h.comp h')
  | _, _, _, .byte h, .byte h' => .byte (Byte.InjRefines.compList h h')
  | _, _, _, .vec h, .vec h' => .vec (go h h')
  | _, _, _, .agg h, .agg h' => .agg (go h h')
  | _, _, _, .unit, .unit => .unit
where go : ∀ {as bs cs}, ListRel (Val.InjRefines j) as bs → ListRel (Val.InjRefines k) bs cs →
    ListRel (Val.InjRefines (j.comp k)) as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (comp h h') (go hs hs')

/-- The value layer's refinement is the identity-injection instance. -/
theorem of_refines_id : ∀ {a b : Val}, a ⊑ b → Val.InjRefines Inj.id a b
  | _, _, .int h => .int h
  | _, _, .ptr h => .ptr (PPtr.InjRefines.id_iff.2 h)
  | _, _, .byte h => .byte (h.weaken fun _ _ h => Byte.InjRefines.id_iff.2 h)
  | _, _, .vec h => .vec (go h)
  | _, _, .agg h => .agg (go h)
  | _, _, .unit => .unit
where go : ∀ {as bs}, ListRel Val.Refines as bs → ListRel (Val.InjRefines Inj.id) as bs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (of_refines_id h) (go hs)

theorem to_refines_id : ∀ {a b : Val}, Val.InjRefines Inj.id a b → a ⊑ b
  | _, _, .int h => .int h
  | _, _, .ptr h => .ptr (PPtr.InjRefines.id_iff.1 h)
  | _, _, .byte h => .byte (h.weaken fun _ _ h => Byte.InjRefines.id_iff.1 h)
  | _, _, .vec h => .vec (go h)
  | _, _, .agg h => .agg (go h)
  | _, _, .unit => .unit
where go : ∀ {as bs}, ListRel (Val.InjRefines Inj.id) as bs → ListRel Val.Refines as bs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (to_refines_id h) (go hs)

/-- Every value refines itself under the identity injection. -/
theorem refl_id (v : Val) : Val.InjRefines Inj.id v v := of_refines_id (Val.Refines.refl v)

/-- Poison weakening on the source side: a value-layer refinement followed by an injected one. -/
theorem of_refines : ∀ {a b c : Val}, a ⊑ b → Val.InjRefines j b c → Val.InjRefines j a c
  | _, _, _, .int h, .int h' => .int (refines_trans h h')
  | _, _, _, .ptr h, .ptr h' => .ptr (PPtr.InjRefines.of_refines h h')
  | _, _, _, .byte h, .byte h' => .byte (Byte.InjRefines.of_refinesList h h')
  | _, _, _, .vec h, .vec h' => .vec (go h h')
  | _, _, _, .agg h, .agg h' => .agg (go h h')
  | _, _, _, .unit, .unit => .unit
where go : ∀ {as bs cs}, ListRel Val.Refines as bs → ListRel (Val.InjRefines j) bs cs →
    ListRel (Val.InjRefines j) as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (of_refines h h') (go hs hs')

end Val.InjRefines

theorem Val.injRefines_id_iff {a b : Val} : Val.InjRefines Inj.id a b ↔ a ⊑ b :=
  ⟨Val.InjRefines.to_refines_id, Val.InjRefines.of_refines_id⟩

end LLVM2Lean.IR
