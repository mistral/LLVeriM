import Equiv.Whole.StartLinkRInitMemAF
import Equiv.Whole.StartLinkInit
import Equiv.Ops.MemInvInitF4
import Equiv.Ops.MemInvInitF4L

/-!
# (i) `memRen_initModule`: the two initialisations are related (option (4), part (vi))

Proof of `StartLinkRInitMemAF.memRen_initModule_stmt`, at any
oracles. Each side's `initModule` run is described up to address (`initModule_shape`, a `KT`
through `initModule` as `MemInvInitF4L.initModule_inv`):

* the globals' blocks (`GChain.shape`: block `1 + i` for global `i`, metadata `gK g`), then the
  code blocks (`codeD`: functions, declarations, labels; `CodeD` keeps every non-block field),
  then the initialiser chain (`IChain`), which changes contents only (`IChain.same`).
* The linked module's globals are `m`'s then possibly `errno` (`StartLinkInit.linkGlobals_F4`);
  its code blocks are `m`'s with the start function's code block after `m`'s functions, the
  start declarations after `m`'s and the start labels after `m`'s (`codeD_link`). So the linked
  metadata list, up to address, is the unlinked one with the extras inserted at `Cut.ren`'s cut
  points (`ren_getElem?`), which gives `«meta»` (`optRel_of_er`).
* Contents: the initialiser chains over `m`'s globals agree (`IChain.contents_eq`: same globals,
  same pointers `1 + i`, same block sizes, every `m` global has an initialiser, `Const.eval` is
  pure on F4), and the `errno` write touches block `c.g + 1` only, an extra (`IChain.contents_off`).
  Unlinked blocks above the globals have no contents. With `NoFrag` of the unlinked memory
  (`MemInvInitF4.side_L`), `renByte` is the identity on every byte, which gives `bytes`; `keys`
  is the same equation of the lookups.
* Every linked initialisation block is alive and of kind const/global/func (`extra_alive`).

No address is read: the result holds at independent oracles on the two sides.
-/

open LLVM2Lean LLVM2Lean.IR FVM LLVM2Lean.IR.CallKept
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Ops.MemInvInitF4 (GChain FChain IChain KT.forIn_prefix KT.chooseInt')

namespace Equiv.Whole.StartLinkRInitMemAF
set_option autoImplicit false

/-- A block's metadata up to its address. -/
def er (k : BlockMeta) : BlockMeta := { k with addr := 0 }

/-- `m` after code allocations from `mG`: same non-block state, block list extended by `D` up to
address. -/
def CodeD (mG : Mem) (D : List BlockMeta) (m : Mem) : Prop :=
  m.contents = mG.contents ∧ m.frames = mG.frames ∧ m.used = mG.used ∧ m.peak = mG.peak ∧
  m.copies = mG.copies ∧ m.queues = mG.queues ∧ m.joins = mG.joins ∧
  m.blocks.toList.map er = mG.blocks.toList.map er ++ D

def codeK (u l : Bool) : BlockMeta :=
  er { size := 0, align := 1, addr := 0, kind := .func, space := 0, region := .all, unnamed := u,
       label := l, copy := false, startsDead := (Live.alive == Live.dead), live := .alive }

theorem CodeD.step {mG m m' : Mem} {D : List BlockMeta} (h : CodeD mG D m) {c : Nat} {u l : Bool}
    {p : Ptr} (e : m.allocFunc c u l = .ok (p, m')) : CodeD mG (D ++ [codeK u l]) m' := by
  unfold Mem.allocFunc at e
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  simp only [Array.toList_push, List.map_append, h8, List.append_assoc]
  rfl

set_option maxHeartbeats 400000 in
theorem kt_allocCodeD (mG : Mem) (D : List BlockMeta) (n : Nat) (u : Nat → Bool) :
    letI : Who := Who.main
    KT (fun s => CodeD mG D s.mem) (IR.allocCode n u : M _)
      (fun _ s => CodeD mG (D ++ (List.range n).map fun i => codeK (u i) false) s.mem) := by
  letI : Who := Who.main
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine (KT.forIn_prefix (fun _ => True)
    (fun pre _ s => CodeD mG (D ++ pre.map fun i => codeK (u i) false) s.mem)
    (fun pre i b _ => ?_) _ [] #[] (fun _ _ => trivial)).conseq (fun s h => by simpa using h)
    (fun _ s h => ?_) |>.bind fun ps => KT.pure ps fun _ h => h
  · refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ s => CodeD mG (D ++ (pre ++ [i]).map fun i => codeK (u i) false) s.mem)
      fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    have := CodeD.step h₀ e
    simpa [List.append_assoc] using this
  · simpa [List.range_eq_range'] using h


/-- The code blocks `initModule m` allocates, up to address: functions, declarations, labels. -/
def codeD (m : Module) : List BlockMeta :=
  (List.range m.funcs.size).map (fun i => codeK (m.unnamedFns.contains i) false) ++
    (List.range m.decls.size).map (fun _ => codeK false false) ++
    List.replicate (m.funcs.toList.map Func.addrCount).sum (codeK false true)

set_option maxHeartbeats 1000000 in
theorem initModule_shape {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    (s0 : St) :
    letI : Who := Who.main
    KT (fun s => s = s0) (IR.initModule m : M Unit) (fun _ s => ∃ ps mG mC,
      GChain s0.mem m.globals.toList ps mG ∧ CodeD mG (codeD m) mC ∧ s.addrs.globals.toList = ps ∧
      IChain mC (m.globals.toList.zip ps) s.mem) := by
  letI : Who := Who.main
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun gs s => GChain s0.mem m.globals.toList gs.toList s.mem) ?_ fun gs => ?_
  · refine ((KT.forIn_prefix (fun _ => True)
      (fun pre gs s => GChain s0.mem pre gs.toList s.mem) (fun pre g gs _ => ?_)
      m.globals.toList [] #[] (fun _ _ => trivial)).conseq
      (fun s hs => by subst hs; exact .nil _) fun _ _ h => by simpa using h)
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => GChain s0.mem (pre ++ [g]) (gs.toList ++ [p]) s.mem)
      fun s hs p mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, by simpa using h⟩
    obtain ⟨s₀, h₀, rfl⟩ := hs
    exact h₀.snoc c e
  let J : List BlockMeta → St → Prop := fun D s =>
    ∃ mG, GChain s0.mem m.globals.toList gs.toList mG ∧ CodeD mG D s.mem
  have hJ0 : ∀ s, GChain s0.mem m.globals.toList gs.toList s.mem → J [] s := fun s h =>
    ⟨s.mem, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  refine (KT.conseq (P' := fun s => GChain s0.mem m.globals.toList gs.toList s.mem)
    (KT.intro fun s₀ ⟨mG, hG, hD⟩ => ((kt_allocCodeD mG [] _ _).conseq (fun s hs => hs ▸ hD)
      fun _ s h => (⟨mG, hG, h⟩ : J _ s))) (fun s h => hJ0 s h) fun _ _ h => h).bind fun funcs => ?_
  refine (KT.intro fun s₀ ⟨mG, hG, hD⟩ => ((kt_allocCodeD mG _ m.decls.size (fun _ => false)).conseq
    (fun s hs => hs ▸ hD) fun _ s h => (⟨mG, hG, h⟩ : J _ s))).bind fun decls => ?_
  let D1 := ((List.range m.funcs.size).map (fun i => codeK (m.unnamedFns.contains i) false) ++
    (List.range m.decls.size).map (fun _ => codeK false false))
  refine KT.bind (R := fun _ => J (codeD m)) ?_ fun bl => ?_
  · refine (KT.forIn_prefix (fun _ => True)
      (fun pre _ s => J (D1 ++ List.replicate (pre.map fun x => x.1.addrCount).sum (codeK false true)) s)
      (fun pre x b _ => ?_) m.funcs.toList.zipIdx [] _ (fun _ _ => trivial)).conseq
      (fun s h => by simpa [D1] using h) fun _ s h => ?_
    · refine (KT.forIn_prefix (fun _ => True)
        (fun pre' _ s => J (D1 ++ List.replicate ((pre.map fun x => x.1.addrCount).sum + pre'.length)
          (codeK false true)) s)
        (fun pre' l b' _ => ?_) _ [] b (fun _ _ => trivial)).conseq (fun s h => by simpa using h)
        (fun _ s h => ?_) |>.bind fun r => KT.pure _ fun s h => ⟨_, rfl, h⟩
      · refine KT.chooseInt'.bind fun c => ?_
        refine (KT.liftMem (Q := fun _ s => J (D1 ++ List.replicate
            ((pre.map fun x => x.1.addrCount).sum + (pre' ++ [l]).length) (codeK false true)) s)
          fun s hs a mm e => ?_).bind fun p => KT.pure _ fun s h => ⟨_, rfl, h⟩
        obtain ⟨s₀, ⟨mG, hG, hD⟩, rfl⟩ := hs
        refine ⟨mG, hG, ?_⟩
        have := CodeD.step hD e
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc, List.replicate_succ']
        simpa [List.append_assoc] using this
      · simpa [List.map_append, List.sum_append] using h
    · have hz : (m.funcs.toList.zipIdx.map fun x => x.1.addrCount) = m.funcs.toList.map Func.addrCount := by
        rw [← List.zipIdx_map_fst 0 m.funcs.toList, List.map_map]; simp [List.zipIdx_map_fst]
      simpa [codeD, D1, hz, List.append_assoc] using h
  refine (KT.modify (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
      GChain s0.mem m.globals.toList gs.toList mG ∧ CodeD mG (codeD m) mC ∧ IChain mC [] s.mem)
    fun s ⟨mG, h1, h2⟩ => ⟨rfl, mG, s.mem, h1, h2, .nil _⟩).bind fun _ => ?_
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList)
    (fun pre _ s => s.addrs.globals = gs ∧ ∃ mG mC,
      GChain s0.mem m.globals.toList gs.toList mG ∧ CodeD mG (codeD m) mC ∧ IChain mC pre s.mem)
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
        GChain s0.mem m.globals.toList gs.toList mG ∧ CodeD mG (codeD m) mC ∧ IChain mC (pre ++ [(g, p)]) s.mem)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_some c v hc hv e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩
  · rename_i hc
    refine (Equiv.Ops.MemInvInitF4.KT.chooseEnvs' (fun _ h => h) g.ty.allocSize).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ s => s.addrs.globals = gs ∧ ∃ mG mC,
        GChain s0.mem m.globals.toList gs.toList mG ∧ CodeD mG (codeD m) mC ∧ IChain mC (pre ++ [(g, p)]) s.mem)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_none hc ks e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩


theorem CodeD.trans {m0 m1 m2 : Mem} {D1 D2 : List BlockMeta} (h1 : CodeD m0 D1 m1)
    (h2 : CodeD m1 D2 m2) : CodeD m0 (D1 ++ D2) m2 := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, k1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, k2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1, g2.trans g1,
    by rw [k2, k1, List.append_assoc]⟩

/-- A global's block, up to address. -/
def gK (g : Global) : BlockMeta :=
  er { size := g.ty.allocSize, align := g.blockAlign, addr := 0,
       kind := (if g.isConst then .const else .global), space := g.space, region := .all,
       unnamed := g.isConst && g.unnamedAddr, label := false, copy := false,
       startsDead := (Live.alive == Live.dead), live := .alive }

theorem GChain.shape {m m' : Mem} {gs : List Global} {ps : List Ptr} (h : GChain m gs ps m') :
    ps = (List.range gs.length).map (fun i => (⟨m.blocks.size + i, 0, []⟩ : Ptr)) ∧
      CodeD m (gs.map gK) m' := by
  induction h with
  | nil m => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  | @cons m m1 m' g gs ps p c e tl ih =>
    unfold Mem.allocGlobal at e
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
    obtain ⟨ihp, ihd⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [ihp, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      simp only [Array.size_push]
      apply List.map_congr_left; intro i _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]; rw [Nat.add_assoc, Nat.add_comm 1 i]
    · rw [List.map_cons, ← List.singleton_append]
      refine CodeD.trans ?_ ihd
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        rw [Array.toList_push, List.map_append]; rfl⟩

/-- The initialiser loop leaves everything but the contents. -/
theorem IChain.same [Who] {m m' : Mem} {gps : List (Global × Ptr)} (h : IChain m gps m') :
    m'.blocks = m.blocks ∧ m'.frames = m.frames ∧ m'.used = m.used ∧ m'.peak = m.peak ∧
      m'.copies = m.copies ∧ m'.queues = m.queues ∧ m'.joins = m.joins := by
  have hw : ∀ {m m1 : Mem} {b t v}, m.initGlobal b t v = .ok m1 →
      m1.blocks = m.blocks ∧ m1.frames = m.frames ∧ m1.used = m.used ∧ m1.peak = m.peak ∧
      m1.copies = m.copies ∧ m1.queues = m.queues ∧ m1.joins = m.joins := by
    intro m m1 b t v e
    unfold Mem.initGlobal at e
    split at e
    · cases e
    split at e
    · split at e
      · cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases e
    · cases e
  induction h with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none _ _ e _ ih =>
    obtain ⟨a, b, c, d, f, g, k⟩ := hw e
    obtain ⟨a', b', c', d', f', g', k'⟩ := ih
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, f'.trans f, g'.trans g, k'.trans k⟩
  | some _ _ _ _ e _ ih =>
    obtain ⟨a, b, c, d, f, g, k⟩ := hw e
    obtain ⟨a', b', c', d', f', g', k'⟩ := ih
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, f'.trans f, g'.trans g, k'.trans k⟩

theorem initGlobal_contents {m m1 : Mem} {b : BlockId} {t : Ty} {v : Val}
    (e : m.initGlobal b t v = .ok m1) : ∃ bs, m1.contents = Mem.writeList m.contents b 0 bs := by
  unfold Mem.initGlobal at e
  split at e
  · cases e
  split at e
  · split at e
    · cases e; exact ⟨_, rfl⟩
    · cases e
  · cases e

/-- Cells of blocks the loop does not initialise keep their contents. -/
theorem IChain.contents_off [Who] {m m' : Mem} {gps : List (Global × Ptr)} (h : IChain m gps m')
    (b : BlockId) (hb : ∀ gp ∈ gps, gp.2.blk ≠ b) (o : Nat) :
    m'.contents[(b, o)]? = m.contents[(b, o)]? := by
  induction h with
  | nil => rfl
  | @none m m1 m' g p rest _ ks e _ ih =>
    rw [ih fun gp h => hb gp (List.mem_cons_of_mem _ h)]
    obtain ⟨bs, hbs⟩ := initGlobal_contents e
    rw [hbs, Mem.getElem?_writeList]
    have := hb (g, p) List.mem_cons_self
    simp only at this
    simp [Ne.symm this]
  | @some m m1 m' g p rest c v _ _ e _ ih =>
    rw [ih fun gp h => hb gp (List.mem_cons_of_mem _ h)]
    obtain ⟨bs, hbs⟩ := initGlobal_contents e
    rw [hbs, Mem.getElem?_writeList]
    have := hb (g, p) List.mem_cons_self
    simp only at this
    simp [Ne.symm this]

/-- **Two initialiser loops over the same globals and pointers agree**: from memories with the
same contents and the same block sizes, when every global has an initialiser (no environment
bytes) and constants evaluate deterministically. -/
theorem IChain.contents_eq [Who] {mU mL mU' mL' : Mem} {gps : List (Global × Ptr)}
    (hU : IChain mU gps mU') (hL : IChain mL gps mL')
    (hc : mU.contents = mL.contents)
    (hsz : ∀ gp ∈ gps, (mU.meta? gp.2.blk).map (·.size) = (mL.meta? gp.2.blk).map (·.size))
    (hI : ∀ gp ∈ gps, gp.1.init.isSome = true) : mU'.contents = mL'.contents := by
  induction hU generalizing mL with
  | nil => cases hL; exact hc
  | none hn _ _ _ _ =>
    have := hI _ List.mem_cons_self
    simp [hn] at this
  | @some m m1 m' g p rest c v hgc hv e tl ih =>
    cases hL with
    | none hn _ _ _ => simp [hn] at hgc
    | @some _ mL1 _ _ _ _ c' v' hgc' hv' e' tl' =>
      rw [hgc] at hgc'; cases hgc'
      rw [hv] at hv'
      have hvv := Equiv.Ops.MemInvInitF4.M_pure_inj hv'
      subst hvv
      refine ih tl' ?_ ?_ (fun gp h => hI gp (List.mem_cons_of_mem _ h))
      · have h0 := hsz (g, p) List.mem_cons_self
        simp only at h0
        unfold Mem.initGlobal at e e'
        split at e
        · cases e
        rename_i hst
        rw [ite_eq_right_of_eq_false _ _ (eq_false hst)] at e'
        cases hk : m.meta? p.blk with
        | none => rw [hk] at e; cases e
        | some k =>
          cases hkL : mL.meta? p.blk with
          | none => rw [hk, hkL] at h0; cases h0
          | some kL =>
            rw [hk, hkL] at h0
            simp only [Option.map_some, Option.some.injEq] at h0
            rw [hk] at e; rw [hkL] at e'
            simp only at e e'
            rw [← h0] at e'
            split at e
            · rename_i hok
              rw [ite_eq_left_of_eq_true _ _ (eq_true hok)] at e'
              cases e; cases e'
              show Mem.writeList m.contents _ _ _ = Mem.writeList mL.contents _ _ _
              rw [hc]
            · cases e
      · intro gp hgp
        rw [show m1.meta? gp.2.blk = m.meta? gp.2.blk by
              simp [Mem.meta?, Equiv.Ops.MemInvInitF4.initGlobal_blocks e],
            show mL1.meta? gp.2.blk = mL.meta? gp.2.blk by
              simp [Mem.meta?, Equiv.Ops.MemInvInitF4.initGlobal_blocks e']]
        exact hsz gp (List.mem_cons_of_mem _ hgp)

theorem er_addrRel {k kL : BlockMeta} (h : er kL = er k) : AddrRel k kL := by
  have := congrArg (fun x : BlockMeta => ({ x with addr := k.addr } : BlockMeta)) h
  exact this

theorem optRel_of_er {o1 o2 : Option BlockMeta} (h : o2.map er = o1.map er) :
    Option.Rel AddrRel o1 o2 := by
  cases o1 <;> cases o2 <;> simp at h
  · exact .none
  · exact .some (er_addrRel h)

theorem meta?_map_er (m : Mem) (b : BlockId) :
    (m.blocks.toList.map er)[b]? = (m.meta? b).map er := by
  simp [Mem.meta?, List.getElem?_map]

theorem IChain.append [Who] {m m' : Mem} {l1 l2 : List (Global × Ptr)} (h : IChain m (l1 ++ l2) m') :
    ∃ m1, IChain m l1 m1 ∧ IChain m1 l2 m' := by
  induction l1 generalizing m with
  | nil => exact ⟨m, .nil _, h⟩
  | cons x l1 ih =>
    cases h with
    | none hn ks hw tl =>
      obtain ⟨m1, h1, h2⟩ := ih tl
      exact ⟨m1, .none hn ks hw h1, h2⟩
    | some c v hc hv hw tl =>
      obtain ⟨m1, h1, h2⟩ := ih tl
      exact ⟨m1, .some c v hc hv hw h1, h2⟩

theorem ren_cases (c : Cut) (a : Nat) :
    (a ≤ c.g ∧ c.ren a = a) ∨ (c.g < a ∧ a ≤ c.g + c.f ∧ c.ren a = a + c.e) ∨
    (c.g + c.f < a ∧ a ≤ c.g + c.f + c.d ∧ c.ren a = a + c.e + 1) ∨
    (c.g + c.f + c.d < a ∧ a ≤ c.g + c.f + c.d + c.lab ∧ c.ren a = a + c.e + 1 + c.s) ∨
    (c.g + c.f + c.d + c.lab < a ∧ c.ren a = a + c.e + 1 + c.s + c.sl) := by
  unfold Cut.ren
  by_cases h1 : a ≤ c.g
  · simp [h1]
  by_cases h2 : a ≤ c.g + c.f
  · simp [h1, h2]; omega
  by_cases h3 : a ≤ c.g + c.f + c.d
  · simp [h1, h2, h3]; omega
  by_cases h4 : a ≤ c.g + c.f + c.d + c.lab
  · simp [h1, h2, h3, h4]; omega
  · simp [h1, h2, h3, h4]; omega

theorem ren_mono' (c : Cut) (a b : Nat) (h : a < b) : c.ren a < c.ren b := by
  rcases ren_cases c a with ⟨_, e1⟩ | ⟨_, _, e1⟩ | ⟨_, _, e1⟩ | ⟨_, _, e1⟩ | ⟨_, e1⟩ <;>
  rcases ren_cases c b with ⟨_, e2⟩ | ⟨_, _, e2⟩ | ⟨_, _, e2⟩ | ⟨_, _, e2⟩ | ⟨_, e2⟩ <;>
  rw [e1, e2] <;> simp only [LLVM2Lean.IR.BlockId] at * <;> omega


section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The linked block list, up to address, read at `Cut.ren b`, is the unlinked one read at `b`:
the extras sit at `Cut.ren`'s cut points. -/
theorem ren_getElem? {α : Type} (c : Cut) (n x : α) (G E F D S Lab SL : List α)
    (hg : G.length = c.g) (he : E.length = c.e) (hf : F.length = c.f) (hd : D.length = c.d)
    (hs : S.length = c.s) (hl : Lab.length = c.lab) (hsl : SL.length = c.sl) (b : Nat) :
    (n :: (G ++ E ++ F ++ x :: (D ++ S ++ Lab ++ SL)))[c.ren b]? =
      (n :: (G ++ F ++ D ++ Lab))[b]? := by
  rcases b with _ | b
  · simp [Cut.ren]
  unfold Cut.ren
  by_cases h1 : b + 1 ≤ c.g
  · simp (disch := omega) only [if_pos, List.getElem?_cons_succ, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
  by_cases h2 : b + 1 ≤ c.g + c.f
  · rw [if_neg h1, if_pos h2, show b + 1 + c.e = (b + c.e) + 1 by omega]
    simp (disch := omega) only [if_pos, List.getElem?_cons_succ, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
    congr 1; omega
  by_cases h3 : b + 1 ≤ c.g + c.f + c.d
  · rw [if_neg h1, if_neg h2, if_pos h3, show b + 1 + c.e + 1 = (b + c.e + 1) + 1 by omega]
    simp (disch := omega) only [if_pos, List.getElem?_cons_succ, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
    rw [show b + c.e + 1 - (c.g + c.e + c.f) = (b - (c.g + c.f)) + 1 by omega,
      List.getElem?_cons_succ]
    simp (disch := omega) only [if_pos, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
  by_cases h4 : b + 1 ≤ c.g + c.f + c.d + c.lab
  · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4,
      show b + 1 + c.e + 1 + c.s = (b + c.e + 1 + c.s) + 1 by omega]
    simp (disch := omega) only [if_pos, List.getElem?_cons_succ, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
    rw [show b + c.e + 1 + c.s - (c.g + c.e + c.f) = (b - (c.g + c.f) + c.s) + 1 by omega,
      List.getElem?_cons_succ]
    simp (disch := omega) only [if_pos, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
    congr 1; omega
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4,
      show b + 1 + c.e + 1 + c.s + c.sl = (b + c.e + 1 + c.s + c.sl) + 1 by omega]
    simp (disch := omega) only [if_pos, List.getElem?_cons_succ, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
    rw [show b + c.e + 1 + c.s + c.sl - (c.g + c.e + c.f) = (b - (c.g + c.f) + c.s + c.sl) + 1 by omega,
      List.getElem?_cons_succ]
    simp (disch := omega) only [if_pos, List.getElem?_append,
      List.length_append, List.length_cons, hg, he, hf, hd, hs, hl, hsl, if_neg]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end

theorem codeD_link (m : Module) (main start : Func) :
    codeD (Start.linkWith m main start false) =
      (List.range m.funcs.size).map (fun i => codeK (m.unnamedFns.contains i) false) ++
      codeK (m.unnamedFns.contains m.funcs.size) false ::
      (List.replicate m.decls.size (codeK false false) ++
       List.replicate (Start.startOps m main).length (codeK false false) ++
       List.replicate (m.funcs.toList.map Func.addrCount).sum (codeK false true) ++
       List.replicate start.addrCount (codeK false true)) := by
  simp [codeD, Start.linkWith, List.range_succ, List.range_add, List.append_assoc, List.map_const', Function.comp_def]


/-- One side's `initModule` run, described: the blocks up to address, and the initialiser chain
from a memory with no contents and the final blocks. -/
theorem side_desc {md : Module}
    (heval : ∀ g ∈ md.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {o : Orc} {l : List Event} {s : St}
    (hrun : (haveI : Who := Who.main; (initModule md : M Unit).run o St.init) = .ret l (.ok (), s)) :
    ∃ mC : Mem, s.mem.blocks.toList.map er = er BlockMeta.null :: (md.globals.toList.map gK ++ codeD md) ∧
      mC.contents = Mem.empty.contents ∧ mC.blocks = s.mem.blocks ∧
      (letI : Who := Who.main; IChain mC (md.globals.toList.zip
        ((List.range md.globals.size).map fun i => (⟨1 + i, 0, []⟩ : Ptr))) s.mem) ∧
      s.mem.frames = [] ∧ s.mem.used = 0 ∧ s.mem.peak = 0 ∧ s.mem.copies = [] ∧
      s.mem.queues = Mem.empty.queues ∧ s.mem.joins = Mem.empty.joins := by
  letI : Who := Who.main
  have := (initModule_shape heval St.init).run (o := o) (s := St.init) rfl
  rw [hrun] at this
  obtain ⟨ps, mG, mC, hG, hC, -, hI⟩ := this
  obtain ⟨hps, hGD⟩ := GChain.shape hG
  have hD := CodeD.trans hGD hC
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hD
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := IChain.same hI
  refine ⟨mC, ?_, a1, b1.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b1, a8]; rfl
  · rw [hps] at hI; exact hI
  · rw [b2, a2]; rfl
  · rw [b3, a3]; rfl
  · rw [b4, a4]; rfl
  · rw [b5, a5]; rfl
  · rw [b6, a6]; rfl
  · rw [b7, a7]; rfl


/-- The linked module's facts on F4: its globals are `m`'s then possibly `errno`, `m`'s globals all
have initialisers, and every initialiser of both modules evaluates. -/
theorem link_facts {p : Equiv.Fragment.Prog} {m : Module} {main start : Func}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) :
    (Start.linkWith m main start false).globals =
        m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) ∧
      (∀ g ∈ m.globals.toList, g.init.isSome = true) ∧
      (∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
        ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v) ∧
      (∀ g ∈ (Start.linkWith m main start false).globals.toList, ∀ c, g.init = some c →
        ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v) := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  obtain ⟨-, hI, -, -⟩ := Equiv.Ops.InitModuleNoOomF4.premises hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (Equiv.Corr.globalsSmallD_of_inF4D hD)
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
    simp [hci]
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    Equiv.Whole.StartLinkInit.linkGlobals_F4 hdb hsome
  refine ⟨hg, hsome, fun g h c hcg => ?_, fun g h c hcg => ?_⟩
  · obtain ⟨v, hv, -⟩ := hI g h c hcg; exact ⟨v, hv⟩
  rw [hg] at h
  have hmem : g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by split at h <;> simp_all
  rcases hmem with h | rfl
  · obtain ⟨v, hv, -⟩ := hI g h c hcg; exact ⟨v, hv⟩
  · obtain ⟨v, hv, -⟩ := Equiv.Whole.StartLinkInit.errno_init c hcg; exact ⟨v, hv⟩


theorem codeD_eq (m : Module) :
    codeD m = (List.range m.funcs.size).map (fun i => codeK (m.unnamedFns.contains i) false) ++
      List.replicate m.decls.size (codeK false false) ++
      List.replicate (m.funcs.toList.map Func.addrCount).sum (codeK false true) := by
  simp [codeD, List.map_const']

theorem er_live (k : BlockMeta) : (er k).live = k.live := rfl
theorem er_kind (k : BlockMeta) : (er k).kind = k.kind := rfl
theorem er_size (k : BlockMeta) : (er k).size = k.size := rfl

theorem renByte_noFrag (ren : BlockId → BlockId) {x : Byte} (h : ∀ q i as, x ≠ .frag q i as) :
    renByte ren x = x := by
  cases x <;> simp_all [renByte]

theorem mem_zip_range {α : Type} {l : List α} {n : Nat} {P : Nat → Ptr} {gp : α × Ptr}
    (h : gp ∈ l.zip ((List.range n).map P)) : ∃ i < n, gp.2 = P i := by
  obtain ⟨-, h2⟩ := List.of_mem_zip h
  obtain ⟨i, hi, e⟩ := List.mem_map.mp h2
  exact ⟨i, List.mem_range.mp hi, e.symm⟩

theorem ren_initU (c : Cut) : c.ren c.initU = c.initL := by
  rcases ren_cases c c.initU with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, e1⟩
  all_goals simp only [Cut.initU, Cut.initL, LLVM2Lean.IR.BlockId] at *
  any_goals omega

set_option maxHeartbeats 1000000 in
theorem memRen_initModule : memRen_initModule_stmt := by
  intro p m lm oU oL hp hc hl lU lL sU sL hrU hrL
  letI : Who := Who.main
  obtain ⟨main, start, rfl⟩ := Equiv.Whole.StartLinkInit.link_eq hl
  obtain ⟨hg, hsome, hevU, hevL⟩ := link_facts (main := main) (start := start) hp hc
  obtain ⟨mCU, hbU, hcU, hblU, hIU, hfU, huU, hpU, hcpU, hqU, hjU⟩ := side_desc hevU hrU
  obtain ⟨mCL, hbL, hcL, hblL, hIL, hfL, huL, hpL, hcpL, hqL, hjL⟩ := side_desc hevL hrL
  -- the unlinked memory has no fragment
  have hnf : Equiv.Ops.MemInvInitF4.NoFrag sU.mem := by
    obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv hevU hrU
    exact (Equiv.Ops.MemInvInitF4.side_L (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) hG hF hI).2.2
  let E : List Global := if Start.needsErrno m then [Start.errnoGlobal] else []
  have hgl : (Start.linkWith m main start false).globals.toList = m.globals.toList ++ E := by
    rw [hg]; simp only [E]; split <;> simp
  have hcg : (Cut.ofLink m (Start.linkWith m main start false)).g = m.globals.size := rfl
  have hce : (Cut.ofLink m (Start.linkWith m main start false)).e = E.length := by
    simp only [Cut.ofLink]
    rw [← Array.length_toList, ← Array.length_toList, hgl, List.length_append]; omega
  have hcf : (Cut.ofLink m (Start.linkWith m main start false)).f = m.funcs.size := rfl
  have hcd : (Cut.ofLink m (Start.linkWith m main start false)).d = m.decls.size := rfl
  have hcs : (Cut.ofLink m (Start.linkWith m main start false)).s = (Start.startOps m main).length := by
    simp [Cut.ofLink, Start.linkWith]
  have hcl : (Cut.ofLink m (Start.linkWith m main start false)).lab =
      (m.funcs.toList.map Func.addrCount).sum := rfl
  have hcsl : (Cut.ofLink m (Start.linkWith m main start false)).sl = start.addrCount := by
    simp [Cut.ofLink, Start.linkWith]
  -- the block lists, up to address
  let G := m.globals.toList.map gK
  let EK := E.map gK
  let F := (List.range m.funcs.size).map (fun i => codeK (m.unnamedFns.contains i) false)
  let D := List.replicate m.decls.size (codeK false false)
  let S := List.replicate (Start.startOps m main).length (codeK false false)
  let Lab := List.replicate (m.funcs.toList.map Func.addrCount).sum (codeK false true)
  let SL := List.replicate start.addrCount (codeK false true)
  let x := codeK (m.unnamedFns.contains m.funcs.size) false
  have hU' : sU.mem.blocks.toList.map er = er BlockMeta.null :: (G ++ F ++ D ++ Lab) := by
    rw [hbU, codeD_eq]; simp only [G, F, D, Lab, List.append_assoc]
  have hL' : sL.mem.blocks.toList.map er =
      er BlockMeta.null :: (G ++ EK ++ F ++ x :: (D ++ S ++ Lab ++ SL)) := by
    rw [hbL, hgl, codeD_link]
    simp only [G, EK, F, D, S, Lab, SL, x, List.map_append, List.append_assoc]
  -- the initialiser chain of the linked side, split into `m`'s globals and the link's
  let P : Nat → Ptr := fun i => ⟨1 + i, 0, []⟩
  have hIL2 : IChain mCL (m.globals.toList.zip ((List.range m.globals.size).map P) ++
      E.zip ((List.range E.length).map fun i => P (m.globals.size + i))) sL.mem := by
    have hsz : (Start.linkWith m main start false).globals.size = m.globals.size + E.length := by
      rw [← Array.length_toList, hgl, List.length_append, Array.length_toList]
    rw [hgl, hsz, List.range_add, List.map_append, List.map_map] at hIL
    rw [← List.zip_append (by simp)]
    exact hIL
  obtain ⟨mL1, hIL1, hILE⟩ := IChain.append hIL2
  clear hIL hIL2
  -- the `m` part: the same contents on both sides
  have hm1 : mL1.contents = sU.mem.contents := by
    refine IChain.contents_eq hIL1 hIU (by rw [hcL, hcU]) ?_ ?_
    · intro gp hgp
      obtain ⟨i, hi, e⟩ := mem_zip_range hgp
      rw [e]
      have hLm : (mCL.meta? (1 + i)).map er = (G ++ EK ++ F ++ x :: (D ++ S ++ Lab ++ SL))[i]? := by
        rw [← meta?_map_er, hblL, hL', Nat.add_comm, List.getElem?_cons_succ]
      have hUm : (mCU.meta? (1 + i)).map er = (G ++ F ++ D ++ Lab)[i]? := by
        rw [← meta?_map_er, hblU, hU', Nat.add_comm, List.getElem?_cons_succ]
      have hGi : i < G.length := by simp [G]; exact hi
      simp only [List.append_assoc, List.getElem?_append_left hGi] at hLm hUm
      have := hLm.trans hUm.symm
      have h2 := congrArg (Option.map fun k : BlockMeta => k.size) this
      simp only [Option.map_map, Function.comp_def, er_size] at h2; exact h2
    · intro gp hgp; exact hsome _ (List.of_mem_zip hgp).1
  have hU0 : ∀ (b : BlockId) (o : Nat), m.globals.size < b → sU.mem.contents[(b, o)]? = none := by
    intro b o hb
    rw [IChain.contents_off hIU b (fun gp hgp => ?_) o, hcU]
    · exact Std.ExtTreeMap.getElem?_empty
    obtain ⟨i, hi, e⟩ := mem_zip_range hgp
    rw [e]; show 1 + i ≠ b; omega
  have hLE : ∀ (b : BlockId) (o : Nat), (b ≤ m.globals.size ∨ m.globals.size + E.length < b) →
      sL.mem.contents[(b, o)]? = mL1.contents[(b, o)]? := by
    intro b o hb
    refine IChain.contents_off hILE b (fun gp hgp => ?_) o
    obtain ⟨i, hi, e⟩ := mem_zip_range hgp
    rw [e]; show 1 + (m.globals.size + i) ≠ b; simp only [LLVM2Lean.IR.BlockId] at *; omega
  generalize Cut.ofLink m (Start.linkWith m main start false) = c at *
  have hcont : ∀ (b : BlockId) (o : Nat), sL.mem.contents[(c.ren b, o)]? = sU.mem.contents[(b, o)]? := by
    intro b o
    rcases ren_cases c b with ⟨h1, e1⟩ | ⟨h1, -, e1⟩ | ⟨h1, -, e1⟩ | ⟨h1, -, e1⟩ | ⟨h1, e1⟩
    · rw [e1, hLE b o (.inl (by simp only [LLVM2Lean.IR.BlockId] at *; omega)), hm1]
    all_goals
      rw [e1, hLE _ o (.inr (by simp only [LLVM2Lean.IR.BlockId] at *; omega)), hm1,
        hU0 _ o (by simp only [LLVM2Lean.IR.BlockId] at *; omega), hU0 _ o (by simp only [LLVM2Lean.IR.BlockId] at *; omega)]
  -- lengths
  have lG : G.length = c.g := by simp [G, hcg]
  have lE : EK.length = c.e := by simp [EK, hce]
  have lF : F.length = c.f := by simp [F, hcf]
  have lD : D.length = c.d := by simp [D, hcd]
  have lS : S.length = c.s := by simp [S, hcs]
  have lL : Lab.length = c.lab := by simp [Lab, hcl]
  have lSL : SL.length = c.sl := by simp [SL, hcsl]
  have hszU : sU.mem.blocks.size = c.initU := by
    have := congrArg List.length hU'
    simp only [List.length_map, Array.length_toList, List.length_cons, List.length_append] at this
    rw [this, lG, lF, lD, lL]; simp only [Cut.initU]; omega
  have hszL : sL.mem.blocks.size = c.initL := by
    have := congrArg List.length hL'
    simp only [List.length_map, Array.length_toList, List.length_cons, List.length_append] at this
    rw [this, lG, lE, lF, lD, lS, lL, lSL]; simp only [Cut.initL]; omega
  have hren0 : c.ren 0 = 0 := by simp [Cut.ren]
  have hnext : c.ren sU.mem.blocks.size = sL.mem.blocks.size := by
    rw [hszU, hszL]; exact ren_initU c
  -- every linked block is alive and no heap block
  have hall : ∀ y ∈ sL.mem.blocks.toList.map er, y.live = .alive ∧ ∀ f, y.kind ≠ .heap f := by
    rw [hL']
    intro y hy
    simp only [List.mem_cons, List.mem_append, G, EK, F, D, S, Lab, SL, x, List.mem_map,
      List.mem_replicate] at hy
    have hgK : ∀ g, (gK g).live = .alive ∧ ∀ f, (gK g).kind ≠ .heap f := fun g =>
      ⟨rfl, fun f h => by simp only [gK, er] at h; split at h <;> cases h⟩
    have hcK : ∀ u l, (codeK u l).live = .alive ∧ ∀ f, (codeK u l).kind ≠ .heap f := fun u l =>
      ⟨rfl, fun f h => by cases h⟩
    rcases hy with rfl | ((⟨g, -, rfl⟩ | ⟨g, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl |
      ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact ⟨rfl, fun f h => by cases h⟩
    · exact hgK g
    · exact hgK g
    all_goals exact hcK _ _
  refine {
    ren_zero := hren0
    ren_mono := ren_mono' c
    next := hnext
    «meta» := fun b => ?_
    bytes := fun b o => ?_
    keys := fun b o => ?_
    cover := fun b' hb' => ?_
    extra_img := fun b b' hx => hx.2 b
    extra_alive := fun b' hx => ?_
    stackU := ⟨hfU, huU, hpU, hcpU⟩
    stackL := ⟨hfL, huL, hpL, hcpL⟩
    queues := hqL.trans hqU.symm
    joins := hjL.trans hjU.symm
    sizeU := hszU }
  · apply optRel_of_er
    rw [← meta?_map_er, ← meta?_map_er, hU', hL']
    exact ren_getElem? c _ x G EK F D S Lab SL lG lE lF lD lS lL lSL b
  · simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?]
    rw [hcont]
    have := hnf b o
    simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?] at this
    exact (renByte_noFrag c.ren fun q i as => this q i as).symm
  · simp only [Std.ExtTreeMap.contains_eq_isSome_getElem?]
    rw [hcont]
  · by_cases hex : ∃ b, c.ren b = b'
    · obtain ⟨b, rfl⟩ := hex
      refine .inl ⟨b, ?_, rfl⟩
      refine Nat.lt_of_not_le fun hle => ?_
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have := ren_mono' c _ _ hlt
        rw [hnext] at this
        exact absurd hb' (Nat.not_lt.mpr (Nat.le_of_lt this))
      · subst heq; rw [hnext] at hb'; exact Nat.lt_irrefl _ hb'
    · exact .inr ⟨by rw [← hszL]; exact hb', fun b h => hex ⟨b, h⟩⟩
  · have hlt : b' < sL.mem.blocks.size := by rw [hszL]; exact hx.1
    refine ⟨sL.mem.blocks[b'], by simp [Mem.meta?, hlt], ?_⟩
    have := hall (er sL.mem.blocks[b']) (List.mem_map.mpr ⟨_, Array.getElem_mem_toList hlt, rfl⟩)
    exact this

end Equiv.Whole.StartLinkRInitMemAF
