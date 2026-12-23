import Equiv.Whole.UBFreeOracleIndepB

/-!
# Oracle independence (B), milestone M1: set-up under renaming

`RS Rv x y` says: running `x` at oracle `o` from `s`
and `y` at oracle `o'` from a renamed `s'` (`StRen`) either hits `oom` on one side, or both
produce the same events, `Rv`-related results and renamed final states. The `RS.*` lemmas
compose it through `bind`, the memory operations, constant evaluation over memory-blind
constants (`cblind`) and the module set-up. `setup_ren` is M1: `main`'s set-up from `St.init`
at any two oracles. `InitsBlind m` is still a premise here (to be discharged from `InF4`).
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

theorem StRen.mem {s s' : St} (h : StRen s s') : AddrRen s.mem s'.mem :=
  congrArg (fun s : St => s.mem) h

theorem StRen.addrs {s s' : St} (h : StRen s s') : s.addrs = s'.addrs := by
  have := congrArg (fun s : St => s.addrs) (show St.blind s = St.blind s' from h)
  exact this

theorem StRen.setMem {s s' : St} {m m' : Mem} (h : StRen s s') (hm : AddrRen m m') :
    StRen (s.setMem m) (s'.setMem m') := by
  show (St.blind s).setMem (Mem.blind m) = (St.blind s').setMem (Mem.blind m')
  rw [h, hm]

theorem StRen.bump {s s' : St} (h : StRen s s') (k : ChoiceKind) :
    StRen (HasTicks.bump s k) (HasTicks.bump s' k) := by
  show HasTicks.bump (St.blind s) k = HasTicks.bump (St.blind s') k
  rw [h]

theorem StRen.tick {s s' : St} (h : StRen s s') (k : ChoiceKind) :
    HasTicks.tick s k = HasTicks.tick s' k := by
  have := congrArg (fun s : St => HasTicks.tick s k) h
  exact this

theorem AddrRen.writeBytes {m m' : Mem} (h : AddrRen m m') (b : BlockId) (o : Nat)
    (bs : List Byte) : AddrRen (m.writeBytes b o bs) (m'.writeBytes b o bs) := by
  have hc := h.contents
  have := congrArg (fun z : Mem => { z with contents := (m.writeBytes b o bs).contents }) h
  simpa [AddrRen, Mem.blind, Mem.writeBytes, hc] using this

/-- Results related by `Rv` on values, equal on outcomes. -/
def ResRel {α β : Type} (Rv : α → β → Prop) : Except Outcome α → Except Outcome β → Prop
  | .ok a, .ok b => Rv a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- **Renaming simulation.** -/
def RS {α β : Type} (Rv : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ (o o' : Orc) (s s' : St) (l : List Event) (r : Except Outcome α) (t : St),
    StRen s s' → x.run o s = .ret l (r, t) →
      r = .error .oom ∨ (∃ l' t', y.run o' s' = .ret l' (.error .oom, t')) ∨
      ∃ r' t', y.run o' s' = .ret l (r', t') ∧ ResRel Rv r r' ∧ StRen t t'

theorem RS.bind {α β γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M δ} (hx : RS Rv x y) (hf : ∀ a b, Rv a b → RS Rw (f a) (g b)) :
    RS Rw (x >>= f) (y >>= g) := by
  intro o o' s s' l r t hs h
  cases hxr : x.run o s with
  | div d => rw [run_bind_div hxr] at h; cases h
  | ret l1 p =>
    obtain ⟨r1, t1⟩ := p
    rcases hx o o' s s' l1 r1 t1 hs hxr with hoom | ⟨l', t', hy⟩ | ⟨r', t', hy, hR, ht⟩
    · subst hoom; rw [run_bind_error hxr] at h; cases h; exact .inl rfl
    · exact .inr (.inl ⟨l', t', run_bind_error hy⟩)
    · cases r1 with
      | error e =>
        cases r' with
        | ok _ => exact hR.elim
        | error e' =>
          cases hR
          rw [run_bind_error hxr] at h; cases h
          exact .inr (.inr ⟨_, _, run_bind_error hy, rfl, ht⟩)
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          rcases hf a b hR o o' t1 t' l2 r t ht h2 with hoom | ⟨l'', t'', hg⟩ | ⟨r'', t'', hg, hR', ht'⟩
          · exact .inl hoom
          · exact .inr (.inl ⟨_, _, by rw [run_bind_ok hy, hg]; rfl⟩)
          · exact .inr (.inr ⟨r'', t'', by rw [run_bind_ok hy, hg]; rfl, hR', ht'⟩)

theorem RS.pure {α β : Type} {Rv : α → β → Prop} {a : α} {b : β} (h : Rv a b) :
    RS Rv (Pure.pure a : M α) (Pure.pure b) := by
  intro o o' s s' l r t hs hx
  rw [run_pure] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_pure _ _ _, h, hs⟩)

theorem RS.throw {α β : Type} {Rv : α → β → Prop} (e : Outcome) :
    RS Rv (throw e : M α) (throw e : M β) := by
  intro o o' s s' l r t hs hx
  rw [run_throw] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_throw _ _ _, rfl, hs⟩)

theorem RS.chooseInt : RS (fun _ _ => True) (FVM.chooseInt : M Nat) FVM.chooseInt := by
  intro o o' s s' l r t hs hx
  rw [run_choose] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_choose _ _ _, trivial, hs.bump _⟩)

/-- A memory step at renamed memories: the left one's result is `oom`, or the right one's, or the
two agree (values by `Rv`, memories renamed). -/
def MemSim {α β : Type} (Rv : α → β → Prop) (f : Mem → Except Outcome (α × Mem))
    (f' : Mem → Except Outcome (β × Mem)) : Prop :=
  ∀ m m', AddrRen m m' →
    f m = .error .oom ∨ f' m' = .error .oom ∨
      (∃ e, f m = .error e ∧ f' m' = .error e) ∨
      ∃ a m1 b m1', f m = .ok (a, m1) ∧ f' m' = .ok (b, m1') ∧ Rv a b ∧ AddrRen m1 m1'

theorem RS.liftMem {α β : Type} {Rv : α → β → Prop} {f : Mem → Except Outcome (α × Mem)}
    {f' : Mem → Except Outcome (β × Mem)} (h : MemSim Rv f f') :
    RS Rv (LLVM2Lean.IR.liftMem f : M α) (LLVM2Lean.IR.liftMem f') := by
  intro o o' s s' l r t hs hx
  rw [run_liftMem] at hx
  rcases h s.mem s'.mem hs.mem with h1 | h1 | ⟨e, h1, h2⟩ | ⟨a, m1, b, m1', h1, h2, hR, hm⟩
  · rw [h1] at hx; cases hx; exact .inl rfl
  · exact .inr (.inl ⟨_, _, by rw [run_liftMem, h1]⟩)
  · rw [h1] at hx; cases hx
    exact .inr (.inr ⟨.error e, _, by rw [run_liftMem, h2], (rfl : e = e), hs⟩)
  · rw [h1] at hx; cases hx
    exact .inr (.inr ⟨.ok b, _, by rw [run_liftMem, h2], hR, hs.setMem hm⟩)

theorem MemSim.alloc {size align c c' : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} :
    MemSim Eq (fun m => m.alloc size align kind live c u l sp r cp)
      (fun m => m.alloc size align kind live c' u l sp r cp) := by
  intro m m' hm
  rcases alloc_ok_or_oom m size align kind live c u l sp r cp with ⟨p, m1, h1⟩ | h1
  · rcases hm.alloc_sim (c' := c') h1 with h2 | ⟨m1', h2, hr⟩
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inr ⟨p, m1, p, m1', h1, h2, rfl, hr⟩))
  · exact .inl h1

theorem RS.allocGlobal {size align c c' : Nat} {ro u : Bool} {sp : AddrSpace} {r : Region} :
    RS Eq (LLVM2Lean.IR.liftMem (·.allocGlobal size align ro c u sp r) : M Ptr)
      (LLVM2Lean.IR.liftMem (·.allocGlobal size align ro c' u sp r)) :=
  RS.liftMem MemSim.alloc

theorem RS.allocFunc {c c' : Nat} {u l : Bool} :
    RS Eq (LLVM2Lean.IR.liftMem (·.allocFunc c u l) : M Ptr) (LLVM2Lean.IR.liftMem (·.allocFunc c' u l)) :=
  RS.liftMem MemSim.alloc

/-- A memory write at renamed memories, with equal outcomes. -/
theorem RS.memWrite {f : Mem → Except Outcome Mem}
    (h : ∀ m m', AddrRen m m' → (∃ e, f m = .error e ∧ f m' = .error e) ∨
      ∃ m1 m1', f m = .ok m1 ∧ f m' = .ok m1' ∧ AddrRen m1 m1') :
    RS Eq (LLVM2Lean.IR.memWrite f : M Unit) (LLVM2Lean.IR.memWrite f) := by
  intro o o' s s' l r t hs hx
  rw [run_memWrite] at hx
  rcases h s.mem s'.mem hs.mem with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, hm⟩
  · rw [h1] at hx; cases hx
    exact .inr (.inr ⟨.error e, _, by rw [run_memWrite, h2], (rfl : e = e), hs⟩)
  · rw [h1] at hx; cases hx
    exact .inr (.inr ⟨.ok (), _, by rw [run_memWrite, h2], (rfl : () = ()), hs.setMem hm⟩)

theorem RS.writeBytes (b : BlockId) (o : Nat) (bs : List Byte) :
    RS Eq (LLVM2Lean.IR.memWrite (fun mm => .ok (mm.writeBytes b o bs)) : M Unit)
      (LLVM2Lean.IR.memWrite fun mm => .ok (mm.writeBytes b o bs)) :=
  RS.memWrite fun _ _ hm => .inr ⟨_, _, rfl, rfl, hm.writeBytes b o bs⟩

theorem RS.initGlobal (b : BlockId) (ty : Ty) (v : Val) :
    RS Eq (LLVM2Lean.IR.memWrite (·.initGlobal b ty v) : M Unit) (LLVM2Lean.IR.memWrite (·.initGlobal b ty v)) := by
  refine RS.memWrite fun m m' hm => ?_
  have hk := hm.meta?_blind b
  unfold Mem.initGlobal
  by_cases hs : ty.storable
  · simp only [hs, not_true_eq_false, ite_false]
    cases h1 : m.meta? b with
    | none =>
      cases h2 : m'.meta? b with
      | none => exact .inl ⟨_, rfl, rfl⟩
      | some _ => rw [h1, h2] at hk; cases hk
    | some k =>
      cases h2 : m'.meta? b with
      | none => rw [h1, h2] at hk; cases hk
      | some k' =>
        rw [h1, h2] at hk
        have hsz : k.size = k'.size := by
          have := congrArg (fun x => x.map (fun k => k.size)) hk
          simpa [BlockMeta.blind] using this
        simp only [hsz]
        split
        · exact .inr ⟨_, _, rfl, rfl, hm.writeBytes _ _ _⟩
        · exact .inl ⟨_, rfl, rfl⟩
  · simp only [hs]
    exact .inl ⟨_, rfl, rfl⟩

theorem RS.getAddrs : RS Eq (LLVM2Lean.IR.getAddrs : M Addrs) LLVM2Lean.IR.getAddrs := by
  intro o o' s s' l r t hs hx
  have h1 : (LLVM2Lean.IR.getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) := rfl
  rw [h1] at hx; cases hx
  exact .inr (.inr ⟨.ok s'.addrs, s', rfl, hs.addrs, hs⟩)

theorem RS.modify {f : St → St} (hf : ∀ s s', StRen s s' → StRen (f s) (f s')) :
    RS Eq (modify f : M Unit) (modify f) := by
  intro o o' s s' l r t hs hx
  rw [IR.run_modify] at hx; cases hx
  exact .inr (.inr ⟨.ok (), _, IR.run_modify _ _ _, (rfl : () = ()), hf _ _ hs⟩)

mutual
/-- The constants whose value does not read the memory: no conversion (`ptrtoint`, `inttoptr`
read addresses), no `getelementptr` and no binary operation. -/
def cblind : Const → Bool
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => true
  | .vec _ cs | .arr _ cs | .struct _ cs => cblindL cs
  | .bin .. | .cast .. | .gep .. => false
def cblindL : List Const → Bool
  | [] => true
  | c :: cs => cblind c && cblindL cs
end

section
variable [Who]

omit [Who] in
theorem RS.addrOf (what : String) (p : Option Ptr) :
    RS Eq (addrOf what p : M Val) (addrOf what p) := by
  cases p with
  | some p => exact RS.pure rfl
  | none => exact RS.throw _

mutual
theorem RS.eval : (c : Const) → cblind c = true → RS Eq (c.eval : M Val) c.eval
  | .int .., _ => RS.pure rfl
  | .poison _, _ => RS.pure rfl
  | .undef _, _ => RS.pure rfl
  | .null _, _ => RS.pure rfl
  | .zero _, _ => RS.pure rfl
  | .global .., _ => by
    simp only [Const.eval]
    exact RS.bind RS.getAddrs fun a b h => h ▸ RS.addrOf _ _
  | .func _, _ => by
    simp only [Const.eval]
    exact RS.bind RS.getAddrs fun a b h => h ▸ RS.addrOf _ _
  | .extern _, _ => by
    simp only [Const.eval]
    exact RS.bind RS.getAddrs fun a b h => h ▸ RS.addrOf _ _
  | .blockaddr .., _ => by
    simp only [Const.eval]
    exact RS.bind RS.getAddrs fun a b h => h ▸ RS.addrOf _ _
  | .vec _ cs, h => by
    simp only [cblind] at h
    simp only [Const.eval]
    exact RS.bind (RS.evalList cs h) fun a b h => h ▸ RS.pure rfl
  | .arr _ cs, h => by
    simp only [cblind] at h
    simp only [Const.eval]
    exact RS.bind (RS.evalList cs h) fun a b h => h ▸ RS.pure rfl
  | .struct _ cs, h => by
    simp only [cblind] at h
    simp only [Const.eval]
    exact RS.bind (RS.evalList cs h) fun a b h => h ▸ RS.pure rfl
theorem RS.evalList : (cs : List Const) → cblindL cs = true →
    RS Eq (Const.evalList cs : M (List Val)) (Const.evalList cs)
  | [], _ => RS.pure rfl
  | c :: cs, h => by
    simp only [cblindL, Bool.and_eq_true] at h
    simp only [Const.evalList]
    exact RS.bind (RS.eval c h.1) fun a b hab => hab ▸
      RS.bind (RS.evalList cs h.2) fun a' b' h' => h' ▸ RS.pure rfl
end

end

/-- The same computation at two oracles from renamed states. -/
abbrev RSelf {α : Type} (x : M α) : Prop := RS Eq x x

theorem RS.forIn_list {β γ : Type} {f : γ → β → M (ForInStep β)} :
    ∀ (xs : List γ) (b : β), (∀ x ∈ xs, ∀ b, RSelf (f x b)) → RSelf (forIn xs b f)
  | [], b, _ => RS.pure rfl
  | x :: xs, b, hf => by
    rw [List.forIn_cons]
    refine RS.bind (hf x (List.mem_cons_self ..) b) fun r r' h => ?_
    subst h
    cases r with
    | done c => exact RS.pure rfl
    | yield c => exact RS.forIn_list xs c fun y hy => hf y (List.mem_cons_of_mem _ hy)

section
variable [Who]

theorem RS.allocCode (n : Nat) (u : Nat → Bool) : RSelf (IR.allocCode n u : M (Array Ptr)) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine RS.bind (RS.forIn_list _ _ fun i _ b => ?_) fun a b h => h ▸ RS.pure rfl
  refine RS.bind RS.chooseInt fun c c' _ => ?_
  simp only [access_mem, memAccess]
  exact RS.bind RS.allocFunc fun p p' h => h ▸ RS.pure rfl

end

theorem StRen.setAddrs {s s' : St} (h : StRen s s') (a : Addrs) :
    StRen (s.setAddrs a) (s'.setAddrs a) := by
  show (St.blind s).setAddrs a = (St.blind s').setAddrs a
  rw [h]

/-- Every global of `m` has an initialiser, and it is a memory-blind constant. In LLVM2Lean (`IR/Sem/Run.lean`), a global without initialiser gets environment bytes
(`chooseEnvs`), which differ at two oracles with different environment answers; so the set-up is
the same at any two oracles only when no global lacks an initialiser (as in every F4 module,
`GlobalRel`). -/
def InitsBlind (m : Module) : Prop :=
  (∀ g ∈ m.globals.toList, ∀ c, g.init = some c → cblind c = true) ∧
    ∀ g ∈ m.globals.toList, g.init ≠ none

section
variable [Who]

/-- **Module initialisation at two placement oracles** from renamed states. -/
theorem RS.initModule (m : Module) (hb : InitsBlind m) : RSelf (IR.initModule m : M Unit) := by
  unfold IR.initModule
  split
  · exact RS.throw _
  dsimp only
  rw [← Array.forIn_toList]
  refine RS.bind (RS.forIn_list _ _ fun g _ b => ?_) fun gs gs' h => ?_
  · refine RS.bind RS.chooseInt fun c c' _ => ?_
    simp only [access_mem, memAccess]
    exact RS.bind RS.allocGlobal fun p p' h => h ▸ RS.pure rfl
  subst h
  refine RS.bind (RS.allocCode _ _) fun fs fs' h => ?_
  subst h
  refine RS.bind (RS.allocCode _ _) fun ds ds' h => ?_
  subst h
  refine RS.bind (RS.forIn_list _ _ fun fn _ b => ?_) fun bs bs' h => ?_
  · refine RS.bind (RS.forIn_list _ _ fun l _ b => ?_) fun a b h => h ▸ RS.pure rfl
    refine RS.bind RS.chooseInt fun c c' _ => ?_
    simp only [access_mem, memAccess]
    exact RS.bind RS.allocFunc fun p p' h => h ▸ RS.pure rfl
  subst h
  refine RS.bind (RS.modify fun s s' h => h.setAddrs _) fun u u' h => ?_
  subst h
  refine RS.bind (RS.forIn_list _ _ fun gp hgp b => ?_) fun _ _ _ => RS.pure rfl
  obtain ⟨g, p⟩ := gp
  have hg : g ∈ m.globals.toList := (List.of_mem_zip hgp).1
  dsimp only
  split
  · rename_i c hc
    refine RS.bind (RS.eval c (hb.1 g hg c hc)) fun v v' h => ?_
    subst h
    simp only [access_mem, memAccess]
    exact RS.bind (RS.initGlobal _ _ _) fun _ _ _ => RS.pure rfl
  · rename_i hn
    exact absurd hn (hb.2 g hg)

end

theorem RS.argvSetupL (file : String) : RSelf (Equiv.Sim.L.argvSetupL file : M Val) := by
  unfold Equiv.Sim.L.argvSetupL
  refine RS.bind RS.chooseInt fun c c' _ => ?_
  refine RS.bind RS.allocGlobal fun p p' h => ?_
  subst h
  refine RS.bind (RS.writeBytes _ _ _) fun _ _ _ => ?_
  refine RS.bind RS.chooseInt fun c c' _ => ?_
  refine RS.bind RS.allocGlobal fun q q' h => ?_
  subst h
  exact RS.bind (RS.writeBytes _ _ _) fun _ _ _ => RS.pure rfl

/-- `main`'s arguments (`mainArgsL`) at two placement oracles. -/
theorem RS.mainArgsL {file : String} {fn : Func} {args : M (List Val)}
    (h : Equiv.Whole.mainArgsL file fn = .ok args) : RSelf args := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · cases h
    exact RS.bind (RS.argvSetupL file) fun a b h => h ▸ RS.pure rfl
  · revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact RS.pure rfl

/-- **The set-up of `main`'s run** (`mainSetupG`) at two placement oracles from renamed states. -/
theorem RS.mainSetupG (m : Module) (hb : InitsBlind m) (f : FnId) {args : M (List Val)}
    (ha : RSelf args) : RSelf (Equiv.Whole.mainSetupG m f args) := by
  unfold Equiv.Whole.mainSetupG
  refine RS.bind (@RS.initModule Who.main m hb) fun _ _ _ => ?_
  exact RS.bind ha fun a b h => h ▸ RS.pure rfl

theorem StRen.refl (s : St) : StRen s s := rfl

/-- **M1, the set-up lemma.** `main`'s set-up from the initial state at any two oracles: one of the
two runs ends in `oom`, or both end with the same events, the same result (the call target and
its arguments, pointers being block ids) and renamed states. -/
theorem setup_ren {m : Module} (hb : InitsBlind m) (f : FnId) {args : M (List Val)}
    (ha : RSelf args) (o o' : Orc) {l : List Event} {r : Except Outcome CallTarget} {t : St}
    (h : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (r, t)) :
    r = .error .oom ∨
      (∃ l' t', (Equiv.Whole.mainSetupG m f args).run o' St.init = .ret l' (.error .oom, t')) ∨
      ∃ r' t', (Equiv.Whole.mainSetupG m f args).run o' St.init = .ret l (r', t') ∧
        ResRel Eq r r' ∧ StRen t t' :=
  RS.mainSetupG m hb f ha o o' St.init St.init l r t (StRen.refl _) h
