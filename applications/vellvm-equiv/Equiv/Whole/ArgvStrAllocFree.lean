import Equiv.Whole.ArgvStrStepAlloc
import Equiv.Whole.F6Corpus
import Equiv.Whole.ArgvStrStepOps
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq

def FreeRest [Who] (dc : Decl) (nr : Bool) (p : PPtr) : M Unit := do
  let why ← Libc.freeGuard dc (paramAt dc.paramAttrs 0) p (some .malloc) none true nr
  LHeap.access ‹Who› (.free .malloc p)
  let _ ← (match p with
    | .val q => if q ≠ Ptr.null then (do
        if let some c := (← get).extFreeCut? q.blk then throw (.cut c)) else pure ()
    | _ => pure () : M Unit)
  let _ ← (match why with | some w => ub w | none => pure () : M Unit)
variable {sb : BlockId} {o : Orc}

/-- **A memory read whose continuation sees only a projection `g`** of the value read, equal on
`MemStrEq` memories. -/
theorem SS.memRead_proj {α β γ : Type} {P : St → Prop} {f : Mem → α} {g : α → γ} {k : α → M β}
    (hf : ∀ m m', MemStrEq sb m m' → StrBound sb m' → g (f m') = g (f m))
    (hk : ∀ a b, g a = g b → k a = k b) (h : ∀ a, SS sb o (fun _ => True) Eq (k a) (k a)) :
    SS sb o P Eq (IR.memRead (fun m => .ok (f m)) >>= k) (IR.memRead (fun m => .ok (f m)) >>= k) := by
  refine SS.bind' (Rv := fun a b => g b = g a) (fun s s' _ hs hB => SSAt.of_run (run_memRead _ _ _)
    (run_memRead _ _ _) (hf _ _ hs.mem hB) hs hB) fun a b hab => ?_
  rw [hk b a hab]; exact h a

/-- **`get` whose continuation agrees on `ArgvStrEq` states.** -/
theorem SS.get_bind_rel {α : Type} {P : St → Prop} {k : St → M α}
    (hk : ∀ s s', ArgvStrEq sb s s' → k s' = k s) (h : ∀ s0, P s0 → SS sb o (· = s0) Eq (k s0) (k s0)) :
    SS sb o P Eq (get >>= k) (get >>= k) := by
  refine SS.get_bind fun s s' hP hs hB => ?_
  rw [hk s s' hs]
  exact h s hP s s' rfl hs hB

theorem MemStrEq.meta?_eq {m m' : Mem} (h : MemStrEq sb m m') {b : Nat} (hb : b ≠ sb) :
    m'.meta? b = m.meta? b := h.meta_ne b hb

theorem freeFns_setMem {s : St} {m : Mem} {q : Ptr} (h : m.meta? q.blk = s.mem.meta? q.blk) :
    (s.setMem m).freeForbiddenVia q.blk (some q) = s.freeForbiddenVia q.blk (some q) ∧
    (s.setMem m).freeRuleForbids q.blk (some q) = s.freeRuleForbids q.blk (some q) ∧
    (s.setMem m).freeWhy q.blk (some q) = s.freeWhy q.blk (some q) ∧
    (s.setMem m).fnNofreeOnly q.blk (some q) = s.fnNofreeOnly q.blk (some q) := by
  have hr : (s.setMem m).rootSets q = s.rootSets q := by
    simp only [StG.rootSets, StG.setMem]
    unfold rootSetsIn
    simp only [heldIn, recEscaped, HeapReg.recsOf_mem, h]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [StG.fnNofreeOnly, StG.freeForbiddenVia, StG.freeForbidden, StG.freeRuleForbids,
      StG.freeVias, StG.freeWhy_mem, St.freeAgeUnknown_eq, hr, HeapReg.foreignFree_mem,
      HeapReg.newer_mem] <;> rfl

theorem ArgvStrEq.freeFns {s s' : St} (hs : ArgvStrEq sb s s') {q : Ptr} (hq : q.blk ≠ sb) :
    s'.freeForbiddenVia q.blk (some q) = s.freeForbiddenVia q.blk (some q) ∧
    s'.freeRuleForbids q.blk (some q) = s.freeRuleForbids q.blk (some q) ∧
    s'.freeWhy q.blk (some q) = s.freeWhy q.blk (some q) ∧
    s'.fnNofreeOnly q.blk (some q) = s.fnNofreeOnly q.blk (some q) := by
  rw [hs.rest]; exact freeFns_setMem (hs.mem.meta_ne _ hq)

variable [Who]

theorem ss_checkFree {P : St → Prop} {q : Ptr} (hq : q.blk ≠ sb) :
    SS sb o P Eq (checkFree q.blk (some q) (some .malloc) : M Unit) (checkFree q.blk (some q) (some .malloc)) := by
  unfold checkFree
  simp only [HeapReg.freeNote_mem, St.freeAgeUnknown_eq, Bool.false_eq_true, ite_false, Option.isSome_some,
    Bool.true_and]
  refine SS.get_bind_rel (fun s s' hs => ?_) fun s0 _ => ?_
  · obtain ⟨h1, h2, h3, -⟩ := hs.freeFns hq
    simp only [h1, h2, h3]
  · repeat' (first | exact SS.pure rfl | exact SS.throw _ | split)

theorem MemStrEq.live_ne {m m' : Mem} (h : MemStrEq sb m m') {b : Nat} (hb : b ≠ sb) :
    (m'.livenessOf b).live = (m.livenessOf b).live := by
  simp only [Mem.livenessOf, h.meta_ne _ hb]
  cases m.meta? b <;> rfl

theorem ss_freeGuard {P : St → Prop} (dc : Decl) (pa : ParamAttrs) {q : Ptr} (hq : q.blk ≠ sb) (nr : Bool) :
    SS sb o P Eq (Libc.freeGuard dc pa (.val q) (some .malloc) none true nr : M (Option String))
      (Libc.freeGuard dc pa (.val q) (some .malloc) none true nr) := by
  unfold Libc.freeGuard
  simp only [access_mem, memAccess_fixedOf, memAccess_liveOf, Bool.true_and, Option.isSome_some, ite_true]
  split
  · split <;> (try refine SS.bind' (Rv := Eq) (SS.throw _) fun _ _ _ => ?_)
    all_goals
      refine SS.get_bind_rel (fun s s' hs => ?_) fun s0 _ => ?_
      · obtain ⟨-, -, -, h4⟩ := hs.freeFns hq
        simp only [h4]
      · refine SS.bind' (ss_checkFree hq) fun _ _ _ => ?_
        split
        · refine SS.bind' (Rv := Eq) (SS.memRead_mem fun m m' h _ => by rw [h.fixedOf_ne hq]) fun a b h => ?_
          subst h
          split
          · refine SS.memRead_proj (g := Mem.Liveness.live) (fun m m' h _ => h.live_ne hq) ?_ fun l => ?_
            · intro a b h
              obtain ⟨la, _, _, _⟩ := a
              obtain ⟨lb, _, _, _⟩ := b
              simp only at h; subst h
              simp only [Libc.cxxMismatch, Libc.cxxUnsettled]
            · repeat' (first | exact SS.pure rfl | exact SS.throw _ | (refine SS.bind' (Rv := Eq) (SS.throw _) fun _ _ _ => ?_) | split)
          · exact SS.pure rfl
        · exact SS.pure rfl
  · exact SS.pure rfl

/-- What `freeChecked`'s tail may see: null, a pointer off `sb`, a pointer without provenance at
`0`, or poison. -/
def FreeArgStr' (sb : BlockId) : PPtr → Prop
  | .val q => q = Ptr.null ∨ q.blk ≠ sb
  | .noprov a .. => a = 0
  | .poison => True

omit [Who] in
theorem MemStrEq.free {m m' : Mem} (h : MemStrEq sb m m') (hB : StrBound sb m') {p : PPtr}
    (hp : FreeArgStr' sb p) :
    (∀ m1, m.free .malloc p = .ok m1 → ∃ m1', m'.free .malloc p = .ok m1' ∧ MemStrEq sb m1 m1' ∧
      StrBound sb m1') ∧ (∀ e, m.free .malloc p = .error e → m'.free .malloc p = .error e) := by
  cases p with
  | poison => exact ⟨fun m1 h1 => by simp [Mem.free, Mem.ub] at h1, fun e h1 => h1⟩
  | noprov a r sl st =>
    simp only [FreeArgStr'] at hp; subst hp
    exact ⟨fun m1 h1 => by simp only [Mem.free, if_pos] at h1; cases h1; exact ⟨m', rfl, h, hB⟩,
      fun e h1 => by simp [Mem.free] at h1⟩
  | val q =>
    by_cases hn : q = Ptr.null
    · subst hn
      exact ⟨fun m1 h1 => by simp only [Mem.free, if_pos] at h1; cases h1; exact ⟨m', rfl, h, hB⟩,
        fun e h1 => by simp [Mem.free] at h1⟩
    · have hq : q.blk ≠ sb := hp.resolve_left hn
      have hm := h.meta_ne _ hq
      simp only [Mem.free, hn, if_false]
      rw [show m'.meta? q.blk = m.meta? q.blk from by first | exact hm | exact hm.symm]
      cases m.meta? q.blk with
      | none => exact ⟨fun m1 h1 => by simp [Mem.ub] at h1, fun e h1 => h1⟩
      | some k =>
        simp only
        by_cases h0 : q.off ≠ 0
        · simp only [if_pos h0]; exact ⟨fun m1 h1 => by simp [Mem.ub] at h1, fun e h1 => h1⟩
        simp only [h0, if_false]
        by_cases h2 : k.live = .freed
        · simp only [if_pos h2]; exact ⟨fun m1 h1 => by simp [Mem.ub] at h1, fun e h1 => h1⟩
        simp only [h2, if_false]
        by_cases h3 : k.kind ≠ .heap .malloc
        · simp only [if_pos h3]; exact ⟨fun m1 h1 => by simp [Mem.ub] at h1, fun e h1 => h1⟩
        simp only [h3, if_false]
        refine ⟨fun m1 h1 => ?_, fun e h1 => by cases h1⟩
        cases h1
        refine ⟨_, rfl, h.modifyMeta_ne hq _ fun k => ⟨rfl, rfl⟩, ?_⟩
        obtain ⟨k, hk⟩ := hB
        refine ⟨k, ?_⟩
        rw [Mem.setLive, Mem.meta?_modifyMeta_ne]
        · exact hk
        · exact hq

theorem ss_free {P : St → Prop} {p : PPtr} (hp : FreeArgStr' sb p) :
    SS sb o P Eq (LHeap.access ‹Who› (.free .malloc p) : M Unit) (LHeap.access ‹Who› (.free .malloc p)) := by
  simp only [access_mem, memAccess_free]
  exact SS.memWrite_mem fun m m' h hB => h.free hB hp

theorem ss_freeRest {P : St → Prop} (dc : Decl) (nr : Bool) {p : PPtr} (hp : FreeArgStr' sb p) :
    SS sb o P Eq (FreeRest dc nr p) (FreeRest dc nr p) := by
  unfold FreeRest
  refine SS.bind' (Rv := Eq) ?_ fun w w' hw => ?_
  · cases p with
    | val q =>
      by_cases hn : q = Ptr.null
      · subst hn; unfold Libc.freeGuard; simp only [ne_eq, not_true_eq_false, ite_false]
        exact SS.pure rfl
      · exact ss_freeGuard dc _ (hp.resolve_left hn) nr
    | _ => unfold Libc.freeGuard; exact SS.pure rfl
  subst hw
  refine SS.bind' (ss_free hp) fun _ _ _ => ?_
  refine SS.bind' (Rv := Eq) ?_ fun _ _ _ => ?_
  · split
    · split
      · exact SS.get_bind_rel (fun s s' hs => by rw [hs.rest]; rfl) fun _ _ => by
          split
          · exact SS.throw _
          · exact SS.pure rfl
      · exact SS.pure rfl
    · exact SS.pure rfl
  · split
    · exact SS.bind' (Rv := Eq) (SS.throw _) fun _ _ _ => SS.pure rfl
    · exact SS.pure rfl
theorem resolveP_free {sb : BlockId} {p : PPtr} (hp : FreeArgStr sb p) :
    (p.resolveP 0 : M PPtr) = pure p := by
  cases p with
  | val q => simp [PPtr.resolveP, PPtr.resolveR]
  | poison => simp [PPtr.resolveP, PPtr.resolveR]
  | noprov a r sl st =>
    simp only [FreeArgStr] at hp
    subst hp
    simp [PPtr.resolveP, PPtr.resolveR, Mem.noprovAccess]

theorem freeChecked_eq (dc : Decl) (nr : Bool) (p : PPtr) :
    (Libc.freeChecked dc .malloc p nr : M Unit) = (do
      let p ← p.resolveP 0
      let k ← p.fixedR
      FreeRest dc nr (Libc.deallocArg k p)) := rfl

theorem freeArgStr'_dealloc {p : PPtr} (hp : FreeArgStr sb p) (k : Option Fixed) :
    FreeArgStr' sb (Libc.deallocArg k p) := by
  cases p with
  | val q =>
    simp only [Libc.deallocArg_val]
    split
    · exact Or.inl rfl
    · exact Or.inr hp
  | noprov a r sl st => exact hp
  | poison => trivial

theorem ss_freeChecked {P : St → Prop} (dc : Decl) (nr : Bool) {p : PPtr} (hp : FreeArgStr sb p) :
    SS sb o P Eq (Libc.freeChecked dc .malloc p nr : M Unit) (Libc.freeChecked dc .malloc p nr) := by
  rw [freeChecked_eq, resolveP_free hp]
  simp only [pure_bind]
  refine SS.bind' (Rv := Eq) ?_ fun k k' hk => ?_
  · cases p with
    | val q =>
      simp only [PPtr.fixedR, access_mem, memAccess_fixedOf]
      exact SS.memRead_mem fun m m' h _ => by rw [h.fixedOf_ne hp]
    | _ => exact SS.pure rfl
  · subst hk; exact ss_freeRest dc nr (freeArgStr'_dealloc hp k)

/-- A `prelude` output that comes out a pointer is the input pointer or poison. -/
def PtrKeep (v a : Val) : Prop := ∀ p, a = .ptr p → p = .poison ∨ v = .ptr p

theorem retsSame_applyLeaf_empty_ptr (v : Val) :
    RetsSame (PtrKeep v) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int]; exact RetsSame.pure fun _ h => Or.inr h
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    intro o s l a s1 hr
    rw [run_memRead] at hr; cases hr
    refine ⟨fun q h => ?_, rfl⟩
    split at h <;> cases h
    · exact Or.inr rfl
    · exact Or.inl rfl
  | _ => exact RetsSame.pure fun _ h => Or.inr h

theorem retsSame_checkAttrs_empty_ptr (what : String) (v : Val) :
    RetsSame (PtrKeep v) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine RetsSame.bind (Q := fun _ => True)
      (RetsSame.mono (retsSame_mapM_head (fun a => retsSame_applyLeaf_empty_ptr a) vs) fun _ _ => trivial)
      fun _ _ => RetsSame.pure fun _ h => by cases h
  | _ => unfold ValMd.applyPoison; exact retsSame_applyLeaf_empty_ptr _

/-- **A run of `Libc.prelude` that returns** (no parameter attributes) keeps the state, and a
pointer it returns first is `e.args`'s first argument or poison (`prelude_run_ok`'s pointer form). -/
theorem prelude_run_ok_ptr (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (hp : ∀ a ∈ dc.paramAttrs, a = {})
    {s t : St} {l : List Event} {args : List Val}
    (h : (Libc.prelude f e dc : M (List Val)).run o s = .ret l (.ok args, t)) :
    t = s ∧ ∀ b, args.head? = some b → ∃ v, e.args.head? = some v ∧ PtrKeep v b := by
  have H : RetsSame (fun r => ∀ b, r.head? = some b → ∃ v, e.args.head? = some v ∧ PtrKeep v b)
      (Libc.prelude f e dc : M (List Val)) := by
    unfold Libc.prelude
    rw [Equiv.Ops.HeapSite.checkArgs_empty _ _ hp]
    refine RetsSame.bind (retsSame_mapM_head (R := fun x b => PtrKeep x.1 b)
      (fun x => retsSame_checkAttrs_empty_ptr _ x.1) _) fun args hargs => ?_
    have hh : ∀ b, args.head? = some b → ∃ v, e.args.head? = some v ∧ PtrKeep v b := by
      intro b hb
      obtain ⟨⟨v, i⟩, h1, h2⟩ := hargs b hb
      refine ⟨v, ?_, h2⟩
      cases ha : e.args with
      | nil => rw [ha] at h1; cases h1
      | cons w ws => rw [ha, List.zipIdx_cons] at h1; cases h1; rfl
    dsimp only
    repeat' (first
      | exact RetsSame.pure hh
      | exact RetsSame.throw _
      | exact MemFree.pure _
      | exact MemFree.throw _
      | (refine MemFree.get_bind (fun _ _ => rfl) fun _ => ?_)
      | (refine MemFree.forIn _ (fun _ _ => ?_) _ _)
      | (refine MemFree.bind ?_ fun _ => ?_)
      | (refine RetsSame.bind (Q := fun _ => True) retsSame_get fun _ _ => ?_)
      | (refine RetsSame.bind (Q := fun _ => True) (retsSame_of_memFree ?_) fun _ _ => ?_)
      | split)
  obtain ⟨h1, h2⟩ := H o s l args t h
  exact ⟨h2, h1⟩

theorem asPtr_run_ok {v : Val} {p : PPtr} {l : List Event} {t t' : St}
    (h : (Val.asPtr v : M PPtr).run o t = .ret l (.ok p, t')) : v = .ptr p ∧ t' = t := by
  cases v with
  | ptr q => rw [Val.asPtr_ptr] at h; cases h; exact ⟨rfl, rfl⟩
  | _ => cases h

/-- **The `free` built-in's body** (`Libc.exec`, i.e. `execAlloc`) with `prelude`'s arguments
`args`, when `e`'s pointer argument is `FreeArgStr`. -/
theorem ss_execFree {m : Module} (e : EnvFrame) (dc : Decl) (args : List Val) (t : St)
    (hargs : ∀ b, args.head? = some b → ∃ v, e.args.head? = some v ∧ PtrKeep v b)
    (hA : ∀ p, e.args.head? = some (.ptr p) → FreeArgStr sb p) :
    SS sb o (· = t) Eq (Libc.exec {} m .free e dc args : M Libc.Res) (Libc.exec {} m .free e dc args) := by
  show SS sb o (· = t) Eq (Libc.execAlloc {} .free e dc args : M Libc.Res) (Libc.execAlloc {} .free e dc args)
  unfold Libc.execAlloc
  split
  all_goals first | (exfalso; simp_all; done) | exact SS.throw _ | skip
  rename_i a _
  refine SS.bind_run (SS.of_memFree (MemFree.asPtr _)) fun p l1 t1 h1 => ?_
  obtain ⟨rfl, rfl⟩ := asPtr_run_ok h1
  obtain ⟨v, hv, hk⟩ := hargs _ rfl
  have hp : FreeArgStr sb p := by
    rcases hk p rfl with rfl | rfl
    · trivial
    · exact hA p hv
  exact SS.bind' (ss_freeChecked dc _ hp) fun _ _ _ => SS.pure rfl

/-- **`envStep` at an acting `free` frame** from the `"todo"` state `s`, when the frame's pointer
argument is `FreeArgStr` (`FreeStrHyp`'s, at `s`). -/
theorem ss_envStep_free (m : Module) (e : EnvFrame) (dc : Decl) (s : St) (hx : e.exit = none)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hp : ∀ a ∈ dc.paramAttrs, a = {})
    (hA : ∀ p, e.args.head? = some (.ptr p) → FreeArgStr sb p) :
    SS sb o (· = s) Eq (envStep {} m e : M StepRes) (envStep {} m e) := by
  have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
  have hr : m.replaces? .free = none := rfl
  unfold envStep
  simp only [hx, hD, hb, hr, pure_bind]
  split
  · exact SS.pure rfl
  refine SS.bind_run (SS.prelude .free e dc hp) fun args l1 t1 h1 => ?_
  obtain ⟨rfl, hargs⟩ := prelude_run_ok_ptr _ _ _ hp h1
  refine SS.get_bind_eq (fun _ _ => rfl) fun s0 hs0 => ?_
  subst hs0
  refine SS.bind' (SS.withLimits e _ (SS.of_eq fun t _ => ?_)) fun r r' h => ?_
  · exact ss_execFree e dc args t hargs hA
  · subst h
    cases r with
    | ret v =>
      refine SS.bind' (SS.builtinResult e dc args v hp) fun a b (h : a = b) => ?_
      subst h
      exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
    | exit c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.beginExit e _
    | trap => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.throw _
    | hang => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl
    | next c => exact SS.bind' (SS.pending _ _ _ _ _) fun _ _ _ => SS.pure rfl


/-- **The `free` arm of `.alloc`**: `EnvArmStrStmt "free"`, from `FreeStrHyp` (`ss_envStep_free`);
the declaration is the built-in `free` with no parameter attributes (`freeDecl_of_inF6`). -/
theorem envArmStr_free : EnvArmStrStmt "free" := by
  intro p m f fn hp hc _ _ _ _ l s1 _ x _ hA e st dc hx1 hx hd hn
  obtain ⟨hb, hpa⟩ := freeDecl_of_inF6 hp hc hd hn
  letI : Who := Who.main
  exact ss_envStep_free m e dc x.2 hx hd hb hpa (hA.free e st dc hx1 hx hd hn)

/-- **`StepStrOn .alloc`**, every arm proved (`allocStrOf_of_free envArmStr_free`). -/
theorem allocStrOf : AllocStrOfStmt := allocStrOf_of_free envArmStr_free

/-! ### Rule 6

*Instance.* `dangle_load.ll` (F6 corpus) declares `free`; its declaration meets `freeDecl_of_inF6`'s
premises, so `ss_envStep_free`'s `hb`/`hp` hold there (`free_decl_dangle_load`). Every argument
shape `FreeArgStr` admits is met: a pointer with provenance off `sb`, `free(NULL)` written as an
integer, and poison (`freeArgStr_examples`).

*Mutations.* A pointer into the string block itself, and a pointer without provenance at a
nonzero address, are rejected (`not_freeArgStr_sb`, `not_freeArgStr_noprov`): on those `free` reads
or changes `sb`'s metadata, where the two sides differ. -/

theorem free_decl_dangle_load :
    ∃ dc : Decl, Equiv.Whole.F6Corpus.dangle_loadM.decls[1]? = some dc ∧ dc.name = "free" ∧
      dc.builtin? = some .free ∧ ∀ a ∈ dc.paramAttrs, a = ({} : ParamAttrs) := by
  have hd : Equiv.Whole.F6Corpus.dangle_loadM.decls[1]? =
      some Equiv.Whole.F6Corpus.dangle_loadM.decls[1] :=
    Array.getElem?_eq_getElem (by decide)
  have hn : Equiv.Whole.F6Corpus.dangle_loadM.decls[1].name = "free" := by
    rfl
  exact ⟨_, hd, hn, freeDecl_of_inF6 (d := 1) Equiv.Whole.F6Corpus.inF6_dangle_load
    Equiv.Whole.F6Corpus.corrP_dangle_load hd hn⟩

theorem freeArgStr_examples (sb : BlockId) :
    FreeArgStr sb (.val ⟨sb + 1, 0, []⟩) ∧ FreeArgStr sb (.noprov 0) ∧ FreeArgStr sb .poison :=
  ⟨by simp [FreeArgStr], rfl, trivial⟩

theorem not_freeArgStr_sb (sb : BlockId) : ¬ FreeArgStr sb (.val ⟨sb, 0, []⟩) := by
  simp [FreeArgStr]

theorem not_freeArgStr_noprov (sb : BlockId) : ¬ FreeArgStr sb (.noprov 8) := by
  simp [FreeArgStr]

end Equiv.Whole.ArgvStrEq
