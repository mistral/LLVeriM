import Equiv.Whole.StartLinkStepEnvKit
import Equiv.Whole.StartLinkFreePair
import Equiv.Whole.StartLinkRelPlaced

/-!
# `stepSim_stmt .env`, `free`: the step-level per-side facts

The lemmas `envCase_free` (`StartLinkStepEnvFree`) consumes, under the
address-free `MemRen` (option (4)). No new hypothesis: each fact is from the arm's own premises
(`FreeOff0U`, `Hyp`, `PairEB`, `StRen`), the kit's named statements (`ActsReachU_stmt`'s
`PlainActs`, `StartActPlain_stmt`), and the proved `Placed` facts (`placedU`, `placedL`).

* **(i) offset 0** (`free_off0`): a reached unlinked `free` frame with argument `.ptr (.val q)` has
  `q.off = 0` (`FreeOff0U`). The linked argument is `renPtr ren q`, with the same offset
  (`free_off0L`). So an interior pointer, whose `k.addr + off` may wrap to 0 on one side only,
  does not arise.
* **(ii) per-side `Placed`** (`placed_pair`): `placedU` on the unlinked run, `placedL` on the linked
  run. With (i), `StartLinkFreePair.deallocArg_keep` and `addrOf_ne_zero_of_placed` apply on each
  side by itself.
* **(iii) the `nofree` guard, paired** (`forbid_pair`). Definitions may be `nofree`, so
  `freeForbiddenVia` is not `false` in general (no named statement gives `NofreeYoung`). Instead its
  verdict is the same on both sides: with no parameter shadows (`PlainActs`), it is "some live
  activation is `nofree` and older than the block" (`freeForbiddenVia_noParams`). The linked
  activations are the renamed unlinked ones (marks by `ren`) plus the start activation, which is not
  `nofree`. `ren` is strictly monotone (`MemRen.ren_mono`), so `mark ≤ b ↔ ren mark ≤ ren b`, and
  the pushed built-in activation's mark is the block count, `ren`-related by `MemRen.next`. At `Mem`,
  `checkFree`'s other reads are constant: `freeRuleForbids_noParams` is `false`, `freeAgeUnknown` is
  `false` (`St.freeAgeUnknown_eq`), `HeapReg.freeNote` is `pure ()`. So `fnNofreeOnly` is the
  forbidden verdict (`fnNofreeOnly_noParams`), paired too (`fnNofreeOnly_pair`).

No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
namespace Equiv.Whole.StartLinkStepEnvFreeOff
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvArms
open Equiv.Whole.StartLinkStepEnvKit
open Equiv.Ops.HeapSite (PlainActs pushed)
set_option autoImplicit false

/-! ## (i) Offset 0 -/

/-- **(i) A reached unlinked `free` frame frees a pointer at offset 0** (`FreeOff0U`). -/
theorem free_off0 {m lm : Module} {file : String} {f : FnId} {args : M (List Val)} {o : Orc}
    (hF : FreeOff0U m lm file f args o) {e : EnvFrame} {st : List CallFrame} {s : St} {dc : Decl}
    {q : Ptr} (hx : ReachL m f args (oU m lm file o) (.exec (.env e) st, s))
    (hex : e.exit = none) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hargs : e.args = [.ptr (.val q)]) : q.off = 0 :=
  hF _ hx e st rfl hex dc hd (Equiv.Sim.HeapDeclF4.name_free hb) q (by simp [hargs])

/-- The linked argument, `renPtr ren q`, has the same offset. -/
theorem free_off0L {m lm : Module} {file : String} {f : FnId} {args : M (List Val)} {o : Orc}
    (hF : FreeOff0U m lm file f args o) {e : EnvFrame} {st : List CallFrame} {s : St} {dc : Decl}
    {q : Ptr} (hx : ReachL m f args (oU m lm file o) (.exec (.env e) st, s))
    (hex : e.exit = none) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hargs : e.args = [.ptr (.val q)]) (ren : BlockId → BlockId) : (renPtr ren q).off = 0 := by
  have h0 : q.off = 0 := free_off0 hF hx hex hd hb hargs
  exact h0

/-! ## (ii) Per-side `Placed` -/

/-- **(ii) Both memories are placed**, each from its own run (`placedU`, `placedL`). -/
theorem placed_pair {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    {xU xL : MCfg} (hP : PairEB m lm file f args o xU xL) :
    xU.2.mem.Placed ∧ xL.2.mem.Placed :=
  ⟨placedU m f args o (inSetting_of_hyp h hA) xU hP.1.1,
    placedL p m lm file o h.inF4 h.corr h.link xL hP.1.2⟩

/-! ## (iii) The `nofree` guard -/

theorem rootSetsIn_ne_nil (held : List (BlockId × List Root)) (rd : BlockId → Option BlockMeta)
    (q : Ptr) : rootSetsIn held rd q ≠ [] := by
  unfold rootSetsIn
  split
  · split
    · simp
    · next hs hne => simpa using hne
  · simp

/-- **The forbidden verdict without parameter shadows**: some live activation is `nofree` and was
entered after the block was made (`mark > b`). -/
theorem freeForbiddenVia_noParams (s : St) (b : BlockId) (q : Ptr)
    (hp : ∀ x ∈ s.acts, x.params = []) :
    s.freeForbiddenVia b (some q) = s.acts.any (fun x => x.nofree && !decide (x.mark ≤ b)) := by
  have hne : (StG.rootSets s q).map (fun T => some { q with tags := T }) ≠ [] := by
    simpa [StG.rootSets] using rootSetsIn_ne_nil s.envHeld (HeapReg.recsOf s.mem) q
  simp only [StG.freeForbiddenVia, StG.freeForbidden, HeapReg.foreignFree_mem, Bool.false_or]
  generalize (StG.rootSets s q).map (fun T => some { q with tags := T }) = vias at hne
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨v, -, hv⟩ := List.any_eq_true.1 hv
    simpa [Act.forbidsFree, Act.paramForbidsFree, hp x hx, Mem.since] using hv
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, hx, List.any_eq_true.2 ?_⟩
    obtain ⟨v, hv'⟩ := List.exists_mem_of_ne_nil vias hne
    exact ⟨v, hv', by simpa [Act.forbidsFree, Act.paramForbidsFree, hp x hx, Mem.since] using hv⟩

/-- Without parameter shadows no rule whose breach is UB forbids the free. -/
theorem freeRuleForbids_noParams (s : St) (b : BlockId) (via : Option Ptr)
    (hp : ∀ x ∈ s.acts, x.params = []) : s.freeRuleForbids b via = false := by
  simp only [StG.freeRuleForbids, HeapReg.foreignFree_mem, Bool.false_or, List.any_eq_false]
  intro x hx
  simp [Act.paramForbidsFree, hp x hx]

/-- Without parameter shadows, a forbidden free is one only a function's `nofree` forbids. -/
theorem fnNofreeOnly_noParams (s : St) (b : BlockId) (via : Option Ptr)
    (hp : ∀ x ∈ s.acts, x.params = []) : s.fnNofreeOnly b via = s.freeForbiddenVia b via := by
  simp [StG.fnNofreeOnly, freeRuleForbids_noParams s b via hp]

/-- The built-in's activation has no parameter shadows. -/
theorem pushed_noParams {s : St} (hp : ∀ x ∈ s.acts, x.params = []) (a : FnAttrs) :
    ∀ x ∈ (pushed a s).acts, x.params = [] := by
  intro x hx
  simp only [pushed, St.acts_setActs, List.mem_cons] at hx
  rcases hx with rfl | hx
  · rfl
  · exact hp x hx

theorem noParams_of_plain {acts : List Act} (h : PlainActs acts) : ∀ x ∈ acts, x.params = [] :=
  fun x hx => (h x hx).1

/-- **The linked activations have no parameter shadows**: the renamed unlinked ones and the start
activation (`StartActPlain_stmt`'s form). -/
theorem noParamsL_of_rel {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} (hS : StRen c k δ Z sf sU sL) (hPl : PlainActs sU.acts)
    (hsa : ∀ a ∈ sL.acts.getLast?, PlainActs [a] ∧ a.nofree = false) :
    ∀ x ∈ sL.acts, x.params = [] := by
  obtain ⟨sa, hsa'⟩ := hS.acts
  rw [hsa'] at hsa ⊢
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simp [renAct, (hPl y hy).1]
  · rw [List.mem_singleton] at hx; subst hx
    exact ((hsa x (by simp)).1 x (by simp)).1

/-- A strictly monotone renaming keeps `≤`. -/
theorem ren_le_iff {ren : BlockId → BlockId} (hm : ∀ a b, a < b → ren a < ren b) (a b : BlockId) :
    ren a ≤ ren b ↔ a ≤ b := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun h' => Nat.not_lt.2 h (hm _ _ h')
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact Nat.le_of_lt (hm _ _ h)
    · exact Nat.le_refl _

/-- **(iii) The `nofree` guard's verdict is the same on both sides**, at the states the guard reads
(the built-in's activation pushed, with the same attributes `a`). -/
theorem forbid_pair {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} (hS : StRen c k δ Z sf sU sL) (hPl : PlainActs sU.acts)
    (hsa : ∀ a ∈ sL.acts.getLast?, PlainActs [a] ∧ a.nofree = false) (a : FnAttrs) (q : Ptr) :
    (pushed a sL).freeForbiddenVia (renPtr c.ren q).blk (some (renPtr c.ren q)) =
      (pushed a sU).freeForbiddenVia q.blk (some q) := by
  have hpU := pushed_noParams (noParams_of_plain hPl) a
  have hpL := pushed_noParams (noParamsL_of_rel hS hPl hsa) a
  rw [freeForbiddenVia_noParams _ _ _ hpU, freeForbiddenVia_noParams _ _ _ hpL]
  have hle := ren_le_iff hS.mem.ren_mono
  obtain ⟨sa, hsa'⟩ := hS.acts
  have hsan : sa.nofree = false := (hsa sa (by rw [hsa']; simp)).2
  simp only [pushed, St.acts_setActs, List.any_cons, renPtr_blk]
  rw [hsa', List.any_append, List.any_map]
  have hmk : (a.envAct sL.mem.blocks.size).mark = c.ren (a.envAct sU.mem.blocks.size).mark := by
    simp [FnAttrs.envAct, FnAttrs.act, hS.mem.next]
  have h1 : ((a.envAct sL.mem.blocks.size).nofree && !decide ((a.envAct sL.mem.blocks.size).mark ≤
      c.ren q.blk)) = ((a.envAct sU.mem.blocks.size).nofree &&
        !decide ((a.envAct sU.mem.blocks.size).mark ≤ q.blk)) := by
    have hnf : (a.envAct sL.mem.blocks.size).nofree = (a.envAct sU.mem.blocks.size).nofree := rfl
    rw [hmk, hnf]; simp only [hle]
  have h2 : List.any sU.acts ((fun x => x.nofree && !decide (x.mark ≤ c.ren q.blk)) ∘ renAct c.ren) =
      List.any sU.acts (fun x => x.nofree && !decide (x.mark ≤ q.blk)) := by
    congr 1; funext x
    simp [renAct, hle]
  simp only [List.any_cons, List.any_nil, hsan, Bool.false_and, Bool.or_false]
  exact congr (congrArg (fun x y => x || y) h1) h2

/-- `fnNofreeOnly` (`freeGuard`'s result) is paired too. -/
theorem fnNofreeOnly_pair {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} (hS : StRen c k δ Z sf sU sL) (hPl : PlainActs sU.acts)
    (hsa : ∀ a ∈ sL.acts.getLast?, PlainActs [a] ∧ a.nofree = false) (a : FnAttrs) (q : Ptr) :
    (pushed a sL).fnNofreeOnly (renPtr c.ren q).blk (some (renPtr c.ren q)) =
      (pushed a sU).fnNofreeOnly q.blk (some q) := by
  rw [fnNofreeOnly_noParams _ _ _ (pushed_noParams (noParamsL_of_rel hS hPl hsa) a),
    fnNofreeOnly_noParams _ _ _ (pushed_noParams (noParams_of_plain hPl) a)]
  exact forbid_pair hS hPl hsa a q

end Equiv.Whole.StartLinkStepEnvFreeOff
