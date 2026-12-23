import LLVM2Lean.IR.Own.WriterPair

/-!
# Exact `noalias` through the access policy

Under the exact `noalias` check (`SemCfg.exact`, `noaliasExact`), entering a function gives each
`noalias` parameter a shadow with a ledger of the bytes of its block accessed through the
parameter and not; every access the policy admits updates the ledgers (`StG.accessAt`), and an
access that would leave a byte of the block modified and accessed both through the parameter and
not is UB (`LangRef c46feed:1511-1520`). The access policy (`IR/Own/Policy.lean`) answers both:

* **the verdict through the callee's own shadows** (`polPass_of_admitsPtr`): an access the
  activations admit (`StG.admitsPtr`) passes the policy to the state with the ledgers updated and,
  for a write, the bytes noted (`StG.accessAt`). Through a rooted parameter whose ledger stays
  within `NoAliasBits.based` (`ArgNA`), every access of the parameter's block passes, and the state
  after it keeps `ArgNA` of every parameter (`ArgNA.accessAt`) and the state inside the call
  (`InCallG.accessAt`): only the top activation changes;
* **a two-array writer's invariant under exact `noalias`** (`WriterInvNA`, the exact form of
  `WriterInvN`): the blocks' records kept, the reads through the source and the writes through the
  destination admitted by their own ledgers. Its verdicts (`.polR`, `.polW`), its owned stores
  (`.keep`), and **the rooted entry at `noaliasExact`** (`WriterInvNA.enter`: every ledger empty at
  entry, the two parameters in different blocks);
* **a refutation when the policy refuses an access** (`PolRefuses`, `PolRefAt`): the policy's
  answer is UB. Its check is UB, the outcome assertion at that reason and the owned frame as they
  were (`ltripleL_checkInstEffect_refused`, the walk's form at a literal store
  `ltripleL_checkStore_refused`). A live activation's ledger that refuses the access gives it
  (`polRefuses_of_naRefuses`): the native form of `checkEffect_ub_of_naRefuses`. Never less UB
  than LangRef: the refusal is the semantics' own answer, read off its run.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## The verdict through the callee's own shadows -/

section
variable {w : Who}

/-- **An access the activations admit passes the policy** (`StG.admitsPtr`, off the fast path):
to the state with the ledgers updated and a write noted (`StG.accessAt`), nothing masked and, for a
read, no unmarked `initializes` byte read. -/
theorem polPass_of_admitsPtr {Φ : St → Prop} {s : St} {q : Ptr} {n : Nat} {write : Bool}
    (hA : s.accessFree = false) (h : s.admitsPtr q n write = true)
    (hΦ : Φ (s.accessAt q n write)) : PolPass Φ s q n write := by
  have hr := checkEffect_admitsPtr_run hA h Orc.zero
  have hc := hr
  rw [checkEffect_eq_policy, run_policyStepObs] at hc
  dsimp only [LReq.blk, ptrBlk] at hc
  revert hc
  cases hp : pol (polA.get s) (s.mem.fixedOf q.blk) (.access (.val q) n write) with
  | error e => intro hc; cases hc
  | ok pd =>
    obtain ⟨p', d⟩ := pd
    intro hc
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, true_and] at hc
    obtain ⟨rfl, hs⟩ := hc
    refine ⟨p', [], hp, fun hw => ⟨rfl, ?_⟩, by rw [hs]; exact hΦ⟩
    subst hw
    exact (unmarkedInits_eq s (.val q) n).symm.trans (unmarkedInits_of_run_nil hr)

theorem accessVia_single (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    s.accessVia #[.ptr (.val q)] 0 n w = s.accessAt q n w := rfl

/-- **An access through a rooted parameter keeps the state inside the call**: its ledger step
changes the top activation alone (`ArgNA.accessVia_tail`). -/
theorem InCallG.accessAt {f : FnId} {s₀ s : St} (h : InCallG f s₀ s) {j : Nat} {w : Bool}
    {p : Ptr} (hn : ArgNA j w p s) {q : Ptr} (hb : q.blk = p.blk) (n : Nat) :
    InCallG f s₀ (s.accessAt q n w) :=
  h.of_acts_tail (St.mem_accessAt s q n w) (St.active_accessAt s q n w)
    (St.tagged_accessAt s q n w) (St.nextAct_accessAt s q n w)
    (by rw [← accessVia_single]; exact hn.accessVia_tail rfl hb n)

/-- **An access through parameter `j`'s pointer keeps `ArgNA` of every parameter**
(`ArgNA.accessVia` at the pointer itself). -/
theorem ArgNA.accessAt {i : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgNA i w p s)
    {j : Nat} {w' : Bool} {p' : Ptr} (h' : ArgNA j w' p' s) {q : Ptr} (hq : q.tags = p'.tags)
    (hb : q.blk = p'.blk) (n : Nat) : ArgNA i w p (s.accessAt q n w') := by
  rw [← accessVia_single]; exact h.accessVia h' rfl hq hb n

/-- **An access through a rooted parameter within its ledger passes the policy**, to a state
where every parameter's `ArgNA` holds again (`polPass_of_admitsPtr`, `ArgNA.admitsPtr`). -/
theorem ArgNA.polPass {j : Nat} {w : Bool} {p : Ptr} {s : St} (h : ArgNA j w p s)
    {Φ : St → Prop} {q : Ptr} (hq : q.tags = p.tags) (hb : q.blk = p.blk) (n : Nat)
    (hΦ : Φ (s.accessAt q n w)) (hen : s.errnoAt q.blk = false := by errno_free) :
    PolPass Φ s q n w :=
  polPass_of_admitsPtr (St.accessFree_of_tagged h.1) (h.admitsPtr hq hb n hen) hΦ

end

/-! ## A two-array writer under exact `noalias` -/

section
variable [Who]

/-- **A two-array writer's invariant inside its call under exact `noalias`**: inside the call of
`g` from `s₀` with the caller's blocks kept (`InCallG`), the reads through `q` (parameter `j`) and
the writes through `d` (parameter `i`) admitted by the top activation, each ledger within
`NoAliasBits.based` (`ArgNA`). The exact form of `WriterInvN`. -/
structure WriterInvNA (g : FnId) (s₀ : St) (i : Nat) (d : Ptr) (j : Nat) (q : Ptr) (s : St) :
    Prop where
  inG : InCallG g s₀ s
  rd : ArgNA j false q s
  wr : ArgNA i true d s

end

section
variable {w : Who}
variable {g : FnId} {s₀ : St} {i j : Nat} {d q : Ptr} {s : St}

theorem WriterInvNA.top (h : WriterInvNA g s₀ i d j q s) : TopFrameEmpty s.mem := h.inG.frame

/-- An access through a rooted parameter within its ledger keeps the invariant. -/
theorem WriterInvNA.access (h : WriterInvNA g s₀ i d j q s) {k : Nat} {w' : Bool} {p' : Ptr}
    (h' : ArgNA k w' p' s) {r : Ptr} (hr : r.tags = p'.tags) (hb : r.blk = p'.blk) (n : Nat) :
    WriterInvNA g s₀ i d j q (s.accessAt r n w') :=
  ⟨h.inG.accessAt h' hb n, ArgNA.accessAt h.rd h' hr hb n, ArgNA.accessAt h.wr h' hr hb n⟩

/-- The loads through the rooted `q` pass the policy, their ledger updated, to a state where the
invariant holds again. -/
theorem WriterInvNA.polR (h : WriterInvNA g s₀ i d j q s) (k n : Nat)
    (hen : s.errnoAt q.blk = false := by errno_free) :
    PolPass (WriterInvNA g s₀ i d j q) s (q.add k) n false :=
  ArgNA.polPass (q := q.add k) h.rd rfl rfl n (h.access (r := q.add k) h.rd rfl rfl n) hen

/-- The stores through the rooted `d` pass the policy, their ledger updated and noted, to a state
where the invariant holds again. -/
theorem WriterInvNA.polW (h : WriterInvNA g s₀ i d j q s) (k n : Nat)
    (hen : s.errnoAt d.blk = false := by errno_free) :
    PolPass (WriterInvNA g s₀ i d j q) s (d.add k) n true :=
  ArgNA.polPass (q := d.add k) h.wr rfl rfl n (h.access (r := d.add k) h.wr rfl rfl n) hen

/-- The caller's guards hold inside the call. -/
theorem WriterInvNA.kept {m₀ : Mem} (h : WriterInvNA g s₀ i d j q s)
    (hK₀ : GuardsKept m₀ s₀.mem) : GuardsKept m₀ s.mem :=
  hK₀.trans (.of_blocks h.inG.blocks)

/-- Room to element `k` of a guarded `i32` array inside the call (`getelementptr`). -/
theorem WriterInvNA.room32 {m₀ : Mem} {p : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : WriterInvNA g s₀ i d j q s) (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 32 p al L acc)
    {k : BitVec 64} (hk : k.toNat < L) : Room s.mem p (k.toNat * 4) :=
  (h.kept hK₀).room (hA.room (Nat.mul_le_mul_right _ (Nat.le_of_lt hk)))

/-- An owned store keeps the invariant: it keeps the global part. -/
theorem WriterInvNA.keep (g : FnId) (s₀ : St) (i : Nat) (d : Ptr) (j : Nat) (q : Ptr) :
    ∀ s m, WriterInvNA g s₀ i d j q s → glob m = glob (stL.get s) →
      WriterInvNA g s₀ i d j q (stL.set m s) :=
  fun _ _ h hg =>
    have hb := congrArg Glob.blocks hg
    ⟨h.inG.of_glob hg, h.rd.congr rfl rfl (kind_of_globBlocks hb _),
      h.wr.congr rfl rfl (kind_of_globBlocks hb _)⟩

/-- **The rooted entry at `noaliasExact`**: entering with roots from a caller whose activations
let the write through `dc` and the read through `qc` pass (`StG.CallerPasses`), the body's
pointers `d` and `q` rooted at parameters `i` and `j` over the caller's pruned roots, and the
entered activation admitting each through its own parameter with its ledger empty
(`Act.admitsArgNA`: `root_simp [Act.admitsArgNA, naWithin, …]` with the blocks' inequality decides
it at `SemCfg.exact`), give the invariant. -/
theorem WriterInvNA.enter {cfg : SemCfg} {fn : Func} {site : FnAttrs} {args : List Val}
    {s : St} (he : EnteredR cfg g fn site args s₀ s) (hm : s.mem.blocks = s₀.mem.blocks)
    {dc qc : Ptr} (hcd : s₀.CallerPasses dc true) (hcq : s₀.CallerPasses qc false)
    {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {kd kq : Keep}
    (hdt : d.tags = .arg s₀.nextAct i kd :: (dc.pruneRoots acts).tags) (hdb : d.blk = dc.blk)
    (hqt : q.tags = .arg s₀.nextAct j kq :: (qc.pruneRoots acts).tags) (hqb : q.blk = qc.blk)
    (hd : (rootAct cfg fn site args s₀).admitsArgNA i d.blk true = true)
    (hq : (rootAct cfg fn site args s₀).admitsArgNA j q.blk false = true) :
    WriterInvNA g s₀ i d j q s :=
  ⟨InCallG.enter he hm, ArgNA.ofEntered he hcq hacts hqt hqb hq,
    ArgNA.ofEntered he hcd hacts hdt hdb hd⟩

end

/-! ## A refutation: the policy refuses an access -/

section
variable [Who]

/-- **The policy refuses an access, UB**: at the policy state of `s` and the fixed fields of `q`'s
block, the access of `n` bytes through `q` (a write when `write`) is UB for some reason; for a read,
also with the rights `none` read as `read` (`PolSt.relaxNone`), since a read that only such a right
forbids is `unsupported`, deferred (`checkRead`). Off the fast path only: the fast path passes every
access (`pol_access_free`). -/
def PolRefuses (s : St) (q : Ptr) (n : Nat) (write : Bool) : Prop :=
  (∃ why, pol (polA.get s) (s.mem.fixedOf q.blk) (.access (.val q) n write) = .error (.ub why)) ∧
    (write = false → ∃ why, pol (polA.get s).relaxNone (s.mem.fixedOf q.blk)
      (.access (.val q) n false) = .error (.ub why))

/-- **The policy's refusal of the plain access of an instruction**: `i` is a plain `load` or
`store` through the local at level `lvl`, which holds `.ptr (.val q)`, and the policy refuses the
access (`PolRefuses`). `False` for any other instruction. -/
@[lvcgen_unfold] def PolRefAt (s : St) (ρ : Env) (i : Inst) : Prop :=
  match plainAcc i with
  | some (.loc lvl, n, write) => ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolRefuses s q n write
  | _ => False

end

section
variable {w : Who}

/-- **The check of a plain access the policy refuses, run**: UB, the state as it was. -/
theorem checkInstEffect_run_refused {ρ : Env} {i : Inst} {p : Opd} {n : Nat} {write : Bool}
    (hi : plainAcc i = some (p, n, write)) {q : Ptr}
    (hq : (p.eval ρ : M Val) = pure (.ptr (.val q))) {s : St} (h : PolRefuses s q n write)
    (o : Orc) :
    ∃ why, (checkInstEffect ρ i : M (List Nat × Option InitPz)).run o s =
      .ret [] (.error (.ub why), s) := by
  obtain ⟨⟨why, hp⟩, hrx⟩ := h
  unfold plainAcc at hi
  split at hi
  · rename_i t _ _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    simp only [checkInstEffect, hq, pure_bind, Val.asPtr_ptr, PPtr.resolveR_val]
    rw [M.run_get_bind]
    cases hA : s.accessFree with
    | true => rw [pol_access_free (p := polA.get s) hA] at hp; cases hp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [checkRead_eq_policy, run_policyStepObs]
      dsimp only [LReq.blk, ptrBlk]
      obtain ⟨why', hp'⟩ := hrx rfl
      refine ⟨why', ?_⟩
      have hrd : pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) t.storeSize) =
          .error (.ub why') := by
        show (readAccessAt _ _ _ _).map _ = _
        rw [readAccessAt_of_errors (why := why) hp hp']
        rfl
      rw [hrd]
  · rename_i t _ _ _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    simp only [checkInstEffect, hq, pure_bind, Val.asPtr_ptr, PPtr.resolveR_val]
    rw [M.run_get_bind]
    cases hA : s.accessFree with
    | true => rw [pol_access_free (p := polA.get s) hA] at hp; cases hp
    | false =>
      refine ⟨why, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine checkWrite_run_error ?_
      rw [checkEffect_eq_policy, run_policyStepObs]
      dsimp only [LReq.blk, ptrBlk]
      rw [hp]
  · cases hi

/-- **The effect check of a plain access the policy refuses**: UB at some reason, the outcome
assertion `QE` holding there of the owned frame `F` (`hQE`), the state as it was; no normal
return. The refutation form of `ltripleL_checkInstEffect_pol`. -/
theorem ltripleL_checkInstEffect_refused (ρ : Env) (i : Inst) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hQE : ∀ why s h r, F r → QE (.ub why) s h r) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => PolRefAt s ρ i ∧ F r) (fun _ _ _ _ _ => False) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  have hP := own_elim hown fun _ h => (sep_elim_right h fun _ h' => h'.1)
  unfold PolRefAt at hP
  split at hP
  · rename_i hpa
    obtain ⟨q, hρ, hq⟩ := hP
    obtain ⟨why, hr⟩ := checkInstEffect_run_refused hpa (Opd.eval_loc hρ) hq o
    rw [wp_eq, hr]
    show Wf (stL.get s) ∧ own (R ∗ QE (.ub why) s (hi ++ [])) (stL.get s)
    rw [List.append_nil]
    exact ⟨hwf, own_mono (sep_mono fun r h => hQE why s hi r h.2) hown⟩
  · exact hP.elim

/-- **A plain `store`'s effect check the policy refuses** (`llvm_lvcgen`'s form at a literal
`store` through local `lvl`). -/
theorem ltripleL_checkStore_refused (ρ : Env) (t : Ty) (v : Opd) (lvl al : Nat)
    (sp : AccSpace) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hQE : ∀ why s h r, F r → QE (.ub why) s h r) :
    LTriple stL (checkInstEffect ρ (.store t v (.loc lvl) al false none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ r => (∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolRefuses s q t.storeSize true) ∧
        F r)
      (fun _ _ _ _ _ => False) QE D :=
  ltripleL_checkInstEffect_refused ρ _ F QE D hQE

/-- **A live activation's `noalias` ledger that refuses the access** (`ParamShadow.naRefuses`),
the pointer's roots live and its block existing, off the fast path: the policy refuses it, UB
(`checkEffect_ub_of_naRefuses`, LangRef's `noalias`). -/
theorem polRefuses_of_naRefuses {s : St} (hA : s.accessFree = false) {q : Ptr}
    (hlive : q.tags.all (Root.live s.acts) = true) {k : BlockMeta}
    (hk : s.mem.meta? q.blk = some k) (n : Nat) (write : Bool) {c : Act} (hc : c ∈ s.acts)
    (hb : c.params.any (ParamShadow.naRefuses c.id q.tags q.blk q.off.toNat n write) = true)
    (hen : s.errnoAt q.blk = false := by errno_free) :
    PolRefuses s q n write := by
  have hpol : ∀ (t : St) (w : Bool), (∃ why, (checkEffect (.val q) n w).run Orc.zero t =
      .ret [] (.error (.ub why), t)) →
      ∃ why, pol (polA.get t) (t.mem.fixedOf q.blk) (.access (.val q) n w) = .error (.ub why) := by
    intro t w ⟨why, hr⟩
    rw [checkEffect_eq_policy, run_policyStepObs] at hr
    dsimp only [LReq.blk, ptrBlk] at hr
    revert hr
    cases hp : pol (polA.get t) (t.mem.fixedOf q.blk) (.access (.val q) n w) with
    | ok pd => intro hr; obtain ⟨p', d⟩ := pd; cases hr
    | error e =>
      intro hr
      simp at hr
      subst hr
      exact ⟨why, rfl⟩
  refine ⟨hpol s write (checkEffect_ub_of_naRefuses hA hlive hk hen n write Orc.zero hc hb), ?_⟩
  intro hw
  subst hw
  have hc' : c.relaxNone ∈ s.relaxNone.acts := by
    simp only [StG.relaxNone, St.acts_setActs]; exact List.mem_map_of_mem hc
  exact hpol s.relaxNone false (checkEffect_ub_of_naRefuses (s := s.relaxNone)
    (by rw [St.accessFree_relaxNone]; exact hA) (Root.live_relaxNone hlive) hk hen n false Orc.zero
    hc' hb)

end

end LLVM2Lean.IR.Own
