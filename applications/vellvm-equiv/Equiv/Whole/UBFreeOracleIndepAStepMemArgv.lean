import Equiv.Whole.UBFreeOracleIndepAStepMemAcc
import Equiv.Whole.UBFreeOracleIndepBM4

/-!
# Oracle independence (A): the argv blocks of a run

Proof of `ArgvStartStmt`
(`UBFreeOracleIndepAStepMemAcc`), as stated there: one `A` serves every oracle.

If no oracle's set-up returns a call target, `ArgvBlocks m f args A` holds vacuously for any `A`.
Otherwise pick one such oracle `o₀` and take its `A` from (B)'s `setup_memJ`. At any other oracle
`o` with a returning set-up, (B)'s `setup_ren o₀ o` gives the same call target and a renamed final
state (`StRen`). So `MemJ4 A` carries over (`MemJ4.of_ren`, with placement from `setup_memJ` at
`o`), the table is the same (`StRen.addrs_eq`), and the arguments are the same.

`A` is cut down to its blocks below `o₀`'s final block count (`memJ4_filter`: above the count a
well-formed memory holds no byte), which gives `ArgvBlocks`' bound conjunct; the count is the same
at every oracle (`AddrRen.size`).

this file adds no statement (`ArgvStartStmt` is stated in `UBFreeOracleIndepAStepMemAcc`).
Status: 0 sorry; `argvStart` uses only `[propext, Classical.choice, Quot.sound]`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAMemJ
set_option autoImplicit false

/-- Avoiding `A` implies avoiding any sublist of `A`. -/
theorem vAvoid_of_subset {A A' : List BlockId} (hs : ∀ b ∈ A', b ∈ A) {v : Val} (h : VAvoid A v) :
    VAvoid A' v := by
  induction h with
  | int w v => exact .int w v
  | ptr p hp =>
    exact .ptr p ⟨fun q hq hm => hp.1 q hq (hs _ hm), hp.2⟩
  | byte bs => exact .byte bs
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
  | unit => exact .unit

/-- An address table avoiding `A` avoids any sublist of `A`. -/
theorem addrsA_of_subset {A A' : List BlockId} (hs : ∀ b ∈ A', b ∈ A) {a : Addrs} (h : AddrsA A a) :
    AddrsA A' a :=
  ⟨fun hm => h.null (hs _ hm), fun p hp hm => h.globals p hp (hs _ hm),
    fun p hp hm => h.funcs p hp (hs _ hm), fun p hp hm => h.decls p hp (hs _ hm),
    fun e he hm => h.blocks e he (hs _ hm)⟩

/-- A block id at or above a well-formed memory's block count holds no byte: `byteAt` is
`poison` there. -/
theorem notFrag_of_ge {mm : Mem} (hw : mm.Wf) {b : BlockId} (hb : mm.blocks.size ≤ b) (o : Nat) :
    NotFrag (mm.byteAt b o) := by
  have hn : (b, o) ∉ mm.contents := by
    intro hm
    obtain ⟨k, hk, -⟩ := hw.contents b o hm
    simp only [Mem.meta?, Array.getElem?_eq_none hb] at hk
    cases hk
  simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_fallback hn]
  trivial

/-- `MemJ4` over `A`'s allocated part, at a well-formed memory. -/
theorem memJ4_filter {A : List BlockId} {mm : Mem} (hw : mm.Wf) (hJ : MemJ4 A mm) :
    MemJ4 (A.filter (· < mm.blocks.size)) mm where
  placed := hJ.placed
  noFrag b hb o := by
    by_cases hA : b ∈ A
    · have hge : mm.blocks.size ≤ b := by
        refine Nat.le_of_not_lt fun hlt => hb ?_
        exact List.mem_filter.2 ⟨hA, decide_eq_true hlt⟩
      exact notFrag_of_ge hw hge o
    · exact hJ.noFrag b hA o

open LLVM2Lean.IR.CallKept in
/-- The set-up of `main` ends in a well-formed memory (at any oracle). -/
theorem wf_setup {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hst : startL m file = some (f, args)) {o : Orc} {l : List Event} {c : CallTarget} {s : St}
    (h : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) : s.mem.Wf := by
  obtain ⟨fn, ha⟩ := UBFreeOracleIndepAAux.startL_args hst
  have hk : KT Equiv.Ops.CSInv (mainSetupG m f args) (fun _ s => s.mem.Wf) := by
    unfold mainSetupG
    refine KT.bind (R := fun _ => Equiv.Ops.CSInv)
      (Equiv.Ops.kt_initModule_copyStack (w := Who.main) m) fun _ => ?_
    exact ((@UBFreeOracleIndepAAux.kt_mainArgsL_wf Who.main _ _ _ ha).conseq
      (fun (s : St) h => h.1) fun _ _ h => h).bind fun _ => KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) ⟨Mem.Wf.empty, Equiv.Ops.CopyStack.empty⟩
  rw [h] at this
  exact this

/-- **`ArgvStartStmt`**: every run in the setting has argv blocks, one `A` for all oracles. -/
theorem argvStart : ArgvStartStmt := by
  intro p m file hs f args hst
  obtain ⟨fn, hfn, hname, ha⟩ := startL_inv hst
  have hb : InitsBlind m := initsBlind_of_inF4 hs.1 hs.2.2.1
  have hm : Equiv.Corr.InF4L m :=
    UBFreeOracleIndepAReachInit.inF4L_of_setting ⟨p, file, hs, hst, libOk_zero m file⟩
  by_cases h0 : ∃ (o : Orc) (l : List Event) (c : CallTarget) (s : St),
      (mainSetupG m f args).run o St.init = .ret l (.ok c, s)
  · obtain ⟨o₀, l₀, c₀, s₀, h₀⟩ := h0
    obtain ⟨A₀, hJ₀, hA₀, hargs₀⟩ := setup_memJ m f fn file args o₀ l₀ c₀ s₀ hm hfn ha h₀
    -- keep only `A₀`'s allocated blocks
    have hsub : ∀ b ∈ A₀.filter (· < s₀.mem.blocks.size), b ∈ A₀ := fun b hb =>
      (List.mem_filter.1 hb).1
    refine ⟨A₀.filter (· < s₀.mem.blocks.size), fun o l c s h => ?_⟩
    have hJf := memJ4_filter (wf_setup hst h₀) (UBFreeOracleIndepAMemJ.MemJ.memJ4 hJ₀)
    rcases setup_ren hb f (RS.mainArgsL ha) o₀ o h₀ with h1 | ⟨l', t', h1⟩ | ⟨r', t', h1, hr, ht⟩
    · cases h1
    · rw [h] at h1; cases h1
    · rw [h] at h1
      simp only [T.ret.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      cases hr
      obtain ⟨A', hJ', -, -⟩ := setup_memJ m f fn file args o _ _ _ hm hfn ha h
      have hk := (setup_code m f ha).run (o := o) (s := St.init) rfl
      rw [h] at hk
      refine ⟨MemJ4.of_ren ht.mem hJf hJ'.inv.placed, ht.addrs_eq ▸ addrsA_of_subset hsub hA₀,
        fun i v hv => ?_, fun b hb => ?_⟩
      · rcases hargs₀ i v hv with h2 | ⟨rfl, hty⟩
        · exact .inl (vAvoid_of_subset hsub h2)
        · exact .inr ⟨f, fn, hk.1, hfn, rfl, hname, by rw [hty]; rfl⟩
      · rw [← ht.mem.size]
        exact of_decide_eq_true (List.mem_filter.1 hb).2
  · exact ⟨[], fun o l c s h => absurd ⟨o, l, c, s, h⟩ h0⟩

end Equiv.Whole.UBFreeOracleIndepAStepMem
