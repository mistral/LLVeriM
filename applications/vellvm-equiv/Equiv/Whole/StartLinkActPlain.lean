import Equiv.Whole.StartLinkActPlainDefs
import Equiv.Whole.StartLinkActPlainArms
import Equiv.Whole.StartLinkActPlainNF
import Equiv.Whole.StartLinkActPlainStart
import Equiv.Whole.StartLinkLinkedShape
import Equiv.Whole.UBFreeOracleIndepAEnvFacts

/-!
# `StartActPlain_stmt`: the walk and the assembly

Two walks along the linked `ReachL`:

* `free_reachLm`: `PF` and `FreeMS`'s frame facts (`PlainActsWalk.reachL_arms`, `pfArms_lm`,
  `StartLinkAFL.freeArms_lm`, the start from `accessFreeL_start`).
* `nfInv_of`: the `nofree` flags `NF s` (`NFInv`): no exit handler; at least as many
  activations as function frames (`depth`); the outermost flag is `false`; with no activation, a
  pending call is the start call and a running environment frame is in exit processing. Its steps
  read the named pieces of `StartLinkActPlainDefs` (`nfInv_of`), which are proved in their own
  files and are not premises of `startActPlain`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkActPlain
set_option autoImplicit false

open Equiv.Whole (ReachL)
open Equiv.Whole.StartLinkActPlainNF (NF NFStep)
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)

/-- Function frames of a machine state, the running one included. -/
def depth : MState CallTarget CallFrame Ret → Nat
  | .call _ st => fnCount st
  | .exec (.fn _) st => fnCount st + 1
  | .exec (.env _) st => fnCount st
  | .ret _ st => fnCount st

/-- With no activation: a pending call is the start call, a running environment frame is in exit
processing. -/
def NoActMS (lm : Module) : MState CallTarget CallFrame Ret → Prop
  | .call c _ => c.code = .fn (Start.startFn lm)
  | .exec (.env e) _ => e.exit ≠ none
  | .exec (.fn _) _ => False
  | .ret _ _ => True

/-- **The `nofree` invariant** of a linked configuration. -/
structure NFInv (lm : Module) (x : MCfg) : Prop where
  handlers : x.2.atexit.handlers = []
  depth : depth x.1 ≤ (NF x.2).length
  last : ∀ b ∈ (NF x.2).getLast?, b = false
  noAct : NF x.2 = [] → NoActMS lm x.1

/-- **`PF` and the frame facts along the linked run** (`PlainActsWalk.reachL_arms` with
`pfArms_lm` and `freeArms_lm`; the set-up ends with no activation, `SetupNF_stmt`, on the fast path,
`accessFreeL_start`). -/
theorem free_reachLm (hS : SetupNF_stmt) {p : Equiv.Fragment.Prog} {m lm : Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) {o : Orc}
    {x : MCfg} (hx : ReachL lm (Start.startFn lm) (pure []) o x) :
    ArgvStrEq.FreeMS x.1 ∧ Equiv.Ops.PF x.2 = true := by
  have h0 : PlainActsWalk.StartOk lm (Start.startFn lm) (pure []) o Equiv.Ops.PF
      PlainActsWalk.FrameInv.free :=
    { setup := fun {l c s} hrun => by
        refine ⟨?_, ArgvStrEq.mainSetupG_site lm _ _ o St.init _ _ _ hrun⟩
        have hacts := (hS p m lm hp hc hl o l c s hrun).1
        have haf := StartLinkAFL.accessFreeL_start hp hc hl hrun
        simp [Equiv.Ops.PF, haf, hacts]
      root := rfl }
  have h := PlainActsWalk.reachL_arms
    (PlainActsWalk.PFArms.arms (StartLinkActPlainArms.pfArms_lm hp hc hl)
      (StartLinkAFL.freeArms_lm hp hc hl)) h0 hx
  exact ⟨(PlainActsWalk.ms_free _).1 h.1, h.2⟩

/-- **The shape along the linked run** (`StartLinkLinkedShape.shapeMS_reachL`): results are
returns, suspended environment frames are in exit processing. -/
theorem shape_reachLm {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) {o : Orc} {x : MCfg}
    (hx : ReachL lm (Start.startFn lm) (pure []) o x) : ArgvStrEq.ShapeMS lm x.1 := by
  obtain ⟨hF, -, hB⟩ := StartLinkLinkedShape.linked_static hp hc hl
  exact StartLinkLinkedShape.shapeMS_reachL (StartLinkLinkedShape.noResume_of_fnShapeL hF) hB hx

/-- Prepending flags keeps a nonempty list's last flag. -/
theorem last_append {pre l : List Bool} (hl : ∀ b ∈ l.getLast?, b = false) (hne : l ≠ []) :
    ∀ b ∈ (pre ++ l).getLast?, b = false := by
  intro b hb
  rw [List.getLast?_append] at hb
  cases h : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
  | some a => rw [h] at hb; exact hl b (by rw [h]; exact hb)

/-- Dropping the head flag keeps the last flag. -/
theorem last_tail {l : List Bool} (hl : ∀ b ∈ l.getLast?, b = false) :
    ∀ b ∈ l.tail.getLast?, b = false := by
  intro b hb
  rw [List.getLast?_tail] at hb
  split at hb
  · cases hb
  · exact hl b hb

theorem fnCount_cons_le (fr : CallFrame) (st : List CallFrame) :
    fnCount (fr :: st) ≤ fnCount st + 1 := by
  cases fr <;> simp [fnCount]

open Equiv.Whole.UBFreeOracleIndepAReach (machineT_inl run_map_ok) in
/-- **`NFInv` at every reached linked configuration**, from the named pieces. -/
theorem nfInv_of (hS : SetupNF_stmt) (hF : StartFnNF_stmt) (hI : InitNF_stmt) (hE : EnvNF_stmt)
    (hR : FnResumeNF_stmt) (hER : EnvResumeNF_stmt)
    {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) {o : Orc} {x : MCfg}
    (hx : ReachL lm (Start.startFn lm) (pure []) o x) : NFInv lm x := by
  letI : Who := Who.main
  induction hx with
  | start hrun =>
    obtain ⟨ha, hh, hcode, -⟩ := hS p m lm hp hc hl _ _ _ _ hrun
    refine ⟨hh, ?_, ?_, fun _ => hcode⟩
    · simp [depth, rootStack, fnCount]
    · simp [NF, ha]
  | @step x x' l hx hm ih =>
    have hfree := free_reachLm hS hp hc hl hx
    have hsh := shape_reachLm hp hc hl hx
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    obtain ⟨ihH, ihD, ihL, ihN⟩ := ih
    simp only at h hfree hsh ihH ihD ihL ihN
    rcases c with ⟨cc, st⟩ | ⟨fr, st⟩ | ⟨r, st⟩
    · -- a call starts
      obtain ⟨fr, h1, h2⟩ := run_map_ok h
      cases h2
      have hH : s'.atexit.handlers = [] :=
        UBFreeOracleIndepAEnvFacts.Preserves.ok
          (preserves_of_fixes (keeps_init {} lm cc) (fun a => a.handlers = [])) ihH h1
      obtain ⟨hfn, henv⟩ := hI lm cc o s l fr s' h1
      simp only [depth] at ihD
      rcases fr with ff | e
      · obtain ⟨f, fn, hcode, hf, hnf⟩ := hfn ff rfl
        refine ⟨hH, ?_, ?_, ?_⟩
        · simp only [depth, hnf, List.length_cons]; omega
        · rw [hnf]
          intro b hb
          cases hNF : NF s with
          | nil =>
            have h0 := ihN hNF
            simp only [NoActMS] at h0
            rw [h0] at hcode
            injection hcode with hcode
            subst hcode
            rw [hNF] at hb
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hb
            subst hb
            have hsite : cc.site = {} := hfree.1.1
            rw [hsite]
            exact hF m lm hl fn hf
          | cons b0 bs =>
            rw [hNF, List.getLast?_cons_cons] at hb
            exact ihL b (by rw [hNF]; exact hb)
        · intro h0; rw [hnf] at h0; cases h0
      · obtain ⟨hcode, -, hnf⟩ := henv e rfl
        refine ⟨hH, ?_, ?_, ?_⟩
        · simp only [depth]; rw [hnf]; exact ihD
        · rw [hnf]; exact ihL
        · intro h0
          rw [hnf] at h0
          have h1 := ihN h0
          simp only [NoActMS] at h1
          exact absurd h1 (hcode _)
    · rcases fr with ff | e
      · -- a function frame steps
        obtain ⟨y, h1, h2⟩ := run_map_ok h
        have hH : s'.atexit.handlers = [] :=
          UBFreeOracleIndepAEnvFacts.Preserves.ok
            (preserves_of_fixes (keeps_fnStep {} lm ff) (fun a => a.handlers = [])) ihH h1
        have hstep := StartLinkActPlainNF.nf_fnStep_lm hp hc hl ff o s l y s' hfree.2 h1
        simp only [depth] at ihD
        have hne : NF s ≠ [] := by intro h0; rw [h0] at ihD; simp at ihD
        rcases y with fr' | r | ⟨cc, susp⟩
        · simp only [NFStep] at hstep
          simp only [FVM.execK, Sum.inl.injEq] at h2
          subst h2
          refine ⟨hH, ?_, ?_, ?_⟩
          · rw [hstep]; cases fr' <;> simp only [depth] <;> omega
          · rw [hstep]; exact ihL
          · intro h0; rw [hstep] at h0; exact absurd h0 hne
        · simp only [NFStep] at hstep
          simp only [FVM.execK, Sum.inl.injEq] at h2
          subst h2
          refine ⟨hH, ?_, ?_, fun _ => trivial⟩
          · rw [hstep, List.length_tail]; simp only [depth]; omega
          · rw [hstep]; exact last_tail ihL
        · simp only [NFStep] at hstep
          simp only [FVM.execK, Sum.inl.injEq] at h2
          subst h2
          refine ⟨hH, ?_, ?_, ?_⟩
          · rw [hstep]; simp only [depth]; have := fnCount_cons_le susp st; omega
          · rw [hstep]; exact ihL
          · intro h0; rw [hstep] at h0; exact absurd h0 hne
      · -- an environment frame steps
        obtain ⟨y, h1, h2⟩ := run_map_ok h
        have hmem : e.attrs.mem = {} := hfree.1.1
        obtain ⟨hH, ⟨pre, hpre⟩, hexit, hnfn, hncall⟩ :=
          hE p m lm hp hc hl e o s l y s' ihH hfree.2 hmem h1
        have hns : NF s = [] → NF s' = NF s ∧ ∃ r, y = .inr (.inl r) := by
          intro h0
          have h3 := ihN h0
          simp only [NoActMS] at h3
          exact hexit h3
        simp only [depth] at ihD
        have hlen : (NF s).length ≤ (NF s').length := by rw [hpre]; simp
        have hlast : ∀ b ∈ (NF s').getLast?, b = false := by
          by_cases h0 : NF s = []
          · rw [(hns h0).1]; exact ihL
          · rw [hpre]; exact last_append ihL h0
        rcases y with fr' | r | ⟨cc, susp⟩
        · rcases fr' with ff | e'
          · exact absurd rfl (hnfn ff)
          simp only [FVM.execK, Sum.inl.injEq] at h2
          subst h2
          refine ⟨hH, ?_, hlast, ?_⟩
          · simp only [depth]; omega
          · intro h0
            have h3 : NF s = [] := by rw [hpre] at h0; exact (List.append_eq_nil_iff.1 h0).2
            obtain ⟨-, r, hr⟩ := hns h3
            cases hr
        · simp only [FVM.execK, Sum.inl.injEq] at h2
          subst h2
          refine ⟨hH, ?_, hlast, fun _ => trivial⟩
          simp only [depth]; omega
        · exact absurd rfl (hncall cc susp)
    · -- a result comes back
      obtain ⟨⟨v, rfl⟩, hsusp⟩ := hsh
      rcases st with _ | ⟨fr, st⟩
      · simp [mstep, SemM.run_pure] at h
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      simp only [depth] at ihD
      rcases fr with ff | e
      · have hk : ff.k = .inst := hfree.1 _ List.mem_cons_self
        have hnf := hR p m lm hp hc hl ff v o s l y s' hk hfree.2 h1
        have hH : s'.atexit.handlers = [] :=
          UBFreeOracleIndepAEnvFacts.Preserves.ok
            (preserves_of_fixes (keeps_fnResume lm ff (.ret v)) (fun a => a.handlers = [])) ihH h1
        simp only [fnCount] at ihD
        have hne : NF s ≠ [] := by intro h0; rw [h0] at ihD; simp at ihD
        rcases y with fr' | r'
        · simp only [FVM.retK, Sum.inl.injEq] at h2
          subst h2
          refine ⟨hH, ?_, ?_, ?_⟩
          · rw [hnf]; cases fr' <;> simp only [depth] <;> omega
          · rw [hnf]; exact ihL
          · intro h0; rw [hnf] at h0; exact absurd h0 hne
        · simp only [FVM.retK, Sum.inl.injEq] at h2
          subst h2
          refine ⟨hH, ?_, ?_, fun _ => trivial⟩
          · rw [hnf]; simp only [depth]; omega
          · rw [hnf]; exact ihL
      · have hex : e.exit ≠ none := hsusp _ List.mem_cons_self
        have hnf := hER e v o s l y s' h1
        have hH : s'.atexit.handlers = [] :=
          UBFreeOracleIndepAEnvFacts.Preserves.ok (envResume_noHandlers e (.ret v)) ihH h1
        obtain ⟨e', rfl, hex'⟩ := ArgvStrEq.envResume_shape (H := Mem) hex v o s l _ s' h1
        simp only [FVM.retK, Sum.inl.injEq] at h2
        subst h2
        simp only [fnCount] at ihD
        refine ⟨hH, ?_, ?_, fun _ => hex'⟩
        · rw [hnf]; simp only [depth]; omega
        · rw [hnf]; exact ihL

/-- **`StartActPlain_stmt` from the named pieces**: the last activation is plain by `PF`
(`plainActs_of_PF`) and not `nofree` by `NFInv.last`. -/
theorem startActPlain_of (hS : SetupNF_stmt) (hF : StartFnNF_stmt) (hI : InitNF_stmt)
    (hE : EnvNF_stmt) (hR : FnResumeNF_stmt) (hER : EnvResumeNF_stmt) :
    StartLinkStepEnvKit.StartActPlain_stmt := by
  intro p m lm file f args o hH xL hx a ha
  have hinv := nfInv_of hS hF hI hE hR hER hH.inF4 hH.corr hH.link hx
  have hpf := (free_reachLm hS hH.inF4 hH.corr hH.link hx).2
  have ha' : xL.2.acts.getLast? = some a := ha
  refine ⟨?_, ?_⟩
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact Equiv.Ops.plainActs_of_PF hpf b (List.mem_of_getLast? ha')
  · exact hinv.last a.nofree (by simp only [NF, List.getLast?_map, ha']; rfl)

end Equiv.Whole.StartLinkActPlain
