import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAll
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.MarkKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix

/-!
# No parameter's clause violated across threads

A parameter's clauses across threads (`XViol`, `Bind/XThread.lean`) are judged at two marks only: a
parameter mark (`parLoc`, for `noalias`, `nofreeobj` and a parameter's `nofree`) and a rooted
window's exit (`winExitLoc`, for `captures`). A graph with neither has no violation
(`not_xviol_of_noMarks`). A frame's push logs a parameter mark only for an activation with an id
(`gPush`), and an exit logs a rooted window's exit only for a non-zero window (`gExit`); under
`rootsNoParam` no activation takes an id (`bindRoots` roots nothing), so a thread whose activations
have id `0` and whose rooted windows are `0` (`NoRootSt`) logs neither, and stays so. The automaton
`markAuto` reads that per thread, through FVM's run lemma (`RunJ.accepts`), and the graph of every run has
neither mark (`noMarks_of_labs`).

Root marks (`rootLoc`) may still be logged: a guessed read can return a pointer fragment that
carries an `arg` root (`Byte.frag` keeps the whole pointer), so no per-thread invariant excludes
them. They need an activation's window exit to violate anything (`CapturesAt`), so they are
harmless here.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-! ## The invariant -/

/-- **No rooted activation**, on a thread of the fragment: the thread is well formed with its
whole stack (`ThrWfS`) or the root in exit processing (`ThrExit`), it has no exit handler, every
open activation's id is `0` (`StG.acts`) and the thread part's stack of rooted windows holds `0`s
(`GThread.wins`), and its `errno` object and set-up are `ErrnoOk`'s. A frame's push then logs no parameter mark and an exit no rooted window's exit
(`gPush`, `gExit`); every move of a `rootsNoParam` module of the fragment keeps it (`thrWfS_keep`,
`thrExit_keep`, `atexit_keep`, `noRoot_keep`, `errnoOk_keep`, `errnoOk_keep_exit`). It says nothing of the pointers' roots: a guessed
read may return one that carries an `arg` root (module doc). -/
def NoRootSt (pick : Pick) (m : Module) (t : Tid) (th : ThrG pick) (_q : Unit) : Prop :=
  (ThrWfS m th ∨ ThrExit m th) ∧ th.st.atexit.handlers = [] ∧
    (∀ a ∈ th.st.acts, a.id = 0) ∧ (∀ w ∈ th.st.mem.mem.wins, w = 0) ∧ ErrnoOk m t th

/-! ## `markAuto`'s readings -/

/-- **A label that is no fence of the two marks is read by `markAuto`.** -/
theorem markOk_of_fence {x : BLab O}
    (h : ∀ md, x = .fence md →
      parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) :
    markOk x := by
  cases x with
  | fence md => exact h md rfl
  | _ => trivial

/-- **The lifted `markAuto` reads every word whose labels it reads one by one.** -/
theorem liftMark_reads {w : List (PoolEv Event BAcc)}
    (h : ∀ e ∈ w, ∀ x, (llvmBinding sm race obs).plab e = some x → markOk x) :
    ((markAuto (O := O)).comap (llvmBinding sm race obs).plab).Reads () w () := by
  induction w with
  | nil => exact .nil _
  | cons e w ih =>
    refine .cons ?_ (ih fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [ThreadAuto.comap]
    split
    · next x hp => exact h e List.mem_cons_self x hp
    · trivial

/-- **What the lifted `markAuto` reads has every label read by `markAuto`.** -/
theorem markOk_of_liftReads {q q' : Unit} {w : List (PoolEv Event BAcc)}
    (h : ((markAuto (O := O)).comap (llvmBinding sm race obs).plab).Reads q w q') :
    ∀ e ∈ w, ∀ x, (llvmBinding sm race obs).plab e = some x → markOk x := by
  induction h with
  | nil => intro e he; cases he
  | @cons q₀ q₁ q₂ e w hs _ ih =>
    intro e' he' x hx
    rcases List.mem_cons.mp he' with rfl | he'
    · simp only [ThreadAuto.comap, hx] at hs
      exact hs
    · exact ih e' he' x hx

/-- The labels of a move whose fences are not the two marks are read by the lifted `markAuto`. -/
theorem liftMark_reads_move {l : List (Ev Event BAcc)}
    (h : ∀ md, (.fence md : BLab O) ∈ movLabs sm race obs l →
      parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) :
    ((markAuto (O := O)).comap (llvmBinding sm race obs).plab).Reads () (l.map Prod.snd) () :=
  liftMark_reads sm race obs fun e he _x hx => markOk_of_fence fun md hmd =>
    h md (List.mem_filterMap.mpr ⟨e, he, hmd ▸ hx⟩)

/-! ## No mark, through FVM's run lemma -/

section Follows
variable {m : Module} {f₀ : FnId} {pick : Pick}

/-- **A move of the root's exit processing keeps `ErrnoOk`**: its step keeps the address table
(`ctl_exitFrame_addrs`), ends at no set-up (`ctlExit_keep`'s `NxWf`), and creates no thread
(`exit_no_new`). -/
theorem errnoOk_keep_exit (hsp : m.spawns = true) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
    {l : List (Ev Event BAcc)} (hwf : ThrExit m th) (hat : th.st.atexit.handlers = [])
    (hJ : ErrnoObjOk i th) (hk : k.get i = some th)
    (hmv : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick}
    (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) : ErrnoOk m t th' := by
  rcases hnew with rfl | hn
  · have hx := hwf
    unfold ThrExit at hx
    cases hst : th.status with
    | run c =>
      rw [hst] at hx
      have hni := thr_after_noInit hk hst hmv (ctlExit_keep hsp hx hat) ht (.inl rfl)
      refine ⟨?_, fun su h => absurd h ((hni.1 su).resolve_right fun h' => h'.1 rfl), hni.2⟩
      obtain ⟨e, st, rfl, he⟩ : ∃ e st, c = .mach (.exec (.env e) st) ∧
          (e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)) := by
        have hx' : CtlExit m c := hx
        unfold CtlExit at hx'
        split at hx'
        · exact ⟨_, _, rfl, hx'.1⟩
        · exact hx'.elim
      have hc := ctl_exitFrame_addrs (i := t) (st₀ := th.st) (st := st) hsp he hat
      obtain ⟨l₀, nx, s₁, hrun, rfl⟩ := moveOk_step hk hst hmv
      have hs₁ := (hc _ _ l₀ nx s₁ hrun).1
      rw [cfgAfter_self hk] at ht
      cases ht
      have hkeep : ∀ th₁ : ThrG pick, th₁.st.addrs = th.st.addrs → ErrnoObjOk t th₁ :=
        fun th₁ h => by unfold ErrnoObjOk; rw [h]; exact hJ
      exact hkeep _ hs₁
    | blocked w => rw [hst] at hx; exact hx.elim
    | done r => rw [hst] at hx; exact hx.elim
  · rw [exit_no_new hsp hwf hat hk hmv hn] at ht
    cases ht

/-- **The invariant after a move**, on the moving thread and on each thread it creates, given
that a call into module code has no argument at the thread's `errno` object (`CallApart`). -/
theorem noRootSt_keep (hr : m.rootsNoParam = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hen : m.entryBlocks = true)
 {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
    {l : List (Ev Event BAcc)} (hinv : NoRootSt pick m i th.own ()) (hea : CallApart th)
    (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick}
    (ht : k'.get t = some th')
    (hnew : t = i ∨ k.get t = none) : NoRootSt pick m t th'.own () := by
  obtain ⟨hwf, hat, ha, hw, hJ⟩ := hinv
  have hwf : ThrWfS m th ∨ ThrExit m th := hwf
  have hJ : ErrnoOk m i th := hJ
  have hnr := noRoot_keep (th := th) (th' := th') hfr hr hsp hen hwf ha hw hea hk hmv ht hnew
  have hJ' : ErrnoOk m t th'.own := by
    rcases hwf with hwf | hwf
    · exact errnoOk_keep (th' := th') hfr hsp hr hen hwf hJ hk hmv ht hnew
    · exact errnoOk_keep_exit (th' := th') hsp hwf hat hJ.1 hk hmv ht hnew
  refine ⟨?_, atexit_keep (th := th) (th' := th') hfr hsp hen hwf hat hk hmv ht hnew, hnr.1, hnr.2,
    hJ'⟩
  rcases hwf with hwf | hwf
  · exact thrWfS_keep (th := th) (th' := th') hfr hsp hen hr hwf hk hmv ht hnew
  · exact thrExit_keep (th := th) (th' := th') hsp hwf hat hk hmv ht hnew

/-- **The two marks are absent from every move of a thread with the invariant**, without a fault
and with one: `moves_noParMark` (`ThreadWalk/ViewsAll.lean`) on a well-formed thread,
`thrExit_noParMark` in exit processing. -/
theorem noParMark_of_inv (hr : m.rootsNoParam = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) {i : Tid} {th : ThrG pick} (hinv : NoRootSt pick m i th.own ())
    (hea : CallApart th) :
    (∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      ∀ md, (.fence md : BLab O) ∈ movLabs sm race obs l →
        parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) ∧
    (∀ po k k' l f, k.get i = some th → MoveFault (Pg pick m) po k i l f k' →
      ∀ md, (.fence md : BLab O) ∈ movLabs sm race obs l →
        parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) := by
  obtain ⟨hwf, hat, ha, hw, hne⟩ := hinv
  rcases hwf with hwf | hwf
  · exact moves_noParMark sm race obs (th := th) hfr hr hsp (ThrWfS.toThrWf hwf)
      (fun su h => (hne.2.1 su h).imp_right fun ⟨_, ct, hct, _⟩ => ⟨ct, hct⟩) ha hw hea
  · exact thrExit_noParMark sm race obs (th := th) hsp hwf hat hw

/-- **No mark logged**: under `rootsNoParam`, no move from a thread with the invariant logs a mark
the clauses read, and every move keeps the invariant (`noParMark_of_inv`, `noRootSt_keep`). The
invariant is `NoRootSt` with an `ApartInv` `X` beside it, which gives `CallApart` (`MixJE` in
`ThreadWalk/Mix.lean`). A faulting move's judged events are some of its events
(`Judge.ubAlways_sub`). -/
theorem markAuto_follows (hr : m.rootsNoParam = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hen : m.entryBlocks = true)
    {X : Tid → ThrG pick → Prop} (hX : ApartInv pick m X) (po : POrc) :
    ((markAuto (O := O)).comap (llvmBinding sm race obs).plab).Follows (JU pick m po) (Pg pick m) po
      (fun t th q => NoRootSt pick m t th q ∧ X t th) (fun _ _ _ => True) where
  step := by
    intro k k' i th q l hk hinv hmv
    cases q
    have hea := hX.apart i th.own hinv.2
    refine ⟨(), ?_, fun th' ht => ⟨noRootSt_keep hr hfr hsp hen hinv.1 hea hk hmv ht (.inl rfl),
      (hX.keep hk hinv.2 hmv).1 th' ht⟩⟩
    exact liftMark_reads_move sm race obs
      ((noParMark_of_inv sm race obs hr hfr hsp hinv.1 hea).1 po k k' l hk hmv)
  spawn := by
    intro k k' i t th u q l hk hinv hmv hnone hu
    cases q
    exact ⟨(), trivial, noRootSt_keep hr hfr hsp hen hinv.1 (hX.apart i th.own hinv.2) hk hmv hu
      (.inr hnone), (hX.keep hk hinv.2 hmv).2 t u hnone hu⟩
  fault := by
    intro k k' i th q f l' l'' hk hinv hmv hj
    cases q
    have hm := (noParMark_of_inv sm race obs hr hfr hsp hinv.1 (hX.apart i th.own hinv.2)).2 po k
      k' l' f hk hmv
    refine ⟨(), ?_, trivial⟩
    refine liftMark_reads sm race obs fun e he x hx => markOk_of_fence fun md hmd => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have he' := Judge.ubAlways_sub _ _ _ _ _ _ _ _ _ hj e₀ he₀
    exact hm md (List.mem_filterMap.mpr ⟨e₀.2, List.mem_map_of_mem he', hmd ▸ hx⟩)

/-- **The start has no rooted activation**: its one thread, the root, at the set-up of the entry
call of a function of the module (well formed, `ThrWfS`), from the empty state (no exit handler,
no activation, no window). -/
theorem markAuto_init (hf₀ : (m.funcs[f₀]?).isSome = true) (args : List Val) :
    ∀ t th, (K0 pick m f₀ args).get t = some th →
      ∃ q₀, (markAuto (O := O)).init t q₀ ∧ NoRootSt pick m t th.own q₀ := by
  intro t th h
  obtain ⟨rfl, hst, hs⟩ := k0_get h
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp hf₀
  have hst' : th.own.status = .run (.init (entrySetup m f₀ args)) := hst
  refine ⟨(), trivial, ?_⟩
  unfold NoRootSt
  refine ⟨Or.inl ?_, show th.st.atexit.handlers = [] by rw [hs], ?_, ?_,
    ⟨⟨0, fun g q hq => by simp [hs] at hq⟩,
      fun p hp => (by cases (show th.st.addrs.errno = none by rw [hs]).symm.trans hp)⟩,
    fun _ _ => Or.inl rfl, fun u kr h' => ?_⟩
  · show ThrWfS m th.own
    unfold ThrWfS
    rw [hst']
    exact ⟨⟨.inl ⟨f₀, args, rfl⟩, fun f hf => by simp [ctlStack] at hf⟩, .inl ⟨f₀, args, fn, rfl, hfn⟩⟩
  · show ∀ a ∈ th.st.acts, a.id = 0
    rw [hs]
    simp
  · show ∀ w ∈ th.st.mem.mem.wins, w = 0
    rw [hs]
    simp [GMem.empty]
  · rw [hst'] at h'
    cases h'

end Follows

/-! ## On the graph -/

/-- **A graph whose threads' labels `markAuto` reads has neither mark**: every graph event is a
thread's label (`graph_lab_of_mem`), and `markOk` refuses a fence that is a parameter mark or a
rooted window's exit. -/
theorem noMarks_of_labs (L : List (Ev Event BAcc))
    (h : ∀ t, ∀ x ∈ labsOf sm race obs L t, markOk x) :
    (∀ p ∈ ((llvmBinding sm race obs).graph L).events,
        parOf ((llvmBinding sm race obs).graph L) p = none) ∧
      ∀ x ∈ ((llvmBinding sm race obs).graph L).events,
        winExitOf ((llvmBinding sm race obs).graph L) x = none := by
  have hf : ∀ e ∈ ((llvmBinding sm race obs).graph L).events, ∀ md,
      ((llvmBinding sm race obs).graph L).lab e = some (.fence md) →
        parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none := by
    intro e he md hl
    obtain ⟨t, -, hlab⟩ := graph_lab_of_mem sm race obs L he
    rw [hl] at hlab
    exact h t _ (List.mem_of_getElem? hlab.symm)
  refine ⟨fun p hp => ?_, fun x hx => ?_⟩
  · unfold parOf fenceAt
    split
    · next md hl => exact (hf p hp md hl).1
    · rfl
  · unfold winExitOf fenceAt
    split
    · next md hl => exact (hf x hx md hl).2
    · rfl

/-- **No cross-thread violation, for any such module**: a `rootsNoParam` module of the fragment
that spawns violates no parameter's clause across threads (`markAuto` through FVM's run lemma,
then `not_xviol_of_noMarks` on each graph). The case studies' `NoXLink` and `XxNoXViol` unfold to
this statement. Only an `alloca` yields a pointer (`PtrsFromAlloca`) and the start's arguments are
pointer-free, so no call's argument meets a thread's `errno` object (`MixJE`, `CallApart`). Its
scope covers modules with the start link's `errno` object, whose spawned threads set up one of
their own (`childCtl`), and with `__libc_single_threaded`, which the first `pthread_create` clears
(`singleClear`). -/
theorem noXLink_of_rootsNoParam {m : Module} {f₀ : FnId} {args : List Val}
    (hp : m.PtrsFromAlloca f₀ = true)
    (hr : m.rootsNoParam = true) (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hen : m.entryBlocks = true)
    (hf₀ : (m.funcs[f₀]?).isSome = true) (hwf : m.wf = .ok ())
    (hargs : ∀ v ∈ args, v.noPtr = true) (pick : Pick) :
    NoXViol sm race obs (Pg pick m) (K0 pick m f₀ args) := by
  intro po L A hrun _
  have hacc := fun t => RunJ.accepts (Judge.ubAlways_sub _ _ _ _).ofThread
    (markAuto_follows sm race obs (pick := pick) hr hfr hsp hen
      (mixJE_apartInv hwf hp hfr hsp hr hen) po)
    (fun t th h => (markAuto_init (O := O) (f₀ := f₀) hf₀ args t th h).imp fun _ hq =>
      ⟨hq.1, hq.2, mixJE_init hf₀ args hargs t th h⟩) hrun t
  have hlabs : ∀ t, ∀ x ∈ labsOf sm race obs L t, markOk x := by
    intro t x hx
    obtain ⟨e, he, hex⟩ := List.mem_filterMap.mp hx
    rcases hacc t with hn | ⟨q₀, q, -, hrd⟩
    · rw [hn] at he; cases he
    · exact markOk_of_liftReads sm race obs hrd e he x hex
  have hm := noMarks_of_labs sm race obs L hlabs
  exact not_xviol_of_noMarks _ hm.1 hm.2

end LLVM2Lean.IR.ThreadWalk
