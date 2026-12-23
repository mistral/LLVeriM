import LLVM2Lean.IR.Own.Sys

/-!
# `close`, over owned kernel objects

The contracts of the POSIX entry `close` (`Libc.PosixFn.close`) through the pair of the memory
and the OS state (`stOsL`), on FVM's `close` (`OS/Linux/Calls/Close.lean`: the table section,
then the flush).

* **The sections' runs**, on the main thread with the OS state started: the table section on a
  slot that names no description gives `EBADF` (`run_section_table_free`); on a slot that names
  description `d` it frees the slot and goes on with the flush of `d`
  (`run_section_table_open`); the flush of an outside stream's last reference drops the
  description and gives the environment's answer (`run_section_flush`).
* **A step of the OS state** (`ltripleO_of_run_os`): a step whose run is known and which changes
  only objects owned in full (`OsKeeps`) keeps every framed resource; the owned part becomes its
  new part (`Res.after`), by FVM's `Frag.join_after_join` on the cells and on the records.
* **The table is owned whole even for `EBADF`**: the runner grows the version of every written
  word, and a section writes the locks it releases (`Spec.writes`), so the table section writes
  the table lock's version, a word of the table's cell.
* **`close` of a descriptor that names no description** (`ltripleO_call_close_ebadf`): one
  section, then `errno` set to `EBADF` and `-1` returned.
* **`close` of an outside stream's last descriptor** (`ltripleO_call_close_stream`): two steps,
  each its own rule (`ltripleO_call_posix`, then `ltripleO_frame_posix`): the table section frees
  the slot; the flush exchanges the last reference for dead, drops the description (its record
  closed for good, `descLast_after`) and returns `0` or the environment's error.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

section Runs
variable [Who]

/-- **The start, once started** (`Sys.ensureStarted`): nothing, on a started OS state. -/
theorem run_ensureStarted (cfg : SemCfg) (o : Orc) (s : St) (hs : s.os.started = true) :
    (Sys.ensureStarted cfg : M Unit).run o s = .ret [] (.ok (), s) := by
  simp only [Sys.ensureStarted, LHeap.osReq, osReqPlain]
  simp [SemM.run_bind, T.ret_bind, hs]

omit [Who] in
/-- **`close`'s row** of the kernel's table: the table section of descriptor `k`. -/
theorem call_close (ptr : Nat → Val) {k : Nat} (hk : k < 2 ^ 32) :
    OS.Linux.Table.call ptr (Sys.posixNumber .close) [k] = some (.close (.table k)) := by
  have h : OS.Linux.Table.call ptr (Sys.posixNumber .close) [k] =
      some (.close (.table (k % 2 ^ 32))) := rfl
  rw [h, Nat.mod_eq_of_lt hk]

/-- **The table section on a slot that names no description**: `EBADF`; the only write is the
table lock's version (its release). -/
theorem run_section_table_free (cfg : SemCfg) {k : Nat} (o : Orc) (s : St)
    (hfree : OS.slotDescription (s.os.wordValue (.slot k)) = none)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg (.close (.table k)) : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩)),
        s.setOs (s.os.bumpAll [.tableLock])) := by
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, LHeap.osReq, osReqPlain,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Close.sectionOf,
    OS.Linux.Close.table, OS.Spec.mapResult, OS.Spec.writes, OS.give, Sys.answer, Sys.src, hsrc,
    SemM.run_bind,
    T.ret_bind, T.prepend_nil, hfree, OS.Outcome.mapResult, OS.Linux.Next.map,
    OS.Linux.Next.fail]

/-- **The table section on a slot that names description `d`**: the slot freed, the versions of
its word and of the table lock grown, the flush of `d` next. -/
theorem run_section_table_open (cfg : SemCfg) {k d : Nat} (o : Orc) (s : St)
    (hd : OS.slotDescription (s.os.wordValue (.slot k)) = some d)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg (.close (.table k)) : M Sys.Ret).run o s =
      .ret [] (.ok (.next (.close (.flush d))),
        s.setOs ((s.os.freeSlot k).bumpAll [.slot k, .tableLock])) := by
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, LHeap.osReq, osReqPlain,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Close.sectionOf,
    OS.Linux.Close.table, OS.Spec.mapResult, OS.Spec.writes, OS.give, Sys.answer, Sys.src, hsrc,
    SemM.run_bind,
    T.ret_bind, T.prepend_nil, hd, OS.Outcome.mapResult, OS.Linux.Next.map]

/-- The 32-bit integer argument that names descriptor `k`. -/
abbrev fdArg (k : Nat) : Val := .int 32 (.val (BitVec.ofNat 32 k))

/-- **`close`'s first step**, from a frame without a phase: the table's call of descriptor `k`,
then what the section gives (`posixFinish`). -/
theorem execPosix_close_first (cfg : SemCfg) {e : EnvFrame} (he : e.sys = none) (dc : Decl)
    {k : Nat} (hk : k < 2 ^ 32) :
    (Sys.execPosix cfg .close e dc [fdArg k] : M Libc.Res) =
      (Sys.exec cfg (Sys.posixPointer [fdArg k]) (Sys.posixNumber .close) [k] >>=
        Sys.posixFinish .close e dc) := by
  simp [Sys.execPosix, he, Sys.checkBuffer, Sys.posixWords, Sys.posixNat, Libc.natArg,
    Libc.PosixFn.buffer?, Libc.PosixFn.ty, Val.asInt,
    Nat.mod_eq_of_lt hk]
  done

/-- **`close`'s first call on a descriptor that names no description**: `EBADF`, the table's
lock word written. -/
theorem run_exec_close_free (cfg : SemCfg) (ptr : Nat → Val) {k : Nat} (hk : k < 2 ^ 32)
    (o : Orc) (s : St) (hm : Sys.mainOnly ‹Who› = true) (hs : s.os.started = true)
    (hfree : OS.slotDescription (s.os.wordValue (.slot k)) = none)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg ptr (Sys.posixNumber .close) [k] : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩)),
        s.setOs (s.os.bumpAll [.tableLock])) := by
  rw [Sys.exec_oracle hsrc]
  simp only [Sys.onMain_of_mainOnly hm]
  rw [run_bind_ret (run_ensureStarted cfg o s hs), call_close ptr hk]
  exact run_section_table_free cfg o s hfree hsrc

/-- The result of an outside stream's flush from the environment's first answer `c`. -/
def closeResult (c : Nat) : OS.Result :=
  match (if c % 2 = 1 then OS.Answer.fail (Sys.errnoOf (c / 2)) else .none) with
  | .fail e => .error e
  | _ => .value 0

/-- **The flush of an outside stream's last reference**: the reference count, read `1`, exchanged
for dead, and the description dropped; the result is the environment's (`closeResult`); the
memory, the activations and the address table kept. -/
theorem run_section_flush (cfg : SemCfg) {d x : Nat} (o : Orc) (s : St)
    (hc : s.os.counterAt (.referenceCount d) = 1)
    (hx : OS.Linux.Close.streamOf s.os d = some x) (hsrc : cfg.osSource = .oracle) :
    ∃ c t, (Sys.runSection cfg (.close (.flush d)) : M Sys.Ret).run o s =
      .ret [] (.ok (.done (closeResult c)), t) ∧
      t.os = (s.os.setCounter (.referenceCount d) OS.Linux.deadCount).dropDescription d ∧
      t.mem = s.mem ∧ t.acts = s.acts ∧ t.addrs = s.addrs ∧ t.tagged = s.tagged := by
  refine ⟨o.env (HasTicks.tick (s.setOs (s.os.setCounter (.referenceCount d) OS.Linux.deadCount))
      ChoiceKind.env), (HasTicks.bump (s.setOs (s.os.setCounter (.referenceCount d)
      OS.Linux.deadCount)) ChoiceKind.env).setOs
      ((s.os.setCounter (.referenceCount d) OS.Linux.deadCount).dropDescription d), ?_, rfl, rfl,
      rfl, rfl, rfl⟩
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, LHeap.osReq, osReqPlain,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Close.sectionOf,
    OS.Linux.Close.flush, OS.Spec.mapResult, OS.Spec.writes, OS.give, Sys.draw, Sys.answer,
    Sys.src, hsrc, SemM.run_bind,
    T.ret_bind, T.prepend_nil, OS.Outcome.mapResult, OS.Linux.Next.map, OS.State.wordValue, hc,
    OS.Linux.Close.flushUpdate, hx, Sys.need, Sys.answerOf, chooseEnvs,
    OS.State.bumpAll, -bind_pure_comp]
  exact ⟨rfl, rfl⟩

end Runs

/-! ## A step of the OS state over objects owned in full -/

/-- A composite of an entry held in full is that entry. -/
theorem full_of_join {V : Type} {a c r : Option (Perm × V)} (h : EJoin a c r) (hf : Full a) :
    Full r := by
  obtain ⟨v, rfl⟩ := hf
  have hc : c = none := EJoin.left_none_of_full h.comm
  subst hc
  exact ⟨v, EJoin.none_right.1 h⟩

/-- **The new owned parts compose as the old ones**, across a step that creates no item. -/
theorem frag_after_join {K V : Type} {a b r : Frag K V} {o o' : K → Option V}
    (h : Frag.Join a b r) (hv : ∀ k p x, r k = some (p, x) → o k = some x)
    (hc : ∀ k, o k = none → o' k = none) :
    Frag.Join (a.after o o') (b.after o o') (r.after o o') := by
  intro k
  have hk := h k
  rcases ha : a k with _ | ⟨p, x⟩ <;> rcases hb : b k with _ | ⟨q, y⟩ <;> rw [ha, hb] at hk
  · have hr : r k = none := hk
    simp only [Frag.after, ha, hb, hr]
    cases hok : o k with
    | none => simp only [hc k hok, Option.map_none]; rfl
    | some _ => rfl
  · have hr : r k = some (q, y) := hk
    rw [Frag.after_none_some ha (hv k q y hr), Frag.after_some hb, Frag.after_some hr]; rfl
  · have hr : r k = some (p, x) := EJoin.none_right.1 hk
    rw [Frag.after_some ha, Frag.after_none_some hb (hv k p x hr), Frag.after_some hr]
    exact EJoin.none_right.2 rfl
  · obtain ⟨rfl, s, hs, hr⟩ := hk
    rw [Frag.after_some ha, Frag.after_some hb, Frag.after_some hr]
    cases o' k with
    | none => rfl
    | some z => exact ⟨rfl, s, hs, rfl⟩

/-- **What a step of the OS state from `o` to `o'` keeps**: the cell of every object outside
`Wc`, the life of every object outside `Wr`, the absence of every cell and life (it creates
none), and the model's invariant (`State.Wf`). -/
structure OsKeeps (Wc Wr : OS.Key → Prop) (o o' : OS.State PosixExt) : Prop where
  /-- the cells outside `Wc` -/
  cells : ∀ k, ¬ Wc k → o'.contents? k = o.contents? k
  /-- the lives outside `Wr` -/
  lives : ∀ k, ¬ Wr k → o'.lifeAt k = o.lifeAt k
  /-- no cell created -/
  noCell : ∀ k, o.contents? k = none → o'.contents? k = none
  /-- no life created -/
  noLife : ∀ k, o.lifeAt k = none → o'.lifeAt k = none
  /-- the invariant kept -/
  wf : o.Wf → o'.Wf

/-- **A step of the OS state that may create objects**, as a local triple through the pair: from a
state of `P`, which meets the OS model's invariant, whose owned part `A` covers in full the cells
`Wc` and the lives `Wr` the step writes, it returns `a` without an event and with the same memory
in a state of `Q a`, keeping every cell outside `Wc` and every life outside `Wr` that exists; the
part `A` becomes its new owned part (`Res.after`), which `A'` holds; any owned frame `F` passes,
and no error. A cell or a life the step creates goes in full to the new owned part (FVM's
`Frag.after`): the frame cannot own what did not exist. The frame's preservation is FVM's
`Frag.join_after_join`, on the cells and on the records. -/
theorem ltripleO_of_run_osNew {α : Type} {x : M α} (P : St → Prop) (Q : α → St → Prop)
    (A A' : OProp) (Wc Wr : OS.Key → Prop)
    (h : ∀ o s r, P s → s.os.Wf → ViewPart r (s.mem, s.os) → A r → ∃ a s',
      x.run o s = .ret [] (.ok a, s') ∧ s'.mem = s.mem ∧ Q a s' ∧
      (∀ k, ¬ Wc k → (s.os.contents? k).isSome → s'.os.contents? k = s.os.contents? k) ∧
      (∀ k, ¬ Wr k → (s.os.lifeAt k).isSome → s'.os.lifeAt k = s.os.lifeAt k) ∧
      (s.os.Wf → s'.os.Wf) ∧
      (∀ k, Wc k → Full (r.cells (.inr k))) ∧ (∀ k, Wr k → Full (r.recs (.inr k))) ∧
      A' (r.after (s.mem, s.os) (s.mem, s'.os)))
    (F : OProp) (QE : SEAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
      (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) Outcome St Event)
    (D : DivPost Event) :
    LTriple stOsL x (fun _ s _ r => P s ∧ (A ∗ F) r) (fun v _ s _ r => Q v s ∧ (A' ∗ F) r)
      QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, ctx, hj, rR, rAF, hb, hR, hP, rA, rF, hAF, hA, hF⟩ => ?_⟩
  obtain ⟨rFR, hFR, hb'⟩ := Res.Join.assoc hAF hb.comm
  obtain ⟨a, s', hx, hm, hQ, hkc, hkl, hkw, hcc, hcr, hA'⟩ :=
    h o s rA hP hwf.2 (ViewPart.of_join hb' ⟨ctx, hj⟩) hA
  rw [wp_eq, hx]
  show Wf (stOsL.get s') ∧ own _ (stOsL.get s')
  rw [stOsL_get, hm]
  let Wl : ((BlockId × Nat) ⊕ OS.Key) → Prop := fun l => Sum.elim (fun _ => False) Wc l
  let Wb : (BlockId ⊕ OS.Key) → Prop := fun l => Sum.elim (fun _ => False) Wr l
  have hunC : ∀ l, ¬ Wl l → (cell? (s.mem, s.os) l).isSome →
      cell? (s.mem, s'.os) l = cell? (s.mem, s.os) l := by
    rintro (l | k) hl hs
    · rfl
    · change ((s.os.contents? k).map Sum.inr).isSome at hs
      show (s'.os.contents? k).map Sum.inr = (s.os.contents? k).map Sum.inr
      rw [hkc k hl (by simpa using hs)]
  have hunR : ∀ l, ¬ Wb l → (info? (s.mem, s.os) l).isSome →
      info? (s.mem, s'.os) l = info? (s.mem, s.os) l := by
    rintro (l | k) hl hs
    · rfl
    · change ((s.os.lifeAt k).map Sum.inr).isSome at hs
      show (s'.os.lifeAt k).map Sum.inr = (s.os.lifeAt k).map Sum.inr
      rw [hkl k hl (by simpa using hs)]
  have hcovC : ∀ l, Wl l → Full (rA.cells l) := by
    rintro (l | k) hl
    · exact hl.elim
    · exact hcc k hl
  have hcovR : ∀ l, Wb l → Full (rA.recs l) := by
    rintro (l | k) hl
    · exact hl.elim
    · exact hcr k hl
  have h1 : Res.Join rFR (rA.after (s.mem, s.os) (s.mem, s'.os))
      (b.after (s.mem, s.os) (s.mem, s'.os)) :=
    ⟨Frag.join_after_join hb'.comm.1 hj.1 hcovC hunC,
      Frag.join_after_join hb'.comm.2 hj.2 hcovR hunR⟩
  have h2 : InView ctx (b.after (s.mem, s.os) (s.mem, s'.os)) (s.mem, s'.os) := by
    have hc := Frag.join_after_join (r := Frag.view (cell? (s.mem, s.os))) hj.1
      (Frag.Join.emp_left_iff.2 rfl) (fun l hl => full_of_join (hb'.1 l) (hcovC l hl)) hunC
    have hr := Frag.join_after_join (r := Frag.view (info? (s.mem, s.os))) hj.2
      (Frag.Join.emp_left_iff.2 rfl) (fun l hl => full_of_join (hb'.2 l) (hcovR l hl)) hunR
    rw [Frag.after_view] at hc hr
    exact ⟨hc, hr⟩
  obtain ⟨y, hy₁, hy₂⟩ := Res.Join.assoc hFR.comm h1
  exact ⟨⟨hwf.1, hkw hwf.2⟩, _, ctx, h2, rR, y, hy₂, hR, hQ, _, rF, hy₁.comm, hA', hF⟩

/-- **A step whose run is known and changes the OS state over objects owned in full**, as a local
triple through the pair: from a state of `P`, which meets the OS model's invariant, whose owned
part `A` covers in full the cells `Wc` and the lives `Wr` the step writes (`OsKeeps`), it returns
`a` without an event and with the same memory in a state of `Q a`, the part `A` becoming its new
owned part (`Res.after`), which `A'` holds; any owned frame `F` passes, and no error. The frame's
preservation is FVM's `Frag.join_after_join`, on the cells and on the records. -/
theorem ltripleO_of_run_os {α : Type} {x : M α} (P : St → Prop) (Q : α → St → Prop)
    (A A' : OProp) (Wc Wr : OS.Key → Prop)
    (h : ∀ o s r, P s → s.os.Wf → ViewPart r (s.mem, s.os) → A r → ∃ a s',
      x.run o s = .ret [] (.ok a, s') ∧ s'.mem = s.mem ∧ Q a s' ∧ OsKeeps Wc Wr s.os s'.os ∧
      (∀ k, Wc k → Full (r.cells (.inr k))) ∧ (∀ k, Wr k → Full (r.recs (.inr k))) ∧
      A' (r.after (s.mem, s.os) (s.mem, s'.os)))
    (F : OProp) (QE : SEAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
      (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) Outcome St Event)
    (D : DivPost Event) :
    LTriple stOsL x (fun _ s _ r => P s ∧ (A ∗ F) r) (fun v _ s _ r => Q v s ∧ (A' ∗ F) r)
      QE D :=
  ltripleO_of_run_osNew P Q A A' Wc Wr (fun o s r hP hwf hv hA => by
    obtain ⟨a, s', hx, hm, hQ, hk, hcc, hcr, hA'⟩ := h o s r hP hwf hv hA
    exact ⟨a, s', hx, hm, hQ, fun k hk' _ => hk.cells k hk', fun k hk' _ => hk.lives k hk',
      hk.wf, hcc, hcr, hA'⟩) F QE D

/-! ## Kernel objects across a step -/

/-- The resources of the pair. -/
abbrev ORes := FVM.Memory.Res (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
  (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life)

/-- **An owned kernel object's cell is the state's**, for a part of the view. -/
theorem osPt_view {mm : Mem} {o : OS.State PosixExt} {r : ORes} {k : OS.Key} {p : Perm}
    {c : OS.Contents PosixExt} (hv : ViewPart r (mm, o)) (h : osPt k p c r) :
    o.contents? k = some c := by
  obtain ⟨ctx, hv⟩ := hv
  have hc := Res.cell_of_join hv h.1
  change (o.contents? k).map Sum.inr = some (Sum.inr c) at hc
  simpa using hc

/-- **An owned kernel object's cell after a step** that creates nothing holds the new
contents. -/
theorem osPt_after {mm : Mem} {o o' : OS.State PosixExt} {Wc Wr : OS.Key → Prop}
    (hk : OsKeeps Wc Wr o o') {r : ORes} {k : OS.Key} {p : Perm} {c c' : OS.Contents PosixExt}
    (h : osPt k p c r) (h' : o'.contents? k = some c') :
    osPt k p c' (r.after (mm, o) (mm, o')) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun l hl => Res.after_cell_none (h2 l hl) ?_,
    fun j => Res.after_rec_none (h3 j) ?_⟩
  · rw [Res.after_cell_some h1]
    show ((o'.contents? k).map Sum.inr).map _ = _
    rw [h']; rfl
  · rcases l with l | j
    · exact id
    · show ((o'.contents? j).map Sum.inr).isSome → ((o.contents? j).map Sum.inr).isSome
      cases hj : o.contents? j with
      | none => rw [hk.noCell j hj]; exact id
      | some _ => intro _; rfl
  · rcases j with j | j
    · exact id
    · show ((o'.lifeAt j).map Sum.inr).isSome → ((o.lifeAt j).map Sum.inr).isSome
      cases hj : o.lifeAt j with
      | none => rw [hk.noLife j hj]; exact id
      | some _ => intro _; rfl

/-- The descriptor table's cell: its slots, the versions and counters of its words. -/
theorem contents_table (o : OS.State PosixExt) : o.contents? .table = some
    { object := .table o.slots, versions := fun w => if w.key = .table then o.version w else 0
      counters := fun w => if w.key = .table then o.counterAt w else 0 } := rfl

/-- **A step that changes only the table's cell**: the other objects, their versions and
counters, and the next fresh id kept. -/
theorem osKeeps_table {o o' : OS.State PosixExt}
    (hobj : ∀ j, j ≠ .table → o'.objectAt j = o.objectAt j)
    (hver : ∀ w : OS.Word, w.key ≠ .table → o'.version w = o.version w)
    (hcnt : ∀ w, o'.counterAt w = o.counterAt w) (hn : o'.next = o.next) :
    OsKeeps (· = .table) (fun _ => False) o o' := by
  have hc : ∀ j, j ≠ .table → o'.contents? j = o.contents? j := by
    intro j hj
    simp only [OS.State.contents?, hobj j hj, hcnt]
    congr 1; funext x; congr 1; funext w
    by_cases hw : w.key = j
    · simp only [hw, ite_true, hver w (hw ▸ hj)]
    · simp only [hw, ite_false]
  have hl : ∀ j, o'.lifeAt j = o.lifeAt j := by
    intro j
    by_cases hj : j = .table
    · subst hj; rfl
    · rw [OS.State.lifeAt, OS.State.lifeAt, hc j hj, hn]
  refine ⟨hc, fun j _ => hl j, fun j h => ?_, fun j h => by rw [hl j]; exact h, fun hw => ?_⟩
  · by_cases hj : j = .table
    · subst hj; simp [contents_table] at h
    · rw [hc j hj]; exact h
  · intro j i hi hs
    have hj : j ≠ .table := by rintro rfl; cases hi
    rw [hn]; rw [hc j hj] at hs; exact hw j i hi hs

/-- **The table after `close`'s table section**: its slots `slots'`, its sharers kept. -/
theorem fdTable_after {mm : Mem} {o o' : OS.State PosixExt}
    (hk : OsKeeps (· = .table) (fun _ => False) o o') {r : ORes} {slots slots' : List OS.Slot}
    (hv : ViewPart r (mm, o)) (h : fdTable Perm.full slots r) (hs : o'.slots = slots')
    (hcnt : o'.counterAt .tableSharers = o.counterAt .tableSharers) :
    fdTable Perm.full slots' (r.after (mm, o) (mm, o')) := by
  obtain ⟨c, -, hsh, hpt⟩ := h
  have hc := osPt_view hv hpt
  rw [contents_table] at hc
  cases hc
  refine ⟨_, by rw [hs], ?_, osPt_after hk hpt (contents_table o')⟩
  simpa [hcnt] using hsh

/-- The full table's cell is held in full. -/
theorem fdTable_full {r : ORes} {slots : List OS.Slot} (h : fdTable Perm.full slots r) :
    Full (r.cells (.inr .table)) := by
  obtain ⟨c, -, -, hpt⟩ := h
  exact ⟨_, hpt.1⟩

/-- `close`'s table section on a free slot keeps all but the table's cell. -/
theorem osKeeps_bumpLock (o : OS.State PosixExt) :
    OsKeeps (· = .table) (fun _ => False) o (o.bumpAll [.tableLock]) := by
  refine osKeeps_table (fun j hj => by cases j <;> first | rfl | exact absurd rfl hj)
    (fun w hw => ?_) (fun _ => rfl) rfl
  rw [OS.State.version_bumpAll]
  have : w ≠ .tableLock := by rintro rfl; exact hw rfl
  simp [Ne.symm this]

/-- `close`'s table section on a slot that names a description keeps all but the table's
cell. -/
theorem osKeeps_freeSlot (o : OS.State PosixExt) (k : Nat) :
    OsKeeps (· = .table) (fun _ => False) o ((o.freeSlot k).bumpAll [.slot k, .tableLock]) := by
  refine osKeeps_table (fun j hj => by cases j <;> first | rfl | exact absurd rfl hj)
    (fun w hw => ?_) (fun _ => rfl) rfl
  rw [OS.State.version_bumpAll]
  have h1 : w ≠ .tableLock := by rintro rfl; exact hw rfl
  have h2 : w ≠ .slot k := by rintro rfl; exact hw rfl
  simp only [List.count_cons, List.count_nil, beq_iff_eq, Ne.symm h1, Ne.symm h2, ite_false,
    Nat.add_zero]
  rfl

/-! ## The flush of a description's last reference -/

/-- **A list of entries without the entries of key `d`** reads as the list at every other key. -/
theorem lookup_filter_ne {β : Type} (l : List (Nat × β)) {d d' : Nat} (h : d' ≠ d) :
    (l.filter (·.1 != d)).lookup d' = l.lookup d' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, x⟩ := p
    by_cases ha : a = d
    · subst ha
      have hb : (d' == a) = false := by simpa using h
      simp [List.lookup, ih, hb]
    · by_cases hd : d' = a <;> simp [List.lookup, ih, ha, hd]

/-- **A list of entries without the entries of key `d`** has none at `d`. -/
theorem lookup_filter_self {β : Type} (l : List (Nat × β)) (d : Nat) :
    (l.filter (·.1 != d)).lookup d = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, x⟩ := p
    by_cases ha : a = d
    · subst ha; simp [ih]
    · have hb : (d == a) = false := by simpa using Ne.symm ha
      simp [List.lookup, ih, ha, hb]

/-- The OS state after the flush of description `d`'s last reference: its count dead, the
description dropped. -/
def flushed (o : OS.State PosixExt) (d : Nat) : OS.State PosixExt :=
  (o.setCounter (.referenceCount d) OS.Linux.deadCount).dropDescription d

/-- After the flush, description `d` has no cell. -/
theorem flushed_gone (o : OS.State PosixExt) (d : Nat) :
    (flushed o d).contents? (.description d) = none := by
  simp [flushed, OS.State.contents?, OS.State.objectAt, OS.State.descriptionAt,
    OS.State.dropDescription, lookup_filter_self]

/-- **The flush keeps every object but description `d`**: cells, lives, the invariant. -/
theorem osKeeps_flush (o : OS.State PosixExt) (d : Nat) :
    OsKeeps (· = .description d) (· = .description d) o (flushed o d) := by
  have hc : ∀ j, j ≠ .description d → (flushed o d).contents? j = o.contents? j := by
    intro j hj
    have ho : (flushed o d).objectAt j = o.objectAt j := by
      cases j with
      | description d' =>
        have : d' ≠ d := fun h => hj (h ▸ rfl)
        simp [flushed, OS.State.objectAt, OS.State.descriptionAt, OS.State.dropDescription,
          OS.State.setCounter, lookup_filter_ne _ this]
      | _ => rfl
    simp only [OS.State.contents?, ho]
    congr 1; funext x; congr 1; funext w
    by_cases hw : w.key = j
    · have hne : w ≠ .referenceCount d := by rintro rfl; exact hj hw.symm
      simp [hw, flushed, OS.State.counterAt, OS.State.setCounter, OS.State.dropDescription,
        OS.lookup_setEntry, hne]
    · simp only [hw, ite_false]
  refine ⟨hc, fun j hj => by rw [OS.State.lifeAt, hc j hj]; rfl, fun j h => ?_, fun j h => ?_,
    fun hw j i hi hs => ?_⟩
  · by_cases hj : j = .description d
    · subst hj; exact flushed_gone o d
    · rw [hc j hj]; exact h
  · by_cases hj : j = .description d
    · subst hj
      cases hco : o.contents? (.description d) with
      | some _ => simp [OS.State.lifeAt, hco, OS.Life.of] at h
      | none =>
        rw [OS.State.lifeAt, flushed_gone]
        rw [OS.State.lifeAt, hco] at h
        exact h
    · rw [OS.State.lifeAt, hc j hj]; exact h
  · by_cases hj : j = .description d
    · subst hj; rw [flushed_gone] at hs; cases hs
    · rw [hc j hj] at hs; exact hw j i hi hs

/-- After the flush, description `d`, below the next fresh id, is closed for good. -/
theorem flushed_closed (o : OS.State PosixExt) {d : Nat} (h : d < o.next) :
    (flushed o d).lifeAt (.description d) = some .closed := by
  rw [OS.State.lifeAt, flushed_gone]
  simp [OS.Life.of, OS.Key.id?, flushed, OS.State.dropDescription, OS.State.setCounter, h]

/-- **An owned record after a step** holds the new life. -/
theorem osRec_after {mm : Mem} {o o' : OS.State PosixExt} {Wc Wr : OS.Key → Prop}
    (hk : OsKeeps Wc Wr o o') {r : ORes} {k : OS.Key} {p : Perm} {l l' : OS.Life}
    (h : osRec k p l r) (h' : o'.lifeAt k = some l') :
    osRec k p l' (r.after (mm, o) (mm, o')) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun j hj => Res.after_rec_none (h2 j hj) ?_,
    fun c => Res.after_cell_none (h3 c) ?_⟩
  · rw [Res.after_rec_some h1]
    show ((o'.lifeAt k).map Sum.inr).map _ = _
    rw [h']; rfl
  · rcases j with j | j
    · exact id
    · show ((o'.lifeAt j).map Sum.inr).isSome → ((o.lifeAt j).map Sum.inr).isSome
      cases hj : o.lifeAt j with
      | none => rw [hk.noLife j hj]; exact id
      | some _ => intro _; rfl
  · rcases c with c | c
    · exact id
    · show ((o'.contents? c).map Sum.inr).isSome → ((o.contents? c).map Sum.inr).isSome
      cases hj : o.contents? c with
      | none => rw [hk.noCell c hj]; exact id
      | some _ => intro _; rfl

/-- **An owned cell that a step removes** leaves nothing owned. -/
theorem osPt_after_gone {mm : Mem} {o o' : OS.State PosixExt} {Wc Wr : OS.Key → Prop}
    (hk : OsKeeps Wc Wr o o') {r : ORes} {k : OS.Key} {p : Perm} {c : OS.Contents PosixExt}
    (h : osPt k p c r) (h' : o'.contents? k = none) :
    r.after (mm, o) (mm, o') = FVM.Memory.Res.emp := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : ∀ l, (r.after (mm, o) (mm, o')).cells l = none := by
    intro l
    by_cases hl : l = .inr k
    · subst hl
      rw [Res.after_cell_some h1]
      show ((o'.contents? k).map Sum.inr).map _ = none
      rw [h']; rfl
    · refine Res.after_cell_none (h2 l hl) ?_
      rcases l with l | j
      · exact id
      · show ((o'.contents? j).map Sum.inr).isSome → ((o.contents? j).map Sum.inr).isSome
        cases hj : o.contents? j with
        | none => rw [hk.noCell j hj]; exact id
        | some _ => intro _; rfl
  have hr : ∀ j, (r.after (mm, o) (mm, o')).recs j = none := by
    intro j
    refine Res.after_rec_none (h3 j) ?_
    rcases j with j | j
    · exact id
    · show ((o'.lifeAt j).map Sum.inr).isSome → ((o.lifeAt j).map Sum.inr).isSome
      cases hj : o.lifeAt j with
      | none => rw [hk.noLife j hj]; exact id
      | some _ => intro _; rfl
  show FVM.Memory.Res.mk _ _ = FVM.Memory.Res.mk _ _
  congr 1
  · funext l; exact hc l
  · funext j; exact hr j

/-- **Description `d` whole, its last reference**: its cell, its fields `e`, its reference count
`1`, and its record open, owned in full. -/
def descLast (d : Nat) (e : OS.Description) : OProp := fun r =>
  ∃ c : OS.Contents PosixExt, c.object = .description e ∧ c.counters (.referenceCount d) = 1 ∧
    (osPt (.description d) Perm.full c ∗ osRec (.description d) Perm.full .open) r

/-- **Description `d` after its flush**: closed for good, its record owned in full. -/
theorem descLast_after {mm : Mem} {o : OS.State PosixExt} {d : Nat} {e : OS.Description}
    {r : ORes} (hv : ViewPart r (mm, o)) (hlt : d < o.next) (h : descLast d e r) :
    osRec (.description d) Perm.full .closed (r.after (mm, o) (mm, flushed o d)) := by
  obtain ⟨c, -, -, r₁, r₂, hj, h₁, h₂⟩ := h
  have hk := osKeeps_flush o d
  obtain ⟨ctx, hv⟩ := hv
  have hJ : FVM.Memory.Res.Join (r₁.after (mm, o) (mm, flushed o d))
      (r₂.after (mm, o) (mm, flushed o d)) (r.after (mm, o) (mm, flushed o d)) := by
    refine ⟨frag_after_join hj.1 (fun l p x hl => Res.cell_of_join hv hl) ?_,
      frag_after_join hj.2 (fun l p x hl => Res.info_of_join hv hl) ?_⟩
    · rintro (l | j) hl
      · exact hl
      · show ((flushed o d).contents? j).map Sum.inr = none
        change (o.contents? j).map Sum.inr = none at hl
        cases hj : o.contents? j with
        | none => rw [hk.noCell j hj]; rfl
        | some _ => rw [hj] at hl; cases hl
    · rintro (l | j) hl
      · exact hl
      · show ((flushed o d).lifeAt j).map Sum.inr = none
        change (o.lifeAt j).map Sum.inr = none at hl
        cases hj : o.lifeAt j with
        | none => rw [hk.noLife j hj]; rfl
        | some _ => rw [hj] at hl; cases hl
  rw [osPt_after_gone hk h₁ (flushed_gone o d)] at hJ
  rw [FVM.Memory.Res.Join.emp_left_iff.1 hJ]
  exact osRec_after hk h₂ (flushed_closed o hlt)

/-! ## Assertions through the pair -/

/-- A pure fact beside a memory assertion read in the pair. -/
theorem sep_inl_and {G : OProp} {φ : Prop} {Y : LProp} {r : ORes} :
    (G ∗ MProp.inl (fun a => φ ∧ Y a)) r ↔ φ ∧ (G ∗ MProp.inl Y) r := by
  constructor
  · rintro ⟨a, b', hj, hG, x, ⟨hφ, hY⟩, rfl⟩
    exact ⟨hφ, a, _, hj, hG, x, hY, rfl⟩
  · rintro ⟨hφ, a, b', hj, hG, x, hY, rfl⟩
    exact ⟨a, _, hj, hG, x, ⟨hφ, hY⟩, rfl⟩

/-! ## `close` on a descriptor that names no description -/

section Ebadf
variable [Who]

/-- **`close` of a descriptor that names no description, called**: from the caller's state `s₀`
(`PosixCall`), whose `errno` object is block `b` and may be written (`hw`, `hN`), owning the
descriptor table whole, with slot `k` free, and `errno ↦ v`: the call returns `-1`, `errno` holds
`EBADF` (9), the table keeps its slots (the section writes only its lock word's version), the
caller's state is kept (`PosixKept`); no error, no divergence. -/
theorem ltripleO_call_close_ebadf {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {k : Nat} (hk : k < 2 ^ 32)
    (hc : PosixCall m d dc .close [fdArg k] tys site s₀) {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc [fdArg k] tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc [fdArg k] tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc [fdArg k] tys site) s₀) b = true)
    {slots : List OS.Slot} (hfree : slots.getD k .free = .free) (v : BitVec 32) (F : OProp)
    (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, [fdArg k], tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable Perm.full slots ∗ (ownErrno b v).inl ∗ F) r)
      (fun x _ s _ r => (x = .ret (.int 32 (.val (BitVec.ofInt 32 (-1)))) ∧ PosixKept s₀ s) ∧
        (fdTable Perm.full slots ∗ (ownErrno b (errnoAfter (some 9) v)).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  let e := envOf d dc [fdArg k] tys site
  let t₁ := (pushEnv e s₀).setOs ((pushEnv e s₀).os.bumpAll [.tableLock])
  let G : OProp := fdTable Perm.full slots ∗ (ownErrno b v).inl ∗ F
  let G' : OProp := fdTable Perm.full slots ∗ (ownErrno b (errnoAfter (some 9) v)).inl ∗ F
  refine ltripleO_call_posix hc.decl hc.builtin hc.replaces
    (A := fun as _ s _ r => (as = [fdArg k] ∧ s = s₀) ∧ G r)
    (B := fun _ x _ s _ r => (x = .int 32 (.val (BitVec.ofInt 32 (-1))) ∧ PosixKept s₀ s) ∧ G' r)
    (N := fun _ _ _ _ _ => False) ?_ (fun _ _ _ _ _ hA => by
      obtain ⟨⟨-, rfl⟩, -⟩ := hA; exact hc.pending) (fun as => ?_) (fun as x => ?_)
    (fun _ => LTriple.of_false fun _ _ _ _ h => h)
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = [fdArg k] ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (e := e) (by subst hs; exact hc.checked o _ rfl rfl)
        hc.poison hc.prelude (by subst hs; exact hc.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · refine (LTriple.pure_pre fun (has : as = [fdArg k]) => ?_).pre fun _ _ _ _ h => ⟨h.1.1, h⟩
    subst has
    -- the finish: `errno` set, `-1` returned
    have hfin : LTriple stOsL (Sys.posixFinish .close e dc
        (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩)) : M Libc.Res)
        (fun _ s _ r => s = t₁ ∧ G r)
        (fun x _ s _ r => (x = .ret (.int 32 (.val (BitVec.ofInt 32 (-1)))) ∧
          PosixKept (pushEnv e s₀) s) ∧ G' r) (fun _ _ _ _ => False) DivPost.total := by
      have hE₁ : ErrnoAt t₁ b := ErrnoAt.congr hE rfl rfl
      have h₀ := LTriple.frame (fdTable Perm.full slots ∗ F) (LTriple.withOs
        (keepsOs_errnoSet e dc _ _) (ltripleL_errnoSet_own e dc (some 9) t₁ hE₁ (fun _ => hw)
          (fun _ => hN) v MProp.emp))
      show LTriple stOsL (Libc.errnoSet e dc (some 9).isSome (some 9) >>= fun _ =>
        pure (Libc.Res.ret (Sys.posixVal .close (-1)))) _ _ _ _
      refine LTriple.bind (h₀.conseq (Q' := fun _ _ s _ r => PosixKept (pushEnv e s₀) s ∧ G' r)
        (QE' := fun _ _ _ _ => False) ?_ ?_ ?_) fun _ =>
        (LTriple.pure _).pre fun _ _ _ _ ⟨hk', hr⟩ => ⟨⟨rfl, hk'⟩, hr⟩
      · rintro _ s _ r ⟨hs, hr⟩
        have hr' : ((fdTable Perm.full slots ∗ F) ∗ (ownErrno b v).inl) r :=
          sep_ac (P := fdTable Perm.full slots ∗ (ownErrno b v).inl ∗ F) (by ac_rfl) hr
        exact sep_mono (fun _ ⟨a, ha, he⟩ => ⟨a, ⟨hs, by rw [MProp.sep_emp]; exact ha⟩, he⟩) _ hr'
      · rintro _ _ s _ r hr
        obtain ⟨⟨hmo, hg⟩, hr⟩ := sep_inl_and.1 hr
        rw [MProp.sep_emp] at hr
        refine ⟨⟨?_, ?_, ?_, ?_⟩, sep_ac
          (Q := fdTable Perm.full slots ∗ (ownErrno b (errnoAfter (some 9) v)).inl ∗ F)
          (by ac_rfl) hr⟩
        · rw [← hmo]; rfl
        · rw [← hmo]; rfl
        · exact hg
        · rw [← hmo]; exact hc.started
      · rintro _ _ _ _ ⟨_, _, _, _, _, hf, _⟩
        exact hf.elim
    refine (ltripleO_withLimits_of (fun s₀' s => PosixKept s₀' s) e _ Libc.Res.endsRun s₀
      (fun s h => ⟨by rw [h.1]; rfl, h.2.1, h.2.2.1, h.2.2.2⟩)
      (B := fun x => x = .ret (.int 32 (.val (BitVec.ofInt 32 (-1))))) (F' := fun _ => G') ?_
      (fun x hx => by subst hx; rfl)).conseq
      (fun _ _ _ _ ⟨⟨_, hs'⟩, hr⟩ => ⟨hs', hr⟩)
      (fun _ _ _ _ _ ⟨⟨hx, hk'⟩, hq⟩ => Or.inl ⟨_, hx, ⟨rfl, hk'⟩, hq⟩)
      (fun _ _ _ _ h => h)
    show LTriple stOsL (Sys.execPosix cfg .close e dc [fdArg k] : M Libc.Res) _ _ _ _
    rw [execPosix_close_first cfg rfl dc hk]
    refine LTriple.bind (ltripleO_of_run_os (fun s => s = pushEnv e s₀)
      (fun a s' => a = .done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩) ∧ s' = t₁)
      (fdTable Perm.full slots) (fdTable Perm.full slots) (· = .table) (fun _ => False) ?_
      ((ownErrno b v).inl ∗ F) _ _) fun a => ?_
    · rintro o s r rfl - hv hT
      have hsl : (pushEnv e s₀).os.slots = slots := by
        obtain ⟨c, hco, -, hpt⟩ := hT
        have h := osPt_view hv hpt
        rw [contents_table] at h
        cases h
        cases hco
        rfl
      have hsk : (pushEnv e s₀).os.slotAt k = .free := by
        show (pushEnv e s₀).os.slots.getD k .free = .free
        rw [hsl, hfree]
      have hfr : OS.slotDescription ((pushEnv e s₀).os.wordValue (.slot k)) = none := by
        simp only [OS.State.wordValue, hsk]; rfl
      exact ⟨.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩), t₁,
        run_exec_close_free cfg _ hk o _ hc.main hc.started hfr hsrc, rfl, ⟨rfl, rfl⟩,
        osKeeps_bumpLock _, fun _ h => h ▸ fdTable_full hT, fun _ h => h.elim,
        fdTable_after (osKeeps_bumpLock _) hv hT hsl rfl⟩
    · refine (LTriple.pure_pre (P := fun _ s _ r => s = t₁ ∧ G r)
        (φ := a = .done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩)) fun ha => ?_).pre ?_
      · subst ha; exact hfin
      · rintro _ _ _ _ ⟨⟨ha, hs⟩, hr⟩; exact ⟨ha, hs, hr⟩
  · exact ltripleO_of_run (fun s => (x = .int 32 (.val (BitVec.ofInt 32 (-1))) ∧ PosixKept s₀ s))
      (fun x' s => (Ret.ret x' = Ret.ret (.int 32 (.val (BitVec.ofInt 32 (-1)))) ∧
        PosixKept s₀ s))
      (fun o s ⟨hx, hs⟩ => ⟨x, s, run_builtinResult hc.result, rfl, rfl, by rw [hx], hs⟩) _ _ _

end Ebadf

/-! ## `close` of an outside stream's last descriptor -/

/-- The assertions of the pair. -/
abbrev OAssn := SAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
  (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) St Event

/-- The error assertions of the pair. -/
abbrev OEAssn := SEAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
  (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) Outcome St Event

/-- **A local triple from one per start state**: the start state fixed as `t`. -/
theorem ltripleO_fix {α : Type} {x : M α} {P : OAssn} {Q : α → OAssn} {QE : OEAssn}
    {D : DivPost Event} (h : ∀ t, LTriple stOsL x (fun o s hi r => s = t ∧ P o s hi r) Q QE D) :
    LTriple stOsL x P Q QE D := by
  intro R
  exact ⟨fun o s hi ⟨hwf, hown⟩ => ((h s) R).le_wp o s hi
    ⟨hwf, own_mono (sep_mono fun _ hp => ⟨rfl, hp⟩) hown⟩⟩

/-- The C `int` a `close` returns. -/
abbrev closeRet (n : Int) : Ret := .ret (.int 32 (.val (BitVec.ofInt 32 n)))

/-- A flush gives `0` or an error. -/
theorem closeResult_cases (c : Nat) :
    closeResult c = .value 0 ∨ ∃ er, closeResult c = .error er := by
  unfold closeResult
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- **The outside stream behind description `d`**, from its fields. -/
theorem streamOf_of {o : OS.State PosixExt} {d x : Nat} {de : OS.Description}
    (h : o.descriptionAt d = some de) (ht : de.target = .stream x) :
    OS.Linux.Close.streamOf o d = some x := by
  cases de
  simp only at ht
  subst ht
  simp [OS.Linux.Close.streamOf, h]

section Stream
variable [Who]

/-- **`close`'s first call on a descriptor that names description `d`**: the slot freed, the flush
of `d` next. -/
theorem run_exec_close_open (cfg : SemCfg) (ptr : Nat → Val) {k d : Nat} (hk : k < 2 ^ 32)
    (o : Orc) (s : St) (hm : Sys.mainOnly ‹Who› = true) (hs : s.os.started = true)
    (hd : OS.slotDescription (s.os.wordValue (.slot k)) = some d)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg ptr (Sys.posixNumber .close) [k] : M Sys.Ret).run o s =
      .ret [] (.ok (.next (.close (.flush d))),
        s.setOs ((s.os.freeSlot k).bumpAll [.slot k, .tableLock])) := by
  rw [Sys.exec_oracle hsrc]
  simp only [Sys.onMain_of_mainOnly hm]
  rw [run_bind_ret (run_ensureStarted cfg o s hs), call_close ptr hk]
  exact run_section_table_open cfg o s hd hsrc

/-- **`close` failing with error `er`** after its sections (`posixFinish`): from the state `t`
whose `errno` object is block `b` and may be written, `errno ↦ v` becomes `errno ↦ er`, `-1`
returned; only the memory changes, its global part kept; any OS-side `G` passes. -/
theorem ltripleO_finish_close_error (e : EnvFrame) (dc : Decl) (er : OS.Errno) (t : St)
    {b : BlockId} (hE : ErrnoAt t b)
    (hw : (e.attrs.mem.errnomem.excludes .write ||
      t.acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased t b = true) (v : BitVec 32) (G : OProp) :
    LTriple stOsL (Sys.posixFinish .close e dc (.done (.error er)) : M Libc.Res)
      (fun _ s _ r => s = t ∧ (G ∗ (ownErrno b v).inl) r)
      (fun x _ s _ r => (x = .ret (.int 32 (.val (BitVec.ofInt 32 (-1)))) ∧ MemOnly t s ∧
        globOf s.mem = globOf t.mem) ∧ (G ∗ (ownErrno b (BitVec.ofNat 32 er.code)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have h₀ := LTriple.frame G (LTriple.withOs (keepsOs_errnoSet e dc _ _)
    (ltripleL_errnoSet_own e dc (some er.code) t hE (fun _ => hw) (fun _ => hN) v MProp.emp))
  show LTriple stOsL (Libc.errnoSet e dc (some er.code).isSome (some er.code) >>= fun _ =>
    pure (Libc.Res.ret (Sys.posixVal .close (-1)))) _ _ _ _
  refine LTriple.bind (h₀.conseq (Q' := fun _ _ s _ r => (MemOnly t s ∧
      globOf s.mem = globOf t.mem) ∧ (G ∗ (ownErrno b (BitVec.ofNat 32 er.code)).inl) r)
      (QE' := fun _ _ _ _ => False) ?_ ?_ ?_) fun _ =>
    (LTriple.pure _).pre fun _ _ _ _ ⟨hk', hr⟩ => ⟨⟨rfl, hk'⟩, hr⟩
  · rintro _ s _ r ⟨hs, hr⟩
    exact sep_mono (fun _ ⟨a, ha, he⟩ => ⟨a, ⟨hs, by rw [MProp.sep_emp]; exact ha⟩, he⟩) _ hr
  · rintro _ _ s _ r hr
    obtain ⟨hφ, hr⟩ := sep_inl_and.1 hr
    rw [MProp.sep_emp] at hr
    exact ⟨hφ, hr⟩
  · rintro _ _ _ _ ⟨_, _, _, _, _, hf, _⟩
    exact hf.elim

/-- **`close` of an outside stream's last descriptor, called**: from the caller's state `s₀`
(`PosixCall`), whose `errno` object is block `b` and may be written (`hw`, `hN`), owning the
descriptor table whole with slot `k` naming description `dd`, that description whole with its
last reference (`descLast`), over outside stream `x`, and `errno ↦ v`: the call frees the slot
(the table section), then flushes the stream and drops the description (the flush, a second
step); it returns `0`, or `-1` with `errno` set to the environment's error; the description is
closed for good, the caller's state kept (`PosixKept`); no error, no divergence. -/
theorem ltripleO_call_close_stream {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {k : Nat} (hk : k < 2 ^ 32)
    (hc : PosixCall m d dc .close [fdArg k] tys site s₀) {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc [fdArg k] tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc [fdArg k] tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc [fdArg k] tys site) s₀) b = true)
    {slots : List OS.Slot} {dd : Nat} {cx : Bool} (hslot : slots.getD k .free = OS.Slot.open dd cx)
    {de : OS.Description} {x : Nat} (htgt : de.target = .stream x) (v : BitVec 32)
    (F : OProp) (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, [fdArg k], tys, site⟩)
      (fun _ s _ r => s = s₀ ∧
        (fdTable Perm.full slots ∗ descLast dd de ∗ (ownErrno b v).inl ∗ F) r)
      (fun y _ s _ r => ((y = closeRet 0 ∨ y = closeRet (-1)) ∧ PosixKept s₀ s) ∧
        (fdTable Perm.full (slots.set k .free) ∗ osRec (.description dd) Perm.full .closed ∗
          MProp.inl (fun a => ∃ v', ownErrno b v' a) ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  let e := envOf d dc [fdArg k] tys site
  let c₁ : OS.Linux.Call Val := .close (.flush dd)
  let e₂ : EnvFrame := { e with sys := some c₁ }
  let o₁ := (s₀.os.freeSlot k).bumpAll [.slot k, .tableLock]
  let s₁ := s₀.setOs o₁
  let G₁ : OProp :=
    fdTable Perm.full (slots.set k .free) ∗ descLast dd de ∗ (ownErrno b v).inl ∗ F
  let Gf : OProp := fdTable Perm.full (slots.set k .free) ∗
    osRec (.description dd) Perm.full .closed ∗ MProp.inl (fun a => ∃ v', ownErrno b v' a) ∗ F
  have hstep2 : LTriple stOsL (frameLoop cfg m e₂) (fun _ s _ r => s = s₁ ∧ G₁ r)
      (fun y _ s _ r => ((y = closeRet 0 ∨ y = closeRet (-1)) ∧ PosixKept s₀ s) ∧ Gf r)
      (fun _ _ _ _ => False) DivPost.total := by
    refine ltripleO_frame_posix (e := e₂) rfl rfl hc.decl hc.builtin hc.replaces
      (A := fun as _ s _ r => (as = [fdArg k] ∧ s = s₁) ∧ G₁ r)
      (B := fun _ y _ s _ r => ((Ret.ret y = closeRet 0 ∨ Ret.ret y = closeRet (-1)) ∧
        PosixKept s₀ s) ∧ Gf r)
      (N := fun _ _ _ _ _ => False) ?_ (fun _ _ _ _ _ hA => by
        obtain ⟨⟨-, rfl⟩, -⟩ := hA; exact hc.pending) (fun as => ?_) (fun as y => ?_)
      (fun _ => LTriple.of_false fun _ _ _ _ h => h)
    · exact ltripleO_of_run (fun s => s = s₁) (fun as s => as = [fdArg k] ∧ s = s₁)
        (fun o s hs => ⟨_, s, run_prelude (e := e₂) (by subst hs; exact hc.checked o _ rfl rfl)
          hc.poison hc.prelude (by subst hs; exact hc.kinds), rfl, rfl, rfl, hs⟩) _ _ _
    · refine (LTriple.pure_pre fun (has : as = [fdArg k]) => ?_).pre
        fun _ _ _ _ h => ⟨h.1.1, h⟩
      subst has
      refine (ltripleO_withLimits_of (fun s₀' s => PosixKept s₀' s) e₂ _ Libc.Res.endsRun s₁
        (fun s h => ⟨by rw [h.1]; rfl, h.2.1, h.2.2.1, h.2.2.2⟩)
        (B := fun y => y = .ret (.int 32 (.val (BitVec.ofInt 32 0))) ∨
          y = .ret (.int 32 (.val (BitVec.ofInt 32 (-1)))))
        (F' := fun _ => Gf) ?_ (fun y hy => by rcases hy with rfl | rfl <;> rfl)).conseq
        (fun _ _ _ _ ⟨⟨_, hs'⟩, hr⟩ => ⟨hs', hr⟩) ?post (fun _ _ _ _ h => h)
      case post =>
        rintro y _ s _ r ⟨⟨hy, hk'⟩, hq⟩
        rcases hy with rfl | rfl
        · exact Or.inl ⟨_, rfl, ⟨Or.inl rfl, hk'⟩, hq⟩
        · exact Or.inl ⟨_, rfl, ⟨Or.inr rfl, hk'⟩, hq⟩
      show LTriple stOsL (Sys.resume cfg c₁ >>= Sys.posixFinish .close e₂ dc) _ _ _ _
      rw [Sys.resume_oracle hsrc, Sys.onMain_of_mainOnly hc.main]
      refine LTriple.bind ((ltripleO_of_run_os (fun s => s = pushEnv e₂ s₁)
        (fun a s' => (∃ cc, a = .done (closeResult cc)) ∧ s'.os = flushed o₁ dd ∧
          s'.mem = s₀.mem ∧ s'.acts = (pushEnv e₂ s₁).acts ∧ s'.addrs = s₀.addrs ∧
          s'.tagged = s₀.tagged)
        (descLast dd de) (osRec (.description dd) Perm.full .closed)
        (· = .description dd) (· = .description dd) ?_
        (fdTable Perm.full (slots.set k .free) ∗ (ownErrno b v).inl ∗ F) _ _).pre ?_)
        fun a => ?_
      · rintro o s r rfl hwf hv hA
        have hA₀ := hA
        obtain ⟨c, hobj, hcnt, r₁, r₂, hj, h₁, h₂⟩ := hA
        have hcon : o₁.contents? (.description dd) = some c :=
          osPt_view (ViewPart.of_join hj hv) h₁
        have hdesc : o₁.descriptionAt dd = some de ∧ o₁.counterAt (.referenceCount dd) = 1 := by
          cases hd : o₁.descriptionAt dd with
          | none =>
            have h0 : o₁.contents? (.description dd) = none := by
              simp [OS.State.contents?, OS.State.objectAt, hd]
            rw [h0] at hcon; cases hcon
          | some de' =>
            have h0 : o₁.contents? (.description dd) = some
                { object := .description de'
                  versions := fun w => if w.key = .description dd then o₁.version w else 0
                  counters := fun w => if w.key = .description dd then o₁.counterAt w else 0 } := by
              simp [OS.State.contents?, OS.State.objectAt, hd]
            rw [h0] at hcon
            cases hcon
            have he : de' = de := OS.Object.description.inj hobj
            exact ⟨by rw [he], by simpa [OS.Word.key] using hcnt⟩
        have hlt : dd < o₁.next := hwf (.description dd) dd rfl
          (by show (o₁.contents? (.description dd)).isSome = true; rw [hcon]; rfl)
        obtain ⟨cc, t, hrun, hos, hmem, hacts, haddrs, htag⟩ :=
          run_section_flush cfg o (pushEnv e₂ s₁) hdesc.2 (streamOf_of hdesc.1 htgt) hsrc
        have hos' : t.os = flushed o₁ dd := hos
        refine ⟨_, t, hrun, hmem, ⟨⟨cc, rfl⟩, hos', hmem, hacts, haddrs, htag⟩, ?_,
          fun _ h => h ▸ full_of_join (hj.1 _) ⟨_, h₁.1⟩,
          fun _ h => h ▸ full_of_join (hj.comm.2 _) ⟨_, h₂.1⟩, ?_⟩
        · rw [hos']; exact osKeeps_flush _ _
        · rw [hos']; exact descLast_after hv hlt hA₀
      · rintro _ s _ r ⟨hs, hr⟩
        exact ⟨hs, sep_ac (P := fdTable Perm.full (slots.set k .free) ∗ descLast dd de ∗
          (ownErrno b v).inl ∗ F) (by ac_rfl) hr⟩
      · refine ltripleO_fix fun t => ?_
        refine (LTriple.pure_pre (P := fun _ s _ r => s = t ∧
            (osRec (.description dd) Perm.full .closed ∗ fdTable Perm.full (slots.set k .free) ∗
              (ownErrno b v).inl ∗ F) r)
          (φ := (∃ cc, a = .done (closeResult cc)) ∧ t.os = flushed o₁ dd ∧ t.mem = s₀.mem ∧
            t.acts = (pushEnv e₂ s₁).acts ∧ t.addrs = s₀.addrs ∧ t.tagged = s₀.tagged)
          fun hφ => ?_).pre ?pre2
        case pre2 =>
          rintro _ s _ r ⟨rfl, hQ, hr⟩
          exact ⟨hQ, rfl, hr⟩
        obtain ⟨⟨cc, rfl⟩, hos, hmem, hacts, haddrs, htag⟩ := hφ
        have hkept : ∀ s : St, s.acts = t.acts → s.addrs = t.addrs →
            globOf s.mem = globOf t.mem → s.os = t.os → PosixKept (pushEnv e₂ s₁) s := by
          intro s h1 h2 h3 h4
          refine ⟨h1.trans hacts, h2.trans haddrs, by rw [h3, hmem]; rfl, ?_⟩
          rw [h4, hos]; exact hc.started
        rcases closeResult_cases cc with h0 | ⟨er, he⟩
        · rw [h0]
          refine (LTriple.pure _).pre fun _ s _ r ⟨hs, hr⟩ => ?_
          subst hs
          refine ⟨⟨Or.inl rfl, hkept _ rfl rfl rfl rfl⟩, ?_⟩
          have hr' := sep_ac (P := osRec (.description dd) Perm.full .closed ∗
            fdTable Perm.full (slots.set k .free) ∗ (ownErrno b v).inl ∗ F)
            (Q := (fdTable Perm.full (slots.set k .free) ∗
              osRec (.description dd) Perm.full .closed ∗ F) ∗ (ownErrno b v).inl)
            (by ac_rfl) hr
          exact sep_ac (P := ((fdTable Perm.full (slots.set k .free) ∗
              osRec (.description dd) Perm.full .closed ∗ F) ∗
              MProp.inl (fun a => ∃ v', ownErrno b v' a)))
            (Q := (fdTable Perm.full (slots.set k .free) ∗
              osRec (.description dd) Perm.full .closed ∗
              MProp.inl (fun a => ∃ v', ownErrno b v' a) ∗ F)) (by ac_rfl)
            (sep_mono (fun _ ⟨a', ha, he'⟩ => ⟨a', ⟨v, ha⟩, he'⟩) _ hr')
        · rw [he]
          have hE₂ : ErrnoAt t b := ErrnoAt.congr hE (by rw [haddrs]) (by rw [hmem])
          have hw₂ : (e₂.attrs.mem.errnomem.excludes .write ||
              t.acts.any (·.errnomem.excludes .write)) = false := by
            rw [hacts]; exact hw
          have hN₂ : Libc.errnoUnaliased t b = true := by
            unfold Libc.errnoUnaliased; rw [htag, hacts]; exact hN
          refine (ltripleO_finish_close_error e₂ dc er t hE₂ hw₂ hN₂ v
            (fdTable Perm.full (slots.set k .free) ∗ osRec (.description dd) Perm.full .closed ∗
              F)).conseq ?_ ?_ (fun _ _ _ _ h => h)
          · rintro _ s _ r ⟨hs, hr⟩
            exact ⟨hs, sep_ac (P := osRec (.description dd) Perm.full .closed ∗
              fdTable Perm.full (slots.set k .free) ∗ (ownErrno b v).inl ∗ F) (by ac_rfl) hr⟩
          · rintro y _ s _ r ⟨⟨hy, hmo, hg⟩, hr⟩
            refine ⟨⟨Or.inr hy, hkept s (by rw [← hmo]; rfl) (by rw [← hmo]; rfl) hg
              (by rw [← hmo]; rfl)⟩, ?_⟩
            exact sep_ac (P := ((fdTable Perm.full (slots.set k .free) ∗
              osRec (.description dd) Perm.full .closed ∗ F) ∗
              MProp.inl (fun a => ∃ v', ownErrno b v' a)))
              (Q := (fdTable Perm.full (slots.set k .free) ∗
              osRec (.description dd) Perm.full .closed ∗
              MProp.inl (fun a => ∃ v', ownErrno b v' a) ∗ F)) (by ac_rfl)
              (sep_mono (fun _ ⟨a', ha, he'⟩ => ⟨a', ⟨_, ha⟩, he'⟩) _ hr)
    · exact ltripleO_of_run (fun s => ((Ret.ret y = closeRet 0 ∨ Ret.ret y = closeRet (-1)) ∧
          PosixKept s₀ s))
        (fun y' s => ((Ret.ret y' = closeRet 0 ∨ Ret.ret y' = closeRet (-1)) ∧ PosixKept s₀ s))
        (fun o s ⟨hy, hs⟩ => ⟨y, s, run_builtinResult hc.result, rfl, rfl, hy, hs⟩) _ _ _
  refine ltripleO_call_posix hc.decl hc.builtin hc.replaces
    (A := fun as _ s _ r => (as = [fdArg k] ∧ s = s₀) ∧
      (fdTable Perm.full slots ∗ descLast dd de ∗ (ownErrno b v).inl ∗ F) r)
    (B := fun _ _ _ _ _ _ => False)
    (N := fun c _ s _ r => (c = c₁ ∧ s = s₁) ∧ G₁ r) ?_ (fun _ _ _ _ _ hA => by
      obtain ⟨⟨-, rfl⟩, -⟩ := hA; exact hc.pending) (fun as => ?_)
    (fun _ _ => LTriple.of_false fun _ _ _ _ h => h) (fun c => ?_)
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = [fdArg k] ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (e := e) (by subst hs; exact hc.checked o _ rfl rfl)
        hc.poison hc.prelude (by subst hs; exact hc.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · refine (LTriple.pure_pre fun (has : as = [fdArg k]) => ?_).pre fun _ _ _ _ h => ⟨h.1.1, h⟩
    subst has
    refine (ltripleO_withLimits_of
      (fun s₀' s => s = s₀'.setOs ((s₀'.os.freeSlot k).bumpAll [.slot k, .tableLock])) e _
      Libc.Res.endsRun s₀ (fun s h => by subst h; cases s₀; rfl)
      (B := fun y => y = .next c₁) (F' := fun _ => G₁) ?_ (fun y hy => by subst hy; rfl)).conseq
      (fun _ _ _ _ ⟨⟨_, hs'⟩, hr⟩ => ⟨hs', hr⟩)
      (fun _ _ _ _ _ ⟨⟨hy, hK⟩, hq⟩ => Or.inr (Or.inl ⟨c₁, hy, ⟨rfl, hK⟩, hq⟩))
      (fun _ _ _ _ h => h)
    show LTriple stOsL (Sys.execPosix cfg .close e dc [fdArg k] : M Libc.Res) _ _ _ _
    rw [execPosix_close_first cfg rfl dc hk]
    refine LTriple.bind (ltripleO_of_run_os (fun s => s = pushEnv e s₀)
      (fun a s' => a = .next c₁ ∧
        s' = (pushEnv e s₀).setOs (((pushEnv e s₀).os.freeSlot k).bumpAll [.slot k, .tableLock]))
      (fdTable Perm.full slots) (fdTable Perm.full (slots.set k .free)) (· = .table)
      (fun _ => False) ?_ (descLast dd de ∗ (ownErrno b v).inl ∗ F) _ _) fun a => ?_
    · rintro o s r rfl - hv hT
      have hsl : (pushEnv e s₀).os.slots = slots := by
        obtain ⟨c, hco, -, hpt⟩ := hT
        have h := osPt_view hv hpt
        rw [contents_table] at h
        cases h
        cases hco
        rfl
      have hsk : (pushEnv e s₀).os.slotAt k = OS.Slot.open dd cx := by
        show (pushEnv e s₀).os.slots.getD k .free = _
        rw [hsl, hslot]
      have hfr : OS.slotDescription ((pushEnv e s₀).os.wordValue (.slot k)) = some dd := by
        simp only [OS.State.wordValue, hsk, OS.slotDescription_succ]
      exact ⟨.next c₁, _, run_exec_close_open cfg _ hk o _ hc.main hc.started hfr hsrc, rfl,
        ⟨rfl, rfl⟩, osKeeps_freeSlot _ k, fun _ h => h ▸ fdTable_full hT, fun _ h => h.elim,
        fdTable_after (osKeeps_freeSlot _ k) hv hT
          (by show (pushEnv e s₀).os.slots.set k .free = _; rw [hsl]) rfl⟩
    · refine (LTriple.pure_pre (P := fun _ s _ r => s = (pushEnv e s₀).setOs
          (((pushEnv e s₀).os.freeSlot k).bumpAll [.slot k, .tableLock]) ∧ G₁ r)
        (φ := a = .next c₁) fun ha => ?_).pre ?_
      · subst ha
        exact (LTriple.pure _).pre fun _ s _ r ⟨hs, hr⟩ => ⟨⟨rfl, hs⟩, hr⟩
      · rintro _ _ _ _ ⟨⟨ha, hs⟩, hr⟩
        exact ⟨ha, hs, hr⟩
  · refine (LTriple.pure_pre (P := fun _ s _ r => s = s₁ ∧ G₁ r) (φ := c = c₁)
      fun hc' => ?_).pre ?_
    · subst hc'; exact hstep2
    · rintro _ _ _ _ ⟨⟨hc', hs⟩, hr⟩
      exact ⟨hc', hs, hr⟩

omit [Who] in
/-- **A closed slot is free**: after `close`, slot `k` of the table's slots names no description,
as a later call on `k` (its `EBADF` contract) asks. -/
theorem getD_set_free (slots : List OS.Slot) (k : Nat) :
    (slots.set k .free).getD k .free = .free := by
  by_cases h : k < slots.length <;> simp [List.getD, h]

end Stream

end LLVM2Lean.IR.Own
