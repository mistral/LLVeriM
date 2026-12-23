import LLVM2Lean.IR.Own.Sys
import LLVM2Lean.IR.Own.BuiltinCmp

/-!
# `write` to an outside stream, over owned memory and owned kernel objects

The contract of the POSIX entry `write` (`Sys.execPosix`) on a descriptor whose description is an
outside stream, through the pair of the memory and the OS state (`stOsL`):
`ltripleO_call_write_stream`. The call takes two steps of its frame, one kernel critical section
each (`IR/Own/Sys.lean`), chained by the rules of a call and of a later step
(`ltripleO_call_posix`, `ltripleO_frame_posix`):

* **The first step** (`ltripleO_write_first`): R2 on the buffer (`run_checkBuffer_write`), the
  table's call, and the lookup section (`run_lookup_write`), which reads the table's sharers and
  the slot and goes on with the operation on the slot's description, the state unchanged.
* **The second step** (`ltripleO_write_second`): the operation (`run_operate_write`) copies the
  caller's bytes in (`Libc.readArea` over owned bytes), draws the environment's answer, emits the
  output event, and sets the description to `advance e k`, which is `e` for a description without
  an offset; then the result (`Sys.posixFinish`): the count, or `-1` with `errno` stored
  (`ltripleL_errnoSet_own`, lifted to the pair).
* **The OS state's cells are only read.** A description set to its own fields keeps every cell
  (`contents_setDescription_self`), and a state with the same cells and next id owns the same
  resources (`view_os_congr`), so the table and the description's cell stay owned at fractions,
  the cell given back exactly as it was owned: a later `close` reads its reference count
  (`descLast`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## Owned resources of the pair -/

/-- **Ownership of a memory assertion in the pair is ownership in the memory**. -/
theorem own_inl_fst {P : LProp} {mm : Mem} {o : OS.State PosixExt}
    (h : own (MProp.inl P : OProp) (mm, o)) : own P mm := by
  obtain ⟨b, c, hj, a, hP, rfl⟩ := h
  have hj' : Res.Join c (Res.inl a) (Res.prod (view mm) (view o)) := by
    have := view_prod (mm, o); unfold InView at hj; rwa [this] at hj
  have h1 := hj'.fst
  simp only [Res.inl, Res.fst_prod] at h1
  exact ⟨a, c.fst, h1, hP⟩

/-- **Two OS states with the same cells and the same next id own the same resources.** -/
theorem view_os_congr {mm : Mem} {o o' : OS.State PosixExt}
    (hc : ∀ k, o'.contents? k = o.contents? k) (hn : o'.next = o.next) :
    view ((mm, o') : Mem × OS.State PosixExt) = view (mm, o) := by
  have hcell : (MemModel.cell? o' : OS.Key → Option (OS.Contents PosixExt)) = MemModel.cell? o :=
    funext hc
  have hinfo : (MemModel.info? o' : OS.Key → Option OS.Life) = MemModel.info? o := by
    funext k
    show OS.Life.of k (o'.contents? k) o'.next = OS.Life.of k (o.contents? k) o.next
    rw [hc, hn]
  rw [view_prod, view_prod]
  show Res.prod (view mm) ⟨Frag.view (MemModel.cell? o'), Frag.view (MemModel.info? o')⟩ =
    Res.prod (view mm) ⟨Frag.view (MemModel.cell? o), Frag.view (MemModel.info? o)⟩
  rw [hcell, hinfo]

/-! ## The runs of the two sections -/

section Runs
variable [Who]

omit [Who] in
/-- No step over an empty list. -/
theorem forM_nil_M {γ : Type} (f : γ → M PUnit) : ([] : List γ).forM f = (pure () : M PUnit) :=
  rfl

omit [Who] in
/-- `modify` then a continuation: the continuation at the modified state. -/
theorem M.run_modify_bind {α : Type} (f : St → St) (g : PUnit → M α) (o : Orc) (s : St) :
    (modify f >>= g).run o s = (g ()).run o (f s) := by
  rw [run_bind_ok (run_modify f o s), T.prepend_nil]

/-- The OS requests at `Mem` are the plain ones (`osReqPlain`). -/
theorem osReq_mem {β : Type} (r : OSReq β) :
    (LHeap.osReq (H := Mem) ‹Who› r : M β) = osReqPlain r := rfl

/-- **R2 on `write`'s buffer passes** when the memory lets `n ≠ 0` bytes at `q` be read from a
block whose lifetime has not ended: nothing changes, no event. -/
theorem run_checkBuffer_write {dc : Decl} {fdv : Val} {q : Ptr} {cnt : BitVec 64} {o : Orc}
    {t : St} {kk : BlockMeta} (hck : t.mem.check q cnt.toNat 1 .read = .ok kk)
    (hlv : kk.live ≠ .dead) (hn : cnt.toNat ≠ 0) :
    (Sys.checkBuffer .write dc [fdv, .ptr (.val q), .int 64 (.val cnt)] : M Unit).run o t =
      .ret [] (.ok (), t) := by
  obtain ⟨-, hk, -, hhk, -, -, -, -, hr⟩ := Mem.check_eq_ok_iff.mp hck
  have hr' : t.mem.reused kk = false := hr rfl
  have hlv' : t.mem.livenessOf q.blk = ⟨kk.live, false, false, kk.noModRef⟩ := by
    simp [Mem.livenessOf, hk, hhk, hr']
  have hrec : Mem.checkRec (t.mem.fixedOf q.blk) ⟨kk.live, false, false, kk.noModRef⟩ q
      cnt.toNat 1 .read = .ok (kk.fixed, ⟨kk.live, false, false, kk.noModRef⟩) := by
    have h := Mem.check_map_eq t.mem q cnt.toNat 1 .read
    rw [hck, hlv'] at h
    simpa [Except.map, hhk, hr'] using h.symm
  have hrecC : Mem.checkRecC (t.mem.fixedOf q.blk) ⟨kk.live, false, false, kk.noModRef⟩ q
      cnt.toNat 1 .read = .ok (kk.fixed, ⟨kk.live, false, false, kk.noModRef⟩) :=
    Mem.checkRecC_eq_ok.mpr hrec
  unfold Sys.checkBuffer
  simp only [Libc.PosixFn.buffer?]
  rw [run_bind_ok (show (Sys.posixNat [fdv, .ptr (.val q), .int 64 (.val cnt)] 64 2 : M Nat).run
    o t = .ret [] (.ok cnt.toNat, t) from rfl), T.prepend_nil]
  simp only [hn, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero, Libc.ptrVal, Sys.r2Tag,
    liftExcept_ok, pure_bind, Mem.deref]
  rw [run_bind_ok (run_access_fixedOf _ _ _), T.prepend_nil,
    run_bind_ok (run_access_liveOf _ _ _), T.prepend_nil]
  simp only [hlv', Bool.false_eq_true, false_and, ↓reduceIte, hrecC, liftExcept_ok, pure_bind,
    beq_iff_eq, hlv]
  rfl

omit [Who] in
/-- **The argument words of `write`**: the descriptor's and the count's bits, the buffer's
position. -/
theorem run_posixWords_write {fd : BitVec 32} {buf : Val} {cnt : BitVec 64} {o : Orc} {t : St} :
    (Sys.posixWords .write [.int 32 (.val fd), buf, .int 64 (.val cnt)] : M (List Nat)).run o t =
      .ret [] (.ok [fd.toNat, 1, cnt.toNat], t) := rfl

/-- **The lookup section of `write`** on a slot that names description `dd`, an outside stream,
in a table no other thread shares: the operation on `dd` next, without a reference; the state
unchanged, no event. -/
theorem run_lookup_write {cfg : SemCfg} {o : Orc} {t : St} {k dd : Nat} {fl : Bool}
    {e : OS.Description} {x : Nat} {buf : Val} {n : Nat}
    (hsl : t.os.slots.getD k .free = .open dd fl) (hsh : t.os.counterAt .tableSharers ≤ 1)
    (hdesc : t.os.descriptionAt dd = some e) (htgt : e.target = .stream x) :
    (Sys.runSection cfg (.descriptor (.lookup k (.write buf n))) : M Sys.Ret).run o t =
      .ret [] (.ok (.next (.descriptor (.operate dd false false (.write buf n)))), t) := by
  have hsh' : ¬ (1 < t.os.counterAt .tableSharers) := Int.not_lt.mpr hsh
  have hset : t.setOs t.os = t := by cases t; rfl
  unfold Sys.runSection OS.OSOps.run
  simp only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec, OS.Spec.select,
    OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
    OS.Linux.Descriptor.lookup, OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.unlockAll,
    OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M, List.mapM_cons, List.mapM_nil,
    M.run_modify_bind,
    bind_assoc, pure_bind, ite_true, M.run_get_bind, OS.State.wordValue, OS.State.slotAt, hsl,
    hsh', ite_false, OS.slotDescription_succ, OS.Linux.Descriptor.found, hdesc, htgt,
    OS.Linux.Descriptor.atomicPosition, Bool.and_false, Bool.false_eq_true,
    Sys.answer, OS.give, OS.Spec.writes, OS.State.bumpAll, List.map_nil, List.reverse_nil,
    List.foldl_nil, OS.Outcome.mapResult, OS.Linux.Next.map, List.append_nil, hset,
    SemM.run_pure]

omit [Who] in
/-- **A stream's description does not move**: it has no offset. -/
theorem advance_of_offset {e : OS.Description} (h : e.offset = none) (k : Nat) :
    OS.Linux.ReadWrite.advance e k = e := by
  cases e; simp_all [OS.Linux.ReadWrite.advance]

omit [Who] in
/-- **`write`'s plan on a writable outside stream** with no offset, for `0 < n ≤ largestSigned`
bytes: ask the environment how many of `moved n` it takes. -/
theorem writePlan_stream {e : OS.Description} {x n : Nat}
    (hmode : OS.Linux.ReadWrite.writable e.mode = true) (htgt : e.target = .stream x)
    (hoff : e.offset = none) (hn0 : n ≠ 0) (hmax : n ≤ OS.Linux.largestSigned) :
    OS.Linux.ReadWrite.writePlan n (some e) = .ask (.output x (OS.Linux.ReadWrite.moved n)) := by
  simp [OS.Linux.ReadWrite.writePlan, OS.Linux.ReadWrite.checks, hmode, hoff, htgt, hn0,
    Nat.not_lt.mpr hmax]

/-- **The operate section of `write`** on description `dd`, an outside stream: the caller's
bytes read (`hread`), the environment's answer drawn; the call returns a count of at most `n`
bytes, or an error. Only the OS state and the oracle counters change; the OS state is the one it
was, or the one with `dd`'s description set to itself. -/
theorem run_operate_write {cfg : SemCfg} {o : Orc} {t : St} {dd x n : Nat}
    {e : OS.Description} {buf : Val} {bs : List UInt8} {qq : Ptr}
    (hmain : Sys.mainOnly ‹Who› = true) (hsrc : cfg.osSource = .oracle)
    (hdesc : t.os.descriptionAt dd = some e) (htgt : e.target = .stream x)
    (hplan : OS.Linux.ReadWrite.writePlan n (some e) =
      .ask (.output x (OS.Linux.ReadWrite.moved n)))
    (hoff : e.offset = none) (hm0 : OS.Linux.ReadWrite.moved n ≠ 0)
    (hread : (Libc.readArea cfg Sys.copyWhat buf (OS.Linux.ReadWrite.moved n) :
      M (Ptr × List UInt8)).run o t = .ret [] (.ok (qq, bs), t)) :
    ∃ (r : Sys.Ret) (evs : List Event) (t' : St),
      (Sys.resume cfg (.descriptor (.operate dd false false (.write buf n))) :
        M Sys.Ret).run o t = .ret evs (.ok r, t') ∧
      (t'.setOs t.os).setTicks t.ticks = t ∧ (t'.os = t.os ∨ t'.os = t.os.setDescription dd e) ∧
      ((∃ k : Nat, k ≤ n ∧ r = .done (.value k)) ∨ ∃ er, r = .done (.error er)) := by
  obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o t
  have h0 : (chooseEnvs 0 : M (List Nat)) = pure [] := rfl
  have hto : (t.setTicks tk).os = t.os := rfl
  have hmn : OS.Linux.ReadWrite.moved n ≤ n := Nat.min_le_left _ _
  rw [Sys.resume_oracle hsrc]
  unfold Sys.runSection OS.OSOps.run
  rw [Sys.onMain_of_mainOnly hmain]
  by_cases hc : c % 2 = 1
  all_goals
    simp only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.ReadWrite.write, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
      List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, ite_true, M.run_get_bind, hdesc,
      hplan, Sys.copyIn, hm0, ite_false, Sys.draw, Sys.answer, Sys.src, hsrc,
      Bool.false_eq_true, List.append_nil,
      run_bind_ok hread, T.prepend_nil, OS.Linux.ReadWrite.Plan.question, run_bind_ok hce, h0,
      Sys.need, Sys.answerOf, hc, hto, OS.Spec.writes, OS.State.bumpAll, OS.give,
      OS.Outcome.mapResult, OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map,
      OS.Linux.ReadWrite.streamEvents, htgt, List.map_nil, List.reverse_nil, List.foldl_nil,
      advance_of_offset hoff]
  · exact ⟨_, _, _, rfl, by cases t; rfl, Or.inl rfl, Or.inr ⟨_, rfl⟩⟩
  · exact ⟨_, [Sys.event (.output x (List.take (min (Sys.taken (OS.Linux.ReadWrite.moved n) c)
      (OS.Linux.ReadWrite.moved n)) bs))], _, rfl, by cases t; rfl, Or.inr rfl,
      Or.inl ⟨_, Nat.le_trans (Nat.min_le_right _ _) hmn, rfl⟩⟩

/-- **R2, `checks` and the table's call, then the lookup section**: `write`'s first step, from a
state whose descriptor table maps slot `fd` to description `dd`, an outside stream, unshared, with
the OS started and the buffer's `n ≠ 0` bytes readable: the call goes on with the operation on
`dd`; the state unchanged, no event. -/
theorem run_write_first {cfg : SemCfg} {o : Orc} {t : St} {e : EnvFrame} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {dd x : Nat} {fl : Bool} {ed : OS.Description}
    {kk : BlockMeta} (hsys : e.sys = none) (hmain : Sys.mainOnly ‹Who› = true)
    (hsrc : cfg.osSource = .oracle) (hst : t.os.started = true)
    (hsl : t.os.slots.getD fd.toNat .free = .open dd fl)
    (hsh : t.os.counterAt .tableSharers ≤ 1) (hdesc : t.os.descriptionAt dd = some ed)
    (htgt : ed.target = .stream x) (hck : t.mem.check q cnt.toNat 1 .read = .ok kk)
    (hlv : kk.live ≠ .dead) (hn : cnt.toNat ≠ 0) :
    (Sys.execPosix cfg .write e dc [.int 32 (.val fd), .ptr (.val q), .int 64 (.val cnt)] :
        M Libc.Res).run o t =
      .ret [] (.ok (.next (.descriptor (.operate dd false false
        (.write (.ptr (.val q)) cnt.toNat)))), t) := by
  have hu : OS.Linux.unsigned32 fd.toNat = fd.toNat := Nat.mod_eq_of_lt fd.isLt
  have hes : (Sys.ensureStarted cfg : M Unit).run o t = .ret [] (.ok (), t) := by
    unfold Sys.ensureStarted
    simp only [osReq_mem, osReqPlain, bind_assoc, pure_bind, M.run_get_bind, hst]
    rfl
  unfold Sys.execPosix
  simp only [hsys, bind_assoc]
  rw [run_bind_ok (run_checkBuffer_write hck hlv hn), T.prepend_nil,
    run_bind_ok run_posixWords_write, T.prepend_nil]
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hmain, bind_assoc, run_bind_ok hes,
    T.prepend_nil]
  show (Sys.runSection cfg (.descriptor (.lookup (OS.Linux.unsigned32 fd.toNat)
    (.write (.ptr (.val q)) cnt.toNat))) >>= _).run o t = _
  rw [hu, run_bind_ok (run_lookup_write hsl hsh hdesc htgt), T.prepend_nil]
  rfl

end Runs

/-! ## The owned facts a `write` reads -/

/-- The pair's ownership of `P ∗ Q` gives ownership of `Q`. -/
theorem own_right {P Q : OProp} {mm : Mem × OS.State PosixExt} (h : own (P ∗ Q) mm) :
    own Q mm :=
  own_weaken (by rw [MProp.sep_comm]; exact h)

/-- **What a `write` reads of its owned resources**: the table's slots and its sharers, the
description held by its owned cell `c`, and the buffer's bytes in the memory. -/
theorem write_facts {s : St} {R F : OProp} {p qd : Perm} {slots : List OS.Slot} {dd : Nat}
    {e : OS.Description} {c : OS.Contents PosixExt} {B : LProp}
    (hce : c.object = .description e)
    (h : own (R ∗ (fdTable p slots ∗ osPt (.description dd) qd c ∗ B.inl ∗ F)) (stOsL.get s)) :
    s.os.slots = slots ∧ s.os.counterAt .tableSharers ≤ 1 ∧ s.os.descriptionAt dd = some e ∧
      own B s.mem := by
  obtain ⟨bb, cc, hj, r₁, r₂, hr, hR, a₁, a₂, ha, ⟨ct, hco, hcs, hpt⟩, hrest⟩ := h
  have h1 := osPt_contents (R := R) (F := osPt (.description dd) qd c ∗ B.inl ∗ F)
    ⟨bb, cc, hj, r₁, r₂, hr, hR, a₁, a₂, ha, hpt, hrest⟩
  simp only [OS.State.contents?, OS.State.objectAt, Option.map_some, Option.some.injEq] at h1
  subst h1
  simp only [OS.Object.table.injEq] at hco
  have h' : own ((R ∗ fdTable p slots) ∗ (osPt (.description dd) qd c ∗ B.inl ∗ F))
      (stOsL.get s) := by
    rw [MProp.sep_assoc]
    exact ⟨bb, cc, hj, r₁, r₂, hr, hR, a₁, a₂, ha, ⟨_, congrArg OS.Object.table hco, hcs, hpt⟩,
      hrest⟩
  obtain ⟨bb', cc', hj', r₁', r₂', hr', hR', a₁', a₂', ha', hpt', hrest'⟩ := h'
  have h2 := osPt_contents (R := R ∗ fdTable p slots) (F := B.inl ∗ F)
    ⟨bb', cc', hj', r₁', r₂', hr', hR', a₁', a₂', ha', hpt', hrest'⟩
  refine ⟨hco, by simpa [OS.Word.key] using hcs, ?_, ?_⟩
  · cases hd : s.os.descriptionAt dd with
    | none => simp [OS.State.contents?, OS.State.objectAt, hd] at h2
    | some e' =>
      simp only [OS.State.contents?, OS.State.objectAt, hd, Option.map_some,
        Option.some.injEq] at h2
      subst h2
      simp only [OS.Object.description.injEq] at hce
      rw [hce]
  · have h3 : own (osPt (.description dd) qd c ∗ B.inl ∗ F) (s.mem, s.os) :=
      own_right ⟨bb', cc', hj', r₁', r₂', hr', hR', a₁', a₂', ha', hpt', hrest'⟩
    exact own_inl_fst (own_weaken (own_right h3))

/-! ## Description `d` set to itself -/

/-- Setting the entries of key `d` leaves every other key's entry. -/
theorem lookup_map_ne {l : List (Nat × OS.Description)} {d d' : Nat} {e : OS.Description}
    (hne : d' ≠ d) :
    (l.map fun y => if y.1 = d then (d, e) else y).lookup d' = l.lookup d' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a₁, a₂⟩ := a
    by_cases ha : a₁ = d
    · subst ha
      simp [List.lookup, ih, beq_false_of_ne hne]
    · simp [List.lookup, ih, ha]

/-- **Setting the entries of key `d` to its entry `e` leaves every lookup.** -/
theorem lookup_map_self {l : List (Nat × OS.Description)} {d : Nat} {e : OS.Description}
    (h : l.lookup d = some e) (d' : Nat) :
    (l.map fun y => if y.1 = d then (d, e) else y).lookup d' = l.lookup d' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a₁, a₂⟩ := a
    by_cases ha : a₁ = d
    · subst ha
      have h' : a₂ = e := by simpa [List.lookup] using h
      subst h'
      by_cases hd : d' = a₁
      · subst hd; simp [List.lookup]
      · simp [List.lookup, lookup_map_ne hd]
    · have h' : l.lookup d = some e := by
        simpa [List.lookup, beq_false_of_ne (Ne.symm ha)] using h
      simp [List.lookup, ha, ih h']

/-- **Description `d` set to its own fields keeps every cell** of the OS state. -/
theorem contents_setDescription_self {o : OS.State PosixExt} {d : Nat} {e : OS.Description}
    (h : o.descriptionAt d = some e) (k : OS.Key) :
    (o.setDescription d e).contents? k = o.contents? k := by
  cases k
  case description d' =>
    have hl := lookup_map_self (l := o.descriptions) h d'
    simp only [OS.State.contents?, OS.State.objectAt, OS.State.descriptionAt,
      OS.State.setDescription, hl]
    rfl
  all_goals rfl

/-! ## A step known from the owned state -/

/-- **A step whose run follows from the owned state**, through the pair: from a state of `P` whose
view owns `F` beside some frame, it returns `a` after some events in a state of `Q a` with the same
memory and an OS state with the same cells and next id; `F` passes, no error. -/
theorem ltripleO_of_runOwn {α : Type} {x : M α} (P : St → Prop) (Q : α → St → Prop) (F : OProp)
    (h : ∀ o s (R : OProp), P s → own (R ∗ F) (stOsL.get s) →
      ∃ (a : α) (evs : List Event) (s' : St), x.run o s = .ret evs (.ok a, s') ∧
        s'.mem = s.mem ∧ (∀ k, s'.os.contents? k = s.os.contents? k) ∧
        s'.os.next = s.os.next ∧ Q a s')
    (QE : SEAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
      (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) Outcome St Event)
    (D : DivPost Event) :
    LTriple stOsL x (fun _ s _ r => P s ∧ F r) (fun v _ s _ r => Q v s ∧ F r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  have hP : P s := own_elim hown fun _ hr => sep_elim_right hr fun _ hb => hb.1
  have hF : own (R ∗ F) (stOsL.get s) := own_mono (sep_mono fun _ hb => hb.2) hown
  obtain ⟨a, evs, s', hx, hm, hc, hn, hQ⟩ := h o s R hP hF
  rw [wp_eq, hx]
  have hv : view (stOsL.get s') = view (stOsL.get s) := by
    rw [stOsL_get, stOsL_get, hm]; exact view_os_congr hc hn
  refine ⟨?_, ?_⟩
  · obtain ⟨hw₁, hw₂⟩ := hwf
    refine ⟨by rw [stOsL_get, hm]; exact hw₁, fun k i hk hs => ?_⟩
    have hs' : (s.os.contents? k).isSome := by rw [← hc k]; exact hs
    show i < s'.os.next
    rw [hn]; exact hw₂ k i hk hs'
  · obtain ⟨b, c, hj, hb⟩ := hown
    refine own_mono (sep_mono fun _ hb => ⟨hQ, hb.2⟩) ⟨b, c, ?_, hb⟩
    unfold InView at hj ⊢
    rw [hv]; exact hj

/-! ## The contract -/

/-- The arguments of a `write` of `cnt` bytes at `q` to descriptor `fd`: `i32`, `ptr`, `i64`. -/
abbrev writeArgs (fd : BitVec 32) (q : Ptr) (cnt : BitVec 64) : List Val :=
  [.int 32 (.val fd), .ptr (.val q), .int 64 (.val cnt)]

/-- **What a `write` of `n` bytes returns, and `errno` after it**: a count `k ≤ n` at `i64` with
`errno` unchanged (`w = w₀`), or `-1` with `errno` set to some error number. -/
def WriteOut (n : Nat) (w₀ : BitVec 32) (v : Val) (w : BitVec 32) : Prop :=
  (∃ k, k ≤ n ∧ v = .int 64 (.val (BitVec.ofNat 64 k)) ∧ w = w₀) ∨
    (v = .int 64 (.val (BitVec.ofInt 64 (-1))) ∧ ∃ c : Nat, w = BitVec.ofNat 32 c)

/-- **The resources of a `write`**: the descriptor table and the description's cell `c` at
fractions, the buffer's bytes and `errno ↦ w` in the memory, a frame `F`. -/
abbrev writeRes (p qd : Perm) (slots : List OS.Slot) (dd : Nat) (c : OS.Contents PosixExt)
    (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (b : BlockId) (w : BitVec 32) (F : OProp) :
    OProp :=
  fdTable p slots ∗ osPt (.description dd) qd c ∗ (ownBytes q π xs ∗ ownErrno b w).inl ∗ F

/-- **The memory's part of a `write`'s resources**, moved to the right: `errno` and the buffer. -/
theorem writeRes_split (p qd : Perm) (slots : List OS.Slot) (dd : Nat)
    (c : OS.Contents PosixExt) (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (b : BlockId)
    (w : BitVec 32) (F : OProp) :
    writeRes p qd slots dd c q π xs b w F =
      ((fdTable p slots ∗ osPt (.description dd) qd c ∗ F) ∗
        (ownErrno b w ∗ ownBytes q π xs).inl) := by
  unfold writeRes
  rw [MProp.sep_comm (ownBytes q π xs) (ownErrno b w), MProp.sep_comm _ F,
    ← MProp.sep_assoc (osPt (.description dd) qd c) F, ← MProp.sep_assoc (fdTable p slots)]

/-- A pure fact inside a memory assertion read in the pair is beside it. -/
theorem inl_pure_iff {φ : Prop} {P : LProp}
    {r : FVM.Memory.Res (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
      (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life)} :
    (MProp.inl (fun a => φ ∧ P a) : OProp) r ↔ φ ∧ (MProp.inl P : OProp) r :=
  ⟨fun ⟨a, ⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, a, h₂, h₃⟩, fun ⟨h₁, a, h₂, h₃⟩ => ⟨a, ⟨h₁, h₂⟩, h₃⟩⟩

section Contract
variable [Who]

/-- **Only the OS state and the oracle counters changed** from `t` to `s`, the OS started. -/
def OsTicksOnly (t s : St) : Prop := (s.setOs t.os).setTicks t.ticks = t ∧ s.os.started = true

omit [Who] in
/-- What `OsTicksOnly` keeps: the memory, the activations, the addresses, the tagging flag. -/
theorem OsTicksOnly.kept {t s : St} (h : OsTicksOnly t s) :
    s.mem = t.mem ∧ s.acts = t.acts ∧ s.addrs = t.addrs ∧ s.tagged = t.tagged := by
  have h₁ := congrArg StG.mem h.1
  have h₂ := congrArg StG.acts h.1
  have h₃ := congrArg StG.addrs h.1
  have h₄ := congrArg StG.tagged h.1
  exact ⟨h₁, h₂, h₃, h₄⟩

omit [Who] in
/-- What `MemOnly` keeps: the activations, the addresses, the OS state. -/
theorem MemOnly.kept {t s : St} (h : MemOnly t s) :
    s.acts = t.acts ∧ s.addrs = t.addrs ∧ s.os = t.os := by
  have h₂ := congrArg StG.acts h
  have h₃ := congrArg StG.addrs h
  have h₄ := congrArg StG.os h
  exact ⟨h₂.symm, h₃.symm, h₄.symm⟩

/-- **`write`'s first step**, the lookup: from the caller's state `s₀` under the built-in's limits,
the call goes on with the operation on description `dd`; the state and the resources unchanged. -/
theorem ltripleO_write_first {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .write (writeArgs fd q cnt) tys site s₀)
    {π : Perm} {xs : List (BitVec 8)} (hlen : xs.length = cnt.toNat) (hn0 : cnt.toNat ≠ 0)
    (hG : RangeOK (globOf s₀.mem) q xs.length)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {x : Nat}
    (hslot : slots.getD fd.toNat .free = .open dd fl) (htgt : e.target = .stream x)
    {c : OS.Contents PosixExt} (hce : c.object = .description e)
    {b : BlockId} {w₀ : BitVec 32} {F : OProp} (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Libc.exec cfg m (.posix .write) (envOf d dc (writeArgs fd q cnt) tys site) dc
        (writeArgs fd q cnt))
      (fun _ s _ r => s = pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀ ∧
        writeRes p qd slots dd c q π xs b w₀ F r)
      (fun v _ s _ r => (v = .next (.descriptor (.operate dd false false
          (.write (.ptr (.val q)) cnt.toNat))) ∧
        s = pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀) ∧
        writeRes p qd slots dd c q π xs b w₀ F r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_runOwn _ _ _ (fun o s R hs hown => ?_) _ _
  subst hs
  obtain ⟨hsl, hsh, hdesc, hbuf⟩ := write_facts hce hown
  obtain ⟨kk, hck, hkl⟩ := check_ownBytes (k := cnt.toNat) (own_weaken hbuf) hG
    (Nat.le_of_eq hlen.symm)
  refine ⟨_, [], _, ?_, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  show (Sys.execPosix cfg .write (envOf d dc (writeArgs fd q cnt) tys site) dc
    (writeArgs fd q cnt) : M Libc.Res).run o _ = _
  exact run_write_first (t := pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀) rfl hC.main
    hsrc hC.started (by rw [hsl]; exact hslot) hsh hdesc htgt hck (by rw [hkl]; decide) hn0

/-- The frame of a `write` call that keeps the operation on description `dd` for its next step. -/
abbrev writeNext (d : DeclId) (dc : Decl) (fd : BitVec 32) (q : Ptr) (cnt : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (dd : Nat) : EnvFrame :=
  { envOf d dc (writeArgs fd q cnt) tys site with
    sys := some (.descriptor (.operate dd false false (.write (.ptr (.val q)) cnt.toNat))) }

/-- **`write`'s second step**, the operation, from the frame that keeps it (`writeNext`), under
the built-in's limits: the call returns a count `k ≤ n` with `errno` unchanged, or `-1` with
`errno` set; only the OS state, the oracle counters and `errno` change, the OS state's cells
kept. -/
theorem ltripleO_write_second {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .write (writeArgs fd q cnt) tys site s₀) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (writeArgs fd q cnt) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀) b = true)
    {π : Perm} {xs : List (BitVec 8)} (hlen : xs.length = cnt.toNat) (hn0 : cnt.toNat ≠ 0)
    (hmax : cnt.toNat ≤ OS.Linux.largestSigned) (hG : RangeOK (globOf s₀.mem) q xs.length)
    (hpass : (pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀).passesPtr q false = true)
    (hbulk : cfg.bulkLimit.any (· < cnt.toNat) = false) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {e : OS.Description} {x : Nat}
    (hmode : OS.Linux.ReadWrite.writable e.mode = true) (htgt : e.target = .stream x)
    (hoff : e.offset = none) {c : OS.Contents PosixExt} (hce : c.object = .description e)
    {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .write) (writeNext d dc fd q cnt tys site dd) dc
        (writeArgs fd q cnt))
      (fun _ s _ r => s = pushEnv (writeNext d dc fd q cnt tys site dd) s₀ ∧
        writeRes p qd slots dd c q π xs b w₀ F r)
      (fun v _ s _ r => ((∃ val, v = .ret val) ∧
          PosixKept (pushEnv (writeNext d dc fd q cnt tys site dd) s₀) s) ∧
        ∃ val w, v = .ret val ∧ WriteOut cnt.toNat w₀ val w ∧
          writeRes p qd slots dd c q π xs b w F r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hm0 : OS.Linux.ReadWrite.moved cnt.toNat ≠ 0 := by
    unfold OS.Linux.ReadWrite.moved OS.Linux.X86_64.MAX_RW_COUNT; omega
  have hmn : OS.Linux.ReadWrite.moved cnt.toNat ≤ cnt.toNat := Nat.min_le_left _ _
  have hbulk' : cfg.bulkLimit.any (· < OS.Linux.ReadWrite.moved cnt.toNat) = false := by
    cases hl : cfg.bulkLimit with
    | none => rfl
    | some l =>
      simp only [hl, Option.any_some, decide_eq_false_iff_not, Nat.not_lt] at hbulk ⊢
      omega
  have hplan := writePlan_stream hmode htgt hoff hn0 hmax
  show LTriple stOsL (Sys.resume cfg (.descriptor (.operate dd false false
    (.write (.ptr (.val q)) cnt.toNat))) >>= fun r =>
      Sys.posixFinish .write (writeNext d dc fd q cnt tys site dd) dc r) _ _ _ _
  refine LTriple.bind (ltripleO_of_runOwn
    (fun s => s = pushEnv (writeNext d dc fd q cnt tys site dd) s₀)
    (fun r s => OsTicksOnly (pushEnv (writeNext d dc fd q cnt tys site dd) s₀) s ∧
      ((∃ k : Nat, k ≤ cnt.toNat ∧ r = .done (.value k)) ∨ ∃ er, r = .done (.error er)))
    (writeRes p qd slots dd c q π xs b w₀ F) (fun o s R hs hown => ?_) _ _) fun r => ?_
  · subst hs
    obtain ⟨-, -, hdesc, hbuf⟩ := write_facts hce hown
    have hread := run_readArea_own (w := ‹Who›) (cfg := cfg) (what := Sys.copyWhat) (o := o)
      (s := pushEnv (writeNext d dc fd q cnt tys site dd) s₀)
      (k := OS.Linux.ReadWrite.moved cnt.toNat) (by rw [hlen]; exact hmn) hbulk' hG hpass
      (own_weaken hbuf)
    obtain ⟨r, evs, t', hrun, hrel, hos, hout⟩ :=
      run_operate_write hC.main hsrc hdesc htgt hplan hoff hm0 hread
    have hst : t'.os.started = true := by rcases hos with h | h <;> rw [h] <;> exact hC.started
    refine ⟨r, evs, t', hrun, (OsTicksOnly.kept ⟨hrel, hst⟩).1, fun k => ?_, ?_, ⟨hrel, hst⟩,
      hout⟩
    · rcases hos with h | h <;> rw [h]
      exact contents_setDescription_self hdesc k
    · rcases hos with h | h <;> rw [h] <;> rfl
  rcases r with res | cn | n | n
  · cases res with
    | value v =>
      refine LTriple.ret fun o s h rr ⟨⟨hrel, hout⟩, hr⟩ => ?_
      have hex : ∃ k : Nat, k ≤ cnt.toNat ∧ v = k := by
        rcases hout with ⟨k, hk, h⟩ | ⟨_, h⟩
        · simp only [Sys.Ret.done.injEq, OS.Result.value.injEq] at h
          exact ⟨k, hk, h⟩
        · simp at h
      rcases hex with ⟨k, hk, rfl⟩
      obtain ⟨hm, ha, had, -⟩ := hrel.kept
      refine ⟨⟨⟨_, rfl⟩, ha, had, by rw [hm], hrel.2⟩, _, w₀, rfl, Or.inl ⟨_, hk, ?_, rfl⟩, hr⟩
      simp [Sys.posixVal, Libc.PosixFn.ty]
    | error er =>
      show LTriple stOsL (Libc.errnoSet (writeNext d dc fd q cnt tys site dd) dc true
        (some er.code) >>= fun _ => pure (Libc.Res.ret (Sys.posixVal .write (-1)))) _ _ _ _
      refine (LTriple.exists (A := St) (P := fun t _ s _ rr => (s = t ∧
          OsTicksOnly (pushEnv (writeNext d dc fd q cnt tys site dd) s₀) t) ∧
          writeRes p qd slots dd c q π xs b w₀ F rr) fun t => ?_).pre
        fun o s h rr ⟨⟨hrel, _⟩, hr⟩ => ⟨s, ⟨rfl, hrel⟩, hr⟩
      refine (LTriple.pure_pre
        (φ := OsTicksOnly (pushEnv (writeNext d dc fd q cnt tys site dd) s₀) t)
        (P := fun _ s _ rr => s = t ∧ writeRes p qd slots dd c q π xs b w₀ F rr)
        fun hrel => ?_).pre fun o s h rr ⟨⟨hs, hrel⟩, hr⟩ => ⟨hrel, hs, hr⟩
      obtain ⟨hmem, hacts, haddr, htag⟩ := hrel.kept
      have hEt : ErrnoAt t b := hE.congr (by rw [haddr]; rfl) (by rw [hmem]; rfl)
      have hwt : ((writeNext d dc fd q cnt tys site dd).attrs.mem.errnomem.excludes .write ||
          t.acts.any (·.errnomem.excludes .write)) = false := by rw [hacts]; exact hw
      have hNt : Libc.errnoUnaliased t b = true := by
        unfold Libc.errnoUnaliased at hN ⊢; rw [htag, hacts]; exact hN
      have h2 := (LTriple.withOs (keepsOs_errnoSet _ _ _ _)
        (ltripleL_errnoSet_own (writeNext d dc fd q cnt tys site dd) dc (some er.code) t hEt
          (fun _ => hwt) (fun _ => hNt) w₀ (ownBytes q π xs))).frame
        (fdTable p slots ∗ osPt (.description dd) qd c ∗ F)
      refine LTriple.bind (Q := fun _ _ s _ rr =>
          PosixKept (pushEnv (writeNext d dc fd q cnt tys site dd) s₀) s ∧
          writeRes p qd slots dd c q π xs b (BitVec.ofNat 32 er.code) F rr)
        (h2.conseq ?_ ?_ ?_) fun _ => LTriple.ret ?_
      · intro o s h rr ⟨hs, hr⟩
        rw [writeRes_split] at hr
        obtain ⟨a₁, a₂, hj, hGr, hX⟩ := hr
        exact ⟨a₁, a₂, hj, hGr, inl_pure_iff.2 ⟨hs, hX⟩⟩
      · intro _ o s h rr ⟨a₁, a₂, hj, hGr, hX⟩
        obtain ⟨⟨hM, hg⟩, hX⟩ := inl_pure_iff.1 hX
        obtain ⟨hMa, hMd, hMo⟩ := hM.kept
        refine ⟨⟨hMa.trans hacts, hMd.trans haddr, hg.trans (by rw [hmem]),
          by rw [hMo]; exact hrel.2⟩, ?_⟩
        rw [writeRes_split]
        exact ⟨a₁, a₂, hj, hGr, hX⟩
      · intro _ s h rr ⟨_, _, _, _, ⟨_, hf, _⟩⟩
        exact hf.elim
      · intro o s h rr ⟨hK, hr⟩
        exact ⟨⟨⟨_, rfl⟩, hK⟩, _, _, rfl,
          Or.inr ⟨by simp [Sys.posixVal, Libc.PosixFn.ty], er.code, rfl⟩, hr⟩
  all_goals
    refine LTriple.of_false fun _ _ _ _ h => ?_
    rcases h.1.2 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h

/-- **`write` to an outside stream, called** (`Sys.execPosix`, two steps of the call's frame): for
a declaration that is the POSIX entry `write` (`PosixCall`), on descriptor `fd` whose slot in the
table names description `dd`, open for writing on outside stream `x` without an offset, with a
buffer of `n = cnt` owned bytes at `q`, `0 < n ≤ largestSigned`, readable under the call's limits,
and `errno ↦ w₀` with the right to store it (`ErrnoAt`, `hw`, `hN`): the call returns a count of
at most `n` bytes at `i64` with `errno` unchanged, or `-1` with `errno` set (`WriteOut`); the
table, the description's cell `c` (whose object is `e`) and the buffer unchanged, the caller's
activations, addresses and global part kept (`PosixKept`); any frame `F` passes; no error. The
first step looks the descriptor up (R2, then the table's lookup section, the state unchanged), the
second runs the operation (the buffer copied in, the environment's answer, the output event, the
description set to itself); the OS state's cells are only read, at fractions `p` and `qd`. -/
theorem ltripleO_call_write_stream {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .write (writeArgs fd q cnt) tys site s₀) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (writeArgs fd q cnt) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀) b = true)
    {π : Perm} {xs : List (BitVec 8)} (hlen : xs.length = cnt.toNat) (hpos : 0 < cnt.toNat)
    (hmax : cnt.toNat ≤ OS.Linux.largestSigned) (hG : RangeOK (globOf s₀.mem) q xs.length)
    (hpass : (pushEnv (envOf d dc (writeArgs fd q cnt) tys site) s₀).passesPtr q false = true)
    (hbulk : cfg.bulkLimit.any (· < cnt.toNat) = false) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {x : Nat}
    (hslot : slots.getD fd.toNat .free = .open dd fl)
    (hmode : OS.Linux.ReadWrite.writable e.mode = true) (htgt : e.target = .stream x)
    (hoff : e.offset = none) {c : OS.Contents PosixExt} (hce : c.object = .description e)
    (F : OProp) (w₀ : BitVec 32) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, writeArgs fd q cnt, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧
        (fdTable p slots ∗ osPt (.description dd) qd c ∗ (ownBytes q π xs ∗ ownErrno b w₀).inl ∗
          F) r)
      (fun v _ s _ r => PosixKept s₀ s ∧ ∃ (val : Val) (w : BitVec 32), v = .ret val ∧
        WriteOut cnt.toNat w₀ val w ∧
        (fdTable p slots ∗ osPt (.description dd) qd c ∗ (ownBytes q π xs ∗ ownErrno b w).inl ∗
          F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hn0 : cnt.toNat ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  refine ltripleO_call_posix hC.decl hC.builtin hC.replaces
    (A := fun as _ s _ r => (as = writeArgs fd q cnt ∧ s = s₀) ∧
      writeRes p qd slots dd c q π xs b w₀ F r)
    (B := fun _ _ _ _ _ _ => False)
    (N := fun cs _ s _ r => (cs = .descriptor (.operate dd false false
      (.write (.ptr (.val q)) cnt.toNat)) ∧ s = s₀) ∧ writeRes p qd slots dd c q π xs b w₀ F r)
    ?_ ?_ ?_ (fun _ _ => LTriple.of_false fun _ _ _ _ h => h) ?_
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = writeArgs fd q cnt ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = writeArgs fd q cnt)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = writeArgs fd q cnt := Classical.byContradiction has
    exact (ltripleO_withLimits_of (fun a b => b = a) _ _ Libc.Res.endsRun s₀
      (fun s hs => by subst hs; cases s₀; rfl)
      (F := writeRes p qd slots dd c q π xs b w₀ F)
      (B := fun v => v = .next (.descriptor (.operate dd false false
        (.write (.ptr (.val q)) cnt.toNat))))
      (F' := fun _ => writeRes p qd slots dd c q π xs b w₀ F)
      (ltripleO_write_first hC hlen hn0 hG hslot htgt hce hsrc)
      (fun v hv => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ h => Or.inr (Or.inl ⟨_, h.1.1, ⟨rfl, h.1.2⟩, h.2⟩)) (fun _ _ _ _ h => h)
  · intro cs
    by_cases hc : ¬(cs = .descriptor (.operate dd false false (.write (.ptr (.val q)) cnt.toNat)))
    · exact LTriple.of_false fun _ _ _ _ h => hc h.1.1
    obtain rfl : cs = .descriptor (.operate dd false false (.write (.ptr (.val q)) cnt.toNat)) :=
      Classical.byContradiction hc
    refine (ltripleO_frame_posix (e := writeNext d dc fd q cnt tys site dd) rfl rfl hC.decl
      hC.builtin hC.replaces
      (P := fun _ s _ r => s = s₀ ∧ writeRes p qd slots dd c q π xs b w₀ F r)
      (A := fun as _ s _ r => (as = writeArgs fd q cnt ∧ s = s₀) ∧
        writeRes p qd slots dd c q π xs b w₀ F r)
      (B := fun _ val _ s _ r => PosixKept s₀ s ∧ ∃ w, WriteOut cnt.toNat w₀ val w ∧
        writeRes p qd slots dd c q π xs b w F r)
      (N := fun _ _ _ _ _ => False) ?_ ?_ ?_ ?_
      (fun _ => LTriple.of_false fun _ _ _ _ h => h)).pre (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
    · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = writeArgs fd q cnt ∧ s = s₀)
        (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
          hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
    · intro as o s h r ⟨⟨_, hs⟩, _⟩
      rw [hs]; exact hC.pending
    · intro as
      by_cases has : ¬(as = writeArgs fd q cnt)
      · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
      obtain rfl : as = writeArgs fd q cnt := Classical.byContradiction has
      exact (ltripleO_withLimits_of PosixKept _ _ Libc.Res.endsRun s₀
        (fun s ⟨ha, had, hg, hs⟩ => ⟨by show s.acts.tail = s₀.acts; rw [ha]; rfl, had, hg, hs⟩)
        (F := writeRes p qd slots dd c q π xs b w₀ F) (B := fun v => ∃ val, v = .ret val)
        (F' := fun v r => ∃ val w, v = .ret val ∧ WriteOut cnt.toNat w₀ val w ∧
          writeRes p qd slots dd c q π xs b w F r)
        (ltripleO_write_second hC hE hw hN hlen hn0 hmax hG hpass hbulk hsrc hmode htgt hoff hce)
        (fun v ⟨val, hv⟩ => by subst hv; rfl)).conseq
        (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
        (fun _ _ _ _ _ ⟨⟨_, hK⟩, val, w, hv, hW, hr⟩ => Or.inl ⟨val, hv, hK, w, hW, hr⟩)
        (fun _ _ _ _ h => h)
    · intro as val
      refine (LTriple.exists (A := BitVec 32) (P := fun w _ s _ r =>
          (PosixKept s₀ s ∧ WriteOut cnt.toNat w₀ val w) ∧
          writeRes p qd slots dd c q π xs b w F r) fun w => ?_).pre
        (fun _ _ _ _ ⟨hK, w, hW, hr⟩ => ⟨w, ⟨hK, hW⟩, hr⟩)
      exact (ltripleO_of_run (fun s => PosixKept s₀ s ∧ WriteOut cnt.toNat w₀ val w)
        (fun v s => v = val ∧ PosixKept s₀ s ∧ WriteOut cnt.toNat w₀ val w)
        (fun o s hs => ⟨val, s, run_builtinResult hC.result, rfl, rfl, rfl, hs⟩) _ _ _).post
        (fun v _ _ _ _ ⟨⟨hv, hK, hW⟩, hr⟩ => ⟨hK, val, w, by rw [hv], hW, hr⟩)

end Contract


end LLVM2Lean.IR.Own
