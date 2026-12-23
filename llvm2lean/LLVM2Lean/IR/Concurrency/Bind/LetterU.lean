import LLVM2Lean.IR.Concurrency.Bind.Guess
import LLVM2Lean.IR.Memory.Laws
import LLVM2Lean.IR.Memory.Space
import FVM.Core.Effects.TickRead
import FVM.Core.Effects.Rets
import FVM.Core.Trace.Step

/-!
# A request that fails on its records, over the guessing heap

(docs: memory model and atomic orderings, "What follows undefined behaviour")

`ReportsJ (Judge.ubAlways notWrite notAccess p po)` (`IR/Concurrency/Bind/Letter.lean`) judges the
move of a thread that faults with UB whatever its oracle (`UBAlways`) with its accesses dropped.
Over the guessing
heap (`GMem pick`, `IR/Concurrency/Bind/Guess.lean`) a request that reads takes its bytes from its
thread's oracle through `pick`. It first runs the heap's own code on the thread part as it is, its
block records read through the thread's reader (`recCheck`, `gOwn`, `GThread.rd`; `Mem.rmwCheckIn` for
a read-modify-write), and only then logs its read (`issue`), so a request its records refuse throws
before it logs anything. This module shows that such a failure is the same whatever `pick` returns,
at every oracle:

* **The memory's failing loads and `byval` reads through a record reader fail on the records**
  (`Mem.loadIn_error_of_rd`, `Mem.loadViaIn_error_of_rd`, `Mem.byvalBytesIn_error_of_rd`): their
  errors come from `deref`, the type's layout, `Mem.checkIn` and the address-space check
  (`Mem.spaceCheckIn`), which read the reader, and decoding the bytes read is total. The same
  request over other contents, the guessed bytes put in place, fails the same way. So do a failing
  `memcpy` and `memmove` (`Mem.memcpyIn_error_of_rd`, `Mem.memmoveIn_error_of_rd`,
  `Mem.copyIn_error_of_rd`): their checks and overlap tests read the pointers and the records, and
  the bytes they copy are read once those passed. A read-modify-write applies its update to the
  bytes read, which may fail on them; its records check (`Mem.rmwCheckIn`: the dereference, then
  the read check with the hide set aside) runs before it reads (`Mem.rmwIn_error_of_rmwCheckIn`).
* **The guessing heap's requests**: a request the heap's own code refuses on the thread part as it
  is throws the error from every state, at every oracle, whatever `pick` returns, with nothing
  issued and the state as it was (`kAccess_run_error`, `recCheck_run_error`,
  `guessRead_run_error`, `gCopy_run_error`, `gRmw_run_error`, which take that failure as a
  hypothesis). So do the guessing heap's requests for a load, a `byval` read, a copy and a
  read-modify-write that the records refuse (`gAccess_load_run_error`, `gAccess_byval_run_error`,
  `gAccess_copy_run_error`, `gAccess_rmw_run_error`).

That the whole move of a thread is UB whatever its oracle (`UBAlways`) also asks what the move
does before and after its request: `IR/Concurrency/Bind/UBAlways.lean` shows it for every program
at a load and a read-modify-write, and at a `byval` argument's check.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! ## The memory's failing requests fail on its records -/

namespace Mem

/-- `spaceCheckIn` passes through space 0 without metadata. -/
@[simp] theorem spaceCheckIn_generic (rd : Rd) (p : PPtr) : spaceCheckIn rd {} p = .ok () := by
  unfold spaceCheckIn
  repeat' split
  all_goals simp_all [AccSpace.excludes, AddrSpace.reaches]

/-- `loadViaIn` is the address-space check, then the core load, at every space. -/
theorem loadViaIn_eq (rd : Rd) (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    loadViaIn rd m sp t p a = (do spaceCheckIn rd sp p; loadIn rd m t p a) := by
  unfold loadViaIn; split
  · rw [spaceCheckIn_generic]; rfl
  · rfl

/-- `checkIn` fails only with UB on a store or a block no `tail` call hides (`checkIn_error_ub_or`:
a load from a hidden block is `unsupported`, `hiddenRead`), of at least one byte (a zero-size access
to a hidden block is `unsupported`, `zeroSizeAccess`). -/
theorem checkIn_error_ub {rd : Rd} {p : Ptr} {n a : Nat} {acc : Access} {e : Outcome}
    (h : checkIn rd p n a acc = .error e)
    (hv : acc = .write ∨ ∀ k, rd p.blk = some k → k.hidden = false) (hn : n ≠ 0) :
    ∃ why, e = .ub why := by
  rcases checkIn_error_ub_or h with h' | ⟨hr, -, k, hk, hh⟩ | ⟨hn0, -⟩
  · exact h'
  · rcases hv with hw | hv
    · rw [hr] at hw; cases hw
    · rw [hv k hk] at hh; cases hh
  · exact absurd hn0 hn

/-- **`checkIn` is `checkRec` on the reader's fixed fields and liveness** (`check_map_eq`'s form):
the record check from the record requests' answers. -/
theorem checkIn_map_eq (rd : Rd) (p : Ptr) (n a : Nat) (acc : Access) :
    (checkIn rd p n a acc).map
        (fun k => (k.fixed, (⟨k.live, k.hidden, false, k.noModRef⟩ : Liveness))) =
      checkRec (rd.fixed p.blk) (rd.liveness p.blk) p n a acc := by
  unfold checkIn checkRec Rd.fixed Rd.liveness
  by_cases h0 : p.blk = 0
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceIte]
    cases rd p.blk with
    | none => rfl
    | some k =>
      simp only [Option.map, Option.getD, checkLive, checkZero, BlockMeta.readOnly_eq,
        BlockMeta.alignsFor_eq]
      repeat' split
      all_goals first | rfl | (exfalso; contradiction) | simp_all

/-- **A failing load fails on the records**: the same load of other contents fails the same way:
its errors come from `deref`, the type's layout and `checkIn`, and decoding the bytes read is
total. -/
theorem loadIn_error_of_rd {rd : Rd} {m₁ m₂ : Mem} {t : Ty} {p : PPtr} {a : Nat} {e : Outcome}
    (h : loadIn rd m₁ t p a = .error e) : loadIn rd m₂ t p a = .error e := by
  cases p with
  | poison => simpa [loadIn, deref, ub, bind, Except.bind] using h
  | noprov => simpa [loadIn, deref, ub, bind, Except.bind] using h
  | val q =>
    by_cases ht : t.storable = true
    · cases hk : checkIn rd q t.storeSize a .read with
      | error e' =>
        simp [loadIn, ht, hk, bind, Except.bind] at h
        simp [loadIn, ht, hk, bind, Except.bind, h]
      | ok k => simp [loadIn, ht, hk, bind, Except.bind, pure, Except.pure] at h
    · simpa [loadIn, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] using h

/-- **So does a load through an address space.** -/
theorem loadViaIn_error_of_rd {rd : Rd} {m₁ m₂ : Mem} {sp : AccSpace} {t : Ty} {p : PPtr}
    {a : Nat} {e : Outcome} (h : loadViaIn rd m₁ sp t p a = .error e) :
    loadViaIn rd m₂ sp t p a = .error e := by
  rw [loadViaIn_eq] at h ⊢
  cases hs : spaceCheckIn rd sp p with
  | error e' => simpa [hs, bind, Except.bind] using h
  | ok u =>
    simp only [hs, bind, Except.bind] at h ⊢
    exact loadIn_error_of_rd h

/-- **`loadUIn` is `loadIn` or its refusal**: the same answer, or an `unsupported` one where
`loadIn` succeeds (`Fixed.loadRefusal`). The refusal reads the bytes, so unlike `loadIn`'s errors it
is no function of the records alone; `loadIn`'s errors are `loadUIn`'s
(`loadUIn_error_of_loadIn`). -/
theorem loadUIn_cases (rd : Rd) (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    loadUIn rd m t p a = loadIn rd m t p a ∨
      ((loadUIn rd m t p a = .error unspecRead ∨ loadUIn rd m t p a = .error addrRead) ∧
        ∃ v, loadIn rd m t p a = .ok v) := by
  cases p with
  | noprov _ => exact Or.inl rfl
  | poison => exact Or.inl rfl
  | val q =>
    by_cases ht : t.storable = true
    · cases hc : checkIn rd q t.storeSize a .read with
      | error e => left; simp [loadUIn, loadIn, ht, hc, bind, Except.bind]
      | ok k =>
        have hl : loadIn rd m t (.val q) a =
            .ok (decode t (loadBytesIn rd t (m.bytesOf k q t.storeSize))) := by
          simp [loadIn, ht, hc, bind, Except.bind, pure, Except.pure]
        rw [hl]
        by_cases h1 : Bytes.unspecHit t (m.bytesOf k q t.storeSize) = true
        · refine Or.inr ⟨Or.inl ?_, _, rfl⟩
          simp [loadUIn, ht, hc, Fixed.loadRefusal, h1, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw]
        · by_cases h2 : Fixed.loadHidesAddr rd.fixed t (m.bytesOf k q t.storeSize) = true
          · refine Or.inr ⟨Or.inr ?_, _, rfl⟩
            simp [loadUIn, ht, hc, Fixed.loadRefusal, h1, h2, bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw]
          · left
            simp [loadUIn, ht, hc, Fixed.loadRefusal, h1, h2, bind, Except.bind, pure, Except.pure]
    · left; simp [loadUIn, loadIn, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- `loadIn`'s errors are `loadUIn`'s: the decided UB comes before the refusal. -/
theorem loadUIn_error_of_loadIn {rd : Rd} {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {e : Outcome}
    (h : loadIn rd m t p a = .error e) : loadUIn rd m t p a = .error e := by
  rcases loadUIn_cases rd m t p a with h' | ⟨-, v, hv⟩
  · rw [h']; exact h
  · rw [hv] at h; cases h

/-- `loadViaUIn` is the address-space check, then the load with its refusal, at every space. -/
theorem loadViaUIn_eq (rd : Rd) (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    loadViaUIn rd m sp t p a = (do spaceCheckIn rd sp p; loadUIn rd m t p a) := by
  unfold loadViaUIn; split
  · rw [spaceCheckIn_generic]; rfl
  · rfl

/-- `loadViaIn`'s errors are `loadViaUIn`'s. -/
theorem loadViaUIn_error_of_loadViaIn {rd : Rd} {m : Mem} {sp : AccSpace} {t : Ty} {p : PPtr}
    {a : Nat} {e : Outcome} (h : loadViaIn rd m sp t p a = .error e) :
    loadViaUIn rd m sp t p a = .error e := by
  rw [loadViaIn_eq] at h
  rw [loadViaUIn_eq]
  cases hs : spaceCheckIn rd sp p with
  | error e' => simpa [hs, bind, Except.bind] using h
  | ok u =>
    simp only [hs, bind, Except.bind] at h ⊢
    exact loadUIn_error_of_loadIn h

/-- **So does a `byval` read.** -/
theorem byvalBytesIn_error_of_rd {rd : Rd} {m₁ m₂ : Mem} {p : PPtr} {n a : Nat} {e : Outcome}
    (h : byvalBytesIn rd m₁ p n a = .error e) : byvalBytesIn rd m₂ p n a = .error e := by
  by_cases hn : n = 0
  · simp [byvalBytesIn, hn, pure, Except.pure] at h
  cases p with
  | poison => simpa [byvalBytesIn, hn, deref, ub, bind, Except.bind] using h
  | noprov => simpa [byvalBytesIn, hn, deref, ub, bind, Except.bind] using h
  | val q =>
    cases hk : checkIn rd q n a .read with
    | error e' =>
      simp [byvalBytesIn, hn, hk, bind, Except.bind] at h
      simp [byvalBytesIn, hn, hk, bind, Except.bind, h]
    | ok k => simp [byvalBytesIn, hn, hk, bind, Except.bind, pure, Except.pure] at h

/-- **A read-modify-write whose records check fails fails the same way**, whatever its update and
the contents (`Mem.rmwIn`). -/
theorem rmwIn_error_of_rmwCheckIn {rd : Rd} {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {e : Outcome}
    (h : rmwCheckIn rd t p a = .error e) (f : RmwUpd) : m.rmwIn rd t p a f = .error e := by
  unfold rmwCheckIn at h
  unfold Mem.rmwIn
  simp only [bind, Except.bind] at h ⊢
  cases hd : deref p t.storeSize a <;> simp only [hd] at h ⊢
  · cases h; rfl
  rename_i q
  cases hk : checkIn (rd.unhide q.blk) q t.storeSize a .read <;> simp only [hk] at h ⊢
  · cases h; rfl
  · cases h

/-- **A failing `memcpy` fails on the records**: its errors come from the pointers' dereference,
the two checks and the overlap tests, which read the pointers and the records only; the bytes it
copies are read once they all passed. -/
theorem memcpyIn_error_of_rd {rd : Rd} {m₁ m₂ : Mem} {d s : PPtr} {n : Nat} {e : Outcome}
    (h : memcpyIn rd m₁ d s n = .error e) : memcpyIn rd m₂ d s n = .error e := by
  unfold memcpyIn at h ⊢
  split at h
  · cases h
  rename_i hn
  rw [ite_eq_right hn]
  split at h
  rotate_left
  all_goals try exact h
  rename_i qd qs _ _
  simp only [bind, Except.bind, pure, Except.pure] at h ⊢
  cases hk2 : checkIn rd qd n 1 .write <;> simp only [hk2] at h ⊢
  · exact h
  cases hk1 : checkIn rd qs n 1 .read <;> simp only [hk1] at h ⊢
  · exact h
  split at h
  · rename_i hx; rw [ite_eq_left hx]; exact h
  · rename_i hx; rw [ite_eq_right hx]
    split at h
    · rename_i hy; rw [ite_eq_left hy]; exact h
    · cases h

/-- **So does a failing `memmove`.** -/
theorem memmoveIn_error_of_rd {rd : Rd} {m₁ m₂ : Mem} {d s : PPtr} {n : Nat} {e : Outcome}
    (h : memmoveIn rd m₁ d s n = .error e) : memmoveIn rd m₂ d s n = .error e := by
  unfold memmoveIn at h ⊢
  split at h
  · cases h
  rename_i hn
  rw [ite_eq_right hn]
  split at h
  rotate_left
  all_goals try exact h
  rename_i qd qs _ _
  simp only [bind, Except.bind, pure, Except.pure] at h ⊢
  cases hk2 : checkIn rd qd n 1 .write <;> simp only [hk2] at h ⊢
  · exact h
  cases hk1 : checkIn rd qs n 1 .read <;> simp only [hk1] at h ⊢
  · exact h
  · cases h

/-- **A copy through the reader `rd`**, `memmoveIn` when `move` holds, else `memcpyIn` (the copy
request of the guessing heap's own code, `gOwn`). -/
def copyIn (rd : Rd) (m : Mem) (move : Prop) [Decidable move] (d s : PPtr) (n : Nat) :
    Except Outcome Mem :=
  if move then memmoveIn rd m d s n else memcpyIn rd m d s n

/-- **A failing copy fails on the records.** -/
theorem copyIn_error_of_rd {rd : Rd} {m₁ m₂ : Mem} {move : Prop} [Decidable move] {d s : PPtr}
    {n : Nat} {e : Outcome} (h : copyIn rd m₁ move d s n = .error e) :
    copyIn rd m₂ move d s n = .error e := by
  unfold copyIn at h ⊢
  split
  · rename_i hm; rw [ite_eq_left hm] at h; exact memmoveIn_error_of_rd h
  · rename_i hm; rw [ite_eq_right hm] at h; exact memcpyIn_error_of_rd h

end Mem

/-! ## The guessing heap's requests -/

section
variable (pick : Pick)

/-- **The choice the guessing heap draws for request `mk g`** at oracle `o` from state `s`, `g`
the running thread's next group (`GThread.nextGrp`, as `issueG` takes it from `grpNext`): `pick` at
the oracle's next internal answer, with the log in view. -/
def gChoice [Who] (o : Orc) (s : StG (GMem pick)) {β : Type} (mk : Nat → BReq β) :
    (mk s.mem.mem.nextGrp).Ch :=
  pick (mk s.mem.mem.nextGrp) (o.int s.ticks.int) s.mem.log

/-- **The state after issuing request `mk g`** (`issueG`): the thread's count of groups and the
internal counter moved, the operation with its choice (`gChoice`) logged. -/
def gIssued [Who] (o : Orc) (s : StG (GMem pick)) {β : Type} (mk : Nat → BReq β) :
    StG (GMem pick) :=
  let s₀ := s.setMem { s.mem with mem := { s.mem.mem with grp := s.mem.mem.grp + 1 } }
  let s₁ := HasTicks.bump s₀ .int
  s₁.setMem
    { s₁.mem with log := s₁.mem.log ++ [BOp.of (mk s.mem.mem.nextGrp) (gChoice pick o s mk)] }

/-- **Issuing a request**: its choice's answer, the state `gIssued`, no event. -/
theorem issueG_run [Who] (o : Orc) (s : StG (GMem pick)) {β : Type} (mk : Nat → BReq β) :
    (issueG pick mk).run o s =
      .ret [] (.ok ((mk s.mem.mem.nextGrp).gans (gChoice pick o s mk)), gIssued pick o s mk) :=
  rfl

/-- Issuing a request keeps the memory's records and contents. -/
theorem view_gIssued [Who] (o : Orc) (s : StG (GMem pick)) {β : Type} (mk : Nat → BReq β) :
    (gIssued pick o s mk).view = s.view := rfl

end

section
variable {H : Type} [HeapView H] [HeapMem H]

theorem getMem_run (o : Orc) (s : StG H) : (getMem : MG H Mem).run o s = .ret [] (.ok s.view, s) :=
  rfl

theorem setMem_run (m : Mem) (o : Orc) (s : StG H) :
    (setMem m : MG H Unit).run o s = .ret [] (.ok (), s.setView m) := rfl

omit [HeapMem H] in
theorem get_run (o : Orc) (s : StG H) : (get : MG H (StG H)).run o s = .ret [] (.ok s, s) := rfl

/-- **A request that reads the records and fails throws its error**, the state unchanged. -/
theorem memRead_run_error {α : Type} {f : Mem → Except Outcome α} {e : Outcome} (o : Orc)
    (s : StG H) (h : f s.view = .error e) :
    (memRead f : MG H α).run o s = .ret [] (.error e, s) := by
  simp only [memRead, SemM.run_bind, getMem_run, T.ret_bind, T.prepend_nil, h, liftExcept_error,
    SemM.run_throw]

/-- The copy request at every heap (`memAccess_copy` is the one at `Mem`). -/
theorem memAccess_copy_eq (move : Prop) [Decidable move] (d s : PPtr) (n : Nat) :
    memAccess (H := H) (.copy move d s n) =
      if move then memWrite (·.memmove d s n) else memWrite (·.memcpy d s n) := rfl

/-- **A request that updates the records and fails throws its error**, the state unchanged. -/
theorem memWrite_run_error {f : Mem → Except Outcome Mem} {e : Outcome} (o : Orc) (s : StG H)
    (h : f s.view = .error e) : (memWrite f : MG H Unit).run o s = .ret [] (.error e, s) := by
  simp only [memWrite, SemM.run_bind, getMem_run, T.ret_bind, T.prepend_nil, h, liftExcept_error,
    SemM.run_throw]; rfl

/-- **So does one that returns a result.** -/
theorem liftMem_run_error {α : Type} {f : Mem → Except Outcome (α × Mem)} {e : Outcome} (o : Orc)
    (s : StG H) (h : f s.view = .error e) :
    (liftMem f : MG H α).run o s = .ret [] (.error e, s) := by
  simp only [liftMem, SemM.run_bind, getMem_run, T.ret_bind, T.prepend_nil, h, liftExcept_error,
    SemM.run_throw]; rfl

end

section
variable (pick : Pick) {w : Who}

/-- The reader of the records answers the running thread part's (`gRd`). -/
theorem gRd_run (o : Orc) (s : StG (GMem pick)) :
    (gRd pick).run o s = .ret [] (.ok s.mem.mem.rd, s) := rfl

/-- **A function of the thread part that fails throws its error**, the state unchanged. -/
theorem liftG_run_error {β : Type} {f : GThread pick → Except Outcome (β × GThread pick)}
    {e : Outcome} (o : Orc) (s : StG (GMem pick)) (h : f s.mem.mem = .error e) :
    (liftG pick f).run o s = .ret [] (.error e, s) := by
  simp only [liftG, SemM.run_bind, get_run, T.ret_bind, T.prepend_nil, h, liftExcept_error,
    SemM.run_throw]
  rfl

/-- **A request the heap's own code refuses throws its error**, the state unchanged (`kAccess`). -/
theorem kAccess_run_error {β : Type} {r : CReq β} {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (h : gOwn r s.mem.mem = .error e) : (kAccess pick r).run o s = .ret [] (.error e, s) :=
  liftG_run_error pick o s h

/-- **The record check throws the request's error** when the heap's own code refuses the request on
the thread part as it is: nothing issued, the state as it was (`recCheck`). -/
theorem recCheck_run_error {β : Type} {r : CReq β} {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (h : gOwn r s.mem.mem = .error e) : (recCheck pick r).run o s = .ret [] (.error e, s) :=
  liftG_run_error pick o s (by simp [h, Except.map])

/-- **A guessed read whose request the records refuse throws its error**, whatever `pick` returns,
at every oracle, before it issues anything: the record check comes first (`recCheck_run_error`). -/
theorem guessRead_run_error {β : Type} {r : CReq β} {md : AccMode} {x : AccLoc} {e : Outcome}
    (o : Orc) (s : StG (GMem pick)) (h : gOwn r s.mem.mem = .error e) :
    (guessRead pick r md x).run o s = .ret [] (.error e, s) := by
  simp only [guessRead, SemM.run_bind, recCheck_run_error pick o s h, T.ret_bind, T.prepend_nil]
  rfl

/-- **A guessed copy whose request the records refuse throws its error**, whatever `pick` returns,
at every oracle, before it issues anything (`gCopy`). -/
theorem gCopy_run_error {r : CReq Unit} {xs xd : AccLoc} {e : Outcome} (o : Orc)
    (s : StG (GMem pick)) (h : gOwn r s.mem.mem = .error e) :
    (gCopy pick r xs xd).run o s = .ret [] (.error e, s) := by
  simp only [gCopy, SemM.run_bind, recCheck_run_error pick o s h, T.ret_bind, T.prepend_nil]
  rfl

/-- **A guessed read-modify-write whose records check fails throws its error**
(`Mem.rmwCheckIn`), whatever `pick` returns, at every oracle, before it issues anything. -/
theorem gRmw_run_error {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} {upd fail : Atomic}
    {x : AccLoc} {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (h : Mem.rmwCheckIn s.mem.mem.rd t p a = .error e) :
    (gRmw pick t p a f upd fail x).run o s = .ret [] (.error e, s) := by
  simp only [gRmw, SemM.run_bind, getMem_run, gRd_run, T.ret_bind, T.prepend_nil, h,
    liftExcept_error, SemM.run_throw]
  rfl

/-- **The guessing heap's load request that the records refuse throws the error**, whatever `pick`
returns, at every oracle, an `unordered` load in a module that spawns included: the refusal of
`unordered` comes after the request (`gOrdered`). Through a pointer with provenance it is a guessed
read (`guessRead_run_error`), otherwise the heap's own code, which issues nothing. -/
theorem gAccess_load_run_error {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {ur : List Nat}
    {ao : Option Atomic} {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (h : (s.view.maskUnread p ur).loadViaIn s.mem.mem.rd sp t p a = .error e) :
    ∃ s', (gAccess pick (.load sp t p a ur ao)).run o s = .ret [] (.error e, s') := by
  have hg : gOwn (pick := pick) (.load sp t p a ur ao) s.mem.mem = .error e := by
    exact (congrArg (Except.map _) (Mem.loadViaUIn_error_of_loadViaIn h) : _)
  cases p with
  | val q => exact ⟨_, guessRead_run_error pick o s hg⟩
  | poison => exact ⟨_, kAccess_run_error pick o s hg⟩
  | noprov _ => exact ⟨_, kAccess_run_error pick o s hg⟩

/-- **The guessing heap's `byval` read that the records refuse throws the error**, whatever `pick`
returns, at every oracle: a guessed read through a pointer with provenance, otherwise the heap's own
code. -/
theorem gAccess_byval_run_error {p : PPtr} {n a : Nat} {ur : List Nat} {e : Outcome} (o : Orc)
    (s : StG (GMem pick)) (h : (s.view.maskUnread p ur).byvalBytesIn s.mem.mem.rd p n a = .error e) :
    ∃ s', (gAccess pick (.byvalBytes p n a ur)).run o s = .ret [] (.error e, s') := by
  have hg : gOwn (pick := pick) (.byvalBytes p n a ur) s.mem.mem = .error e := by
    exact (congrArg (Except.map _) h : _)
  cases p with
  | val q => exact ⟨_, guessRead_run_error pick o s hg⟩
  | poison => exact ⟨_, kAccess_run_error pick o s hg⟩
  | noprov _ => exact ⟨_, kAccess_run_error pick o s hg⟩

/-- **The guessing heap's copy that the records refuse throws the error**, whatever `pick` returns,
at every oracle: a guessed copy between pointers with provenance, otherwise the heap's own code. -/
theorem gAccess_copy_run_error {move : Prop} [Decidable move] {d sp : PPtr} {n : Nat}
    {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (h : s.view.copyIn s.mem.mem.rd move d sp n = .error e) :
    ∃ s', (gAccess pick (.copy move d sp n)).run o s = .ret [] (.error e, s') := by
  have hg : gOwn (pick := pick) (.copy move d sp n) s.mem.mem = .error e := by
    exact (congrArg (Except.map _) h : _)
  cases sp with
  | val qs =>
    cases d with
    | val qd => exact ⟨_, gCopy_run_error pick o s hg⟩
    | poison => exact ⟨_, kAccess_run_error pick o s hg⟩
    | noprov _ => exact ⟨_, kAccess_run_error pick o s hg⟩
  | poison => cases d <;> exact ⟨_, kAccess_run_error pick o s hg⟩
  | noprov _ => cases d <;> exact ⟨_, kAccess_run_error pick o s hg⟩

/-- **The guessing heap's read-modify-write whose records check fails throws its error**,
whatever `pick` returns and its update, at every oracle (`Mem.rmwCheckIn`): a guessed update
through a pointer with provenance (`gRmw_run_error`), otherwise the heap's own code. -/
theorem gAccess_rmw_run_error {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} {upd fail : Atomic}
    {e : Outcome} (o : Orc) (s : StG (GMem pick))
    (h : Mem.rmwCheckIn s.mem.mem.rd t p a = .error e) :
    ∃ s', (gAccess pick (.rmw t p a f upd fail)).run o s = .ret [] (.error e, s') := by
  have hg : gOwn (pick := pick) (.rmw t p a f upd fail) s.mem.mem = .error e := by
    show Except.map _ _ = _; rw [Mem.rmwIn_error_of_rmwCheckIn h f]; rfl
  cases p with
  | val q => exact ⟨_, gRmw_run_error pick o s h⟩
  | poison => exact ⟨_, kAccess_run_error pick o s hg⟩
  | noprov _ => exact ⟨_, kAccess_run_error pick o s hg⟩

end

end LLVM2Lean.IR
