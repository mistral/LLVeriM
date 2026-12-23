import LLVM2Lean.IR.Own.Sys

/-!
# `write` on a descriptor that names no description, and `getpid`

Two contracts of the POSIX entry (`IR/Sem/Sys/Posix.lean`) through the pair of the memory and the
OS state (`stOsL`), each a call that ends in its first section:

* **`write` on a free descriptor** (`ltripleO_call_write_free`): the lookup of the descriptor
  fails with `EBADF` (`run_runSection_lookup_free`), so the call stores `9` into `errno` and
  returns `-1`. The descriptor table, owned at any permission, says the slot is free
  (`fdTable_slots`); the `errno` object, owned whole, takes the store.
* **`getpid`** (`ltripleO_call_getpid`): the process id of the OS state, the state unchanged. It
  owns nothing.

Both go through `ltripleO_call_posix_ret`, the call rule of a POSIX entry that returns in its
first section: the checks, the limits and the result's checks discharged from `PosixCall`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## Facts the owned precondition implies -/

section Lens

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {L : Lens St μ}

/-- **Strengthening by ownership**: a fact `φ` on the state that every owned precondition implies,
beside any frame `R`, may be assumed in the precondition. -/
theorem LTriple.of_own {α : Type} {x : M α} {P : SAssn Blk Loc Cell Info St Event}
    {Q : α → SAssn Blk Loc Cell Info St Event} {QE : SEAssn Blk Loc Cell Info Outcome St Event}
    {D : DivPost Event} {φ : St → Prop}
    (hφ : ∀ R o s hi, own (R ∗ P o s hi) (L.get s) → φ s)
    (h : LTriple L x (fun o s hi r => φ s ∧ P o s hi r) Q QE D) : LTriple L x P Q QE D := by
  intro R
  exact ⟨fun o s hi ⟨hwf, hown⟩ => (h R).le_wp o s hi
    ⟨hwf, own_mono (sep_mono fun _ hr => ⟨hφ R o s hi hown, hr⟩) hown⟩⟩

end Lens

/-- **An owned descriptor table is the state's**: from ownership of `fdTable p slots` in the
pair's view of a state, the OS state's slots are `slots`. -/
theorem fdTable_slots {s : St} {R F : OProp} {p : Perm} {slots : List OS.Slot}
    (h : own (R ∗ (fdTable p slots ∗ F)) (stOsL.get s)) : s.os.slots = slots := by
  obtain ⟨b, ctx, hj, r₁, r₂, hr, hR, a₁, a₂, ha, ⟨c, hobj, -, hpt⟩, hF⟩ := h
  have hc := osPt_contents ⟨b, ctx, hj, r₁, r₂, hr, hR, a₁, a₂, ha, hpt, hF⟩
  simp only [OS.State.contents?, OS.State.objectAt, Option.map_some, Option.some.injEq] at hc
  rw [← hc] at hobj
  simpa using hobj

/-! ## The call of a POSIX entry that returns in its first section -/

section Call
variable {w : Who}

/-- **The call of a POSIX entry that returns in its first section**, as a local triple through the
pair, from its static and caller facts (`PosixCall`): a total local triple of the entry's
semantics under its activation, from the caller's state with the activation pushed (`pushEnv`),
that returns a value of `R` and ends in a state `K`-related to the one it started in, a relation
the activation's pop keeps (`hK`), gives the call's: it returns a value of `R` and ends in a state
`K`-related to the caller's `s₀`; no error, no divergence. -/
theorem ltripleO_call_posix_ret {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {op : Libc.PosixFn} {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hc : PosixCall m d dc op args tys site s₀) (F F' : OProp) (R : Val → Prop)
    (K : St → St → Prop)
    (hK : ∀ s, K (pushEnv (envOf d dc args tys site) s₀) s → K s₀ (s.setActs s.acts.tail))
    (hx : LTriple stOsL (Libc.exec cfg m (.posix op) (envOf d dc args tys site) dc args :
        M Libc.Res)
      (fun _ s _ r => s = pushEnv (envOf d dc args tys site) s₀ ∧ F r)
      (fun v _ s _ r => ((∃ x, v = .ret x ∧ R x) ∧
        K (pushEnv (envOf d dc args tys site) s₀) s) ∧ F' r)
      (fun _ _ _ _ => False) DivPost.total) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, args, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ F r)
      (fun v _ s _ r => ((∃ x, v = .ret x ∧ R x) ∧ K s₀ s) ∧ F' r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_call_posix hc.decl hc.builtin hc.replaces
    (A := fun as _ s _ r => as = args ∧ s = s₀ ∧ F r)
    (B := fun _ v _ s _ r => (R v ∧ K s₀ s) ∧ F' r)
    (N := fun _ _ _ _ _ => False) ?_ ?_ (fun as => ?_) (fun as v => ?_)
    (fun _ => LTriple.of_false fun _ _ _ _ h => h)
  · refine (ltripleO_of_run (fun s => s = s₀) (fun as s => as = args ∧ s = s₀)
      (fun o s hs => ?_) F _ _).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩) (fun _ _ _ _ h => h)
    subst hs
    exact ⟨_, s, run_prelude (e := envOf d dc args tys site) (hc.checked o s rfl rfl) hc.poison
      hc.prelude hc.kinds, rfl, rfl, rfl, rfl⟩
  · rintro as o s h res ⟨-, rfl, -⟩
    exact hc.pending
  · refine LTriple.pure_pre fun has => ?_
    subst as
    refine (ltripleO_withLimits_of K (envOf d dc args tys site) _ Libc.Res.endsRun s₀ hK
      (B := fun v => ∃ x, v = .ret x ∧ R x) (F' := fun _ => F') hx ?_).conseq
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨⟨x, hv, hR⟩, hk⟩, hq⟩ => Or.inl ⟨x, hv, ⟨hR, hk⟩, hq⟩)
      (fun _ _ _ _ h => h)
    rintro v ⟨x, rfl, -⟩
    rfl
  · exact ltripleO_of_run (fun s => R v ∧ K s₀ s)
      (fun v' s => (∃ x, Ret.ret v' = .ret x ∧ R x) ∧ K s₀ s)
      (fun o s ⟨hv, hs⟩ =>
        ⟨v, s, run_builtinResult hc.result, rfl, rfl, ⟨v, rfl, hv⟩, hs⟩)
      F' _ _

end Call

/-! ## `errno` set beside an owned kernel object -/

section Errno
variable {w : Who}

/-- **`errno` set on a failure path, through the pair** (`ltripleL_errnoSet_own` lifted by
`LTriple.withOs`), beside any owned OS-side or memory-side assertion `G`: `errno ↦ x` becomes
`errno ↦ errnoAfter code x`; only the memory changes, its global part kept; no error. -/
theorem ltripleO_errnoSet_own (e : EnvFrame) (dc : Decl) (code : Option Nat) (t : St)
    {b : BlockId} (hE : ErrnoAt t b)
    (hw : code.isSome = true → (e.attrs.mem.errnomem.excludes .write ||
      t.acts.any (·.errnomem.excludes .write)) = false)
    (hN : code.isSome = true → Libc.errnoUnaliased t b = true) (x : BitVec 32) (G : OProp) :
    LTriple stOsL (Libc.errnoSet e dc code.isSome code : M Unit)
      (fun _ s _ r => s = t ∧ (G ∗ (ownErrno b x).inl) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (G ∗ (ownErrno b (errnoAfter code x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.frame G (LTriple.withOs (keepsOs_errnoSet e dc _ code)
    (ltripleL_errnoSet_own e dc code t hE hw hN x emp))).conseq ?_ ?_ ?_
  · rintro _ s _ r ⟨hs, a, _, hj, hG, c, hc, rfl⟩
    exact ⟨a, _, hj, hG, c, ⟨hs, by rw [MProp.sep_emp]; exact hc⟩, rfl⟩
  · rintro _ _ s _ r ⟨a, _, hj, hG, c, ⟨hK, hc⟩, rfl⟩
    rw [MProp.sep_emp] at hc
    exact ⟨hK, a, _, hj, hG, c, hc, rfl⟩
  · rintro _ _ _ r ⟨_, _, _, _, _, hf, _⟩
    exact hf

end Errno

/-! ## `write` on a descriptor that names no description -/

section Write
variable {w : Who}

/-- **R2 of a `write` of no byte passes**: `checkBuffer` returns at once for a length of `0`. -/
theorem run_checkBuffer_zero (dc : Decl) (fd bufv : Val) (o : Orc) (s : St) :
    (Sys.checkBuffer .write dc [fd, bufv, .int 64 (.val 0)] : M Unit).run o s =
      .ret [] (.ok (), s) := by
  simp [Sys.checkBuffer, Libc.PosixFn.buffer?, Sys.posixNat, Libc.natArg]

/-- **`write`'s argument words**: the descriptor's value, the buffer's position `1`, the count's
value. -/
theorem posixWords_write (k : Nat) (hk : k < 2 ^ 32) (bufv : Val) (cnt : BitVec 64) :
    (Sys.posixWords .write [.int 32 (.val (BitVec.ofNat 32 k)), bufv, .int 64 (.val cnt)] :
      M (List Nat)) = pure [k, 1, cnt.toNat] := by
  simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty, List.range_succ,
    Nat.mod_eq_of_lt hk]

/-- **The system call of a `write` on a free descriptor fails with `EBADF`**: on the main thread,
in a started OS state whose slot `k` is free, the table's `write` looks the descriptor up and
fails, the state unchanged, no event. -/
theorem run_exec_write_free (cfg : SemCfg) (args : List Val) (k n : Nat) (hk : k < 2 ^ 32)
    (o : Orc) (s : St) (hm : Sys.mainOnly w = true) (hst : s.os.started = true)
    (hfree : s.os.slotAt k = .free) (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber .write) [k, 1, n] : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hcall : OS.Linux.Table.call (Sys.posixPointer args) (Sys.posixNumber .write) [k, 1, n] =
      some (.descriptor (.lookup k (.write (Sys.posixPointer args 1) n))) := by
    simp [OS.Linux.Table.call, OS.Linux.Table.rows, Sys.posixNumber, OS.Linux.unsigned32,
      OS.Linux.X86_64.SystemCall.read, OS.Linux.X86_64.SystemCall.write, List.lookup,
      Nat.mod_eq_of_lt hk]
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [Sys.ensureStarted, hreq, osReqPlain, hcall]
  simp [SemM.run_bind, hst]
  exact run_runSection_lookup_free cfg k _ o s hfree

/-- **`write` on a descriptor that names no description**, called: for a call that `PosixCall`
admits, whose descriptor `k` is below `2 ^ 32` and whose buffer passes R2 at the activation's state
(`hR2`; `run_checkBuffer_zero` for a count of `0`), from the caller's state `s₀` owning the
descriptor table, slot `k` free, at any permission, and the current thread's `errno` object
(`ErrnoAt`), which neither the call's `memory(...)` nor a live activation keeps from being written
(`hw`) and no live `noalias` parameter sees (`hN`): the lookup fails with `EBADF`, so the call
returns `-1` and `errno` holds `9` (`EBADF`); the caller's activations, addresses, global part and
started OS state are kept (`PosixKept`), the table unchanged; no error, no divergence. -/
theorem ltripleO_call_write_free {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St} {k : Nat} {bufv : Val}
    {cnt : BitVec 64} (hc : PosixCall m d dc .write args tys site s₀)
    (ha : args = [.int 32 (.val (BitVec.ofNat 32 k)), bufv, .int 64 (.val cnt)])
    (hk : k < 2 ^ 32)
    (hR2 : ∀ o, (Sys.checkBuffer .write dc args : M Unit).run o
      (pushEnv (envOf d dc args tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc args tys site) s₀))
    {p : Perm} {slots : List OS.Slot} (hfree : slots.getD k .free = .free) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc args tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc args tys site) s₀).acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc args tys site) s₀) b = true)
    (x : BitVec 32) (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, args, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ (ownErrno b x).inl) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofInt 64 (-1)))) ∧ PosixKept s₀ s) ∧
        (fdTable p slots ∗ (ownErrno b (errnoAfter (some 9) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.of_own (φ := fun s => s.os.slots = slots)
    (fun _ _ _ _ h => fdTable_slots (own_mono (sep_mono fun _ hr => hr.2) h)) ?_
  refine (LTriple.pure_pre (φ := s₀.os.slots = slots)
    (P := fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ (ownErrno b x).inl) r) fun hsl => ?_).pre
    fun _ _ _ _ h => ⟨h.2.1 ▸ h.1, h.2⟩
  refine (ltripleO_call_posix_ret hc (fdTable p slots ∗ (ownErrno b x).inl)
    (fdTable p slots ∗ (ownErrno b (errnoAfter (some 9) x)).inl)
    (fun v => v = .int 64 (.val (BitVec.ofInt 64 (-1))))
    (fun t s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun _ h => ⟨MemOnly.pop _ h.1, h.2⟩) ?_).conseq (fun _ _ _ _ h => h)
    (fun _ _ s _ _ ⟨⟨⟨_, hv, hy⟩, hM, hg⟩, hr⟩ => ⟨⟨hy ▸ hv,
      by rw [← hM]; rfl, by rw [← hM]; rfl, hg, by rw [← hM]; exact hc.started⟩, hr⟩)
    (fun _ _ _ _ h => h)
  rw [show (Libc.exec cfg m (.posix .write) (envOf d dc args tys site) dc args : M Libc.Res) =
    ((Sys.checkBuffer .write dc args >>= fun _ => Sys.posixWords .write args >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber .write) ws) >>= fun r =>
      Sys.posixFinish .write (envOf d dc args tys site) dc r) from rfl]
  refine LTriple.bind (ltripleO_of_run (fun s => s = pushEnv (envOf d dc args tys site) s₀)
    (fun r s => r = .done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩) ∧
      s = pushEnv (envOf d dc args tys site) s₀) (fun o s hs => ?_) _ _ _) fun r => ?_
  · subst hs
    refine ⟨_, _, ?_, rfl, rfl, rfl, rfl⟩
    subst ha
    rw [run_bind_ok (hR2 o), T.prepend_nil, posixWords_write k hk bufv cnt, pure_bind]
    refine run_exec_write_free cfg _ k _ hk o _ hc.main hc.started ?_ hsrc
    show s₀.os.slots.getD k .free = .free
    rw [hsl, hfree]
  · refine (LTriple.pure_pre (P := fun _ s _ q => s = pushEnv (envOf d dc args tys site) s₀ ∧
      (fdTable p slots ∗ (ownErrno b x).inl) q) fun hr => ?_).pre
      fun _ _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩
    subst hr
    show LTriple stOsL (Libc.errnoSet (envOf d dc args tys site) dc (some 9).isSome (some 9) >>=
      fun _ => pure (Libc.Res.ret (Sys.posixVal .write (-1)))) _ _ _ _
    refine LTriple.bind (ltripleO_errnoSet_own (envOf d dc args tys site) dc (some 9)
      (pushEnv (envOf d dc args tys site) s₀) (hE.congr rfl rfl) (fun _ => hw) (fun _ => hN) x
      (fdTable p slots)) fun _ => LTriple.ret ?_
    rintro _ _ _ _ ⟨hK, hr⟩
    exact ⟨⟨⟨_, rfl, rfl⟩, hK⟩, hr⟩

end Write

/-! ## `getpid` -/

section Getpid
variable {w : Who}

/-- **The section of `getpid`**: the process id, the state unchanged, no event. -/
theorem run_runSection_getpid (cfg : SemCfg) (o : Orc) (s : St) :
    (Sys.runSection cfg .getpid : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value s.os.pid)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : s.setOs s.os = s := by cases s; rfl
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Process.getpid, OS.Spec.mapResult,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    Sys.answer, SemM.run_bind, OS.give, OS.Spec.writes, OS.Linux.Next.map, OS.State.bumpAll,
    OS.Outcome.mapResult]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  simp [hos]

/-- **The system call of `getpid`**: on the main thread, in a started OS state, the table's
`getpid` returns the process id, the state unchanged, no event. -/
theorem run_exec_getpid (cfg : SemCfg) (args : List Val) (o : Orc) (s : St)
    (hm : Sys.mainOnly w = true) (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber .getpid) [] : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value s.os.pid)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hcall : OS.Linux.Table.call (Sys.posixPointer args) (Sys.posixNumber .getpid) [] =
      some .getpid := rfl
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [Sys.ensureStarted, hreq, osReqPlain, hcall]
  simp [SemM.run_bind, hst]
  exact run_runSection_getpid cfg o s

/-- **`getpid`, called**: for a call that `PosixCall` admits, from the caller's state `s₀`, the
call returns the process id of the OS state at `pid_t` (`i32`, `posixVal`) and the state is `s₀`
again, its activation pushed and popped. It owns nothing; any owned memory passes the call (the
frame rule); no error, no divergence. -/
theorem ltripleO_call_getpid {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} (hc : PosixCall m d dc .getpid [] tys site s₀)
    (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, [], tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ emp r)
      (fun v _ s _ r => (v = .ret (Sys.posixVal .getpid s₀.os.pid) ∧ s = s₀) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleO_call_posix_ret hc emp emp (fun v => v = Sys.posixVal .getpid s₀.os.pid)
    (fun t s => s = t) (fun s hs => by subst hs; cases s₀; rfl) ?_).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv, hy⟩, hs⟩, hr⟩ => ⟨⟨hy ▸ hv, hs⟩, hr⟩)
    (fun _ _ _ _ h => h)
  refine ltripleO_of_run (fun s => s = pushEnv (envOf d dc [] tys site) s₀)
    (fun v s => (∃ y, v = Libc.Res.ret y ∧ y = Sys.posixVal .getpid s₀.os.pid) ∧
      s = pushEnv (envOf d dc [] tys site) s₀) (fun o s hs => ?_) emp _ _
  subst hs
  refine ⟨_, _, ?_, rfl, rfl, ⟨_, rfl, rfl⟩, rfl⟩
  have h₁ : (Sys.checkBuffer .getpid dc [] : M Unit) = pure () := rfl
  have h₂ : (Sys.posixWords .getpid [] : M (List Nat)) = pure [] := rfl
  rw [show (Libc.exec cfg m (.posix .getpid) (envOf d dc [] tys site) dc [] : M Libc.Res) =
    ((Sys.checkBuffer .getpid dc [] >>= fun _ => Sys.posixWords .getpid [] >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer []) (Sys.posixNumber .getpid) ws) >>= fun r =>
      Sys.posixFinish .getpid (envOf d dc [] tys site) dc r) from rfl, h₁, h₂, pure_bind,
    pure_bind, run_bind_ok
      (run_exec_getpid cfg [] o (pushEnv (envOf d dc [] tys site) s₀) hc.main hc.started hsrc),
    T.prepend_nil]
  rfl

end Getpid

end LLVM2Lean.IR.Own
