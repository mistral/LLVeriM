import LLVM2Lean.IR.Own.Sys.Free
import LLVM2Lean.IR.Own.Sys.Misc

/-!
# `read`, `lseek` and `fstat`

Contracts of the POSIX entries on a descriptor that are not `write` (`IR/Sem/Sys/Posix.lean`), as
local triples through the pair of the memory and the OS state (`stOsL`):

* **On a descriptor that names no description** (`ltripleO_call_read_free`,
  `ltripleO_call_lseek_free`, `ltripleO_call_fstat_free`): the lookup fails with `EBADF`
  (`run_runSection_lookup_free`), so the call stores `9` into `errno` and returns `-1` at its C
  type. All three are `ltripleO_call_lookup_free`, the contract of any call whose table row starts
  with the lookup of a free slot, as `write`'s (`ltripleO_call_write_free`).
* **`read` from an outside stream** (`ltripleO_call_read_stream`), two sections as `write`'s: the
  lookup (`ltripleO_read_first`), then the operation (`ltripleO_read_second`), whose run is its
  steps (`readSteps`, `run_resume_read`): the environment's bytes, at most the count, are copied
  out to the start of a buffer owned in full whatever it holds (`ownOut`). After, the bytes moved
  are owned (`ownBytes`) and the other cells stay as they were (`outRest`); a failure moves none
  (`ownOut_split_none`). The copy-out is `ltripleO_copyOut_front`.
* **`fstat`'s runs** (`run_fstat_first`, `run_resume_fstat`): the lookup goes on with the
  operation, which copies out the 144 bytes of the environment's `struct stat`
  (`length_recordOf`) and returns `0`, or fails.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## A descriptor that names no description -/

section Free
variable {w : Who}

/-- **The system call of a lookup on a free slot fails with `EBADF`**: on the main thread, in a
started OS state whose slot `k` is free, a call whose table row starts with the lookup of `k`
fails at once, the state unchanged, no event. -/
theorem run_exec_lookup_free (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (ws : List Nat)
    {k : Nat} {dop : OS.Linux.DescriptorCall Val}
    (hcall : OS.Linux.Table.call pointer n ws = some (.descriptor (.lookup k dop)))
    (o : Orc) (s : St) (hm : Sys.mainOnly w = true) (hst : s.os.started = true)
    (hfree : s.os.slotAt k = .free) (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg pointer n ws : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [Sys.ensureStarted, hreq, osReqPlain, hcall]
  simp [SemM.run_bind, hst]
  exact run_runSection_lookup_free cfg k _ o s hfree

/-- **A call on a descriptor that names no description**, called: for a call that `PosixCall`
admits, whose argument words are `ws` (`hws`) and whose table row starts with the lookup of slot
`k` (`hcall`), whose buffer, if any, passes R2 at the activation's state (`hR2`), from the
caller's state `s₀` owning the descriptor table, slot `k` free, at any permission, and the current
thread's `errno` object, writable (`ErrnoAt`, `hw`, `hN`): the call returns `-1` at its C type
(`posixVal`) and `errno` holds `9` (`EBADF`); the caller's activations, addresses, global part and
started OS state are kept (`PosixKept`), the table unchanged; no error, no divergence. -/
theorem ltripleO_call_lookup_free {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {op : Libc.PosixFn} {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hc : PosixCall m d dc op args tys site s₀) {ws : List Nat} {k : Nat}
    {dop : OS.Linux.DescriptorCall Val}
    (hws : (Sys.posixWords op args : M (List Nat)) = pure ws)
    (hcall : OS.Linux.Table.call (Sys.posixPointer args) (Sys.posixNumber op) ws =
      some (.descriptor (.lookup k dop)))
    (hR2 : ∀ o, (Sys.checkBuffer op dc args : M Unit).run o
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
      (fun v _ s _ r => (v = .ret (Sys.posixVal op (-1)) ∧ PosixKept s₀ s) ∧
        (fdTable p slots ∗ (ownErrno b (errnoAfter (some 9) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.of_own (φ := fun s => s.os.slots = slots)
    (fun _ _ _ _ h => fdTable_slots (own_mono (sep_mono fun _ hr => hr.2) h)) ?_
  refine (LTriple.pure_pre (φ := s₀.os.slots = slots)
    (P := fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ (ownErrno b x).inl) r) fun hsl => ?_).pre
    fun _ _ _ _ h => ⟨h.2.1 ▸ h.1, h.2⟩
  refine (ltripleO_call_posix_ret hc (fdTable p slots ∗ (ownErrno b x).inl)
    (fdTable p slots ∗ (ownErrno b (errnoAfter (some 9) x)).inl)
    (fun v => v = Sys.posixVal op (-1))
    (fun t s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun _ h => ⟨MemOnly.pop _ h.1, h.2⟩) ?_).conseq (fun _ _ _ _ h => h)
    (fun _ _ s _ _ ⟨⟨⟨_, hv, hy⟩, hM, hg⟩, hr⟩ => ⟨⟨hy ▸ hv,
      by rw [← hM]; rfl, by rw [← hM]; rfl, hg, by rw [← hM]; exact hc.started⟩, hr⟩)
    (fun _ _ _ _ h => h)
  rw [show (Libc.exec cfg m (.posix op) (envOf d dc args tys site) dc args : M Libc.Res) =
    ((Sys.checkBuffer op dc args >>= fun _ => Sys.posixWords op args >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber op) ws) >>= fun r =>
      Sys.posixFinish op (envOf d dc args tys site) dc r) from rfl]
  refine LTriple.bind (ltripleO_of_run (fun s => s = pushEnv (envOf d dc args tys site) s₀)
    (fun r s => r = .done (.error ⟨OS.Linux.X86_64.ErrorNumber.EBADF⟩) ∧
      s = pushEnv (envOf d dc args tys site) s₀) (fun o s hs => ?_) _ _ _) fun r => ?_
  · subst hs
    refine ⟨_, _, ?_, rfl, rfl, rfl, rfl⟩
    rw [run_bind_ok (hR2 o), T.prepend_nil, hws, pure_bind]
    refine run_exec_lookup_free cfg _ _ ws hcall o _ hc.main hc.started ?_ hsrc
    show s₀.os.slots.getD k .free = .free
    rw [hsl, hfree]
  · refine (LTriple.pure_pre (P := fun _ s _ q => s = pushEnv (envOf d dc args tys site) s₀ ∧
      (fdTable p slots ∗ (ownErrno b x).inl) q) fun hr => ?_).pre
      fun _ _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩
    subst hr
    show LTriple stOsL (Libc.errnoSet (envOf d dc args tys site) dc (some 9).isSome (some 9) >>=
      fun _ => pure (Libc.Res.ret (Sys.posixVal op (-1)))) _ _ _ _
    refine LTriple.bind (ltripleO_errnoSet_own (envOf d dc args tys site) dc (some 9)
      (pushEnv (envOf d dc args tys site) s₀) (hE.congr rfl rfl) (fun _ => hw) (fun _ => hN) x
      (fdTable p slots)) fun _ => LTriple.ret ?_
    rintro _ _ _ _ ⟨hK, hr⟩
    exact ⟨⟨⟨_, rfl, rfl⟩, hK⟩, hr⟩

omit w in
/-- **`read`'s argument words**: the descriptor's value, the buffer's position `1`, the count's
value; as `write`'s. -/
theorem posixWords_read [Who] (k : Nat) (hk : k < 2 ^ 32) (bufv : Val) (cnt : BitVec 64) :
    (Sys.posixWords .read [.int 32 (.val (BitVec.ofNat 32 k)), bufv, .int 64 (.val cnt)] :
      M (List Nat)) = pure [k, 1, cnt.toNat] := by
  simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty, List.range_succ,
    Nat.mod_eq_of_lt hk]

omit w in
/-- **`lseek`'s argument words**: the descriptor's value, the offset's bits, the origin's. -/
theorem posixWords_lseek [Who] (k : Nat) (hk : k < 2 ^ 32) (off : BitVec 64) (wh : BitVec 32) :
    (Sys.posixWords .lseek [.int 32 (.val (BitVec.ofNat 32 k)), .int 64 (.val off),
      .int 32 (.val wh)] : M (List Nat)) = pure [k, off.toNat, wh.toNat] := by
  simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty, List.range_succ,
    Nat.mod_eq_of_lt hk]

omit w in
/-- **`fstat`'s argument words**: the descriptor's value, the buffer's position `1`. -/
theorem posixWords_fstat [Who] (k : Nat) (hk : k < 2 ^ 32) (bufv : Val) :
    (Sys.posixWords .fstat [.int 32 (.val (BitVec.ofNat 32 k)), bufv] : M (List Nat)) =
      pure [k, 1] := by
  simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty, List.range_succ,
    Nat.mod_eq_of_lt hk]

/-- **`read` on a descriptor that names no description**, called (`ltripleO_call_lookup_free`):
for descriptor `k < 2 ^ 32` and a buffer that passes R2 (`hR2`, writable for `cnt` bytes, or a
count of `0`), from the caller's state owning the table, slot `k` free, at any permission, and
`errno ↦ x`: the call returns `-1` at `ssize_t` (`i64`) and `errno` holds `9` (`EBADF`); the
table unchanged, the caller's state kept (`PosixKept`); no error, no divergence. -/
theorem ltripleO_call_read_free {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St} {k : Nat} {bufv : Val}
    {cnt : BitVec 64} (hc : PosixCall m d dc .read args tys site s₀)
    (ha : args = [.int 32 (.val (BitVec.ofNat 32 k)), bufv, .int 64 (.val cnt)])
    (hk : k < 2 ^ 32)
    (hR2 : ∀ o, (Sys.checkBuffer .read dc args : M Unit).run o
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
  subst ha
  exact ltripleO_call_lookup_free hc (posixWords_read k hk bufv cnt)
    (dop := .read bufv cnt.toNat)
    (by simp [OS.Linux.Table.call, OS.Linux.Table.rows, Sys.posixNumber, OS.Linux.unsigned32,
      OS.Linux.X86_64.SystemCall.read, Nat.mod_eq_of_lt hk, Sys.posixPointer])
    hR2 hfree hE hw hN x hsrc

/-- **`lseek` on a descriptor that names no description**, called (`ltripleO_call_lookup_free`):
for descriptor `k < 2 ^ 32`, any offset and origin, from the caller's state owning the table, slot
`k` free, at any permission, and `errno ↦ x`: the lookup fails before the origin is read, so the
call returns `-1` at `off_t` (`i64`) and `errno` holds `9` (`EBADF`); the table unchanged, the
caller's state kept (`PosixKept`); no error, no divergence. -/
theorem ltripleO_call_lseek_free {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St} {k : Nat} {off : BitVec 64}
    {wh : BitVec 32} (hc : PosixCall m d dc .lseek args tys site s₀)
    (ha : args = [.int 32 (.val (BitVec.ofNat 32 k)), .int 64 (.val off), .int 32 (.val wh)])
    (hk : k < 2 ^ 32) {p : Perm} {slots : List OS.Slot} (hfree : slots.getD k .free = .free)
    {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc args tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc args tys site) s₀).acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc args tys site) s₀) b = true)
    (x : BitVec 32) (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, args, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ (ownErrno b x).inl) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofInt 64 (-1)))) ∧ PosixKept s₀ s) ∧
        (fdTable p slots ∗ (ownErrno b (errnoAfter (some 9) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst ha
  exact ltripleO_call_lookup_free hc (posixWords_lseek k hk off wh)
    (dop := .lseek (OS.Linux.signed64 off.toNat) (OS.Linux.unsigned32 wh.toNat))
    (by simp [OS.Linux.Table.call, OS.Linux.Table.rows, Sys.posixNumber, OS.Linux.unsigned32,
      OS.Linux.X86_64.SystemCall.read, OS.Linux.X86_64.SystemCall.write,
      OS.Linux.X86_64.SystemCall.close, OS.Linux.X86_64.SystemCall.fstat,
      OS.Linux.X86_64.SystemCall.lseek, List.lookup, Nat.mod_eq_of_lt hk])
    (fun _ => rfl) hfree hE hw hN x hsrc

/-- **`fstat` on a descriptor that names no description**, called (`ltripleO_call_lookup_free`):
for descriptor `k < 2 ^ 32` and a buffer that passes R2 (`hR2`, 144 writable bytes), from the
caller's state owning the table, slot `k` free, at any permission, and `errno ↦ x`: the call
returns `-1` at `int` (`i32`) and `errno` holds `9` (`EBADF`); the table unchanged, the caller's
state kept (`PosixKept`); no error, no divergence. -/
theorem ltripleO_call_fstat_free {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St} {k : Nat} {bufv : Val}
    (hc : PosixCall m d dc .fstat args tys site s₀)
    (ha : args = [.int 32 (.val (BitVec.ofNat 32 k)), bufv]) (hk : k < 2 ^ 32)
    (hR2 : ∀ o, (Sys.checkBuffer .fstat dc args : M Unit).run o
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
      (fun v _ s _ r => (v = .ret (.int 32 (.val (BitVec.ofInt 32 (-1)))) ∧ PosixKept s₀ s) ∧
        (fdTable p slots ∗ (ownErrno b (errnoAfter (some 9) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst ha
  exact ltripleO_call_lookup_free hc (posixWords_fstat k hk bufv) (dop := .fstat bufv)
    (by simp [OS.Linux.Table.call, OS.Linux.Table.rows, Sys.posixNumber, OS.Linux.unsigned32,
      OS.Linux.X86_64.SystemCall.read, OS.Linux.X86_64.SystemCall.write,
      OS.Linux.X86_64.SystemCall.close, OS.Linux.X86_64.SystemCall.fstat, List.lookup,
      Nat.mod_eq_of_lt hk, Sys.posixPointer])
    hR2 hfree hE hw hN x hsrc

end Free

/-! ## The runs of the sections -/

section Runs
variable [Who]

omit [Who] in
/-- One step over a list of one element. -/
theorem forM_single_M {γ : Type} (f : γ → M PUnit) (a : γ) :
    ([a] : List γ).forM f = (f a >>= fun _ => pure () : M PUnit) :=
  rfl

omit [Who] in
/-- **The argument words of `read`**: the descriptor's and the count's bits, the buffer's
position; as `write`'s. -/
theorem run_posixWords_read {fd : BitVec 32} {buf : Val} {cnt : BitVec 64} {o : Orc} {t : St} :
    (Sys.posixWords .read [.int 32 (.val fd), buf, .int 64 (.val cnt)] : M (List Nat)).run o t =
      .ret [] (.ok [fd.toNat, 1, cnt.toNat], t) := rfl

/-- **The lookup section** of a call on slot `k`, which names description `dd`, in a table no
other thread shares: the phase after the lookup (`Descriptor.found`), without a reference; the
state unchanged, no event. -/
theorem run_lookup_found {cfg : SemCfg} {o : Orc} {t : St} {k dd : Nat} {fl : Bool}
    {dop : OS.Linux.DescriptorCall Val} (hsl : t.os.slots.getD k .free = .open dd fl)
    (hsh : t.os.counterAt .tableSharers ≤ 1) :
    (Sys.runSection cfg (.descriptor (.lookup k dop)) : M Sys.Ret).run o t =
      .ret [] (.ok (.next (.descriptor (OS.Linux.Descriptor.found
        OS.Linux.DescriptorCall.operation t.os dd false dop))), t) := by
  have hsh' : ¬ (1 < t.os.counterAt .tableSharers) := Int.not_lt.mpr hsh
  have hset : t.setOs t.os = t := by cases t; rfl
  unfold Sys.runSection OS.OSOps.run
  simp only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec, OS.Spec.select,
    OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
    OS.Linux.Descriptor.lookup, OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.unlockAll,
    OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M, List.mapM_cons, List.mapM_nil,
    M.run_modify_bind, bind_assoc, pure_bind, ite_true, M.run_get_bind, OS.State.wordValue,
    OS.State.slotAt, hsl, hsh', ite_false, OS.slotDescription_succ, Sys.answer, OS.give,
    OS.Spec.writes, OS.State.bumpAll, List.map_nil, List.reverse_nil, List.foldl_nil,
    OS.Outcome.mapResult, OS.Linux.Next.map, List.append_nil, hset, SemM.run_pure]

/-- **R2 on `read`'s buffer passes** when the memory lets `n ≠ 0` bytes at `q` be written to a
block whose lifetime has not ended: nothing changes, no event. -/
theorem run_checkBuffer_read {dc : Decl} {fdv : Val} {q : Ptr} {cnt : BitVec 64} {o : Orc}
    {t : St} {kk : BlockMeta} (hck : t.mem.check q cnt.toNat 1 .write = .ok kk)
    (hlv : kk.live ≠ .dead) (hn : cnt.toNat ≠ 0) :
    (Sys.checkBuffer .read dc [fdv, .ptr (.val q), .int 64 (.val cnt)] : M Unit).run o t =
      .ret [] (.ok (), t) := by
  obtain ⟨-, hk, -, hhk, hw, -, -, -, -⟩ := Mem.check_eq_ok_iff.mp hck
  have hr' : t.mem.reused kk = false := Mem.reused_of_live_ne (by rw [(hw rfl).1]; decide)
  have hlv' : t.mem.livenessOf q.blk = ⟨kk.live, false, false, kk.noModRef⟩ := by
    simp [Mem.livenessOf, hk, hhk, hr']
  have hrec : Mem.checkRec (t.mem.fixedOf q.blk) ⟨kk.live, false, false, kk.noModRef⟩ q
      cnt.toNat 1 .write = .ok (kk.fixed, ⟨kk.live, false, false, kk.noModRef⟩) := by
    have h := Mem.check_map_eq t.mem q cnt.toNat 1 .write
    rw [hck, hlv'] at h
    simpa [Except.map, hhk, hr'] using h.symm
  have hrecC : Mem.checkRecC (t.mem.fixedOf q.blk) ⟨kk.live, false, false, kk.noModRef⟩ q
      cnt.toNat 1 .write = .ok (kk.fixed, ⟨kk.live, false, false, kk.noModRef⟩) :=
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

/-- **`read`'s first step**: R2, the table's call and the lookup section, from a state whose
table maps slot `fd` to description `dd`, an outside stream, unshared, with the OS started and
the buffer's `n ≠ 0` bytes writable: the call goes on with the operation on `dd`; the state
unchanged, no event. -/
theorem run_read_first {cfg : SemCfg} {o : Orc} {t : St} {e : EnvFrame} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {dd x : Nat} {fl : Bool} {ed : OS.Description}
    {kk : BlockMeta} (hsys : e.sys = none) (hmain : Sys.mainOnly ‹Who› = true)
    (hsrc : cfg.osSource = .oracle) (hst : t.os.started = true)
    (hsl : t.os.slots.getD fd.toNat .free = .open dd fl)
    (hsh : t.os.counterAt .tableSharers ≤ 1) (hdesc : t.os.descriptionAt dd = some ed)
    (htgt : ed.target = .stream x) (hck : t.mem.check q cnt.toNat 1 .write = .ok kk)
    (hlv : kk.live ≠ .dead) (hn : cnt.toNat ≠ 0) :
    (Sys.execPosix cfg .read e dc [.int 32 (.val fd), .ptr (.val q), .int 64 (.val cnt)] :
        M Libc.Res).run o t =
      .ret [] (.ok (.next (.descriptor (.operate dd false false
        (.read (.ptr (.val q)) cnt.toNat)))), t) := by
  have hu : OS.Linux.unsigned32 fd.toNat = fd.toNat := Nat.mod_eq_of_lt fd.isLt
  have hes : (Sys.ensureStarted cfg : M Unit).run o t = .ret [] (.ok (), t) := by
    unfold Sys.ensureStarted
    simp only [osReq_mem, osReqPlain, bind_assoc, pure_bind, M.run_get_bind, hst]
    rfl
  have hfound : OS.Linux.Descriptor.found OS.Linux.DescriptorCall.operation t.os dd false
      (.read (Val.ptr (.val q)) cnt.toNat) = .operate dd false false (.read (Val.ptr (.val q))
        cnt.toNat) := by
    simp [OS.Linux.Descriptor.found, hdesc, htgt, OS.Linux.Descriptor.atomicPosition]
  unfold Sys.execPosix
  simp only [hsys, bind_assoc]
  rw [run_bind_ok (run_checkBuffer_read hck hlv hn), T.prepend_nil,
    run_bind_ok run_posixWords_read, T.prepend_nil]
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hmain, bind_assoc, run_bind_ok hes,
    T.prepend_nil]
  show (Sys.runSection cfg (.descriptor (.lookup (OS.Linux.unsigned32 fd.toNat)
    (.read (.ptr (.val q)) cnt.toNat))) >>= _).run o t = _
  rw [hu, run_bind_ok (run_lookup_found hsl hsh), T.prepend_nil, hfound]
  rfl

omit [Who] in
/-- **`read`'s plan on a readable outside stream** with no offset, for `0 < n ≤ largestSigned`
bytes: ask the environment for at most `moved n` bytes. -/
theorem readPlan_stream {e : OS.Description} {x n : Nat}
    (hmode : OS.Linux.ReadWrite.readable e.mode = true) (htgt : e.target = .stream x)
    (hoff : e.offset = none) (hn0 : n ≠ 0) (hmax : n ≤ OS.Linux.largestSigned) :
    OS.Linux.ReadWrite.readPlan n (some e) = .ask (.input x (OS.Linux.ReadWrite.moved n)) := by
  simp [OS.Linux.ReadWrite.readPlan, OS.Linux.ReadWrite.checks, hmode, hoff, htgt, hn0,
    Nat.not_lt.mpr hmax]

/-- **The bytes a `read` of at most `n` gets from answers `c` and `ns`**: `given` of them, at most
`moved n`. -/
abbrev readBytes (n c : Nat) (ns : List Nat) : List UInt8 :=
  (Sys.bytesOf (Sys.given (OS.Linux.ReadWrite.moved n) c) ns).take (OS.Linux.ReadWrite.moved n)

/-- **The operate section of `read` on an outside stream, as the steps it takes**
(`run_resume_read`): the environment's first answer `c`; an odd one fails with the error it names;
otherwise the answers after it give the bytes (`readBytes`), the description is set to `e`, the
bytes are copied out to `buf` and are an input event, and the call returns their number. -/
def readSteps (cfg : SemCfg) (buf : Val) (x n dd : Nat) (e : OS.Description) : M Sys.Ret :=
  chooseEnv >>= fun c =>
    if c % 2 = 1 then pure (.done (.error (Sys.errnoOf (c / 2))))
    else chooseEnvs (Sys.given (OS.Linux.ReadWrite.moved n) c) >>= fun ns =>
      modify (fun s => s.setOs (s.os.setDescription dd e)) >>= fun _ =>
      Sys.copyOut cfg buf (readBytes n c ns) >>= fun _ =>
      SemM.emit (Sys.event (.input x (readBytes n c ns))) >>= fun _ =>
      pure (.done (.value (readBytes n c ns).length))

/-- **The operate section of `read`** on description `dd`, an outside stream without an offset,
runs as its steps (`readSteps`). -/
theorem run_resume_read {cfg : SemCfg} {o : Orc} {t : St} {dd x n : Nat} {e : OS.Description}
    {buf : Val} (hmain : Sys.mainOnly ‹Who› = true) (hsrc : cfg.osSource = .oracle)
    (hdesc : t.os.descriptionAt dd = some e)
    (hplan : OS.Linux.ReadWrite.readPlan n (some e) =
      .ask (.input x (OS.Linux.ReadWrite.moved n)))
    (htgt : e.target = .stream x) (hoff : e.offset = none) :
    (Sys.resume cfg (.descriptor (.operate dd false false (.read buf n))) : M Sys.Ret).run o t =
      (readSteps cfg buf x n dd e).run o t := by
  obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o t
  have h0 : (chooseEnvs 0 : M (List Nat)) = pure [] := rfl
  have hto : (t.setTicks tk).os = t.os := rfl
  have hset : (t.setTicks tk).setOs t.os = t.setTicks tk := by cases t; rfl
  rw [Sys.resume_oracle hsrc]
  unfold Sys.runSection OS.OSOps.run readSteps
  rw [Sys.onMain_of_mainOnly hmain]
  by_cases hc : c % 2 = 1
  · simp only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.ReadWrite.read, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
      List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, M.run_get_bind, hdesc,
      hplan, Sys.draw, Sys.answer, Sys.src, hsrc, Bool.false_eq_true, List.append_nil,
      run_bind_ok hce, T.prepend_nil,
      OS.Linux.ReadWrite.Plan.question, h0, Sys.need, Sys.answerOf, hc, hto, hset,
      OS.Spec.writes, OS.State.bumpAll, OS.give, OS.Outcome.mapResult,
      OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map, List.map_nil, List.reverse_nil,
      List.foldl_nil, ↓reduceIte]
  · obtain ⟨ns, tk', hcs⟩ := OnlyTicks.chooseEnvs (Sys.given (OS.Linux.ReadWrite.moved n) c) o
      (t.setTicks tk)
    have hto' : ((t.setTicks tk).setTicks tk').os = t.os := rfl
    simp only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.ReadWrite.read, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
      forM_single_M, List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, M.run_get_bind,
      hdesc, hplan, Sys.draw, Sys.answer, Sys.src, hsrc, Bool.false_eq_true, List.append_nil,
      run_bind_ok hce, run_bind_ok hcs, T.prepend_nil, OS.Linux.ReadWrite.Plan.question,
      Sys.need, Sys.answerOf, hc, hto', OS.Spec.writes, OS.State.bumpAll, OS.give,
      OS.Outcome.mapResult, OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map,
      OS.Linux.ReadWrite.streamEvents, htgt, List.map_nil, List.reverse_nil, List.foldl_nil,
      advance_of_offset hoff, ↓reduceIte]

end Runs

/-! ## A destination filled from its start -/

/-- **An owned destination split after its first `k` cells**: those cells with the block's
record (`ownOut q k f`), beside the others (`outRest`). -/
theorem ownOut_split_rest {q : Ptr} {n k : Nat} (hk : k ≤ n)
    (f : BlockId × Nat → Option Byte) :
    ownOut q n f = (ownOut q k f ∗ outRest q n k f : LProp) :=
  ownOut_split_sub rfl (Nat.le_refl _) (by omega) f

/-- **An owned destination is an empty byte string beside all its cells**: what a `read` that
moves no byte leaves (`ownOut_split_rest` at `0`). -/
theorem ownOut_split_none (q : Ptr) (n : Nat) (f : BlockId × Nat → Option Byte) :
    ownOut q n f = (ownBytes q Perm.full [] ∗ outRest q n 0 f : LProp) := by
  rw [ownOut_split_rest (Nat.zero_le n) f]
  congr 1
  have hf : ∀ l, cellsIn q.blk q.off.toNat 0 l → f l = arrCells q [] l :=
    fun _ ⟨_, h2, h3⟩ => absurd h3 (by omega)
  funext r
  exact propext ⟨fun h => blockPt_congr h hf,
    fun h => blockPt_congr h fun l hl => (hf l hl).symm⟩

/-- **The memory's write check of owned cells** passes, on an alive block. -/
theorem check_ownOut {m : Mem} {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte}
    (ho : own (ownOut q n f) m) (hW : AccessOK (globOf m) q n 1 .write) :
    ∃ kk, m.check q n 1 .write = .ok kk ∧ kk.live = .alive := by
  obtain ⟨b, c, hj, hb⟩ := ho
  have hi : infoOf m q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨kk, -, hkl, hck⟩ := check_of_guard hW hi rfl (fun _ => rfl)
  exact ⟨kk, hck, hkl⟩

section Copy
variable {w : Who}

/-- **The copy-out of `bs` to the start of an owned destination**, through the pair, beside any
memory-side `H` and any `G`: for `|bs| ≤ n` cells at `q`, writable (`hW`, `hp`), the first `|bs|`
cells hold `bs`, owned in full (`ownBytes`), the others stay (`outRest`); only the memory changes,
its global part kept; no error. A copy of no byte does nothing (`ownOut_split_none`). -/
theorem ltripleO_copyOut_front (cfg : SemCfg) (q : Ptr) (bs : List UInt8) {n : Nat}
    (f : BlockId × Nat → Option Byte) (hk : bs.length ≤ n)
    (hbulk : cfg.bulkLimit.any (· < bs.length) = false) (t : St)
    (hW : AccessOK (globOf t.mem) q n 1 .write) (hp : t.passesPtr q true = true)
    (H : LProp) (G : OProp) :
    LTriple stOsL (Sys.copyOut cfg (.ptr (.val q)) bs : M Unit)
      (fun _ s _ r => s = t ∧ (G ∗ (ownOut q n f ∗ H).inl) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (G ∗ ((ownBytes q Perm.full (bvBytes bs) ∗ outRest q n bs.length f) ∗ H).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  by_cases hb : bs = []
  · subst hb
    rw [ownOut_split_none q n f]
    exact ltripleO_of_run (fun s => s = t) (fun _ s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
      (fun o s hs => ⟨(), s, rfl, rfl, rfl, by subst hs; exact ⟨MemOnly.refl _, rfl⟩⟩) _ _ _
  rw [ownOut_split_rest hk f]
  have hco := ltripleL_copyOut_own (w := w) cfg q (bvBytes bs) f (by simpa [bvBytes] using hb)
    (by simpa using hbulk) t (by simpa using AccessOK.of_le hW hk) hp
    (outRest q n bs.length f ∗ H)
  rw [cBytes_bvBytes] at hco
  refine (LTriple.frame G (LTriple.withOs (keepsOs_copyOut cfg _ bs) hco)).conseq ?_ ?_ ?_
  · rintro _ s _ r ⟨hs, a, _, hj, hG, c, hc, rfl⟩
    rw [length_bvBytes]
    exact ⟨a, _, hj, hG, c, ⟨hs, by rwa [MProp.sep_assoc] at hc⟩, rfl⟩
  · rintro _ _ s _ r ⟨a, _, hj, hG, c, ⟨hK, hc⟩, rfl⟩
    exact ⟨hK, a, _, hj, hG, c, by rwa [← MProp.sep_assoc] at hc, rfl⟩
  · rintro _ _ _ r ⟨_, _, _, _, _, hf, _⟩
    exact hf

end Copy

/-! ## `read` from an outside stream -/

/-- The arguments of a `read` of `cnt` bytes into `q` from descriptor `fd`: `i32`, `ptr`, `i64`. -/
abbrev readArgs (fd : BitVec 32) (q : Ptr) (cnt : BitVec 64) : List Val :=
  [.int 32 (.val fd), .ptr (.val q), .int 64 (.val cnt)]

/-- **The resources of a `read`**: the descriptor table and the description at fractions, the
buffer's cells `B` and `errno ↦ w` in the memory, a frame `F`. -/
abbrev readRes (p qd : Perm) (slots : List OS.Slot) (dd : Nat) (cd : OS.Contents PosixExt)
    (B : LProp) (b : BlockId) (w : BitVec 32) (F : OProp) : OProp :=
  fdTable p slots ∗ osPt (.description dd) qd cd ∗ (B ∗ ownErrno b w).inl ∗ F

/-- **The memory's part of a `read`'s resources**, moved to the right: the buffer, then `errno`. -/
theorem readRes_split (p qd : Perm) (slots : List OS.Slot) (dd : Nat)
    (cd : OS.Contents PosixExt) (B : LProp) (b : BlockId) (w : BitVec 32) (F : OProp) :
    readRes p qd slots dd cd B b w F =
      ((fdTable p slots ∗ osPt (.description dd) qd cd ∗ F) ∗ (B ∗ ownErrno b w).inl) := by
  unfold readRes
  rw [MProp.sep_comm _ F, ← MProp.sep_assoc (osPt (.description dd) qd cd) F,
    ← MProp.sep_assoc (fdTable p slots)]

/-- **What a `read` of `n` bytes returns, and `errno` after it**: the number of the bytes `ys` it
got, at most `n`, at `i64`, with `errno` unchanged; or `-1`, no byte, and `errno` set to some
error number. -/
def ReadOut (n : Nat) (w₀ : BitVec 32) (ys : List (BitVec 8)) (v : Val) (w : BitVec 32) : Prop :=
  (ys.length ≤ n ∧ v = .int 64 (.val (BitVec.ofNat 64 ys.length)) ∧ w = w₀) ∨
    (ys = [] ∧ v = .int 64 (.val (BitVec.ofInt 64 (-1))) ∧ ∃ c : Nat, w = BitVec.ofNat 32 c)

section Contract
variable [Who]

/-- **`read`'s first step**, the lookup: from the caller's state `s₀` under the built-in's limits,
the call goes on with the operation on description `dd`; the state and the resources unchanged. -/
theorem ltripleO_read_first {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .read (readArgs fd q cnt) tys site s₀) (hn0 : cnt.toNat ≠ 0)
    (hW : AccessOK (globOf s₀.mem) q cnt.toNat 1 .write) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {x : Nat}
    (hslot : slots.getD fd.toNat .free = .open dd fl) (htgt : e.target = .stream x)
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e)
    {f : BlockId × Nat → Option Byte} {b : BlockId} {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .read) (envOf d dc (readArgs fd q cnt) tys site) dc
        (readArgs fd q cnt))
      (fun _ s _ r => s = pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀ ∧
        readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r)
      (fun v _ s _ r => (v = .next (.descriptor (.operate dd false false
          (.read (.ptr (.val q)) cnt.toNat))) ∧
        s = pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀) ∧
        readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_runOwn _ _ _ (fun o s R hs hown => ?_) _ _
  subst hs
  obtain ⟨hsl, hsh, hdesc, hbuf⟩ := write_facts hce hown
  obtain ⟨kk, hck, hkl⟩ := check_ownOut (own_weaken hbuf) hW
  refine ⟨_, [], _, ?_, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  show (Sys.execPosix cfg .read (envOf d dc (readArgs fd q cnt) tys site) dc
    (readArgs fd q cnt) : M Libc.Res).run o _ = _
  exact run_read_first (t := pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀) rfl hC.main
    hsrc hC.started (by rw [hsl]; exact hslot) hsh hdesc htgt hck (by rw [hkl]; decide) hn0

/-- The frame of a `read` call that keeps the operation on description `dd` for its next step. -/
abbrev readNext (d : DeclId) (dc : Decl) (fd : BitVec 32) (q : Ptr) (cnt : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (dd : Nat) : EnvFrame :=
  { envOf d dc (readArgs fd q cnt) tys site with
    sys := some (.descriptor (.operate dd false false (.read (.ptr (.val q)) cnt.toNat))) }

/-- **`read`'s second step**, the operation, from the frame that keeps it (`readNext`), under the
built-in's limits: the environment's bytes `ys`, at most `n`, copied out to the start of the
buffer and their number returned with `errno` unchanged, or `-1` with no byte and `errno` set
(`ReadOut`); only the OS state, the oracle counters, the buffer and `errno` change, the OS state's
cells kept. -/
theorem ltripleO_read_second {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .read (readArgs fd q cnt) tys site s₀) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (readArgs fd q cnt) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀) b = true)
    (hn0 : cnt.toNat ≠ 0) (hmax : cnt.toNat ≤ OS.Linux.largestSigned)
    (hW : AccessOK (globOf s₀.mem) q cnt.toNat 1 .write)
    (hpass : (pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < cnt.toNat) = false) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {e : OS.Description} {x : Nat}
    (hmode : OS.Linux.ReadWrite.readable e.mode = true) (htgt : e.target = .stream x)
    (hoff : e.offset = none) {cd : OS.Contents PosixExt} (hce : cd.object = .description e)
    {f : BlockId × Nat → Option Byte} {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .read) (readNext d dc fd q cnt tys site dd) dc
        (readArgs fd q cnt))
      (fun _ s _ r => s = pushEnv (readNext d dc fd q cnt tys site dd) s₀ ∧
        readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r)
      (fun v _ s _ r => ((∃ val, v = .ret val) ∧
          PosixKept (pushEnv (readNext d dc fd q cnt tys site dd) s₀) s) ∧
        ∃ val ys w, v = .ret val ∧ ReadOut cnt.toNat w₀ ys val w ∧
          readRes p qd slots dd cd (ownBytes q Perm.full ys ∗ outRest q cnt.toNat ys.length f) b
            w F r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hplan := readPlan_stream hmode htgt hoff hn0 hmax
  refine LTriple.of_own (φ := fun s => s.os.descriptionAt dd = some e)
    (fun _ _ _ _ h => (write_facts hce (own_mono (sep_mono fun _ hr => hr.2) h)).2.2.1) ?_
  refine (LTriple.pure_pre
    (φ := (pushEnv (readNext d dc fd q cnt tys site dd) s₀).os.descriptionAt dd = some e)
    (P := fun _ s _ r => s = pushEnv (readNext d dc fd q cnt tys site dd) s₀ ∧
      readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r) fun hdesc => ?_).pre
    fun _ _ _ _ h => ⟨h.2.1 ▸ h.1, h.2⟩
  show LTriple stOsL (Sys.resume cfg (.descriptor (.operate dd false false
    (.read (.ptr (.val q)) cnt.toNat))) >>= fun r =>
      Sys.posixFinish .read (readNext d dc fd q cnt tys site dd) dc r) _ _ _ _
  refine LTriple.of_run_eq (y := readSteps cfg (.ptr (.val q)) x cnt.toNat dd e >>= fun r =>
      Sys.posixFinish .read (readNext d dc fd q cnt tys site dd) dc r)
    (fun o s hs => by
      subst hs
      rw [SemM.run_bind, SemM.run_bind, run_resume_read hC.main hsrc hdesc hplan htgt hoff]) ?_
  unfold readSteps
  simp only [bind_assoc]
  refine LTriple.bind (ltripleO_of_run
    (fun s => s = pushEnv (readNext d dc fd q cnt tys site dd) s₀)
    (fun _ s => ∃ tk, s = (pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk)
    (fun o s hs => ?_) _ _ _) fun c => ?_
  · obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o s
    subst hs
    exact ⟨c, _, hce, rfl, rfl, tk, rfl⟩
  by_cases hc : c % 2 = 1
  · simp only [hc, ↓reduceIte, pure_bind]
    show LTriple stOsL (Libc.errnoSet (readNext d dc fd q cnt tys site dd) dc true
      (some (Sys.errnoOf (c / 2)).code) >>= fun _ =>
        pure (Libc.Res.ret (Sys.posixVal .read (-1)))) _ _ _ _
    refine (LTriple.exists (A := Ticks) (P := fun tk _ s _ rr =>
        s = (pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk ∧
        readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F rr) fun tk => ?_).pre
      fun _ _ _ _ ⟨⟨tk, hs⟩, hr⟩ => ⟨tk, hs, hr⟩
    have h2 := (LTriple.withOs (keepsOs_errnoSet _ _ _ _)
      (ltripleL_errnoSet_own (readNext d dc fd q cnt tys site dd) dc
        (some (Sys.errnoOf (c / 2)).code)
        ((pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk) (hE.congr rfl rfl)
        (fun _ => hw) (fun _ => hN) w₀ (ownOut q cnt.toNat f))).frame
      (fdTable p slots ∗ osPt (.description dd) qd cd ∗ F)
    refine LTriple.bind (Q := fun _ _ s _ rr =>
        PosixKept (pushEnv (readNext d dc fd q cnt tys site dd) s₀) s ∧
        readRes p qd slots dd cd (ownOut q cnt.toNat f) b
          (BitVec.ofNat 32 (Sys.errnoOf (c / 2)).code) F rr)
      (h2.conseq ?_ ?_ ?_) fun _ => LTriple.ret ?_
    · intro o s h rr ⟨hs, hr⟩
      rw [readRes_split, MProp.sep_comm (ownOut q cnt.toNat f)] at hr
      obtain ⟨a₁, a₂, hj, hGr, hX⟩ := hr
      exact ⟨a₁, a₂, hj, hGr, inl_pure_iff.2 ⟨hs, hX⟩⟩
    · intro _ o s h rr ⟨a₁, a₂, hj, hGr, hX⟩
      obtain ⟨⟨hM, hg⟩, hX⟩ := inl_pure_iff.1 hX
      obtain ⟨hMa, hMd, hMo⟩ := hM.kept
      refine ⟨⟨hMa, hMd, hg, by rw [hMo]; exact hC.started⟩, ?_⟩
      rw [readRes_split, MProp.sep_comm (ownOut q cnt.toNat f)]
      exact ⟨a₁, a₂, hj, hGr, hX⟩
    · intro _ s h rr ⟨_, _, _, _, ⟨_, hf, _⟩⟩
      exact hf.elim
    · intro o s h rr ⟨hK, hr⟩
      refine ⟨⟨⟨_, rfl⟩, hK⟩, _, [], BitVec.ofNat 32 (Sys.errnoOf (c / 2)).code, rfl,
        Or.inr ⟨rfl, by simp [Sys.posixVal, Libc.PosixFn.ty], _, rfl⟩, ?_⟩
      rw [List.length_nil, ← ownOut_split_none]
      exact hr
  simp only [hc, ↓reduceIte, bind_assoc, pure_bind]
  -- the answers after the first: the counters alone
  refine LTriple.bind (ltripleO_of_run
    (fun s => ∃ tk, s = (pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk)
    (fun _ s => ∃ tk, s = (pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk)
    (fun o s ⟨tk, hs⟩ => ?_) _ _ _) fun ns => ?_
  · obtain ⟨ns, tk', hcs⟩ := OnlyTicks.chooseEnvs (Sys.given (OS.Linux.ReadWrite.moved
      cnt.toNat) c) o s
    subst hs
    exact ⟨ns, _, hcs, rfl, rfl, tk', rfl⟩
  -- the description set to itself: the OS state's cells kept
  refine LTriple.bind (ltripleO_of_runOwn
    (fun s => ∃ tk, s = (pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk)
    (fun _ s => ∃ tk, s = ((pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk).setOs
      (s₀.os.setDescription dd e))
    _ (fun o s _ ⟨tk, hs⟩ _ => ?_) _ _) fun _ => ?_
  · subst hs
    exact ⟨(), [], _, run_modify _ o _, rfl, fun k => contents_setDescription_self hdesc k, rfl,
      tk, rfl⟩
  -- the copy-out
  have hlen : (readBytes cnt.toNat c ns).length ≤ cnt.toNat :=
    Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _)
  have hbulk' : cfg.bulkLimit.any (· < (readBytes cnt.toNat c ns).length) = false := by
    cases hl : cfg.bulkLimit with
    | none => rfl
    | some l =>
      simp only [hl, Option.any_some, decide_eq_false_iff_not, Nat.not_lt] at hbulk ⊢
      omega
  refine (LTriple.exists (A := Ticks) (P := fun tk _ s _ rr =>
      s = ((pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk).setOs
        (s₀.os.setDescription dd e) ∧
      readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F rr) fun tk => ?_).pre
    fun _ _ _ _ ⟨⟨tk, hs⟩, hr⟩ => ⟨tk, hs, hr⟩
  refine LTriple.bind ((ltripleO_copyOut_front cfg q (readBytes cnt.toNat c ns) f hlen hbulk'
    (((pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk).setOs
      (s₀.os.setDescription dd e)) hW hpass (ownErrno b w₀)
    (fdTable p slots ∗ osPt (.description dd) qd cd ∗ F)).pre fun _ _ _ _ ⟨hs, hr⟩ =>
      ⟨hs, by rw [readRes_split] at hr; exact hr⟩) fun _ => ?_
  -- the input event, then the count
  refine LTriple.bind (ltripleO_of_runOwn _ (fun _ s => MemOnly
    (((pushEnv (readNext d dc fd q cnt tys site dd) s₀).setTicks tk).setOs
      (s₀.os.setDescription dd e)) s ∧ globOf s.mem = globOf s₀.mem) _
    (fun o s _ hs _ => ⟨(), _, s, rfl, rfl, fun _ => rfl, rfl, hs⟩) _ _) fun _ => ?_
  refine LTriple.ret fun o s h rr ⟨⟨hM, hg⟩, hr⟩ => ?_
  obtain ⟨hMa, hMd, hMo⟩ := hM.kept
  refine ⟨⟨⟨_, rfl⟩, hMa, hMd, hg, by rw [hMo]; exact hC.started⟩, _,
    bvBytes (readBytes cnt.toNat c ns), w₀, rfl, Or.inl ⟨by simpa using hlen,
      by simp [Sys.posixVal, Libc.PosixFn.ty], rfl⟩, ?_⟩
  rw [readRes_split, length_bvBytes]
  exact hr

/-- **`read` from an outside stream, called** (`Sys.execPosix`, two steps of the call's frame):
for a declaration that is the POSIX entry `read` (`PosixCall`), on descriptor `fd` whose slot in
the table names description `dd`, open for reading on outside stream `x` without an offset, into
a buffer of `n = cnt` cells at `q` owned in full whatever they hold (`ownOut`), writable
(`hW`, `hpass`), `0 < n ≤ largestSigned`, and `errno ↦ w₀` with the right to store it
(`ErrnoAt`, `hw`, `hN`): the call returns the number of the environment's bytes `ys` it got, at
most `n`, at `i64`, with `errno` unchanged, or `-1`, no byte, and `errno` set (`ReadOut`); the
first `|ys|` cells hold `ys`, owned in full (`ownBytes`), the others stay as they were
(`outRest`); the table and the description's cell `cd` (whose object is `e`) unchanged, the
caller's activations, addresses and global part kept (`PosixKept`); any frame `F` passes; no
error. The first step looks the descriptor up (R2 on the whole buffer, then the table's lookup
section, the state unchanged), the second runs the operation (the environment's answer, the bytes
copied out, the input event, the description set to itself); the OS state's cells are only read,
at fractions `p` and `qd`. -/
theorem ltripleO_call_read_stream {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {cnt : BitVec 64} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .read (readArgs fd q cnt) tys site s₀) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (readArgs fd q cnt) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀) b = true)
    (hpos : 0 < cnt.toNat) (hmax : cnt.toNat ≤ OS.Linux.largestSigned)
    (hW : AccessOK (globOf s₀.mem) q cnt.toNat 1 .write)
    (hpass : (pushEnv (envOf d dc (readArgs fd q cnt) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < cnt.toNat) = false) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {x : Nat}
    (hslot : slots.getD fd.toNat .free = .open dd fl)
    (hmode : OS.Linux.ReadWrite.readable e.mode = true) (htgt : e.target = .stream x)
    (hoff : e.offset = none) {cd : OS.Contents PosixExt} (hce : cd.object = .description e)
    (f : BlockId × Nat → Option Byte) (F : OProp) (w₀ : BitVec 32) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, readArgs fd q cnt, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ osPt (.description dd) qd cd ∗
        (ownOut q cnt.toNat f ∗ ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => PosixKept s₀ s ∧ ∃ (val : Val) (ys : List (BitVec 8)) (w : BitVec 32),
        v = .ret val ∧ ReadOut cnt.toNat w₀ ys val w ∧
        (fdTable p slots ∗ osPt (.description dd) qd cd ∗
          ((ownBytes q Perm.full ys ∗ outRest q cnt.toNat ys.length f) ∗ ownErrno b w).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hn0 : cnt.toNat ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  refine ltripleO_call_posix hC.decl hC.builtin hC.replaces
    (A := fun as _ s _ r => (as = readArgs fd q cnt ∧ s = s₀) ∧
      readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r)
    (B := fun _ _ _ _ _ _ => False)
    (N := fun c _ s _ r => (c = .descriptor (.operate dd false false
      (.read (.ptr (.val q)) cnt.toNat)) ∧ s = s₀) ∧
      readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r)
    ?_ ?_ ?_ (fun _ _ => LTriple.of_false fun _ _ _ _ h => h) ?_
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = readArgs fd q cnt ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = readArgs fd q cnt)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = readArgs fd q cnt := Classical.byContradiction has
    exact (ltripleO_withLimits_of (fun a b => b = a) _ _ Libc.Res.endsRun s₀
      (fun s hs => by subst hs; cases s₀; rfl)
      (F := readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F)
      (B := fun v => v = .next (.descriptor (.operate dd false false
        (.read (.ptr (.val q)) cnt.toNat))))
      (F' := fun _ => readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F)
      (ltripleO_read_first hC hn0 hW hsrc hslot htgt hce) (fun v hv => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ h => Or.inr (Or.inl ⟨_, h.1.1, ⟨rfl, h.1.2⟩, h.2⟩)) (fun _ _ _ _ h => h)
  · intro c
    by_cases hc : ¬(c = .descriptor (.operate dd false false (.read (.ptr (.val q)) cnt.toNat)))
    · exact LTriple.of_false fun _ _ _ _ h => hc h.1.1
    obtain rfl : c = .descriptor (.operate dd false false (.read (.ptr (.val q)) cnt.toNat)) :=
      Classical.byContradiction hc
    refine (ltripleO_frame_posix (e := readNext d dc fd q cnt tys site dd) rfl rfl hC.decl
      hC.builtin hC.replaces
      (P := fun _ s _ r => s = s₀ ∧ readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r)
      (A := fun as _ s _ r => (as = readArgs fd q cnt ∧ s = s₀) ∧
        readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F r)
      (B := fun _ val _ s _ r => PosixKept s₀ s ∧ ∃ ys w, ReadOut cnt.toNat w₀ ys val w ∧
        readRes p qd slots dd cd (ownBytes q Perm.full ys ∗ outRest q cnt.toNat ys.length f) b w
          F r)
      (N := fun _ _ _ _ _ => False) ?_ ?_ ?_ ?_
      (fun _ => LTriple.of_false fun _ _ _ _ h => h)).pre (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
    · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = readArgs fd q cnt ∧ s = s₀)
        (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
          hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
    · intro as o s h r ⟨⟨_, hs⟩, _⟩
      rw [hs]; exact hC.pending
    · intro as
      by_cases has : ¬(as = readArgs fd q cnt)
      · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
      obtain rfl : as = readArgs fd q cnt := Classical.byContradiction has
      exact (ltripleO_withLimits_of PosixKept _ _ Libc.Res.endsRun s₀
        (fun s ⟨ha, had, hg, hs⟩ => ⟨by show s.acts.tail = s₀.acts; rw [ha]; rfl, had, hg, hs⟩)
        (F := readRes p qd slots dd cd (ownOut q cnt.toNat f) b w₀ F)
        (B := fun v => ∃ val, v = .ret val)
        (F' := fun v r => ∃ val ys w, v = .ret val ∧ ReadOut cnt.toNat w₀ ys val w ∧
          readRes p qd slots dd cd (ownBytes q Perm.full ys ∗ outRest q cnt.toNat ys.length f) b
            w F r)
        (ltripleO_read_second hC hE hw hN hn0 hmax hW hpass hbulk hsrc hmode htgt hoff hce)
        (fun v ⟨val, hv⟩ => by subst hv; rfl)).conseq
        (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
        (fun _ _ _ _ _ ⟨⟨_, hK⟩, val, ys, w, hv, hW, hr⟩ =>
          Or.inl ⟨val, hv, hK, ys, w, hW, hr⟩)
        (fun _ _ _ _ h => h)
    · intro as val
      refine (LTriple.exists (A := List (BitVec 8) × BitVec 32) (P := fun yw _ s _ r =>
          (PosixKept s₀ s ∧ ReadOut cnt.toNat w₀ yw.1 val yw.2) ∧
          readRes p qd slots dd cd (ownBytes q Perm.full yw.1 ∗ outRest q cnt.toNat yw.1.length f)
            b yw.2 F r) fun yw => ?_).pre
        (fun _ _ _ _ ⟨hK, ys, w, hW, hr⟩ => ⟨(ys, w), ⟨hK, hW⟩, hr⟩)
      exact (ltripleO_of_run (fun s => PosixKept s₀ s ∧ ReadOut cnt.toNat w₀ yw.1 val yw.2)
        (fun v s => v = val ∧ PosixKept s₀ s ∧ ReadOut cnt.toNat w₀ yw.1 val yw.2)
        (fun o s hs => ⟨val, s, run_builtinResult hC.result, rfl, rfl, rfl, hs⟩) _ _ _).post
        (fun v _ _ _ _ ⟨⟨hv, hK, hW⟩, hr⟩ => ⟨hK, val, yw.1, yw.2, by rw [hv], hW, hr⟩)


end Contract

/-! ## `fstat`: the runs of its sections -/

/-- **`struct stat` is 144 bytes**: the record `fstat` copies out, whatever the metadata. -/
theorem length_recordOf (k : Option Nat) (st : OS.Stat) :
    (OS.Linux.Metadata.recordOf k st).length = 144 := by
  simp [OS.Linux.Metadata.recordOf, OS.Linux.X86_64.Layout.encode, OS.Linux.X86_64.stat,
    OS.Linux.X86_64.Layout.bytesLittleEndian]

section FstatRuns
variable [Who]

/-- **R2 on `fstat`'s buffer passes** when the memory lets the 144 bytes of `struct stat` at `q`
be written to a block whose lifetime has not ended: nothing changes, no event. -/
theorem run_checkBuffer_fstat {dc : Decl} {fdv : Val} {q : Ptr} {o : Orc} {t : St}
    {kk : BlockMeta} (hck : t.mem.check q 144 1 .write = .ok kk) (hlv : kk.live ≠ .dead) :
    (Sys.checkBuffer .fstat dc [fdv, .ptr (.val q)] : M Unit).run o t = .ret [] (.ok (), t) := by
  obtain ⟨-, hk, -, hhk, hw, -, -, -, -⟩ := Mem.check_eq_ok_iff.mp hck
  have hr' : t.mem.reused kk = false := Mem.reused_of_live_ne (by rw [(hw rfl).1]; decide)
  have hlv' : t.mem.livenessOf q.blk = ⟨kk.live, false, false, kk.noModRef⟩ := by
    simp [Mem.livenessOf, hk, hhk, hr']
  have hrec : Mem.checkRec (t.mem.fixedOf q.blk) ⟨kk.live, false, false, kk.noModRef⟩ q
      144 1 .write = .ok (kk.fixed, ⟨kk.live, false, false, kk.noModRef⟩) := by
    have h := Mem.check_map_eq t.mem q 144 1 .write
    rw [hck, hlv'] at h
    simpa [Except.map, hhk, hr'] using h.symm
  have hrecC : Mem.checkRecC (t.mem.fixedOf q.blk) ⟨kk.live, false, false, kk.noModRef⟩ q
      144 1 .write = .ok (kk.fixed, ⟨kk.live, false, false, kk.noModRef⟩) :=
    Mem.checkRecC_eq_ok.mpr hrec
  unfold Sys.checkBuffer
  simp only [Libc.PosixFn.buffer?, pure_bind, ↓reduceIte, List.getD_cons_succ,
    List.getD_cons_zero, Libc.ptrVal, Sys.r2Tag, liftExcept_ok, Mem.deref]
  rw [ite_eq_right_of_eq_false _ _ (show ((144 : Nat) = 0) = False by decide)]
  rw [run_bind_ok (run_access_fixedOf _ _ _), T.prepend_nil,
    run_bind_ok (run_access_liveOf _ _ _), T.prepend_nil]
  simp only [hlv', Bool.false_eq_true, false_and, ↓reduceIte, hrecC, liftExcept_ok, pure_bind,
    beq_iff_eq, hlv]
  rfl

/-- **`fstat`'s first step**: R2, the table's call and the lookup section, from a state whose
table maps slot `fd` to description `dd`, unshared, with the OS started and the 144 bytes at `q`
writable: the call goes on with the operation on `dd` (`fstat` takes no position lock); the state
unchanged, no event. -/
theorem run_fstat_first {cfg : SemCfg} {o : Orc} {t : St} {e : EnvFrame} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {dd : Nat} {fl : Bool} {kk : BlockMeta} (hsys : e.sys = none)
    (hmain : Sys.mainOnly ‹Who› = true) (hsrc : cfg.osSource = .oracle)
    (hst : t.os.started = true)
    (hsl : t.os.slots.getD fd.toNat .free = .open dd fl)
    (hsh : t.os.counterAt .tableSharers ≤ 1) (hck : t.mem.check q 144 1 .write = .ok kk)
    (hlv : kk.live ≠ .dead) :
    (Sys.execPosix cfg .fstat e dc [.int 32 (.val fd), .ptr (.val q)] : M Libc.Res).run o t =
      .ret [] (.ok (.next (.descriptor (.operate dd false false (.fstat (.ptr (.val q)))))),
        t) := by
  have hu : OS.Linux.unsigned32 fd.toNat = fd.toNat := Nat.mod_eq_of_lt fd.isLt
  have hes : (Sys.ensureStarted cfg : M Unit).run o t = .ret [] (.ok (), t) := by
    unfold Sys.ensureStarted
    simp only [osReq_mem, osReqPlain, bind_assoc, pure_bind, M.run_get_bind, hst]
    rfl
  have hfound : OS.Linux.Descriptor.found OS.Linux.DescriptorCall.operation t.os dd false
      (.fstat (Val.ptr (.val q))) = .operate dd false false (.fstat (Val.ptr (.val q))) := by
    unfold OS.Linux.Descriptor.found
    split <;> rfl
  have hws : (Sys.posixWords .fstat ([.int 32 (.val fd), .ptr (.val q)] : List Val) :
      M (List Nat)).run o t = .ret [] (.ok [fd.toNat, 1], t) := rfl
  unfold Sys.execPosix
  simp only [hsys, bind_assoc]
  rw [run_bind_ok (run_checkBuffer_fstat hck hlv), T.prepend_nil, run_bind_ok hws,
    T.prepend_nil]
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hmain, bind_assoc, run_bind_ok hes,
    T.prepend_nil]
  show (Sys.runSection cfg (.descriptor (.lookup (OS.Linux.unsigned32 fd.toNat)
    (.fstat (.ptr (.val q))))) >>= _).run o t = _
  rw [hu, run_bind_ok (run_lookup_found hsl hsh), T.prepend_nil, hfound]
  rfl

/-- **The operate section of `fstat` on description `dd`, as the steps it takes**
(`run_resume_fstat`): the environment's first answer `c`; an odd one fails with the error it
names; otherwise the 13 answers after it are the metadata, whose `stat` record is copied out to
`buf`, and the call returns `0`. The OS state is not written. -/
def fstatSteps (cfg : SemCfg) (buf : Val) (e : OS.Description) : M Sys.Ret :=
  chooseEnv >>= fun c =>
    if c % 2 = 1 then pure (.done (.error (Sys.errnoOf (c / 2))))
    else chooseEnvs 13 >>= fun ns =>
      Sys.copyOut cfg buf (OS.Linux.Metadata.recordOf (OS.Linux.Metadata.kind e.target)
        (Sys.statOf ns)) >>= fun _ =>
      pure (.done (.value 0))

/-- **The operate section of `fstat`** on description `dd` runs as its steps (`fstatSteps`). -/
theorem run_resume_fstat {cfg : SemCfg} {o : Orc} {t : St} {dd : Nat} {e : OS.Description}
    {buf : Val} (hmain : Sys.mainOnly ‹Who› = true) (hsrc : cfg.osSource = .oracle)
    (hdesc : t.os.descriptionAt dd = some e) :
    (Sys.resume cfg (.descriptor (.operate dd false false (.fstat buf))) : M Sys.Ret).run o t =
      (fstatSteps cfg buf e).run o t := by
  obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o t
  have h0 : (chooseEnvs 0 : M (List Nat)) = pure [] := rfl
  have hto : (t.setTicks tk).os = t.os := rfl
  have hset : (t.setTicks tk).setOs t.os = t.setTicks tk := by cases t; rfl
  rw [Sys.resume_oracle hsrc]
  unfold Sys.runSection OS.OSOps.run fstatSteps
  rw [Sys.onMain_of_mainOnly hmain]
  by_cases hc : c % 2 = 1
  · simp only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.Metadata.fstat, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
      List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, M.run_get_bind, hdesc,
      Sys.draw, Sys.answer, Sys.src, hsrc, Bool.false_eq_true, List.append_nil,
      run_bind_ok hce, T.prepend_nil, h0,
      Sys.need, Sys.answerOf, hc, hto, hset, OS.Spec.writes, OS.State.bumpAll, OS.give,
      OS.Outcome.mapResult, OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map,
      List.map_nil, List.reverse_nil, List.foldl_nil, ↓reduceIte]
  · obtain ⟨ns, tk', hcs⟩ := OnlyTicks.chooseEnvs 13 o (t.setTicks tk)
    have hto' : ((t.setTicks tk).setTicks tk').os = t.os := rfl
    have hset' : ((t.setTicks tk).setTicks tk').setOs t.os = (t.setTicks tk).setTicks tk' := by
      cases t; rfl
    simp only [Sys.osOps, osReq_mem, osReqPlain, OS.Linux.Table.spec, OS.Spec.select,
      OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.Metadata.fstat, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
      List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, M.run_get_bind, hdesc,
      Sys.draw, Sys.answer, Sys.src, hsrc, Bool.false_eq_true, List.append_nil,
      run_bind_ok hce, run_bind_ok hcs, T.prepend_nil, Sys.need, Sys.answerOf, hc, hto', hset',
      OS.Spec.writes, OS.State.bumpAll, OS.give, OS.Outcome.mapResult,
      OS.Linux.Descriptor.afterOperation,
      OS.Linux.Next.map, List.map_nil, List.reverse_nil, List.foldl_nil, ↓reduceIte]

end FstatRuns

/-! ## A failure after the sections -/

section Finish
variable [Who]

/-- **A POSIX entry failing with error `er`** after its sections (`posixFinish`), as `close`'s
(`ltripleO_finish_close_error`) for any entry: from the state `t` whose `errno` object is block `b`
and may be written, `errno ↦ v` becomes `errno ↦ er`, `-1` returned at the entry's C type
(`posixVal`); only the memory changes, its global part kept; any OS-side `G` passes. -/
theorem ltripleO_finish_error (op : Libc.PosixFn) (e : EnvFrame) (dc : Decl) (er : OS.Errno)
    (t : St) {b : BlockId} (hE : ErrnoAt t b)
    (hw : (e.attrs.mem.errnomem.excludes .write ||
      t.acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased t b = true) (v : BitVec 32) (G : OProp) :
    LTriple stOsL (Sys.posixFinish op e dc (.done (.error er)) : M Libc.Res)
      (fun _ s _ r => s = t ∧ (G ∗ (ownErrno b v).inl) r)
      (fun x _ s _ r => (x = .ret (Sys.posixVal op (-1)) ∧ MemOnly t s ∧
        globOf s.mem = globOf t.mem) ∧ (G ∗ (ownErrno b (BitVec.ofNat 32 er.code)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have h₀ := LTriple.frame G (LTriple.withOs (keepsOs_errnoSet e dc _ _)
    (ltripleL_errnoSet_own e dc (some er.code) t hE (fun _ => hw) (fun _ => hN) v MProp.emp))
  show LTriple stOsL (Libc.errnoSet e dc (some er.code).isSome (some er.code) >>= fun _ =>
    pure (Libc.Res.ret (Sys.posixVal op (-1)))) _ _ _ _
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

end Finish

/-! ## `fstat` of a description -/

/-- The arguments of a `fstat` of descriptor `fd` into `q`: `i32`, `ptr`. -/
abbrev fstatArgs (fd : BitVec 32) (q : Ptr) : List Val := [.int 32 (.val fd), .ptr (.val q)]

/-- **The 144 bytes `fstat` writes for metadata `st`** of what `tgt` refers to: its `stat` record,
with the type bits the library knows of `tgt` (`recordOf`). -/
abbrev statBytes (tgt : OS.Target) (st : OS.Stat) : List (BitVec 8) :=
  bvBytes (OS.Linux.Metadata.recordOf (OS.Linux.Metadata.kind tgt) st)

/-- **What a `fstat` returns, and `errno` after it**: `0` with `errno` unchanged when it got
metadata (`some`); `-1` with `errno` set to some error number when it got none. -/
def FstatOut (w₀ : BitVec 32) (st : Option OS.Stat) (v : Val) (w : BitVec 32) : Prop :=
  (st.isSome ∧ v = .int 32 (.val 0) ∧ w = w₀) ∨
    (st = none ∧ v = .int 32 (.val (BitVec.ofInt 32 (-1))) ∧ ∃ c : Nat, w = BitVec.ofNat 32 c)

/-- **The buffer after a `fstat`**: the record of the metadata it got, owned in full
(`statBytes`); the cells as they were (`ownOut`) when it got none. -/
def statBuf (tgt : OS.Target) (q : Ptr) (f : BlockId × Nat → Option Byte) :
    Option OS.Stat → LProp
  | some st => ownBytes q Perm.full (statBytes tgt st)
  | none => ownOut q 144 f

section FstatContract
variable [Who]

/-- **`fstat`'s first step**, the lookup: from the caller's state `s₀` under the built-in's
limits, the call goes on with the operation on description `dd`; the state and the resources
unchanged. -/
theorem ltripleO_fstat_first {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .fstat (fstatArgs fd q) tys site s₀)
    (hW : AccessOK (globOf s₀.mem) q 144 1 .write) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description}
    (hslot : slots.getD fd.toNat .free = .open dd fl)
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e)
    {f : BlockId × Nat → Option Byte} {b : BlockId} {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .fstat) (envOf d dc (fstatArgs fd q) tys site) dc
        (fstatArgs fd q))
      (fun _ s _ r => s = pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀ ∧
        readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r)
      (fun v _ s _ r => (v = .next (.descriptor (.operate dd false false
          (.fstat (.ptr (.val q))))) ∧
        s = pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀) ∧
        readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_runOwn _ _ _ (fun o s R hs hown => ?_) _ _
  subst hs
  obtain ⟨hsl, hsh, -, hbuf⟩ := write_facts hce hown
  obtain ⟨kk, hck, hkl⟩ := check_ownOut (own_weaken hbuf) hW
  refine ⟨_, [], _, ?_, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  show (Sys.execPosix cfg .fstat (envOf d dc (fstatArgs fd q) tys site) dc
    (fstatArgs fd q) : M Libc.Res).run o _ = _
  exact run_fstat_first (t := pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀) rfl hC.main
    hsrc hC.started (by rw [hsl]; exact hslot) hsh hck (by rw [hkl]; decide)

/-- The frame of a `fstat` call that keeps the operation on description `dd` for its next step. -/
abbrev fstatNext (d : DeclId) (dc : Decl) (fd : BitVec 32) (q : Ptr) (tys : List Ty)
    (site : FnAttrs) (dd : Nat) : EnvFrame :=
  { envOf d dc (fstatArgs fd q) tys site with
    sys := some (.descriptor (.operate dd false false (.fstat (.ptr (.val q))))) }

/-- **`fstat`'s second step**, the operation, from the frame that keeps it (`fstatNext`), under the
built-in's limits: the environment's metadata, whose `stat` record is copied out to the buffer,
and `0` returned with `errno` unchanged; or `-1` with the buffer as it was and `errno` set
(`FstatOut`, `statBuf`); only the oracle counters, the buffer and `errno` change. -/
theorem ltripleO_fstat_second {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .fstat (fstatArgs fd q) tys site s₀) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (fstatArgs fd q) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀) b = true)
    (hW : AccessOK (globOf s₀.mem) q 144 1 .write)
    (hpass : (pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < 144) = false) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {e : OS.Description}
    {cd : OS.Contents PosixExt} (hce : cd.object = .description e)
    {f : BlockId × Nat → Option Byte} {w₀ : BitVec 32} {F : OProp} :
    LTriple stOsL (Libc.exec cfg m (.posix .fstat) (fstatNext d dc fd q tys site dd) dc
        (fstatArgs fd q))
      (fun _ s _ r => s = pushEnv (fstatNext d dc fd q tys site dd) s₀ ∧
        readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r)
      (fun v _ s _ r => ((∃ val, v = .ret val) ∧
          PosixKept (pushEnv (fstatNext d dc fd q tys site dd) s₀) s) ∧
        ∃ val st w, v = .ret val ∧ FstatOut w₀ st val w ∧
          readRes p qd slots dd cd (statBuf e.target q f st) b w F r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hac : ∀ X Y Z : OProp, (X ∗ (Y ∗ Z)) = ((X ∗ Y) ∗ Z) := fun _ _ _ => by ac_rfl
  refine LTriple.of_own (φ := fun s => s.os.descriptionAt dd = some e)
    (fun _ _ _ _ h => (write_facts hce (own_mono (sep_mono fun _ hr => hr.2) h)).2.2.1) ?_
  refine (LTriple.pure_pre
    (φ := (pushEnv (fstatNext d dc fd q tys site dd) s₀).os.descriptionAt dd = some e)
    (P := fun _ s _ r => s = pushEnv (fstatNext d dc fd q tys site dd) s₀ ∧
      readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r) fun hdesc => ?_).pre
    fun _ _ _ _ h => ⟨h.2.1 ▸ h.1, h.2⟩
  show LTriple stOsL (Sys.resume cfg (.descriptor (.operate dd false false
    (.fstat (.ptr (.val q))))) >>= fun r =>
      Sys.posixFinish .fstat (fstatNext d dc fd q tys site dd) dc r) _ _ _ _
  refine LTriple.of_run_eq (y := fstatSteps cfg (.ptr (.val q)) e >>= fun r =>
      Sys.posixFinish .fstat (fstatNext d dc fd q tys site dd) dc r)
    (fun o s hs => by
      subst hs
      rw [SemM.run_bind, SemM.run_bind, run_resume_fstat hC.main hsrc hdesc]) ?_
  unfold fstatSteps
  simp only [bind_assoc]
  refine LTriple.bind (ltripleO_of_run
    (fun s => s = pushEnv (fstatNext d dc fd q tys site dd) s₀)
    (fun _ s => ∃ tk, s = (pushEnv (fstatNext d dc fd q tys site dd) s₀).setTicks tk)
    (fun o s hs => ?_) _ _ _) fun c => ?_
  · obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o s
    subst hs
    exact ⟨c, _, hce, rfl, rfl, tk, rfl⟩
  by_cases hc : c % 2 = 1
  · -- the environment's error
    simp only [hc, ↓reduceIte, pure_bind]
    refine (LTriple.exists (A := Ticks) (P := fun tk _ s _ rr =>
        s = (pushEnv (fstatNext d dc fd q tys site dd) s₀).setTicks tk ∧
        readRes p qd slots dd cd (ownOut q 144 f) b w₀ F rr) fun tk => ?_).pre
      fun _ _ _ _ ⟨⟨tk, hs⟩, hr⟩ => ⟨tk, hs, hr⟩
    refine ((ltripleO_finish_error .fstat (fstatNext d dc fd q tys site dd) dc
      (Sys.errnoOf (c / 2)) ((pushEnv (fstatNext d dc fd q tys site dd) s₀).setTicks tk)
      (hE.congr rfl rfl) hw hN w₀ ((fdTable p slots ∗ osPt (.description dd) qd cd ∗ F) ∗
        (ownOut q 144 f).inl)).pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, ?_⟩).post
      fun _ _ s _ rr ⟨⟨hv, hM, hg⟩, hr⟩ => ?_
    · obtain ⟨hMa, hMd, hMo⟩ := hM.kept
      refine ⟨⟨⟨_, hv⟩, hMa, hMd, hg, by rw [hMo]; exact hC.started⟩, _, none,
        BitVec.ofNat 32 (Sys.errnoOf (c / 2)).code, hv,
        Or.inr ⟨rfl, by simp [Sys.posixVal, Libc.PosixFn.ty], _, rfl⟩, ?_⟩
      rw [readRes_split, MProp.inl_sep, hac]
      exact hr
    · rw [readRes_split, MProp.inl_sep, hac] at hr
      exact hr
  simp only [hc, ↓reduceIte, bind_assoc]
  -- the 13 answers: the counters alone
  refine LTriple.bind (ltripleO_of_run
    (fun s => ∃ tk, s = (pushEnv (fstatNext d dc fd q tys site dd) s₀).setTicks tk)
    (fun _ s => ∃ tk, s = (pushEnv (fstatNext d dc fd q tys site dd) s₀).setTicks tk)
    (fun o s ⟨tk, hs⟩ => ?_) _ _ _) fun ns => ?_
  · obtain ⟨ns, tk', hcs⟩ := OnlyTicks.chooseEnvs 13 o s
    subst hs
    exact ⟨ns, _, hcs, rfl, rfl, tk', rfl⟩
  -- the copy-out of the record
  have hlen : (statBytes e.target (Sys.statOf ns)).length = 144 := by
    rw [length_bvBytes, length_recordOf]
  refine (LTriple.exists (A := Ticks) (P := fun tk _ s _ rr =>
      s = (pushEnv (fstatNext d dc fd q tys site dd) s₀).setTicks tk ∧
      readRes p qd slots dd cd (ownOut q 144 f) b w₀ F rr) fun tk => ?_).pre
    fun _ _ _ _ ⟨⟨tk, hs⟩, hr⟩ => ⟨tk, hs, hr⟩
  have hco := ltripleO_copyOut_own (w := ‹Who›) cfg q (statBytes e.target (Sys.statOf ns)) f
    (List.ne_nil_of_length_pos (by rw [hlen]; decide)) (by rw [hlen]; exact hbulk)
    ((pushEnv (fstatNext d dc fd q tys site dd) s₀).setTicks tk) (by rw [hlen]; exact hW) hpass
    ((fdTable p slots ∗ osPt (.description dd) qd cd ∗ F) ∗ (ownErrno b w₀).inl)
  rw [hlen, cBytes_bvBytes] at hco
  refine LTriple.bind (hco.pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, ?_⟩) fun _ => ?_
  · rw [readRes_split, MProp.inl_sep, MProp.sep_comm (ownOut q 144 f).inl, hac] at hr
    exact hr
  refine LTriple.ret fun o s h rr ⟨⟨hM, hg⟩, hr⟩ => ?_
  obtain ⟨hMa, hMd, hMo⟩ := hM.kept
  refine ⟨⟨⟨_, rfl⟩, hMa, hMd, hg, by rw [hMo]; exact hC.started⟩, _, some (Sys.statOf ns), w₀,
    rfl, Or.inl ⟨rfl, by simp [Sys.posixVal, Libc.PosixFn.ty], rfl⟩, ?_⟩
  rw [readRes_split, MProp.inl_sep, MProp.sep_comm (statBuf e.target q f _).inl, hac]
  exact hr

/-- **`fstat` of a description, called** (`Sys.execPosix`, two steps of the call's frame): for a
declaration that is the POSIX entry `fstat` (`PosixCall`), on descriptor `fd` whose slot in the
table names description `dd`, held by its owned cell `cd` (whose object is `e`), into a buffer of
the 144 cells of `struct stat` at `q` owned in full whatever they hold (`ownOut`), writable
(`hW`, `hpass`), and `errno ↦ w₀` with the right to store it (`ErrnoAt`, `hw`, `hN`): the call
returns `0` with `errno` unchanged and the buffer holding the `stat` record of some metadata `st`
the environment answers, the type bits the library knows of `e`'s target in place
(`statBytes`), owned in full; or `-1`, the buffer as it was and `errno` set (`FstatOut`,
`statBuf`); the table and the cell unchanged, the caller's activations, addresses and global part
kept (`PosixKept`); any frame `F` passes; no error. The first step looks the descriptor up (R2 on
the 144 bytes, then the table's lookup section, the state unchanged); `fstat` takes no position
lock, so the second runs the operation (the environment's answer, the record copied out); the OS
state's cells are only read, at fractions `p` and `qd`. -/
theorem ltripleO_call_fstat {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {fd : BitVec 32} {q : Ptr} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hC : PosixCall m d dc .fstat (fstatArgs fd q) tys site s₀) {b : BlockId}
    (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (fstatArgs fd q) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀) b = true)
    (hW : AccessOK (globOf s₀.mem) q 144 1 .write)
    (hpass : (pushEnv (envOf d dc (fstatArgs fd q) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < 144) = false) (hsrc : cfg.osSource = .oracle)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description}
    (hslot : slots.getD fd.toNat .free = .open dd fl) {cd : OS.Contents PosixExt}
    (hce : cd.object = .description e) (f : BlockId × Nat → Option Byte) (F : OProp)
    (w₀ : BitVec 32) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, fstatArgs fd q, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable p slots ∗ osPt (.description dd) qd cd ∗
        (ownOut q 144 f ∗ ownErrno b w₀).inl ∗ F) r)
      (fun v _ s _ r => PosixKept s₀ s ∧ ∃ (val : Val) (st : Option OS.Stat) (w : BitVec 32),
        v = .ret val ∧ FstatOut w₀ st val w ∧ (fdTable p slots ∗ osPt (.description dd) qd cd ∗
          (statBuf e.target q f st ∗ ownErrno b w).inl ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_call_posix hC.decl hC.builtin hC.replaces
    (A := fun as _ s _ r => (as = fstatArgs fd q ∧ s = s₀) ∧
      readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r)
    (B := fun _ _ _ _ _ _ => False)
    (N := fun c _ s _ r => (c = .descriptor (.operate dd false false (.fstat (.ptr (.val q)))) ∧
      s = s₀) ∧ readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r)
    ?_ ?_ ?_ (fun _ _ => LTriple.of_false fun _ _ _ _ h => h) ?_
  · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = fstatArgs fd q ∧ s = s₀)
      (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
        hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
  · intro as o s h r ⟨⟨_, hs⟩, _⟩
    rw [hs]; exact hC.pending
  · intro as
    by_cases has : ¬(as = fstatArgs fd q)
    · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
    obtain rfl : as = fstatArgs fd q := Classical.byContradiction has
    exact (ltripleO_withLimits_of (fun a b => b = a) _ _ Libc.Res.endsRun s₀
      (fun s hs => by subst hs; cases s₀; rfl)
      (F := readRes p qd slots dd cd (ownOut q 144 f) b w₀ F)
      (B := fun v => v = .next (.descriptor (.operate dd false false (.fstat (.ptr (.val q))))))
      (F' := fun _ => readRes p qd slots dd cd (ownOut q 144 f) b w₀ F)
      (ltripleO_fstat_first hC hW hsrc hslot hce) (fun v hv => by subst hv; rfl)).conseq
      (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ _ _ _ h => Or.inr (Or.inl ⟨_, h.1.1, ⟨rfl, h.1.2⟩, h.2⟩)) (fun _ _ _ _ h => h)
  · intro c
    by_cases hc : ¬(c = .descriptor (.operate dd false false (.fstat (.ptr (.val q)))))
    · exact LTriple.of_false fun _ _ _ _ h => hc h.1.1
    obtain rfl : c = .descriptor (.operate dd false false (.fstat (.ptr (.val q)))) :=
      Classical.byContradiction hc
    refine (ltripleO_frame_posix (e := fstatNext d dc fd q tys site dd) rfl rfl hC.decl
      hC.builtin hC.replaces
      (P := fun _ s _ r => s = s₀ ∧ readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r)
      (A := fun as _ s _ r => (as = fstatArgs fd q ∧ s = s₀) ∧
        readRes p qd slots dd cd (ownOut q 144 f) b w₀ F r)
      (B := fun _ val _ s _ r => PosixKept s₀ s ∧ ∃ st w, FstatOut w₀ st val w ∧
        readRes p qd slots dd cd (statBuf e.target q f st) b w F r)
      (N := fun _ _ _ _ _ => False) ?_ ?_ ?_ ?_
      (fun _ => LTriple.of_false fun _ _ _ _ h => h)).pre (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
    · exact ltripleO_of_run (fun s => s = s₀) (fun as s => as = fstatArgs fd q ∧ s = s₀)
        (fun o s hs => ⟨_, s, run_prelude (hC.checked o s (by rw [hs]) (by rw [hs])) hC.poison
          hC.prelude (by rw [hs]; exact hC.kinds), rfl, rfl, rfl, hs⟩) _ _ _
    · intro as o s h r ⟨⟨_, hs⟩, _⟩
      rw [hs]; exact hC.pending
    · intro as
      by_cases has : ¬(as = fstatArgs fd q)
      · exact LTriple.of_false fun _ _ _ _ h => has h.1.1
      obtain rfl : as = fstatArgs fd q := Classical.byContradiction has
      exact (ltripleO_withLimits_of PosixKept _ _ Libc.Res.endsRun s₀
        (fun s ⟨ha, had, hg, hs⟩ => ⟨by show s.acts.tail = s₀.acts; rw [ha]; rfl, had, hg, hs⟩)
        (F := readRes p qd slots dd cd (ownOut q 144 f) b w₀ F)
        (B := fun v => ∃ val, v = .ret val)
        (F' := fun v r => ∃ val st w, v = .ret val ∧ FstatOut w₀ st val w ∧
          readRes p qd slots dd cd (statBuf e.target q f st) b w F r)
        (ltripleO_fstat_second hC hE hw hN hW hpass hbulk hsrc hce)
        (fun v ⟨val, hv⟩ => by subst hv; rfl)).conseq
        (fun _ _ _ _ h => ⟨h.1.2, h.2⟩)
        (fun _ _ _ _ _ ⟨⟨_, hK⟩, val, st, w, hv, hO, hr⟩ =>
          Or.inl ⟨val, hv, hK, st, w, hO, hr⟩)
        (fun _ _ _ _ h => h)
    · intro as val
      refine (LTriple.exists (A := Option OS.Stat × BitVec 32) (P := fun sw _ s _ r =>
          (PosixKept s₀ s ∧ FstatOut w₀ sw.1 val sw.2) ∧
          readRes p qd slots dd cd (statBuf e.target q f sw.1) b sw.2 F r) fun sw => ?_).pre
        (fun _ _ _ _ ⟨hK, st, w, hO, hr⟩ => ⟨(st, w), ⟨hK, hO⟩, hr⟩)
      exact (ltripleO_of_run (fun s => PosixKept s₀ s ∧ FstatOut w₀ sw.1 val sw.2)
        (fun v s => v = val ∧ PosixKept s₀ s ∧ FstatOut w₀ sw.1 val sw.2)
        (fun o s hs => ⟨val, s, run_builtinResult hC.result, rfl, rfl, rfl, hs⟩) _ _ _).post
        (fun v _ _ _ _ ⟨⟨hv, hK, hO⟩, hr⟩ => ⟨hK, val, sw.1, sw.2, by rw [hv], hO, hr⟩)

end FstatContract

end LLVM2Lean.IR.Own
