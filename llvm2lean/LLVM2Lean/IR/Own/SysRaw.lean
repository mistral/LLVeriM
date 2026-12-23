import LLVM2Lean.IR.Own.Sys.Misc

/-!
# The raw entry, over owned memory and owned kernel objects

The contracts of the raw system-call entry (`Intrinsic.syscall`, `IR/Sem/Sys/Raw.lean`) as local
triples through the pair of the memory and the OS state (`stOsL`), beside the POSIX entry's
(`IR/Own/Sys.lean`), whose resources they use: the kernel objects' cells (`osPt`, `fdTable`,
`signalsPt`) and the memory's bytes.

* **The call rule.** An intrinsic has no frame: its call evaluates the arguments and runs
  `Intrinsic.exec` within the caller's step (`beginCall`), and the `syscall` arm runs the whole
  system call there (`Sys.raw`), then gives its result as the kernel's register (`rawK`): the
  value or the error number negated, as an `i64`, or the process's end (`exec_syscall`). So a
  contract is a triple of `Intrinsic.exec` on the call's registers, with no activation pushed, no
  `errno` and no R2 check, and its sections chained within one program (`Sys.rawWhole`) rather
  than one per step (`ltripleO_call_posix`).
* **The registers** are `i64` words (`rawReg`): the number first, then the arguments, which the
  kernel's table decodes (`run_rawDecode`, `rawWords_regs`). A call whose row reads or writes a
  buffer needs the `~{memory}` clobber (`mem`), which the contracts of `write`, `clock_gettime`
  and `getrandom` take.
* **The sections that copy nothing** (`Sys.quietSection`) run as the POSIX entry's
  (`run_quietSection_getpid` and the others, the same steps as `run_runSection_getpid`).
* **An address word** (`Sys.rawPointer`) is a pointer without provenance, stamped at the call;
  each copy resolves it by exposure (`PPtr.resolveP`). A contract takes the block it resolves to
  as a fact of the caller's state (`RawResolves`), which a state with the same memory, activations
  and address table keeps (`RawResolves.congr`), and which the block's record and the layout
  invariant give (`RawResolves.of_block`), or the `ptrtoint` that made the word
  (`RawResolves.of_expose`).
* **Contracts**: `getpid` (`ltripleO_raw_getpid`), `gettid` (`ltripleO_raw_gettid`),
  `getppid` (`ltripleO_raw_getppid`), `exit_group` (`ltripleO_raw_exit_group`); `write` to a
  stream in `IR/Own/SysRaw/Write.lean`; `clock_gettime` and `getrandom`, with the raw copy-out, in
  `IR/Own/SysRaw/Copy.lean`. The table's calls run on the main thread, whose id is the process id,
  so `gettid` returns the process id, as `getpid` does (`OS.Linux.Process.gettid_eq_getpid`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## The intrinsic's call -/

/-- **A register**: the `i64` word `x`. -/
abbrev rawReg (x : BitVec 64) : Val := .int 64 (.val x)

section Rule
variable {w : Who}

/-- **What the `syscall` arm makes of the raw entry's answer** (`Intrinsic.exec`): the kernel's
register (`Sys.rawWord`); the process's end with its status; `unsupported` for a thread's end and
for a call the step cannot hold. -/
def rawK : Sys.Ret → M Val
  | .done r => pure (rawReg (Sys.rawWord r))
  | .exitGroup st => throw (.exit (BitVec.ofNat 32 st))
  | .exitThread _ => unsupported Sys.rawExitMsg
  | .next _ => unsupported Sys.rawLongMsg

/-- **The `syscall` intrinsic is the raw entry, then its register** (`rawK`). -/
theorem exec_syscall (n : Nat) (mem : Bool) (num : Val) (regs : List Val) (fty : FnTy)
    (cfg : SemCfg) :
    (Intrinsic.exec (.syscall n mem) (num :: regs) fty cfg : M Val) =
      (Sys.raw cfg mem num regs >>= rawK) := rfl

/-- **The call rule of the raw entry**, as a local triple through any lens: from triples of the
raw entry and of the arm's result (`rawK`), the intrinsic's. -/
theorem ltripleG_syscall {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
    [MemModel μ Blk Loc Cell Info Γ Op Err] {L : Lens St μ} {n : Nat} {mem : Bool} {num : Val}
    {regs : List Val} {fty : FnTy} {cfg : SemCfg}
    {P : SAssn Blk Loc Cell Info St Event} {A : Sys.Ret → SAssn Blk Loc Cell Info St Event}
    {Q : Val → SAssn Blk Loc Cell Info St Event} {QE : SEAssn Blk Loc Cell Info Outcome St Event}
    {D : DivPost Event}
    (hR : LTriple L (Sys.raw cfg mem num regs : M Sys.Ret) P A QE D)
    (hK : ∀ r, LTriple L (rawK r) (A r) Q QE D) :
    LTriple L (Intrinsic.exec (.syscall n mem) (num :: regs) fty cfg : M Val) P Q QE D := by
  rw [exec_syscall]
  exact LTriple.bind hR hK

/-- **A raw call that returns**, run: the register of its result. -/
theorem run_exec_syscall_done {n : Nat} {mem : Bool} {num : Val} {regs : List Val} {fty : FnTy}
    {cfg : SemCfg} {o : Orc} {s s' : St} {evs : List Event} {r : OS.Result}
    (h : (Sys.raw cfg mem num regs : M Sys.Ret).run o s =
      .ret evs (.ok (.done r), s')) :
    (Intrinsic.exec (.syscall n mem) (num :: regs) fty cfg : M Val).run o s =
      .ret evs (.ok (rawReg (Sys.rawWord r)), s') := by
  rw [exec_syscall, SemM.run_bind, h, T.ret_bind]
  show T.prepend evs (T.ret [] (Except.ok (rawReg (Sys.rawWord r)), s')) = _
  rw [T.prepend_ret, List.append_nil]

end Rule

/-! ## The registers, decoded -/

section Decode
variable {w : Who}

/-- **Registers of defined words** read as their words (`Sys.rawWords`). -/
theorem rawWords_regs (ws : List (BitVec 64)) :
    (Sys.rawWords (ws.map rawReg) : M (List Nat)) = pure (ws.map BitVec.toNat) := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have h1 : ((rawReg x).asInt 64 : M (PVal 64)) = pure (.val x) := rfl
    have h2 : (PVal.getDefined (m := M) Sys.poisonRegMsg (.val x)) = pure x := rfl
    simp only [List.map_cons, Sys.rawWords, h1, h2, ih, pure_bind]

/-- **The decoding of a call** on registers of defined words: the row of the kernel's table for
its number, its address words as pointers stamped at the call's state; no buffer without the
`~{memory}` clobber (`hb`); the state unchanged, no event. -/
theorem run_rawDecode {mem : Bool} {nu : BitVec 64} {ws : List (BitVec 64)}
    {c : OS.Linux.Call Val} {o : Orc} {s : St}
    (hc : OS.Linux.Table.call (Sys.rawPointer s) nu.toNat (ws.map BitVec.toNat) = some c)
    (hb : (!mem && Sys.buffered c) = false) :
    (Sys.rawDecode mem (rawReg nu) (ws.map rawReg) : M (OS.Linux.Call Val)).run o s =
      .ret [] (.ok c, s) := by
  have h1 : (Sys.rawWords [rawReg nu] : M (List Nat)) = pure [nu.toNat] := rawWords_regs [nu]
  unfold Sys.rawDecode
  rw [h1, rawWords_regs ws]
  simp only [pure_bind, List.headD_cons]
  rw [M.run_get_bind]
  simp only [hc, hb, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **The raw entry, run**, on the main thread in a started OS state: its decoding
(`run_rawDecode`), then the whole call (`Sys.rawWhole`). -/
theorem run_raw {cfg : SemCfg} {mem : Bool} {num : Val} {regs : List Val}
    {c : OS.Linux.Call Val} {o : Orc} {s : St} (hm : Sys.mainOnly w = true)
    (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle)
    (hd : (Sys.rawDecode mem num regs : M (OS.Linux.Call Val)).run o s = .ret [] (.ok c, s)) :
    (Sys.raw cfg mem num regs : M Sys.Ret).run o s = (Sys.rawWhole cfg c : M Sys.Ret).run o s := by
  rw [Sys.raw_oracle hsrc]
  rw [run_bind_ret hd, Sys.onMain_of_mainOnly hm, run_bind_ret (run_ensureStarted cfg o s hst)]

end Decode

/-! ## A whole call's sections -/

section Whole
variable {w : Who}

/-- **The last section that copies nothing**: the call ends there. -/
theorem run_rawQuiet_last (cfg : SemCfg) (k : Nat) {c : OS.Linux.Call Val} {o : Orc}
    {s s' : St} {r : Sys.Ret} (hc : Sys.copies c = false)
    (h : (Sys.quietSection cfg c : M Sys.Ret).run o s = .ret [] (.ok r, s'))
    (hr : ∀ c', r ≠ .next c') :
    (Sys.rawQuiet cfg (k + 1) c : M Sys.Ret).run o s = .ret [] (.ok r, s') := by
  rw [Sys.rawQuiet]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret h]
  cases r with
  | next c' => exact absurd rfl (hr c')
  | _ => rfl

/-- **A section that copies nothing and goes on**: the next phase's sections. -/
theorem run_rawQuiet_step (cfg : SemCfg) (k : Nat) {c c' : OS.Linux.Call Val} {o : Orc}
    {s s' : St} (hc : Sys.copies c = false)
    (h : (Sys.quietSection cfg c : M Sys.Ret).run o s = .ret [] (.ok (.next c'), s')) :
    (Sys.rawQuiet cfg (k + 1) c : M Sys.Ret).run o s =
      (Sys.rawQuiet cfg k c' : M Sys.Ret).run o s' := by
  rw [Sys.rawQuiet]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret h]

/-- **A phase that copies** ends the quiet sections. -/
theorem run_rawQuiet_copies (cfg : SemCfg) (k : Nat) {c : OS.Linux.Call Val} {o : Orc} {s : St}
    (hc : Sys.copies c = true) :
    (Sys.rawQuiet cfg (k + 1) c : M Sys.Ret).run o s = .ret [] (.ok (.next c), s) := by
  rw [Sys.rawQuiet]
  simp only [hc, ↓reduceIte]
  rfl

/-- **A call whose quiet sections end it**: the whole call is those sections. -/
theorem run_rawWhole_quiet (cfg : SemCfg) {c : OS.Linux.Call Val} {o : Orc} {s s' : St}
    {r : Sys.Ret}
    (h : (Sys.rawQuiet cfg Sys.rawFuel c : M Sys.Ret).run o s = .ret [] (.ok r, s'))
    (hr : ∀ c', r ≠ .next c') :
    (Sys.rawWhole cfg c : M Sys.Ret).run o s = .ret [] (.ok r, s') := by
  unfold Sys.rawWhole
  rw [run_bind_ret h]
  cases r with
  | next c' => exact absurd rfl (hr c')
  | _ => rfl

/-- **A call whose quiet sections reach a copying phase `c'`**: the copying sections from it. -/
theorem run_rawWhole_copying (cfg : SemCfg) {c c' : OS.Linux.Call Val} {o : Orc} {s s' : St}
    (h : (Sys.rawQuiet cfg Sys.rawFuel c : M Sys.Ret).run o s = .ret [] (.ok (.next c'), s')) :
    (Sys.rawWhole cfg c : M Sys.Ret).run o s = (Sys.rawCopying cfg c' : M Sys.Ret).run o s' := by
  unfold Sys.rawWhole
  rw [run_bind_ret h]

end Whole

/-! ## The sections that copy nothing -/

section Quiet
variable {w : Who}

/-- **`getpid`'s section at the raw entry**: the process id, the state unchanged, no event
(`run_runSection_getpid`). -/
theorem run_quietSection_getpid (cfg : SemCfg) (o : Orc) (s : St) :
    (Sys.quietSection cfg .getpid : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value s.os.pid)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : s.setOs s.os = s := by cases s; rfl
  simp [Sys.quietSection, Sys.retOf, OS.OSOps.run, Sys.quietOps, Sys.rawOps, hreq, osReqPlain,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Process.getpid,
    OS.Spec.mapResult, OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll,
    OS.OSOps.emitAll, Sys.answer, SemM.run_bind, OS.give, OS.Spec.writes, OS.Linux.Next.map,
    OS.State.bumpAll, OS.Outcome.mapResult]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  simp [hos]

/-- **`gettid`'s section at the raw entry**: the process id, the id of the main thread the table's
calls run on; the state unchanged, no event (`run_quietSection_getpid`). -/
theorem run_quietSection_gettid (cfg : SemCfg) (o : Orc) (s : St) :
    (Sys.quietSection cfg .gettid : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value s.os.pid)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : s.setOs s.os = s := by cases s; rfl
  simp [Sys.quietSection, Sys.retOf, OS.OSOps.run, Sys.quietOps, Sys.rawOps, hreq, osReqPlain,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Process.gettid,
    OS.Spec.mapResult, OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll,
    OS.OSOps.emitAll, Sys.answer, SemM.run_bind, OS.give, OS.Spec.writes, OS.Linux.Next.map,
    OS.State.bumpAll, OS.Outcome.mapResult]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  simp [hos]

/-- **`getppid`'s section at the raw entry**: the environment's answer becomes the parent's id
and the result (`run_runSection_getppid`). -/
theorem run_quietSection_getppid (cfg : SemCfg) (o : Orc) (s : St)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.quietSection cfg .getppid : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value (o.get .env (HasTicks.tick s .env)))),
        (HasTicks.bump s .env).setOs { s.os with ppid := o.get .env (HasTicks.tick s .env) }) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  simp [Sys.quietSection, Sys.retOf, OS.OSOps.run, Sys.quietOps, Sys.rawOps, hreq, osReqPlain,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Process.getppid,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    Sys.answer, Sys.src, hsrc, Sys.draw, Sys.need, Sys.answerOf, chooseEnvs, SemM.run_bind,
    OS.give, OS.Spec.writes, OS.State.bumpAll, run_choose]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  rfl

/-- **`exit_group`'s section at the raw entry** (`run_runSection_exit`). -/
theorem run_quietSection_exit (cfg : SemCfg) (n : Nat) (o : Orc) (s : St) :
    (Sys.quietSection cfg (.exit_group n) : M Sys.Ret).run o s =
      .ret [] (.ok (.exitGroup (exitStatus s.os.signals n)), s.setOs (exited s.os n)) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  cases h : s.os.signals.exit <;>
    simp [Sys.quietSection, Sys.retOf, OS.OSOps.run, Sys.quietOps, Sys.rawOps, hreq,
      osReqPlain, OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
      OS.Linux.Exit.exit_group, OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll,
      OS.OSOps.unlockAll, OS.OSOps.emitAll, Sys.answer, SemM.run_bind, OS.give, OS.Spec.writes, h,
      exitStatus, exited, exitSignals] <;>
    rw [map_eq_pure_bind, SemM.run_bind, run_modify] <;> rfl

end Quiet

/-! ## Calls that copy nothing -/

section Calls
variable {w : Who}

/-- **A call with no copy, whole**: from its decoding to its one section's end. -/
theorem run_raw_quiet {cfg : SemCfg} {mem : Bool} {nu : BitVec 64} {ws : List (BitVec 64)}
    {c : OS.Linux.Call Val} {o : Orc} {s s' : St} {r : Sys.Ret} (hm : Sys.mainOnly w = true)
    (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle)
    (hc : OS.Linux.Table.call (Sys.rawPointer s) nu.toNat (ws.map BitVec.toNat) = some c)
    (hb : Sys.buffered c = false) (hcp : Sys.copies c = false)
    (h : (Sys.quietSection cfg c : M Sys.Ret).run o s = .ret [] (.ok r, s'))
    (hr : ∀ c', r ≠ .next c') :
    (Sys.raw cfg mem (rawReg nu) (ws.map rawReg) : M Sys.Ret).run o s = .ret [] (.ok r, s') := by
  rw [run_raw hm hst hsrc (run_rawDecode hc (by rw [hb]; cases mem <;> rfl))]
  exact run_rawWhole_quiet cfg (run_rawQuiet_last cfg 15 hcp h hr) hr

/-- **`getpid` through the raw entry**: whatever the registers after the number, a call of
`Intrinsic.syscall` on the main thread, in a started OS state, returns the process id of the OS
state at `i64`; the state unchanged, so any owned `G` passes; no error, no divergence. -/
theorem ltripleO_raw_getpid {n : Nat} {mem : Bool} {fty : FnTy} {cfg : SemCfg}
    (ws : List (BitVec 64)) {s₀ : St} (hm : Sys.mainOnly w = true)
    (hst : s₀.os.started = true) (hsrc : cfg.osSource = .oracle) (G : OProp) :
    LTriple stOsL (Intrinsic.exec (.syscall n mem) (rawReg 39 :: ws.map rawReg) fty cfg :
        M Val)
      (fun _ s _ r => s = s₀ ∧ G r)
      (fun v _ s _ r => (v = rawReg (Sys.rawWord (.value s₀.os.pid)) ∧ s = s₀) ∧ G r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_run (fun s => s = s₀)
    (fun v s => v = rawReg (Sys.rawWord (.value s₀.os.pid)) ∧ s = s₀) (fun o s hs => ?_) G _ _
  subst hs
  exact ⟨_, s, run_exec_syscall_done (run_raw_quiet hm hst hsrc rfl rfl rfl
    (run_quietSection_getpid _ o s) (fun _ h => by cases h)), rfl, rfl, rfl, rfl⟩

/-- **`gettid` through the raw entry**: whatever the registers after the number, a call on the
main thread, in a started OS state, returns the process id of the OS state at `i64`, the main
thread's id; the state unchanged, so any owned `G` passes; no error, no divergence. A call from
another thread is not the table's (`Sys.mainOnly`). -/
theorem ltripleO_raw_gettid {n : Nat} {mem : Bool} {fty : FnTy} {cfg : SemCfg}
    (ws : List (BitVec 64)) {s₀ : St} (hm : Sys.mainOnly w = true)
    (hst : s₀.os.started = true) (hsrc : cfg.osSource = .oracle) (G : OProp) :
    LTriple stOsL (Intrinsic.exec (.syscall n mem) (rawReg 186 :: ws.map rawReg) fty cfg :
        M Val)
      (fun _ s _ r => s = s₀ ∧ G r)
      (fun v _ s _ r => (v = rawReg (Sys.rawWord (.value s₀.os.pid)) ∧ s = s₀) ∧ G r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_run (fun s => s = s₀)
    (fun v s => v = rawReg (Sys.rawWord (.value s₀.os.pid)) ∧ s = s₀) (fun o s hs => ?_) G _ _
  subst hs
  exact ⟨_, s, run_exec_syscall_done (run_raw_quiet hm hst hsrc rfl rfl rfl
    (run_quietSection_gettid _ o s) (fun _ h => by cases h)), rfl, rfl, rfl, rfl⟩

/-- **`getppid` through the raw entry**: whatever the registers after the number, a call on the
main thread, in a started OS state, returns some parent's id `k` at `i64`, the environment's
answer, which the OS state then records (`PpidSet`). It owns nothing: the parent's id is in the
OS state's global part, so any owned `G` passes; no error, no divergence. -/
theorem ltripleO_raw_getppid {n : Nat} {mem : Bool} {fty : FnTy} {cfg : SemCfg}
    (ws : List (BitVec 64)) {s₀ : St} (hm : Sys.mainOnly w = true)
    (hst : s₀.os.started = true) (hsrc : cfg.osSource = .oracle) (G : OProp) :
    LTriple stOsL (Intrinsic.exec (.syscall n mem) (rawReg 110 :: ws.map rawReg) fty cfg :
        M Val)
      (fun _ s _ r => s = s₀ ∧ G r)
      (fun v _ s _ r =>
        (∃ k : Nat, v = rawReg (Sys.rawWord (.value k)) ∧ PpidSet k s₀ s) ∧ G r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_of_runOwn (fun s => s = s₀)
    (fun v s => ∃ k : Nat, v = rawReg (Sys.rawWord (.value k)) ∧ PpidSet k s₀ s) G
    (fun o s _ hs _ => ?_) _ _
  subst hs
  exact ⟨_, [], _, run_exec_syscall_done (run_raw_quiet hm hst hsrc rfl rfl rfl
    (run_quietSection_getppid _ o s hsrc) (fun _ h => by cases h)), rfl, fun _ => rfl, rfl,
    ⟨_, rfl, rfl⟩⟩

/-- **`exit_group` through the raw entry**, with status word `st` and any registers after it: on
the main thread, in a started OS state, from the caller's state `s₀` owning the signal state whole
(`signalsPt g`), the call does not return: the process ends (`Outcome.exit`) with the status
already recorded, or else the low byte of `st` (`exitStatus`), which the signal state then records
(`exitSignals`); no exit handler runs. Any owned `G` passes; no divergence. -/
theorem ltripleO_raw_exit_group {n : Nat} {mem : Bool} {fty : FnTy} {cfg : SemCfg} (st : BitVec 64)
    (ws : List (BitVec 64)) {s₀ : St}
    (hm : Sys.mainOnly w = true) (hst : s₀.os.started = true) (hsrc : cfg.osSource = .oracle)
    (g : OS.ProcessSignals) (G : OProp) :
    LTriple stOsL
      (Intrinsic.exec (.syscall n mem) (rawReg 231 :: (st :: ws).map rawReg) fty cfg : M Val)
      (fun _ s _ r => s = s₀ ∧ (signalsPt g ∗ G) r)
      (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = .exit (BitVec.ofNat 32 (exitStatus g st.toNat)) ∧
        (signalsPt (exitSignals g st.toNat) ∗ G) r)
      DivPost.total := by
  refine ltripleG_syscall (A := fun r _ _ _ q => r = .exitGroup (exitStatus g st.toNat) ∧
    (signalsPt (exitSignals g st.toNat) ∗ G) q) ?_ fun r => ?_
  · refine (ltripleO_of_run_os (fun s => s = s₀)
      (fun (r : Sys.Ret) _ => r = .exitGroup (exitStatus g st.toNat)) (signalsPt g)
      (signalsPt (exitSignals g st.toNat)) (· = .signals) (fun _ => False)
      (fun o s r hs _ hv hA => ?_) G _ _)
    subst hs
    obtain ⟨c, hcobj, hpt⟩ := hA
    have hc' := osPt_view hv hpt
    rw [contents_signals] at hc'
    cases hc'
    have hg : s.os.signals = g := by simpa using hcobj
    refine ⟨_, _, run_raw_quiet hm hst hsrc rfl rfl rfl (run_quietSection_exit _ st.toNat o s)
        (fun _ h => by cases h), rfl, by rw [hg], osKeeps_exited _ _, fun k hk => ?_,
      fun k hk => hk.elim, ⟨_, ?_, osPt_after (osKeeps_exited _ _) hpt (contents_signals _)⟩⟩
    · subst hk; exact ⟨_, hpt.1⟩
    · show OS.Object.signals (exitSignals _ _) = _
      rw [hg]
  · refine (LTriple.pure_pre (P := fun _ s _ q => (signalsPt (exitSignals g st.toNat) ∗ G) q)
      (fun hr => ?_)).pre fun _ _ _ _ h => ⟨h.1, h.2⟩
    subst hr
    show LTriple stOsL (throw (Outcome.exit (BitVec.ofNat 32 (exitStatus g st.toNat))) : M Val)
      _ _ _ _
    exact LTriple.throw _ fun _ _ _ _ h => ⟨rfl, h⟩

end Calls

/-! ## An address word, resolved -/

/-- **The pointer the raw entry makes of address word `a` at the call's state `s₀`**
(`Sys.rawPointer`): no provenance, with what a cast at `s₀` sees. -/
abbrev rawPtr (s₀ : St) (a : Nat) : PPtr := (PPtr.noprov (BitVec.ofNat 64 a)).stampIn s₀

/-- **Address word `a`, made a pointer at the call's state `s₀`, resolves for `n` bytes to `q` at
state `t`**, as a copy resolves it (`PPtr.resolveP`, alignment 1): exposure does not make the use
UB (`PPtr.unexposedIn`), and answers `q` (`PPtr.resolveIn`): the block that holds the address and
was exposed before the call, at the address's offset. -/
def RawResolves (s₀ t : St) (a n : Nat) (q : Ptr) : Prop :=
  (rawPtr s₀ a).unexposedIn t n 1 = false ∧ ((rawPtr s₀ a).resolveIn t n 1).1 = .val q

/-- **Resolution reads the memory, the activations and the address table only.** -/
theorem resolveIn_congr (p : PPtr) {s t : St} (hm : t.mem = s.mem) (ha : t.acts = s.acts)
    (hd : t.addrs = s.addrs) (n al : Nat) (c : Bool) :
    p.resolveIn t n al c = p.resolveIn s n al c ∧
      p.unexposedIn t n al c = p.unexposedIn s n al c := by
  cases s; cases t; simp only at hm ha hd; subst hm ha hd; exact ⟨rfl, rfl⟩

/-- **A state with the same memory, activations and address table resolves alike.** -/
theorem RawResolves.congr {s₀ t t' : St} {a n : Nat} {q : Ptr} (h : RawResolves s₀ t a n q)
    (hm : t'.mem = t.mem) (ha : t'.acts = t.acts) (hd : t'.addrs = t.addrs) :
    RawResolves s₀ t' a n q := by
  obtain ⟨h₁, h₂⟩ := resolveIn_congr (rawPtr s₀ a) hm ha hd n 1 false
  exact ⟨h₂ ▸ h.1, h₁ ▸ h.2⟩

/-! ## An address word into an exposed block

`RawResolves` from the facts a `ptrtoint` and the heap's invariants give (`PPtr.resolveIn`'s
step 2 at the whole memory, docs: pointers, "Resolving a pointer made from an integer"): the
block's record, alive and escaped; the address word inside it; the layout invariant
(`Mem.Placed`), which keeps every other alive block off the address; no dead block of the running
thread's stack on it; no parameter shadow on the block; exposure standing for its kind
(`StG.exposureStands`). -/

/-- **The whole memory lists each block with its record** (`HeapReg.recsList` at `Mem`): a pair is
listed exactly where it is the block's record. -/
private theorem mem_recsList {m : Mem} {x : BlockId × BlockMeta} :
    x ∈ m.blocks.toList.mapIdx (fun b k => (b, k)) ↔ m.meta? x.1 = some x.2 := by
  obtain ⟨b, k⟩ := x
  simp only [List.mem_mapIdx, Mem.meta?, Prod.mk.injEq, Array.length_toList,
    Array.getElem_toList]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact Array.getElem?_eq_getElem hi
  · intro h
    obtain ⟨hb, hk⟩ := Array.getElem?_eq_some_iff.mp h
    exact ⟨b, hb, rfl, hk⟩

/-- **The whole memory lists each block once** (`HeapReg.recsList` at `Mem`). -/
private theorem nodup_recsList (m : Mem) : (m.blocks.toList.mapIdx (fun b k => (b, k))).Nodup := by
  have hr : ((m.blocks.toList.mapIdx (fun b k => (b, k))).map Prod.fst).Nodup := by
    rw [show (m.blocks.toList.mapIdx (fun b k => (b, k))).map Prod.fst =
        List.range m.blocks.toList.length from List.ext_getElem (by simp) (by simp)]
    exact List.nodup_range
  exact List.Pairwise.of_map Prod.fst (fun _ _ h e => h (congrArg Prod.fst e)) hr

/-- **A list without repeats whose one element satisfying `p` is `x` filters to `[x]`.** -/
private theorem filter_eq_single {α : Type} {l : List α} {p : α → Bool} {x : α} (hl : l.Nodup)
    (hx : x ∈ l) (hp : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) : l.filter p = [x] := by
  have hn := hl.filter p
  have hall : ∀ y ∈ l.filter p, y = x := fun y hy => by
    rw [List.mem_filter] at hy
    exact hu y hy.1 hy.2
  have hmem : x ∈ l.filter p := List.mem_filter.mpr ⟨hx, hp⟩
  generalize l.filter p = l' at hn hall hmem
  match l', hn, hall, hmem with
  | [y], _, hall, _ => rw [hall y (List.mem_singleton_self _)]
  | y :: z :: r, hn, hall, _ =>
    have hy := hall y (by simp)
    have hz := hall z (by simp)
    simp [hy, hz] at hn

/-- **The whole memory knows whether each block holds an address** (`StG.holds`): every stack
block is the running thread's (`HeapReg.oneStack`). -/
theorem _root_.LLVM2Lean.IR.St.holds_ne_none (t : St) (b : BlockId) (k : BlockMeta) :
    t.holds b k ≠ none := by
  unfold StG.holds
  split
  · simp
  · split <;> simp
  · simp

/-- **The alive block whose range holds the address is its holder** (`StG.holder`) at the whole
memory: the layout invariant keeps every other alive block off the address (`Mem.Placed`), and
`hdead` every dead block of the running thread's stack; a freed block, or a dead one off that
stack, holds no address. -/
theorem _root_.LLVM2Lean.IR.St.holder_blocksAt {t : St} {a : BitVec 64} {b : BlockId}
    {k : BlockMeta} (hP : t.mem.Placed) (hk : t.mem.meta? b = some k) (hlive : k.live = .alive)
    (hlo : k.addr.toNat ≤ a.toNat) (hhi : a.toNat < k.addr.toNat + k.size)
    (hdead : ∀ b' k', t.mem.meta? b' = some k' → k'.live = .dead →
      HeapView.ownStack t.mem b' = true →
        ¬ (k'.addr.toNat ≤ a.toNat ∧ a.toNat < k'.addr.toNat + k'.size)) :
    ∃ bs, t.blocksAt a = some bs ∧ (b, k) ∈ bs ∧ t.holder bs = some (b, k) := by
  refine ⟨_, rfl, List.mem_filter.mpr ⟨mem_recsList.mpr hk, by simp [hlo, hhi]⟩, ?_⟩
  unfold StG.holder
  split
  · rename_i h
    simp [St.holds_ne_none] at h
  rw [List.filter_filter, filter_eq_single (x := (b, k)) (nodup_recsList _) (mem_recsList.mpr hk)
      (by simp [StG.holds, hlive, hlo, hhi])]
  rintro ⟨b', k'⟩ hy hp
  have hk' := mem_recsList.mp hy
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨hh, hlo', hhi'⟩ := hp
  by_cases hb : b' = b
  · subst hb
    rw [hk] at hk'
    cases hk'
    rfl
  · exfalso
    unfold StG.holds at hh
    split at hh
    · rename_i hl'
      have hd := hP.disjoint b b' k k' (Ne.symm hb) hk hk' hlive hl'
      simp only [Layout.Disjoint, BlockMeta.range, Layout.Range.stop] at hd
      omega
    · rename_i hl'
      split at hh
      · exact hdead b' k' hk' hl' (by assumption) ⟨hlo', hhi'⟩
      · simp at hh
    · simp at hh

/-- **An address word into an exposed block resolves to it**: for the alive block `b` of record
`k` at the use's state `t`, escaped there and at the call's state `s₀` (so a cast at `s₀` saw the
exposure, `StG.i2pStamp`), the address word `a` and the `n > 0` bytes from it inside the block,
the layout invariant at `t` (`Mem.Placed`), no dead block of the running thread's stack holding
`a`, no parameter shadow on `b` (`StG.shadowsBlk`) and exposure standing for `k`'s kind
(`StG.exposureStands`: always for a global's, a constant's or a function's block, under
`Addrs.allOptnone` for a stack or heap block): `a` resolves to `b` at offset `a - k.addr`. -/
theorem RawResolves.of_block {s₀ t : St} {a : BitVec 64} {n : Nat} {b : BlockId}
    {k k₀ : BlockMeta} (hP : t.mem.Placed) (hk : t.mem.meta? b = some k)
    (hlive : k.live = .alive) (he : k.escaped = true) (hk₀ : s₀.mem.meta? b = some k₀)
    (he₀ : k₀.escaped = true) (hx : t.exposureStands k = true) (hsh : t.shadowsBlk b = false)
    (hlo : k.addr.toNat ≤ a.toNat) (hn : 0 < n) (hhi : a.toNat + n ≤ k.addr.toNat + k.size)
    (hdead : ∀ b' k', t.mem.meta? b' = some k' → k'.live = .dead →
      HeapView.ownStack t.mem b' = true →
        ¬ (k'.addr.toNat ≤ a.toNat ∧ a.toNat < k'.addr.toNat + k'.size)) :
    RawResolves s₀ t a.toNat n ⟨b, a - k.addr, []⟩ := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    have := (hP.null k hk).2
    omega
  have hS := hP.base b k hk hb0
  have htop := Mem.layout_top_le
  have ha0 : a ≠ 0#64 := by
    intro h
    have h0 : a.toNat = 0 := by rw [h]; rfl
    have := hS.nonnull
    omega
  obtain ⟨msg, hmsg⟩ : ∃ msg, Mem.noprovAccess a n 1 = .unsupported msg := by
    have := hS.fits
    exact ⟨_, by
      simp [Mem.noprovAccess, ha0, Nat.mod_one, show ¬ 2 ^ 64 < a.toNat + n by omega]; rfl⟩
  have hc : b ∈ ((s₀.mem.blocks.toList.mapIdx fun b k => (b, k)).filter (·.2.escaped)).map
      (·.1) :=
    List.mem_map.mpr ⟨(b, k₀), List.mem_filter.mpr ⟨mem_recsList.mpr hk₀, he₀⟩, rfl⟩
  obtain ⟨bs, hbs, hmem, hhold⟩ := St.holder_blocksAt hP hk hlive hlo (by omega) hdead
  have hres : t.exposedRes a none (s₀.i2pStamp a) = some ⟨b, a - k.addr, []⟩ := by
    simp [StG.exposedRes, StG.i2pStamp, hbs, hhold, he, hx, hsh, ha0, hc, StG.holdsCast, hlo,
      show a.toNat < k.addr.toNat + k.size by omega]
  have hun : t.unexposedAt a (s₀.i2pStamp a) = false := by
    have hany : (bs.any fun (b, k) => t.holds b k == some true && k.escaped &&
        (s₀.i2pStamp a).all (·.exposed.contains b)) = true :=
      List.any_eq_true.mpr ⟨(b, k), hmem, by simp [StG.holds, hlive, he, StG.i2pStamp, ha0, hc]⟩
    simp only [StG.unexposedAt, hbs, hany, Bool.not_true, Bool.and_false]
  unfold RawResolves rawPtr
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp [PPtr.stampIn, PPtr.unexposedIn, PPtr.resolveIn, hmsg, hres, hun]

/-- **`ptrtoint` of a pointer into a block, then the raw entry's address word**: from the state
`s` before the `ptrtoint` of `⟨b, off, []⟩` into the alive block `b` of record `k`, the integer it
gives (`PPtr.toInt` at `s`, `Spec.castVal_ptrtoint`) resolves for the `n > 0` bytes at `off`
inside the block, at the state the `ptrtoint` leaves (`StG.expose`: the block escapes), to
`⟨b, off, []⟩`. The memory invariant at `s` (`Mem.Wf`), no dead block of the running thread's
stack holding the address, no parameter shadow on `b` and exposure standing for `k`'s kind
(`StG.exposureStands`) are the rest (`RawResolves.of_block`). -/
theorem RawResolves.of_expose {s : St} {b : BlockId} {off a : BitVec 64} {n : Nat}
    {k : BlockMeta} (hw : s.mem.Wf) (hk : s.mem.meta? b = some k) (hlive : k.live = .alive)
    (hv : (PPtr.val ⟨b, off, []⟩).toInt s.mem 64 = .val a) (hx : s.exposureStands k = true)
    (hsh : s.shadowsBlk b = false) (hn : 0 < n) (hoff : off.toNat + n ≤ k.size)
    (hdead : ∀ b' k', s.mem.meta? b' = some k' → k'.live = .dead →
      HeapView.ownStack s.mem b' = true →
        ¬ (k'.addr.toNat ≤ a.toNat ∧ a.toNat < k'.addr.toNat + k'.size)) :
    RawResolves (s.expose ⟨b, off, []⟩) (s.expose ⟨b, off, []⟩) a.toNat n ⟨b, off, []⟩ := by
  have ha : a = k.addr + off := by
    simp [PPtr.toInt, PPtr.addr?, Mem.addrOf, hk, PPtr.inrFree, Ptr.inrFree] at hv
    exact hv.symm
  have hb0 : b ≠ 0 := by
    rintro rfl
    have := (hw.placed.null k hk).2
    omega
  have hS := hw.placed.base b k hk hb0
  have htop := Mem.layout_top_le
  have hat : a.toNat = k.addr.toNat + off.toNat := by
    have := hS.fits
    rw [ha, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hk' : (s.mem.escape b).meta? b = some { k with escaped := true } := by
    simp [Mem.escape, hk]
  have h := RawResolves.of_block (s₀ := s.expose ⟨b, off, []⟩) (t := s.expose ⟨b, off, []⟩)
    (a := a) (n := n) (hw.escape b).placed hk' hlive rfl hk' rfl hx hsh
    (show k.addr.toNat ≤ a.toNat by omega) hn
    (show a.toNat + n ≤ k.addr.toNat + k.size by omega) fun b' k' h' hd ho => by
      change (s.mem.escape b).meta? b' = some k' at h'
      by_cases hb : b' = b
      · rw [hb, hk'] at h'
        cases h'
        simp [hlive] at hd
      · rw [Mem.escape, Mem.meta?_modifyMeta_ne _ _ (Ne.symm hb)] at h'
        exact hdead b' k' h' hd ho
  rwa [show a - k.addr = off by rw [ha]; bv_omega] at h

section Resolve
variable [Who]

/-- **An address word that resolves, run**: `PPtr.resolveP` answers `q`, the state unchanged. -/
theorem run_resolveP_raw {s₀ t : St} {a n : Nat} {q : Ptr} (h : RawResolves s₀ t a n q)
    (o : Orc) : ((rawPtr s₀ a).resolveP n : M PPtr).run o t = .ret [] (.ok (.val q), t) := by
  unfold PPtr.resolveP
  rw [run_bind_ret (PPtr.resolveR_run _ n 1 false o t h.1), h.2]
  rfl

end Resolve

end LLVM2Lean.IR.Own
