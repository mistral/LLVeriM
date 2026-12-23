import LLVM2Lean.IR.Own.SysRaw

/-!
# Tests of the raw entry's contracts

* **The rows the contracts read**: `getpid`, `gettid`, `getppid` and `exit_group` read no buffer,
  so they need no `~{memory}` clobber; `write` reads one. `gettid` is row 186, with no argument.
* **The register of a result** (`Sys.rawWord`): a value as it is, an error number negated.
* **`getpid` and `gettid` from TinyGo's six-argument template**, run whole: the process id, the
  state as it was (`run_raw_quiet`, `run_quietSection_getpid`, `run_quietSection_gettid`).
* **An address word inside an escaped constant's block** resolves to it with no `optnone`
  condition: exposure always stands for a constant (`RawResolves.of_block`,
  `StG.exposureStands`).
-/

namespace LLVM2Lean.IR.Own.Tests.SysRaw

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

/-- `getpid`, `gettid`, `getppid` and `exit_group` read no buffer; `write` reads its buffer. -/
example (buf : Val) (k n st : Nat) :
    Sys.buffered (P := Val) .getpid = false ∧ Sys.buffered (P := Val) .gettid = false ∧
      Sys.buffered (P := Val) .getppid = false ∧ Sys.buffered (P := Val) (.exit_group st) = false ∧
      Sys.buffered (.descriptor (.lookup k (.write buf n))) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The kernel's table decodes `gettid` (186) whatever the argument words, and the C library's
`syscall()` reads none of them. -/
example (ptr : Nat → Val) (ws : List Nat) :
    OS.Linux.Table.call ptr 186 ws = some .gettid ∧ Sys.rawArity 186 = some 0 := ⟨rfl, rfl⟩

/-- The register of `EBADF` is `-9`; that of a count, the count. -/
example : Sys.rawWord (.error ⟨9⟩) = BitVec.ofInt 64 (-9) ∧
    Sys.rawWord (.value 6) = 6 := ⟨rfl, rfl⟩

section
variable [Who]

/-- `getpid` with TinyGo's six registers, on the main thread in a started OS state: the process
id as an `i64`, the state unchanged, no event. -/
example (fty : FnTy) (cfg : SemCfg) (o : Orc) (s : St)
    (hm : Sys.mainOnly ‹Who› = true) (hst : s.os.started = true)
    (hsrc : cfg.osSource = .oracle) :
    (Intrinsic.exec (.syscall 6 false) (rawReg 39 :: [0, 0, 0, 0, 0, 0].map rawReg) fty cfg :
        M Val).run o s =
      .ret [] (.ok (rawReg (Sys.rawWord (.value s.os.pid))), s) :=
  run_exec_syscall_done (run_raw_quiet hm hst hsrc rfl rfl rfl (run_quietSection_getpid _ o s)
    (fun _ h => by cases h))

/-- `gettid` with TinyGo's six registers, on the main thread in a started OS state: the process
id as an `i64`, the state unchanged, no event. -/
example (fty : FnTy) (cfg : SemCfg) (o : Orc) (s : St)
    (hm : Sys.mainOnly ‹Who› = true) (hst : s.os.started = true)
    (hsrc : cfg.osSource = .oracle) :
    (Intrinsic.exec (.syscall 6 false) (rawReg 186 :: [0, 0, 0, 0, 0, 0].map rawReg) fty cfg :
        M Val).run o s =
      .ret [] (.ok (rawReg (Sys.rawWord (.value s.os.pid))), s) :=
  run_exec_syscall_done (run_raw_quiet hm hst hsrc rfl rfl rfl (run_quietSection_gettid _ o s)
    (fun _ h => by cases h))

end

/-- An address word inside an alive, escaped constant's block, at a state where the layout
invariant holds, no dead block of the running thread's stack holds the word and no parameter
shadow sits on the block, resolves for one byte to the block, at the word's offset. -/
example {t : St} {a : BitVec 64} {b : BlockId} {k : BlockMeta} (hP : t.mem.Placed)
    (hk : t.mem.meta? b = some k) (hc : k.kind = .const) (hl : k.live = .alive)
    (he : k.escaped = true) (hsh : t.shadowsBlk b = false) (hlo : k.addr.toNat ≤ a.toNat)
    (hhi : a.toNat + 1 ≤ k.addr.toNat + k.size)
    (hdead : ∀ b' k', t.mem.meta? b' = some k' → k'.live = .dead →
      HeapView.ownStack t.mem b' = true →
        ¬ (k'.addr.toNat ≤ a.toNat ∧ a.toNat < k'.addr.toNat + k'.size)) :
    RawResolves t t a.toNat 1 ⟨b, a - k.addr, []⟩ :=
  RawResolves.of_block hP hk hl he hk he (by simp [StG.exposureStands, hc]) hsh hlo
    Nat.one_pos hhi hdead

end LLVM2Lean.IR.Own.Tests.SysRaw
