import LLVM2Lean.IR.Own.SysRaw

/-!
# The raw entry's copies out: `clock_gettime` and `getrandom`

The contracts of the raw entry's calls that copy bytes out to the caller, as local triples through
the pair of the memory and the OS state (`stOsL`), beside the POSIX entry's
(`IR/Own/Sys/Misc.lean`), whose resources and section runs they follow. Both calls write a buffer
of the caller's, so the intrinsic carries the `~{memory}` clobber (`Intrinsic.syscall n true`),
without which their decoding is UB (`Sys.buffered`).

* **The copy-out** (`Sys.rawCopyOut`, `copy_to_user`), as `llvm.memcpy` writes its destination:
  the address word resolved by exposure (`RawResolves`, `run_resolveP_raw`), the write checked
  against the activations' limits (`checkEffect`), one `[n x i8]` store, the C library's
  (`Libc.storeBytes`). Owned cells whatever they hold (`ownOut`) become the bytes copied
  (`ltripleO_rawCopyOut_own`); a copy into the front of a larger area leaves it `ownFilled`
  (`ltripleO_rawCopyOut_prefix`), the address word resolving alike for fewer bytes
  (`RawResolves.mono`).
* **A copying phase** (`Sys.rawCopying`): for these calls the quiet sections stop at once
  (`Sys.copies`), and one section with both copies (`Sys.rawSection`) ends the call.
* **`clock_gettime`** (number 228) of a clock whose readings the state does not keep
  (`ltripleO_raw_clock_gettime`): the register of `0`, the reading copied out as a
  `__kernel_timespec`.
* **`getrandom`** (number 318) with valid flags (`ltripleO_raw_getrandom`): the register of the
  number of random bytes the environment gives, at most the length asked, copied out; or the
  register of an error, the area unchanged. No `errno`: the raw entry returns the error number
  negated.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## An address word, for fewer bytes -/

/-- **An address word that resolves for `n` bytes resolves alike for `k ≤ n`**: the range check of
a pointer without provenance (`Mem.noprovAccess`) passes for fewer bytes, and the rest of the
resolution does not read the size. -/
theorem RawResolves.mono {s₀ t : St} {a n k : Nat} {q : Ptr} (h : RawResolves s₀ t a n q)
    (hk : k ≤ n) : RawResolves s₀ t a k q := by
  obtain ⟨h₁, h₂⟩ := h
  unfold RawResolves
  generalize rawPtr s₀ a = p at h₁ h₂ ⊢
  cases p with
  | noprov x r sl st =>
    by_cases ho : 2 ^ 64 < x.toNat + n
    · exfalso
      by_cases hx : x = 0#64 <;> simp [PPtr.resolveIn, Mem.noprovAccess, ho, hx, Nat.mod_one] at h₂
    · have he : Mem.noprovAccess x k 1 = Mem.noprovAccess x n 1 := by
        simp only [Mem.noprovAccess, ho, show ¬ 2 ^ 64 < x.toNat + k by omega]
      have e₁ : (PPtr.noprov x r sl st).unexposedIn t k 1 =
          (PPtr.noprov x r sl st).unexposedIn t n 1 := by
        simp only [PPtr.unexposedIn, he]
      have e₂ : (PPtr.noprov x r sl st).resolveIn t k 1 =
          (PPtr.noprov x r sl st).resolveIn t n 1 := by
        simp only [PPtr.resolveIn, he]
      rw [e₁, e₂]
      exact ⟨h₁, h₂⟩
  | val _ => exact ⟨h₁, h₂⟩
  | poison => exact ⟨h₁, h₂⟩

/-! ## The copy-out -/

section Copy
variable {w : Who}

/-- The raw entry's copy-out (`Sys.rawCopyOut`) keeps the OS state. -/
theorem keepsOs_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes StG.os (Sys.rawCopyOut bulk p bs : M Unit) := by
  unfold Sys.rawCopyOut; keepsOs

/-- **The effect check of a write every live activation lets pass** (`StG.passesPtr`), its
offsets discarded: the state unchanged, no event (`checkEffect_passesPtr_run`). -/
theorem run_discard_checkEffect {q : Ptr} (n : Nat) {o : Orc} {s : St}
    (hp : s.passesPtr q true = true) :
    (discard (checkEffect (.val q) n true) : M Unit).run o s = .ret [] (.ok (), s) := by
  simp only [discard, LawfulFunctor.map_const, Function.comp_apply, map_eq_pure_bind]
  rw [run_bind_ok (checkEffect_passesPtr_run n true o s hp), T.prepend_nil]
  rfl

/-- **The raw entry's copy-out into owned cells** (`Sys.rawCopyOut`, `copy_to_user`), through the
memory: address word `a`, made a pointer at the call's state `s₀`, resolving for the `|bs|` bytes
to `q` at the copy's state `t` (`RawResolves`); the `|bs|` cells at `q` owned in full whatever they
hold (`ownOut`), the area writable (`AccessOK`) and its write let through by the live activations
(`StG.passesPtr`), the interpreter's cap `bulk` allowing `|bs|` bytes; after, the cells hold `bs`
(`ownBytes`); only the memory changes, its global part kept; any framed `F` kept; no error. No byte
is not covered: the copy then touches nothing. -/
theorem ltripleL_rawCopyOut_own (bulk : Option Nat) {s₀ t : St} {a : Nat} {q : Ptr}
    (bs : List UInt8) (f : BlockId × Nat → Option Byte) (hn : bs ≠ [])
    (hbulk : bulk.any (· < bs.length) = false) (hR : RawResolves s₀ t a bs.length q)
    (hW : AccessOK (globOf t.mem) q bs.length 1 .write) (hp : t.passesPtr q true = true)
    (F : LProp) :
    LTriple stL (Sys.rawCopyOut bulk (Sys.rawPointer s₀ a) bs : M Unit)
      (fun _ s _ r => s = t ∧ (ownOut q bs.length f ∗ F) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (ownBytes q Perm.full (bvBytes bs) ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have he : bs.isEmpty = false := by
    cases bs with
    | nil => exact absurd rfl hn
    | cons _ _ => rfl
  have hst := ltripleL_storeBytes_own (w := w) q (bvBytes bs) f
    (fun s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun s hs => by
      show AccessOK (globOf s.mem) q (bvBytes bs).length 1 .write
      rw [hs.2, length_bvBytes]; exact hW)
    (fun s m hs hg => ⟨by
      unfold MemOnly at hs ⊢; show t.setMem m = s.setMem m; rw [← hs.1]; rfl, hg.trans hs.2⟩)
    F (fun _ _ _ _ => False) DivPost.total
  rw [cBytes_bvBytes, length_bvBytes] at hst
  unfold Sys.rawCopyOut
  simp only [he, Bool.false_eq_true, ↓reduceIte, Sys.rawPointer, Val.asPtr_ptr, pure_bind, hbulk]
  refine ltripleL_keepSt (.val q) (fun o => run_resolveP_raw hR o) ?_
  try dsimp only
  refine ltripleL_keepSt () (fun o => run_discard_checkEffect bs.length hp) ?_
  try dsimp only
  exact hst.pre fun _ s _ r ⟨hs, hr⟩ => by subst hs; exact ⟨⟨MemOnly.refl _, rfl⟩, hr⟩

/-- **The raw entry's copy-out into owned cells, through the pair** (`ltripleL_rawCopyOut_own`
lifted by `LTriple.withOs`), beside any owned assertion `G` of either side. -/
theorem ltripleO_rawCopyOut_own (bulk : Option Nat) {s₀ t : St} {a : Nat} {q : Ptr}
    (bs : List UInt8) (f : BlockId × Nat → Option Byte) (hn : bs ≠ [])
    (hbulk : bulk.any (· < bs.length) = false) (hR : RawResolves s₀ t a bs.length q)
    (hW : AccessOK (globOf t.mem) q bs.length 1 .write) (hp : t.passesPtr q true = true)
    (G : OProp) :
    LTriple stOsL (Sys.rawCopyOut bulk (Sys.rawPointer s₀ a) bs : M Unit)
      (fun _ s _ r => s = t ∧ (G ∗ (ownOut q bs.length f).inl) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (G ∗ (ownBytes q Perm.full (bvBytes bs)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.frame G (LTriple.withOs (keepsOs_rawCopyOut bulk _ _)
    (ltripleL_rawCopyOut_own bulk bs f hn hbulk hR hW hp emp))).conseq ?_ ?_ ?_
  · rintro _ s _ r ⟨hs, x, _, hj, hG, c, hc, rfl⟩
    exact ⟨x, _, hj, hG, c, ⟨hs, by rw [MProp.sep_emp]; exact hc⟩, rfl⟩
  · rintro _ _ s _ r ⟨x, _, hj, hG, c, ⟨hK, hc⟩, rfl⟩
    rw [MProp.sep_emp] at hc
    exact ⟨hK, x, _, hj, hG, c, hc, rfl⟩
  · rintro _ _ _ r ⟨_, _, _, _, _, hf, _⟩
    exact hf

/-- **The raw entry's copy-out into the front of an owned area**, through the pair: the `L` cells
from `q` owned in full (`ownOut`), address word `a` resolving for the `L` bytes to `q`
(`RawResolves`, so for fewer: `RawResolves.mono`), the area writable, its write let through, the
interpreter's cap allowing `L` bytes; `|bs| ≤ L` bytes copied out leave the area `ownFilled`; only
the memory changes, its global part kept; no error. -/
theorem ltripleO_rawCopyOut_prefix (bulk : Option Nat) {s₀ t : St} {a : Nat} {q : Ptr} (L : Nat)
    (bs : List UInt8) (f : BlockId × Nat → Option Byte) (hle : bs.length ≤ L)
    (hbulk : bulk.any (· < L) = false) (hR : RawResolves s₀ t a L q)
    (hW : AccessOK (globOf t.mem) q L 1 .write) (hp : t.passesPtr q true = true) (G : OProp) :
    LTriple stOsL (Sys.rawCopyOut bulk (Sys.rawPointer s₀ a) bs : M Unit)
      (fun _ s _ r => s = t ∧ (G ∗ (ownOut q L f).inl) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (G ∗ (ownFilled q L (bvBytes bs) f).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  by_cases hn : bs = []
  · subst hn
    rw [show ownFilled q L (bvBytes []) f = ownOut q L f by simp [ownFilled, bvBytes]]
    exact ltripleO_of_run (fun s => s = t)
      (fun _ s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
      (fun o s hs => ⟨(), s, rfl, rfl, rfl, by subst hs; exact ⟨MemOnly.refl _, rfl⟩⟩) _ _ _
  · have hsplit : ownOut q L f = (ownOut q bs.length f ∗ outRest q L bs.length f) :=
      ownOut_split_sub rfl (Nat.le_refl _) (by omega) f
    have hac : ∀ X Y Z : OProp, (X ∗ (Y ∗ Z)) = ((X ∗ Z) ∗ Y) := fun _ _ _ => by ac_rfl
    have hb : bvBytes bs ≠ [] := by simpa [bvBytes] using hn
    rw [show ownFilled q L (bvBytes bs) f =
        (ownBytes q Perm.full (bvBytes bs) ∗ outRest q L bs.length f) by
      simp [ownFilled, hb], hsplit, MProp.inl_sep, MProp.inl_sep, hac, hac]
    refine ltripleO_rawCopyOut_own bulk bs f hn ?_ (hR.mono hle) (AccessOK.of_le hW hle) hp _
    cases h : bulk <;> simp_all <;> omega

end Copy

/-! ## `clock_gettime` -/

/-- **`clock_gettime`'s row** of the kernel's table on the raw entry's words (number 228), for a
clock id below `2 ^ 31`: the record at address word `x`. -/
theorem call_clock_raw (ptr : Nat → Val) {c : Nat} (x : Nat) (hc : c < 2 ^ 31) :
    OS.Linux.Table.call ptr 228 [c, x] = some (.clock_gettime c (ptr x)) := by
  have h : OS.Linux.Table.call ptr 228 [c, x] =
      some (.clock_gettime (OS.Linux.signed32 c) (ptr x)) := rfl
  rw [h, OS.Linux.signed32, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
  simp only [hc, ↓reduceIte]
  congr 2
  omega

section Clock
variable {w : Who}

/-- **The section of `clock_gettime` at the raw entry**, on a clock whose readings the state does
not keep (`run_runSection_clock`): the environment's answer `n`, the reading, copied out to `buf`
by the raw entry's copy (`Sys.rawCopyOut`), then `0`; the OS state unchanged, no event. -/
theorem run_rawSection_clock (cfg : SemCfg) {c : Nat} (buf : Val)
    (ha : OS.Linux.Time.answered c = true) (hmo : OS.Linux.Time.monotone c = false) (o : Orc)
    (s : St) (hsrc : cfg.osSource = .oracle) :
    (Sys.rawSection cfg (.clock_gettime c buf) : M Sys.Ret).run o s =
      (chooseEnv >>= fun n => Sys.rawCopyOut cfg.bulkLimit buf (OS.Linux.Time.timespecBytes n) >>=
        fun _ => pure (Sys.Ret.done (.value 0)) : M Sys.Ret).run o s := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : ∀ t : St, t.setOs t.os = t := fun t => by cases t; rfl
  simp [Sys.rawSection, Sys.retOf, OS.OSOps.run, Sys.rawOps, hreq, osReqPlain,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Time.clock_gettime, ha,
    OS.Linux.Time.earliest, hmo, OS.Linux.Time.record, OS.OSOps.lockAll, OS.OSOps.peekAll,
    OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll, Sys.answer, Sys.src, hsrc, Sys.draw,
    Sys.need, Sys.answerOf, chooseEnvs, SemM.run_bind, OS.Spec.writes, OS.State.bumpAll, run_choose,
    hos]

/-- **`clock_gettime` through the raw entry, run**, on such a clock, on the main thread in a
started OS state: the environment's answer `k`, the reading, copied out to address word `a` made a
pointer at the call's state, then the register of `0`. -/
theorem run_raw_clock {n : Nat} {fty : FnTy} {cfg : SemCfg} {clk a : BitVec 64}
    (ha : OS.Linux.Time.answered clk.toNat = true)
    (hmo : OS.Linux.Time.monotone clk.toNat = false) (o : Orc) (s : St)
    (hm : Sys.mainOnly w = true) (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle) :
    (Intrinsic.exec (.syscall n true) (rawReg 228 :: [clk, a].map rawReg) fty cfg :
        M Val).run o s =
      (chooseEnv >>= fun k => Sys.rawCopyOut cfg.bulkLimit (Sys.rawPointer s a.toNat)
        (OS.Linux.Time.timespecBytes k) >>= fun _ =>
        pure (rawReg (Sys.rawWord (.value 0))) : M Val).run o s := by
  have hc : clk.toNat < 2 ^ 31 := by
    simp only [OS.Linux.Time.answered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at ha
    omega
  rw [exec_syscall, run_bind_congr _ (run_raw hm hst hsrc
      (run_rawDecode (nu := 228) (ws := [clk, a]) (call_clock_raw (Sys.rawPointer s) a.toNat hc)
        rfl)),
    run_bind_congr _ (run_rawWhole_copying _ (run_rawQuiet_copies _ 15 rfl))]
  unfold Sys.rawCopying
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  rw [run_bind_congr _ (run_rawSection_clock _ _ ha hmo o s hsrc)]
  simp only [bind_assoc, pure_bind, rawK]

/-- **`clock_gettime` of a clock whose readings the state does not keep, through the raw entry**
(`ltripleO_call_clock_gettime`): registers `228`, the clock's id `clk` and the record's address
word `a`, with the `~{memory}` clobber, on the main thread in a started OS state; an answered clock
that may go back (`answered`, not `monotone`: the wall clocks and the calling thread's time); the
address word resolving for 16 bytes to `q` at the caller's state `s₀` (`RawResolves`), the record
writable (`hW`) and let through by the live activations (`hpass`), the interpreter's cap allowing
its 16 bytes (`hbulk`). From `s₀` owning the record's 16 cells whatever they hold (`ownOut`), the
call returns the register of `0` and the record holds some reading `k` as a `__kernel_timespec`;
only the memory and the oracle counters change, the memory's global part kept; the OS state
unchanged; any owned `G` passes; no error, no divergence. -/
theorem ltripleO_raw_clock_gettime {n : Nat} {fty : FnTy} {cfg : SemCfg}
    {s₀ : St} {clk a : BitVec 64} {q : Ptr} (hm : Sys.mainOnly w = true)
    (hst : s₀.os.started = true) (hsrc : cfg.osSource = .oracle)
    (ha : OS.Linux.Time.answered clk.toNat = true) (hmo : OS.Linux.Time.monotone clk.toNat = false)
    (hR : RawResolves s₀ s₀ a.toNat 16 q)
    (hW : AccessOK (globOf s₀.mem) q 16 1 .write) (hpass : s₀.passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < 16) = false) (f : BlockId × Nat → Option Byte) (G : OProp) :
    LTriple stOsL
      (Intrinsic.exec (.syscall n true) (rawReg 228 :: [clk, a].map rawReg) fty cfg : M Val)
      (fun _ s _ r => s = s₀ ∧ (G ∗ (ownOut q 16 f).inl) r)
      (fun v _ s _ r => (v = rawReg (Sys.rawWord (.value 0)) ∧ MemTicksOnly s₀ s ∧
        globOf s.mem = globOf s₀.mem) ∧
        ∃ k, (G ∗ (ownBytes q Perm.full (bvBytes (OS.Linux.Time.timespecBytes k))).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.of_run_eq (φ := fun s => s = s₀)
    (y := chooseEnv >>= fun k => Sys.rawCopyOut cfg.bulkLimit (Sys.rawPointer s₀ a.toNat)
      (OS.Linux.Time.timespecBytes k) >>= fun _ => pure (rawReg (Sys.rawWord (.value 0))))
    (fun o s hs => by subst hs; exact run_raw_clock ha hmo o s hm hst hsrc) ?_
  refine LTriple.bind (ltripleO_of_run (x := (chooseEnv : M Nat)) (fun s => s = s₀)
    (fun _ s => s = HasTicks.bump s₀ .env)
    (fun o s hs => ⟨o.get .env (HasTicks.tick s .env), HasTicks.bump s .env, rfl, rfl, rfl,
      by rw [hs]⟩) _ _ _) fun k => ?_
  have hL : (OS.Linux.Time.timespecBytes k).length = 16 := by
    simpa using length_timespecBytes k
  refine LTriple.bind ((ltripleO_rawCopyOut_own cfg.bulkLimit (t := HasTicks.bump s₀ .env) _ f
      (fun h => by rw [h] at hL; exact absurd hL (by decide)) (by rw [hL]; exact hbulk)
      (by rw [hL]; exact hR.congr rfl rfl rfl) (by rw [hL]; exact hW) hpass G).pre
        fun _ s _ r ⟨hs, hr⟩ => ⟨hs, by rw [hL]; exact hr⟩) fun _ => LTriple.ret ?_
  rintro _ s _ r ⟨⟨hM, hg⟩, hr⟩
  exact ⟨⟨rfl, MemTicksOnly.of_bump hM, hg⟩, k, hr⟩

end Clock

/-! ## `getrandom` -/

/-- **`getrandom`'s row** of the kernel's table on the raw entry's words (number 318): the buffer
at address word `x`, `len` bytes, the flags' low 32 bits. -/
theorem call_getrandom_raw (ptr : Nat → Val) (x len fl : Nat) :
    OS.Linux.Table.call ptr 318 [x, len, fl] = some (.getrandom (ptr x) len (fl % 2 ^ 32)) :=
  rfl

/-- **The steps of a valid `getrandom` of `n` bytes into `buf` at the raw entry** (`randomSteps`
with the raw entry's copy-out under the cap `bulk`): the environment's first answer `c`; for an odd
`c`, the failure `errnoOf (c / 2)`; otherwise the bytes of the next `taken (count n) c` answers,
at most `count n` of them, copied out to `buf`, and their number. -/
def rawRandomSteps [Who] (bulk : Option Nat) (buf : Val) (n : Nat) : M Sys.Ret :=
  chooseEnv >>= fun c =>
    if c % 2 = 1 then pure (.done (.error (Sys.errnoOf (c / 2))))
    else chooseEnvs (Sys.taken (OS.Linux.Random.count n) c) >>= fun ns =>
      Sys.rawCopyOut bulk buf ((Sys.bytesOf (Sys.taken (OS.Linux.Random.count n) c) ns).take
        (OS.Linux.Random.count n)) >>= fun _ =>
      pure (.done (.value ((Sys.bytesOf (Sys.taken (OS.Linux.Random.count n) c) ns).take
        (OS.Linux.Random.count n)).length))

section Random
variable {w : Who}

/-- **The section of a `getrandom` with valid flags at the raw entry** runs `rawRandomSteps`
(`run_runSection_getrandom`): the OS state unchanged, no event. -/
theorem run_rawSection_getrandom (cfg : SemCfg) (buf : Val) (n : Nat) {fl : Nat}
    (hv : OS.Linux.Random.valid fl = true) (o : Orc) (s : St)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.rawSection cfg (.getrandom buf n fl) : M Sys.Ret).run o s =
      (rawRandomSteps cfg.bulkLimit buf n).run o s := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : ∀ t : St, t.setOs t.os = t := fun t => by cases t; rfl
  simp only [rawRandomSteps, Sys.rawSection, OS.OSOps.run, Sys.rawOps, hreq, osReqPlain,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Random.getrandom, hv,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    Sys.answer, Sys.src, hsrc, Sys.draw, pure_bind, SemM.run_bind, run_choose]
  by_cases hc : o.env (HasTicks.tick s .env) % 2 = 1
  · simp [hc, Sys.need, Sys.answerOf, chooseEnvs, OS.Spec.writes, OS.State.bumpAll, OS.give,
      SemM.run_bind, hos, Sys.retOf]
  · obtain ⟨ns, t', hns⟩ := OnlyTicks.chooseEnvs
      (Sys.taken (OS.Linux.Random.count n) (o.env (HasTicks.tick s .env))) o
      (HasTicks.bump s .env)
    by_cases hb : OS.Linux.Random.count n = 0 ∨
        Sys.bytesOf (Sys.taken (OS.Linux.Random.count n) (o.env (HasTicks.tick s .env))) ns = []
    · simp [hc, hb, hns, Sys.need, Sys.answerOf, Sys.rawCopyOut, OS.Spec.writes,
        OS.State.bumpAll, SemM.run_bind, hos, Sys.retOf]
    · simp [hc, hb, hns, Sys.need, Sys.answerOf, OS.Spec.writes, OS.State.bumpAll,
        SemM.run_bind, hos, Sys.retOf]
      simp only [map_eq_pure_bind, SemM.run_bind, bind_assoc]
      congr 1
      funext p
      rcases p with ⟨_ | _, _⟩ <;> rfl

/-- **`getrandom` through the raw entry, run**, with valid flags, on the main thread in a started
OS state: `rawRandomSteps` into address word `a` made a pointer at the call's state, then the
register of its result (`rawK`). -/
theorem run_raw_getrandom {n : Nat} {fty : FnTy} {cfg : SemCfg}
    {a len fl : BitVec 64} (hv : OS.Linux.Random.valid (fl.toNat % 2 ^ 32) = true) (o : Orc)
    (s : St) (hm : Sys.mainOnly w = true) (hst : s.os.started = true)
    (hsrc : cfg.osSource = .oracle) :
    (Intrinsic.exec (.syscall n true) (rawReg 318 :: [a, len, fl].map rawReg) fty cfg :
        M Val).run o s =
      (rawRandomSteps cfg.bulkLimit (Sys.rawPointer s a.toNat) len.toNat >>= rawK).run o s := by
  rw [exec_syscall, run_bind_congr _ (run_raw hm hst hsrc (run_rawDecode (nu := 318)
      (ws := [a, len, fl]) (call_getrandom_raw (Sys.rawPointer s) a.toNat len.toNat fl.toNat)
      rfl)),
    run_bind_congr _ (run_rawWhole_copying _ (run_rawQuiet_copies _ 15 rfl))]
  unfold Sys.rawCopying
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  rw [run_bind_congr _ (run_rawSection_getrandom _ _ _ hv o s hsrc)]
  congr 1
  unfold rawRandomSteps
  simp only [bind_assoc]
  congr 1
  funext c
  split <;> simp only [bind_assoc, pure_bind] <;> rfl

/-- **`getrandom` with valid flags, through the raw entry** (`ltripleO_call_getrandom`): registers
`318`, the buffer's address word `a`, the length `len` and the flags `fl`, with the `~{memory}`
clobber, on the main thread in a started OS state; flags `getrandom` accepts (`valid`); the address
word resolving for `len` bytes to `q` at the caller's state `s₀` (`RawResolves`), the area
writable (`hW`) and let through by the live activations (`hpass`), the interpreter's cap allowing
`len` bytes (`hbulk`). From `s₀` owning the `len` cells from `q` whatever they hold (`ownOut`), the
call returns the register of the number of some random bytes `ys`, at most `len`, which the area's
first cells then hold (`ownFilled`); or it fails (the generator not ready, a signal), returning the
register of the error, the area unchanged. Only the memory and the oracle counters change, the
memory's global part kept; any owned `G` passes; no error, no divergence. -/
theorem ltripleO_raw_getrandom {n : Nat} {fty : FnTy} {cfg : SemCfg}
    {s₀ : St} {a len fl : BitVec 64} {q : Ptr} (hm : Sys.mainOnly w = true)
    (hst : s₀.os.started = true) (hsrc : cfg.osSource = .oracle)
    (hv : OS.Linux.Random.valid (fl.toNat % 2 ^ 32) = true)
    (hR : RawResolves s₀ s₀ a.toNat len.toNat q)
    (hW : AccessOK (globOf s₀.mem) q len.toNat 1 .write) (hpass : s₀.passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < len.toNat) = false) (f : BlockId × Nat → Option Byte)
    (G : OProp) :
    LTriple stOsL
      (Intrinsic.exec (.syscall n true) (rawReg 318 :: [a, len, fl].map rawReg) fty cfg :
        M Val)
      (fun _ s _ r => s = s₀ ∧ (G ∗ (ownOut q len.toNat f).inl) r)
      (fun v _ s _ r => (MemTicksOnly s₀ s ∧ globOf s.mem = globOf s₀.mem) ∧
        ((∃ ys : List (BitVec 8), ys.length ≤ len.toNat ∧
            v = rawReg (Sys.rawWord (.value ys.length)) ∧
            (G ∗ (ownFilled q len.toNat ys f).inl) r) ∨
          (∃ er, v = rawReg (Sys.rawWord (.error er)) ∧ (G ∗ (ownOut q len.toNat f).inl) r)))
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.of_run_eq (φ := fun s => s = s₀)
    (y := rawRandomSteps cfg.bulkLimit (Sys.rawPointer s₀ a.toNat) len.toNat >>= rawK)
    (fun o s hs => by subst hs; exact run_raw_getrandom hv o s hm hst hsrc) ?_
  simp only [rawRandomSteps, bind_assoc]
  refine LTriple.bind (ltripleO_of_run (x := (chooseEnv : M Nat)) (fun s => s = s₀)
    (fun _ s => TicksOnly s₀ s)
    (fun o s hs => ⟨o.get .env (HasTicks.tick s .env), HasTicks.bump s .env, rfl, rfl, rfl,
      by rw [hs]; rfl⟩) _ _ _) fun c => ?_
  by_cases hc2 : c % 2 = 1
  · -- The environment fails: the error's register, the area unchanged.
    simp only [hc2, ↓reduceIte, pure_bind, rawK]
    exact LTriple.ret fun _ s _ r ⟨ht, hr⟩ =>
      ⟨⟨MemTicksOnly.of_ticks ht (MemOnly.refl _), by rw [ht.mem]⟩, Or.inr ⟨_, rfl, hr⟩⟩
  · -- The environment's bytes, copied out.
    simp only [hc2, ↓reduceIte, bind_assoc, pure_bind, rawK]
    refine LTriple.bind (ltripleO_of_run
      (x := (chooseEnvs (Sys.taken (OS.Linux.Random.count len.toNat) c) : M (List Nat)))
      (fun s => TicksOnly s₀ s) (fun _ s => TicksOnly s₀ s) (fun o s hs => ?_) _ _ _)
      fun ns => ?_
    · obtain ⟨x, t', h⟩ := OnlyTicks.chooseEnvs
        (Sys.taken (OS.Linux.Random.count len.toNat) c) o s
      exact ⟨x, s.setTicks t', h, rfl, rfl, by unfold TicksOnly at hs ⊢; rw [← hs]; rfl⟩
    have hle : ((Sys.bytesOf (Sys.taken (OS.Linux.Random.count len.toNat) c) ns).take
        (OS.Linux.Random.count len.toNat)).length ≤ len.toNat := by
      simp only [List.length_take, OS.Linux.Random.count]; omega
    generalize (Sys.bytesOf (Sys.taken (OS.Linux.Random.count len.toNat) c) ns).take
      (OS.Linux.Random.count len.toNat) = bs at hle ⊢
    refine (LTriple.of_state (Q := fun t v _ s _ r =>
        (v = rawReg (Sys.rawWord (.value bs.length)) ∧ MemOnly t s ∧
          globOf s.mem = globOf t.mem) ∧ (G ∗ (ownFilled q len.toNat (bvBytes bs) f).inl) r)
      fun t ht => ?_).conseq (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
    · refine LTriple.bind (ltripleO_rawCopyOut_prefix cfg.bulkLimit len.toNat bs f hle hbulk
        (hR.congr ht.mem (by rw [← ht]; rfl) (by rw [← ht]; rfl)) (by rw [ht.mem]; exact hW)
        (by rw [← ht]; exact hpass) G) fun _ => ?_
      exact LTriple.ret fun _ _ _ _ ⟨hK, hr⟩ => ⟨⟨rfl, hK⟩, hr⟩
    · rintro v _ s _ r ⟨t, ht, ⟨hv', hM, hg⟩, hr⟩
      exact ⟨⟨MemTicksOnly.of_ticks ht hM, by rw [hg, ht.mem]⟩,
        Or.inl ⟨bvBytes bs, by rw [length_bvBytes]; exact hle, by rw [hv', length_bvBytes], hr⟩⟩

end Random

end LLVM2Lean.IR.Own
