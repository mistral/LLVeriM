import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.CallKept.Heap
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.Guarded
import Std.Tactic.Do

/-!
# B2 `str_len`: `strlen`

```c
unsigned long str_len(const char *s) {
  unsigned long n = 0;
  while (s[n] != 0) n++;
  return n;
}
```

`clang -O1 -fno-builtin` (`bench/b2/ll/str_len.O1.ll`; `-O2` gives the same body). Without
`-fno-builtin`, `-O1` recognises the idiom and the body becomes a call to the library `strlen`
(`LoopIdiomRecognize`), which is not code to verify. Clang's default `-O1` infers `nofree readonly
captures(none)` on `%s` and `nofree norecurse nosync memory(argmem: read)` on the function:
entering gives `%s` a root (`arg id 0 .none`, `rootVals`) above the roots the caller's pointer
carries, and pushes an activation that reads through `%s` only, so each load's effect check is the
access policy's `read` request, which the activation and the caller let pass unchanged (`ArgPassR`).

**Contract** (`str_len_rel`): for `s` pointing to the bytes `xs ++ [0]` (`IntArr` at width 8),
`xs` without a zero byte, from a caller state with a well-formed memory (`Mem.Wf`) where `str_len`
is not active (its `norecurse`) and whose activations let a read through `s` pass
(`StG.CallerPasses s false`; `s` may carry the caller's roots), the call returns `|xs|` and gives
the caller its stack, blocks and contents back (`St.KeptR`); total, no UB. As the precondition
allows a block that ends at the terminator, no run reads past it. `str_len_spec` is its corollary
for a caller whose activations restrict nothing.

**Proof, over owned memory** (local triples through `stL`, `llvm_lvcgen` block by block, no
whole-state proof underneath). The string and its terminator are a guarded byte string (`ownArrG`,
`ownBytesG`, at any permission: a reader's share; its read guards read off a snapshot `m₀` whose
guards the caller's state keeps).

- **`str_len_call_bytes`**: the call, entered with roots (`Spec.enterFnR`, lifted by
  `ltripleL_enterFn`), the body under the callee's own activation
  (`ltripleL_checkInstEffect_load_policed`, `ltripleL_loadInt8G_ownArr`),
  the `ret`'s frame pop (`ltripleL_popFrame_kept`), over the string's stored bytes, whatever they
  are, read as the string (`ReadsI8`);
- **`str_len_call`**, **`str_len_spec_local`**: its corollaries over data bytes; **`str_len_heap`**:
  the contract through the heap lens, as a thread's callee;
- **the whole-state statements** (`str_len_rel`, `str_len_spec`), from `str_len_call_bytes`, with
  `Mem.Wf` at the call (`IR/Own/Bridge.lean`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.StrLen

open MProp

ll_def lenMod "; ModuleID = 'str_len.c'
source_filename = \"str_len.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i64 @str_len(ptr nofree noundef readonly captures(none) %s) local_unnamed_addr #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.cond, %entry
  %n.0 = phi i64 [ 0, %entry ], [ %inc, %while.cond ]
  %arrayidx = getelementptr inbounds nuw i8, ptr %s, i64 %n.0
  %0 = load i8, ptr %arrayidx, align 1, !tbaa !9
  %cmp.not = icmp eq i8 %0, 0
  %inc = add i64 %n.0, 1
  br i1 %cmp.not, label %while.end, label %while.cond, !llvm.loop !10

while.end:                                        ; preds = %while.cond
  ret i64 %n.0
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-builtins\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"Homebrew clang version 23.1.3\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!7, !7, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!\"llvm.loop.mustprogress\"}
!12 = !{!\"llvm.loop.unroll.disable\"}
"

section
variable [Who]

/-- The string's bytes with the terminator. -/
abbrev Str (xs : List (BitVec 8)) : List (BitVec 8) := xs ++ [0#8]

/-- The activations the entry prunes the argument's roots over (`rootArgs`): the new one above
the caller's. -/
abbrev acts (s₀ : St) : List Act := (lenMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- `%s` inside the call entered from `s₀` (`rootVals`): the caller's `p`, its roots pruned
(`Ptr.pruneRoots`), under the root of parameter 0 of the new activation (`captures(none)` keeps
nothing, `.none`). -/
abbrev ar (s₀ : St) (p : Ptr) : Ptr :=
  { p.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (p.pruneRoots (acts s₀)).tags }


def μ (L : Nat) : Label × Env → Nat
  | (0, _) => L + 3
  | (1, ρ) => L + 2 - Val.natD (ρ.getD 1 .unit)
  | _ => 0

/-- The postcondition: the length, the string, the caller's stack, blocks and contents. -/
abbrev Post (s₀ : St) (p : Ptr) (xs : List (BitVec 8)) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
    IntArr s.mem 8 1 1 p (Str xs) ∧ St.KeptR s₀ s

end

section
variable {w : Who}

theorem rootVals_eq (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals {} lenMod.f0 {} [.ptr (.val p)] s₀ = [.ptr (.val (ar s₀ p))] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep, acts]

end

section
variable {w : Who}

/-- The byte at `i` is the terminator exactly at `|xs|`. -/
theorem str_zero (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8) (i : Nat)
    (hi : i < (Str xs).length) : (Str xs)[i] = 0#8 ↔ i = xs.length := by
  constructor
  · intro h
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · rw [List.getElem_append_left hlt] at h; exact absurd h (hnz _ (List.getElem_mem hlt))
    · simp at hi; omega
  · rintro rfl; simp

end

section
variable {w : Who}

/-- The loaded byte is the terminator exactly at `|xs|`. -/
theorem zero_at (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8) {i : BitVec 64}
    (hi : i.toNat ≤ xs.length) (h : ((Str xs).getD (i.toNat * 1) 0#8 == 0#8) = true) :
    i = BitVec.ofNat 64 xs.length := by
  have hi' : i.toNat < (Str xs).length := by
    simp only [BenchProofs.B2.StrLen.Str, List.length_append, List.length_singleton]; omega
  rw [Nat.mul_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    beq_iff_eq, str_zero xs hnz _ hi'] at h
  apply BitVec.eq_of_toNat_eq; simp; omega


end

/-! ## The call, entered with roots, under the callee's own activation

Clang's `-O1` gives `str_len` `memory(argmem: read)` and `%s` `nofree readonly captures(none)`:
entering roots `%s` (`ar s₀ p`) and pushes an activation that reads through it only, so the fast
path is off and each load's effect check is the access policy's `read` request
(`ltripleL_checkInstEffect_load_policed`), which the activation and the caller let pass unchanged
(`ArgPassR`, `polRead_of_passesPtr`). -/

section
variable [Who]

/-- **What every block keeps inside the call from `s₀`**: the state inside the call, unchanged
(`InCallKept`: the caller's stack, blocks and bytes, the new frame owning no block), the reads
through `%s` passing the activations (`ArgPassR`), its stored bytes `bs` read as the string
(`ReadsI8`). The string's guards are the resource's (`ownArrG`). -/
structure InvR (s₀ : St) (p : Ptr) (bs : List Byte) (xs : List (BitVec 8)) (s : St) : Prop where
  inK : InCallKept 0 s₀ s
  pass : ArgPassR 0 false (ar s₀ p) s
  bytes : ReadsI8 (globOf s.mem) (ar s₀ p) bs (Str xs)

/-- The cut map inside the call. -/
def cutR (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 8)) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvR s₀ p bs xs s ∧
      ownArrG m₀ (ar s₀ p) π .read bs r
  | (1, ρ), _, s, _, r => (∃ i : BitVec 64, ρ = #[.ptr (.val (ar s₀ p)), .int 64 (.val i)] ∧
      i.toNat ≤ xs.length) ∧ InvR s₀ p bs xs s ∧ ownArrG m₀ (ar s₀ p) π .read bs r
  | (2, ρ), _, s, _, r => (∃ g x c d, ρ = #[.ptr (.val (ar s₀ p)),
      .int 64 (.val (BitVec.ofNat 64 xs.length)), g, x, c, d]) ∧ InvR s₀ p bs xs s ∧
      ownArrG m₀ (ar s₀ p) π .read bs r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem InvR.kept {s₀ : St} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)} {s : St}
    (h : InvR s₀ p bs xs s) : GuardsKept s₀.mem s.mem :=
  .of_blocks (by simp only [globOf, h.inK.blocks])

/-- Room to byte `i ≤ |xs|` of the string (`getelementptr`), from its guards. -/
theorem InvR.room' {s₀ : St} {m₀ : Mem} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)}
    {s : St} {acc : Mem.Access} {i : BitVec 64} (h : InvR s₀ p bs xs s)
    (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 8 (ar s₀ p) 1 bs.length acc)
    (hi : i.toNat ≤ xs.length) : Room s.mem (ar s₀ p) (i.toNat * (Ty.int 8).allocSize) :=
  (hK₀.trans h.kept).room (hA.room (by
    rw [LLVM2Lean.IR.Logic.allocSize_i8, h.bytes.1, show (Ty.int 8).storeSize = 1 from rfl]
    simp only [StrLen.Str, List.length_append, List.length_singleton]; omega))

theorem InvR.reads {s₀ : St} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)} {s : St}
    (h : InvR s₀ p bs xs s)
    (k : Nat) : PolRead s ((ar s₀ p).add k) (Ty.int 8).storeSize :=
  polRead_of_passesPtr _ (h.pass.passesPtr rfl rfl)

theorem InvR.top {s₀ : St} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)} {s : St}
    (h : InvR s₀ p bs xs s) :
    TopFrameEmpty s.mem := h.inK.frame

/-- **`str_len`'s body inside the call from `s₀`**, under its own `memory(argmem: read)`
activation, over the string's stored bytes `bs` owned at `π`, total: it returns `|xs|`, gives the
bytes back and the caller its state (`St.KeptR s₀`); no UB. -/
theorem str_len_body_rooted (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr)
    (π : Perm) (bs : List Byte) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hL : xs.length < 2 ^ 62) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} lenMod call 0 lenMod.f0) (0, #[.ptr (.val (ar s₀ p))]))
      (fun _ s _ r => InvR s₀ p bs xs s ∧ ownArrG m₀ (ar s₀ p) π .read bs r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownArrG m₀ (ar s₀ p) π .read bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutR s₀ m₀ p π bs xs) (μ xs.length) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutR] using InvR.top
    vcs_eq 1
    simp [μ, Env.jump]
  | 1 =>
    llvm_lvcgen [cutR, Val.ptr.injEq, PPtr.val.injEq, exists_eq_left']
      specs [ltripleL_checkInstEffect_load_policed (Φ := InvR s₀ p bs xs),
        ltripleL_loadInt8G_ownArr (π := π) (InvR s₀ p bs xs) (fun _ h => hK₀.trans h.kept)
          (fun _ h => h.bytes)]
      using InvR.room', InvR.reads, InvR.top
    vcs_eq 3
    · simp [μ]; omega
    · have hw := zero_at xs hnz (by assumption) (by assumption)
      subst hw
      env_eq
    · simp [μ, Env.jump]; omega
  | 2 =>
    llvm_lvcgen [cutR] specs [ltripleL_popFrame_kept s₀ (InvR s₀ p bs xs) (fun _ h => h.inK)]
      using InvR.top
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The entry, run from the caller state `s₀`: `%s` rooted (`ar s₀ p`), inside the call. -/
theorem enter_invR (p : Ptr) (bs : List Byte) (xs : List (BitVec 8)) (s₀ : St)
    (hc : s₀.CallerPasses p false)
    (hR : ReadsI8 (globOf s₀.mem) p bs (Str xs)) (hb : p.blk ≠ 0)
    (hroot : rootsNeeded {} lenMod.f0 {} [.ptr (.val p)] = true) :
    InvR s₀ p bs xs (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2 := by
  have he := EnteredR.enter (f := 0) s₀ hroot
  have hm : (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct :
      (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    ArgPassR.ofEntered he hc (fun _ h => List.mem_cons_of_mem _ h) rfl rfl (by root_simp [hb]),
    hR.congr (by simp only [globOf, hm])⟩

/-- **`str_len` over the string's stored bytes**, total correctness, at default `-O1`: from a
caller state `s₀` where `str_len` is not active (`norecurse`) and whose activations let a read
through `p` pass (`StG.CallerPasses p false`; `p` may carry roots), with the bytes `bs` stored there
owned at `π` with their read guards (`ownArrG`, read off a snapshot `m₀` whose guards the caller's
state keeps) and read as the string `xs`
(no zero byte) and its terminator (`ReadsI8`: data bytes, or the fragments of a stored pointer read
as their address bytes), the call returns `|xs|`, gives the bytes back and the caller its stack,
blocks and bytes (`St.KeptR`); no run has UB or diverges. Any other owned memory passes the call
(the frame rule). -/
theorem str_len_call_bytes (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (hL : xs.length < 2 ^ 62) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧ GuardsKept m₀ s.mem ∧
        ReadsI8 (globOf s.mem) p bs (Str xs)) ∧ ownArrG m₀ p π .read bs r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownArrG m₀ p π .read bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn lenMod.get_f0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar s₀ p))] ∧ (InvR s₀ p bs xs s ∧ GuardsKept m₀ s₀.mem) ∧
        ownArrG m₀ p π .read bs r)
    ((ltripleL_enterFn {} lenMod 0 [.ptr (.val p)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvR s₀ p bs xs s ∧
        GuardsKept m₀ s₀.mem)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownArrG m₀ p π .read bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : p.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} lenMod.f0 {} [.ptr (.val p)] = true := by root_simp [hb]
    refine (Spec.enterFnR lenMod.get_f0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb s]
    · exact ⟨enter_invR p bs xs s hc hR hb hroot, hK⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hK₀ => ?_
    exact ((str_len_body_rooted s₀ m₀ hK₀ p π bs xs hnz hL _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ => ⟨hI, hr.1.retag_one rfl rfl, hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, hr.1.retag_one rfl rfl, hr.2⟩

/-- **`str_len`, total correctness, at default `-O1`, from any caller that lets it read `p`, over
owned memory**: `str_len_call_bytes` with the string's data bytes (`ownBytesG`), which read as the
string. From a caller state `s₀` where `str_len` is not active and whose activations let a read
through `p` pass, with the string `xs` (no zero byte) and its terminator owned at `π` with their
read guards (read off a snapshot `m₀` whose guards the caller's state keeps), the call returns
`|xs|`, gives the string back and the caller its stack, blocks and bytes (`St.KeptR`); no run has
UB or diverges. -/
theorem str_len_call (p : Ptr) (π : Perm) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hL : xs.length < 2 ^ 62) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧ GuardsKept m₀ s.mem) ∧
        ownBytesG m₀ p π .read (Str xs) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownBytesG m₀ p π .read (Str xs) r)
      (fun _ _ _ _ => False) DivPost.total :=
  (str_len_call_bytes p π (intBytes 8 (Str xs)) xs hnz hL tys m₀ s₀).conseq
    (fun _ _ _ _ ⟨⟨hs, hna, hc, hK⟩, hok, hr⟩ =>
      ⟨⟨hs, hna, hc, hK, readsI8_intBytes _ _ _ (by
        have := hok.lt; simp only [show (Ty.int 8).storeSize = 1 from rfl] at this; omega)⟩,
        by rw [length_intBytes8]; exact hok, hr⟩)
    (fun _ _ _ _ _ ⟨hv, hok, hr⟩ => ⟨hv, by rw [length_intBytes8] at hok; exact hok, hr⟩)
    (fun _ _ _ _ h => h)

/-- **`str_len` from a caller whose activations restrict nothing, over owned memory**
(`str_len_call` with `StG.CallerPasses.of_untaggedFree`), as `str_len_spec`.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem str_len_spec_local (p : Ptr) (hp : p.tags = []) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (hL : xs.length < 2 ^ 62) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧ GuardsKept m₀ s.mem) ∧ ownBytesG m₀ p π .read (Str xs) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownBytesG m₀ p π .read (Str xs) r)
      (fun _ _ _ _ => False) DivPost.total :=
  (str_len_call p π xs hnz hL tys m₀ s₀).pre
    fun _ _ _ _ ⟨⟨hs, hna, ⟨hu, hids, hen⟩, hK⟩, hr⟩ =>
    ⟨⟨hs, hna, .of_untaggedFree hu hids hp false (StG.errnoAt_of_none hen), hK⟩, hr⟩

/-- **`str_len` as a thread's callee, over the heap** (`Module.call_rule_heap_of_stL`): the
contract through the heap lens `heapL`, with the joint invariant of the heap and the thread's stack
(`HJ`) and the string's access guard on the heap, which the call keeps (`callStableH_accessOK`). -/
theorem str_len_heap (p : Ptr) (π : Perm) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hL : xs.length < 2 ^ 62) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple heapL (Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (((s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧
          GuardsKept m₀ s.mem) ∧ ownBytesG m₀ p π .read (Str xs) r) ∧
        HJ (heapL.get s) (stackL.get s)) ∧
        AccessOK ((hglobOf (heapL.get s)).toGlob {}) p (Str xs).length 1 .read)
      (fun v _ s _ r => (((v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
          St.KeptR s₀ s) ∧ ownBytesG m₀ p π .read (Str xs) r) ∧ HJ (heapL.get s) (stackL.get s)) ∧
        AccessOK ((hglobOf (heapL.get s)).toGlob {}) p (Str xs).length 1 .read)
      (fun _ s _ _ => False ∧ HJ (heapL.get s) (stackL.get s)) DivPost.total :=
  Module.call_rule_heap_of_stL (CallKept.callStableH_accessOK p _ 1 .read)
    (str_len_call p π xs hnz hL tys m₀ s₀)

/-! ## The whole-state statements, from the native contract

`str_len_rel` asks the string as loads see it (`IntArr`); `str_len_call_bytes` owns the bytes
stored there, read as the string (`ReadsI8`), with their read guards. `IntArr` gives all of it: the
stored bytes, which read as the string whatever they are (`own_storedBytes_of_intArr`), the block
alive, the read guards and room of the range (`intsOK_of_intArr`), read off the caller's own state
(the snapshot is `s₀.mem`, so `GuardsKept` holds by reflexivity). The return gives `IntArr` back from
the caller's, by the kept blocks and contents (`St.KeptR`). The one added hypothesis is `Mem.Wf` at
the call: a local triple says nothing of a memory outside the invariant. `llvm_from_native` finds
each of these facts. `str_len_call`, over data bytes (`ownBytes`), is narrower: it excludes a string
stored as the fragments of a pointer, which `IntArr` reads as its address bytes. -/

/-- **`str_len`, total correctness, at default `-O1`, from any caller that lets it read `p`**: on a
string `p` (which may carry roots) of the bytes `xs` (no zero byte) and its terminator, from a
caller state `s₀` with a well-formed memory where `str_len` is not active (`norecurse`) and whose
activations let a read through `p` pass (`StG.CallerPasses p false`), the call returns `|xs|`; the
string is unchanged and the caller gets its stack, blocks and contents back (`St.KeptR`); no run has
UB or diverges. From `str_len_call_bytes`.

Scope: the module has only this function; any argument types, no call-site attribute. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem str_len_rel (p : Ptr) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hL : xs.length < 2 ^ 62) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧ IntArr s.mem 8 1 1 p (Str xs) ∧
      s.mem.Wf ∧ NoArgFrag (storedBytes s.mem p (Str xs).length)⦄
      Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩
    ⦃Post s₀ p xs; ET⦄ := by
  llvm_from_native fun bs => str_len_call_bytes p Perm.full bs xs hnz hL tys s₀.mem s₀
    using (by simp [StrLen.Str] : 0 < (Str xs).length)

/-- **`str_len` from a caller whose activations restrict nothing** (`str_len_rel` with
`StG.CallerPasses.of_untaggedFree`): from a caller state `s₀` with a well-formed memory where
`str_len` is not active, whose activations restrict no access based on none of their parameters
(`StG.untaggedFree`) and whose activation ids are fresh (`StG.IdsBelow`), on a string `p` carrying
no root, as `str_len_rel`. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem str_len_spec (p : Ptr) (hp : p.tags = []) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (hL : xs.length < 2 ^ 62) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧ IntArr s.mem 8 1 1 p (Str xs) ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem p (Str xs).length)⦄
      Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
      IntArr s.mem 8 1 1 p (Str xs) ∧ St.KeptR s₀ s; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, hA, hW, hf⟩ => (str_len_rel p xs hnz hL tys s₀).le_wp o s h
    ⟨hs, hna, .of_untaggedFree hu hids hp false (StG.errnoAt_of_none hen), hA, hW, hf⟩⟩

end

end BenchProofs.B2.StrLen
