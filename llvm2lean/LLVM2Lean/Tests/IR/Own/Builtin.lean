import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.BuiltinStr
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.Concrete

/-!
# A client of the built-in `strlen`, proved at call level

```c
size_t len_of(const char *s) { return strlen(s); }
```

Clang 23.1.5 `-O1` for x86-64 Linux keeps the call to the C library's `strlen`, a built-in of the
semantics (`Libc.Fn.strlen`): `tail call i64 @strlen(ptr noundef nonnull dereferenceable(1) %0)`.
The IR below is Clang's output with the metadata and every string attribute dropped (the
elaborator drops them too).
It infers `memory(argmem: read)` and `norecurse` on `len_of`, `nofree readonly captures(none)` on
its parameter, so the call is entered with roots and `len_of`'s activation judges the built-in's
read of the string (a built-in's accesses count as its caller's; docs: attributes and operand
bundles, "The effect check").

**Contract** (`len_of_call`): from a caller state `s₀` where `len_of` is not active, whose
activations let a read through `p` pass (`StG.CallerPasses`), with the string `xs` (no zero byte)
and its terminator readable at `p` (`RangeOK`) and owned at any permission, the call returns `|xs|`
and gives the caller its stack, blocks and bytes back (`St.KeptR`); no UB, no divergence. No
hypothesis: the built-in's call is proved by its contract (`ltripleL_call_strlen`), whose static
checks are decided on the literal module.

**Proof**: the entry with roots (`Spec.enterFnR`), then the one block walked by `llvm_lvcgen`: the
begin of the call to the declaration (`Spec.beginCall_decl`), the call-site check of the argument
(`noundef nonnull dereferenceable(1)`: `ptrArgsOK_of_range`), the call (`ltripleL_call_strlen`
through `ltripleL_call_keep`), the result's checks, the `ret`'s frame pop.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Builtin

ll_def lenMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local i64 @len_of(ptr nofree noundef readonly captures(none) %0) local_unnamed_addr #0 {
  %2 = tail call i64 @strlen(ptr noundef nonnull dereferenceable(1) %0) #2
  ret i64 %2
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read)
declare i64 @strlen(ptr noundef captures(none)) local_unnamed_addr #1

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read) }
attributes #2 = { nounwind }
"

section
variable [Who]

/-- The string's bytes with the terminator. -/
abbrev Str (xs : List (BitVec 8)) : List (BitVec 8) := xs ++ [0#8]

/-- The activations the entry prunes the argument's roots over: the new one above the caller's. -/
abbrev acts (s₀ : St) : List Act := (lenMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- `%0` inside the call entered from `s₀`: the caller's `p`, its roots pruned, under the root of
parameter 0 of the new activation. -/
abbrev ar (s₀ : St) (p : Ptr) : Ptr :=
  { p.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (p.pruneRoots (acts s₀)).tags }

/-- The call site's function attributes (`#2`). -/
abbrev siteL : FnAttrs := { nounwind := true }

/-- **What the block keeps inside the call from `s₀`**: the state inside the call
(`InCallKept`), the reads through `%0` passing the activations (`ArgPassR`), the string's range
readable, its block alive, its address `ad`. -/
structure InvL (s₀ : St) (p : Ptr) (n : Nat) (ad : BitVec 64) (s : St) : Prop where
  inK : InCallKept 0 s₀ s
  pass : ArgPassR 0 false (ar s₀ p) s
  range : RangeOK (globOf s.mem) p (n + 1)
  live : ∃ k, s.mem.meta? p.blk = some k ∧ k.live = .alive
  addr : s.mem.addrOf p = some ad

/-- The cut map: the one block, from its entry. -/
def cutL (s₀ : St) (p : Ptr) (π : Perm) (xs : List (BitVec 8)) (ad : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvL s₀ p xs.length ad s ∧
      ownBytes (ar s₀ p) π (Str xs) r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem InvL.top {s₀ : St} {p : Ptr} {n : Nat} {ad : BitVec 64} {s : St}
    (h : InvL s₀ p n ad s) : TopFrameEmpty s.mem := h.inK.frame

/-- The call site's check of `%0`: `noundef nonnull dereferenceable(1)` with the declaration's
`noundef`. -/
theorem InvL.ptrArgs {s₀ : St} {p : Ptr} {n : Nat} {ad : BitVec 64} {s : St}
    (h : InvL s₀ p n ad s) (h0 : ad ≠ 0) :
    PtrArgsOK s.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }]
      (ar s₀ p) :=
  ptrArgsOK_of_range (L := n + 1) rfl (Nat.le_add_left 1 n) (h.range.retag rfl rfl) h.live h.addr h0

/-- The built-in's read of the string passes: its range readable, the activations letting it
through (`ArgPassR`). -/
theorem InvL.cStrOK {s₀ : St} {p : Ptr} {n : Nat} {ad : BitVec 64} {s : St}
    (h : InvL s₀ p n ad s) : CStrOK (ar s₀ p) n s :=
  ⟨h.range.retag rfl rfl, h.pass.passesPtr rfl rfl⟩

/-- **The call of `strlen` at `len_of`'s call site**, the caller's facts kept: `ltripleL_call_strlen`
through `ltripleL_call_keep`. -/
theorem strlen_site (s₀ : St) (p : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (ad : BitVec 64) (tys : List Ty) (G : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} lenMod ⟨.decl 0, [.ptr (.val (ar s₀ p))], tys, siteL⟩)
      (fun _ s _ r => InvL s₀ p xs.length ad s ∧ (ownBytes (ar s₀ p) π (Str xs) ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        InvL s₀ p xs.length ad s ∧ (ownBytes (ar s₀ p) π (Str xs) ∗ G) r) QE DivPost.total :=
  ltripleL_call_keep (fun _ h => h.cStrOK) (fun _ _ h hs => hs ▸ h)
    (fun s₁ => ltripleL_call_strlen rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (ar s₀ p) π xs hnz tys s₁) G QE

/-- **`len_of`'s block inside the call from `s₀`**, total: it returns `|xs|` and gives the caller
its state back (`St.KeptR s₀`); no UB. -/
theorem len_of_body (s₀ : St) (p : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (ad : BitVec 64) (h0 : ad ≠ 0) :
    LTriple stL (runBM (fnBody {} lenMod (Module.call {} lenMod) 0 lenMod.f0)
        (0, #[.ptr (.val (ar s₀ p))]))
      (fun _ s _ r => InvL s₀ p xs.length ad s ∧ ownBytes (ar s₀ p) π (Str xs) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownBytes (ar s₀ p) π (Str xs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hP : ∀ s, InvL s₀ p xs.length ad s →
      PtrArgsOK s.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }]
        (ar s₀ p) := fun _ h => h.ptrArgs h0
  refine (LTriple.runBM_total (cutL s₀ p π xs ad) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutL] specs [strlen_site s₀ p π xs hnz ad,
      ltripleL_popFrame_kept s₀ (InvL s₀ p xs.length ad) (fun _ h => h.inK)]
      using InvL.top, hP
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h


theorem rootVals_eq (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals {} lenMod.f0 {} [.ptr (.val p)] s₀ = [.ptr (.val (ar s₀ p))] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep, acts]

/-- The entry, run from the caller state `s₀`: `%0` rooted, inside the call. -/
theorem enter_invL (p : Ptr) (n : Nat) (ad : BitVec 64) (s₀ : St)
    (hc : s₀.CallerPasses p false) (hr : RangeOK (globOf s₀.mem) p (n + 1))
    (hl : ∃ k, s₀.mem.meta? p.blk = some k ∧ k.live = .alive) (had : s₀.mem.addrOf p = some ad)
    (hb : p.blk ≠ 0) (hroot : rootsNeeded {} lenMod.f0 {} [.ptr (.val p)] = true) :
    InvL s₀ p n ad (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2 := by
  have he := EnteredR.enter (f := 0) s₀ hroot
  have hm : (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct :
      (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  have hmeta : ∀ b, (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2.mem.meta? b =
      s₀.mem.meta? b := fun b => by simp only [Mem.meta?, hm]
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    ArgPassR.ofEntered he hc (fun _ h => List.mem_cons_of_mem _ h) rfl rfl (by root_simp [hb]),
    hr.of_blocks hm, by rw [hmeta]; exact hl, by simp only [Mem.addrOf, hmeta]; exact had⟩

/-- **`len_of`, called**, total, at default `-O1`: from a caller state `s₀` where `len_of` is not
active (`norecurse`), whose activations let a read through `p` pass (`StG.CallerPasses p false`;
`p` may carry roots), with the string `xs` (no zero byte) and its terminator readable at `p`
(`RangeOK`) and owned at any permission, the call returns `|xs|` and gives the caller its stack,
blocks and bytes back (`St.KeptR`); no run has UB or diverges. Any other owned memory passes the
call (the frame rule). No hypothesis: the call of the built-in `strlen` inside is proved
(`ltripleL_call_strlen`). -/
theorem len_of_call (p : Ptr) (π : Perm) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧
        RangeOK (globOf s.mem) p (xs.length + 1)) ∧ ownBytes p π (Str xs) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownBytes p π (Str xs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_fact_of_own (fun s => (∃ k, s.mem.meta? p.blk = some k ∧ k.live = .alive) ∧
    s.mem.Wf) (fun _ _ _ hw hj hb _ => ⟨ownBytes_alive hj hb, hw⟩) ?_
  refine ltripleL_pure_of (φ := RangeOK (globOf s₀.mem) p (xs.length + 1) ∧
      (∃ k, s₀.mem.meta? p.blk = some k ∧ k.live = .alive) ∧ s₀.mem.Wf)
    (fun _ s _ _ ⟨⟨⟨hs, _, _, hr⟩, hφ⟩, _⟩ => by subst hs; exact ⟨hr, hφ⟩)
    fun ⟨hr, ⟨k, hk, hkl⟩, hw⟩ => ?_
  have hb : p.blk ≠ 0 := hr.1.1
  have ho : p.off.toNat ≤ k.size := by
    obtain ⟨⟨-, kg, hkg, -, -, hs, -⟩, -⟩ := hr
    simp only [globOf, Array.getElem?_map] at hkg
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hkg
    have : k' = k := Option.some.inj ((show s₀.mem.meta? p.blk = some k' from hk').symm.trans hk)
    subst this
    exact Nat.le_trans (Nat.le_add_right _ _) hs
  obtain ⟨ad, had, h0⟩ := Mem.addrOf_ne_zero_of_placed hw.placed hk hb ho
  refine ltripleL_call_fn lenMod.get_f0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar s₀ p))] ∧ InvL s₀ p xs.length ad s ∧ ownBytes p π (Str xs) r)
    ((ltripleL_enterFn {} lenMod 0 [.ptr (.val p)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvL s₀ p xs.length ad s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownBytes p π (Str xs))).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨⟨hs, hna, hc, hR⟩, hl, _⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded {} lenMod.f0 {} [.ptr (.val p)] = true := by root_simp [hb]
    refine (Spec.enterFnR lenMod.get_f0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.meta_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb s]
    · exact enter_invL p xs.length ad s hc hR hl had hb hroot
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact len_of_body s₀ p π xs hnz ad h0

end

/-! ## The contracts at concrete states

The caller's state `sS`: one writable global block holding `"abc"` and its terminator, no
activation. The built-in's contract (`ltripleL_call_strlen`), the string's read
(`ltripleL_cStr_own`) and `len_of`'s contract (`len_of_call`) apply there, with nothing left
abstract. -/

section

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- `"abc"`, without its terminator. -/
def abc : List (BitVec 8) := [0x61#8, 0x62#8, 0x63#8]

theorem abc_nz : ∀ x ∈ abc, x ≠ 0#8 := by decide

/-- The caller's state: the string's block, no activation. -/
def sS : St := { mem := globalsMem [.ints 8 (Str abc)] }

/-- The string is readable at `sS`, and its read allowed. -/
theorem sS_cStrOK : CStrOK (gptr 0) abc.length sS := ⟨by decide +kernel, by decide +kernel⟩

/-- The string's read. -/
example : Applies (ltripleL_cStr_own (w := Who.main) (gptr 0) Perm.full abc abc_nz
    (CStrOK (gptr 0) abc.length) (fun _ h => h) emp (fun _ _ _ _ => False) DivPost.total) sS := by
  concrete_applies using sS_cStrOK

/-- `strlen`'s contract at `len_of`'s call site, from `sS`. -/
example : Applies (ltripleL_call_strlen (w := Who.main) (cfg := {}) (m := lenMod) (d := 0) rfl rfl
    (site := siteL) (by decide +kernel) (by decide +kernel) (by decide +kernel) (gptr 0) Perm.full
    abc abc_nz [.ptr 0] sS) sS := by
  concrete_applies using sS_cStrOK

/-- `len_of`'s contract, from `sS`. -/
example : Applies (len_of_call (w := Who.main) (gptr 0) Perm.full abc abc_nz [.ptr 0] sS) sS := by
  concrete_applies

end

end LLVM2Lean.Tests.IR.Own.Builtin
