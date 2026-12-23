import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.BuiltinCmp
import LLVM2Lean.IR.Own.WriterCall
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.Globals
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.WriterPair

/-!
# Clients of the string readers, proved at call level

`check_key` (the research trial's `strcmp` client) and the readers' contracts at concrete states.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.BuiltinCmp

/- `check_key.c` (`return strcmp(k, "secret") == 0;`), Clang 23.1.5 `-O1` for x86-64 Linux, with
the metadata, every string attribute and `main` dropped. -/
ll_def keyMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [7 x i8] c\"secret\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local range(i32 0, 2) i32 @check_key(ptr nofree noundef readonly captures(none) %0) local_unnamed_addr #0 {
  %2 = tail call i32 @strcmp(ptr noundef nonnull dereferenceable(1) %0, ptr noundef nonnull dereferenceable(7) @.str) #4
  %3 = icmp eq i32 %2, 0
  %4 = zext i1 %3 to i32
  ret i32 %4
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read)
declare i32 @strcmp(ptr noundef captures(none), ptr noundef captures(none)) local_unnamed_addr #1

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read) }
attributes #4 = { nounwind willreturn memory(read) }
"

/-- `strcmp`'s declaration in `check_key`'s module. -/
def keyDecl : Decl := keyMod.decls[0]?.get (by decide +kernel)

theorem keyDecl_eq : keyMod.decls[0]? = some keyDecl := (Option.some_get _).symm

/-- The declaration is the built-in `strcmp`, and its pointer parameters' declared checks are
those `ltripleL_call_strcmp` reads (`ptrDeclOK`). -/
example : keyDecl.builtin? = some (.strRead .strcmp) ∧
    ptrDeclOK (paramAt keyDecl.paramAttrs 0) = true ∧
    ptrDeclOK (paramAt keyDecl.paramAttrs 1) = true := by
  decide +kernel

/-- Its static checks pass at a call site of `nounwind willreturn`. -/
example : callOK (.strRead .strcmp) keyDecl { nounwind := true, willreturn := true } = true ∧
    envPasses (keyDecl.attrs.meet { nounwind := true, willreturn := true }) false = true := by
  decide +kernel

end LLVM2Lean.Tests.IR.Own.BuiltinCmp

/-!
## `check_key`, proved at call level

```c
int check_key(const char *k) { return strcmp(k, "secret") == 0; }
```
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.BuiltinCmp

/-- `"secret"`, without its terminator. -/
def secret : List (BitVec 8) := [0x73#8, 0x65#8, 0x63#8, 0x72#8, 0x65#8, 0x74#8]

theorem secret_nz : ∀ x ∈ secret, x ≠ 0#8 := by decide

section
variable [Who]

/-- The string's bytes with the terminator. -/
abbrev Str (xs : List (BitVec 8)) : List (BitVec 8) := xs ++ [0#8]

/-- The activations the entry prunes the argument's roots over: the new one above the caller's. -/
abbrev acts (s₀ : St) : List Act := (keyMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- `%0` inside the call entered from `s₀`. -/
abbrev ar (s₀ : St) (p : Ptr) : Ptr :=
  { p.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (p.pruneRoots (acts s₀)).tags }

/-- The call site's function attributes (`#4 = { nounwind willreturn memory(read) }`). -/
abbrev siteK : FnAttrs :=
  { mem := { argmem := .read, inaccessiblemem := .read, errnomem := .read, other := .read },
    nounwind := true, willreturn := true }

/-- **What the caller gives of `@.str`**: its address in the table, no root, its 7 bytes
readable, its block alive and constant, no activation with a `noalias` parameter, not `errno`. -/
structure GlobK (s : St) (g : Ptr) : Prop where
  table : s.addrs.globals[0]? = some g
  tags : g.tags = []
  range : RangeOK (globOf s.mem) g 7
  const : ∃ k, s.mem.meta? g.blk = some k ∧ k.live = .alive ∧ k.kind = .const
  noalias : s.acts.all (fun a => a.params.all (!·.noalias)) = true
  errno : s.errnoAt g.blk = false

/-- **What the block keeps inside the call from `s₀`**. -/
structure InvK (s₀ : St) (p g : Ptr) (n : Nat) (ad adg : BitVec 64) (s : St) : Prop where
  inK : InCallKept 0 s₀ s
  pass : ArgPassR 0 false (ar s₀ p) s
  range : RangeOK (globOf s.mem) p (n + 1)
  live : ∃ k, s.mem.meta? p.blk = some k ∧ k.live = .alive
  addr : s.mem.addrOf p = some ad
  table : s.addrs.globals[0]? = some g
  grange : RangeOK (globOf s.mem) g 7
  glive : ∃ k, s.mem.meta? g.blk = some k ∧ k.live = .alive
  gaddr : s.mem.addrOf g = some adg
  gpass : s.passesPtr g false = true

/-- The cut map: the one block, from its entry. -/
def cutK (s₀ : St) (p g : Ptr) (π πg : Perm) (xs : List (BitVec 8)) (ad adg : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvK s₀ p g xs.length ad adg s ∧
      (ownBytes (ar s₀ p) π (Str xs) ∗ ownBytes g πg (Str secret)) r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem InvK.top {s₀ : St} {p g : Ptr} {n : Nat} {ad adg : BitVec 64} {s : St}
    (h : InvK s₀ p g n ad adg s) : TopFrameEmpty s.mem := h.inK.frame

theorem InvK.ptrArgs0 {s₀ : St} {p g : Ptr} {n : Nat} {ad adg : BitVec 64} {s : St}
    (h : InvK s₀ p g n ad adg s) (h0 : ad ≠ 0) :
    PtrArgsOK s.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }]
      (ar s₀ p) :=
  ptrArgsOK_of_range (L := n + 1) rfl (Nat.le_add_left 1 n) (h.range.retag rfl rfl) h.live h.addr h0

theorem InvK.ptrArgs1 {s₀ : St} {p g : Ptr} {n : Nat} {ad adg : BitVec 64} {s : St}
    (h : InvK s₀ p g n ad adg s) (h0 : adg ≠ 0) :
    PtrArgsOK s.mem [{ noundef := true, nonnull := true, deref := 7 }, { noundef := true }] g :=
  ptrArgsOK_of_range (L := 7) rfl (by decide) h.grange h.glive h.gaddr h0

theorem InvK.argsOK {s₀ : St} {p g : Ptr} {n : Nat} {ad adg : BitVec 64} {s : St}
    (h : InvK s₀ p g n ad adg s) :
    StrcmpArgsOK keyDecl (ar s₀ p) g n secret.length s :=
  ⟨⟨h.range.retag rfl rfl, h.pass.passesPtr rfl rfl⟩, ⟨h.grange, h.gpass⟩,
    PtrArgOK.of_meta (h.range.retag rfl rfl).meta_isSome rfl rfl rfl rfl,
    PtrArgOK.of_meta h.grange.meta_isSome rfl rfl rfl rfl⟩

/-- A step that changed only the oracle's counters keeps the caller's stack, blocks and bytes. -/
theorem keptR_of_memTicksOnly {s s' : St} (hM : MemTicksOnly s s') (hm : s'.mem = s.mem) :
    St.KeptR s s' := by
  obtain ⟨hsk, hb⟩ := keptG_of_memTicksOnly hM (by rw [hm])
  exact ⟨hsk, by rw [hm], by rw [hm]⟩

/-- `InvK` survives a step that changed only the oracle's counters (`strcmp`'s choice). -/
theorem InvK.ticks {s₀ : St} {p g : Ptr} {n : Nat} {ad adg : BitVec 64} {s s' : St}
    (h : InvK s₀ p g n ad adg s) (hM : MemTicksOnly s s') (hm : s'.mem = s.mem) :
    InvK s₀ p g n ad adg s' := by
  have hM' : (s.setMem s'.mem).setTicks s'.ticks = s' := hM
  have ha : s'.acts = s.acts := (congrArg (·.acts) hM'.symm : _)
  have hd : s'.addrs = s.addrs := (congrArg (·.addrs) hM'.symm : _)
  refine ⟨h.inK.keptR (keptR_of_memTicksOnly hM hm), h.pass.congr ha (by rw [hm]) (by rw [hd]),
    by rw [hm]; exact h.range, by rw [hm]; exact h.live, by rw [hm]; exact h.addr,
    by rw [hd]; exact h.table, by rw [hm]; exact h.grange, by rw [hm]; exact h.glive,
    by rw [hm]; exact h.gaddr, ?_⟩
  rw [St.passesPtr_congr (s := s) (s' := s') (q := g) ha (by rw [hm]) _ (by rw [hd])]
  exact h.gpass

/-- **The call of `strcmp` at `check_key`'s call site**, the caller's facts kept. -/
theorem strcmp_site (s₀ : St) (p g : Ptr) (π πg : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (ad adg : BitVec 64) (tys : List Ty) (G : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} keyMod ⟨.decl 0, [.ptr (.val (ar s₀ p)), .ptr (.val g)], tys, siteK⟩)
      (fun _ s _ r => InvK s₀ p g xs.length ad adg s ∧
        ((ownBytes (ar s₀ p) π (Str xs) ∗ ownBytes g πg (Str secret)) ∗ G) r)
      (fun v _ s _ r => (∃ x : BitVec 32, v = .ret (.int 32 (.val x)) ∧ (x = 0 ↔ xs = secret)) ∧
        InvK s₀ p g xs.length ad adg s ∧
        ((ownBytes (ar s₀ p) π (Str xs) ∗ ownBytes g πg (Str secret)) ∗ G) r) QE DivPost.total :=
  (ltripleL_call_keep (fun _ h => h.argsOK) (fun _ _ h hk => h.ticks hk.1 hk.2)
    (fun s₁ => ltripleL_call_strcmp keyDecl_eq (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (ar s₀ p) g π πg xs secret hnz
      secret_nz tys s₁) G QE).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨w, hv, hw⟩, hI, hr⟩ => by
      obtain ⟨x, hx, -⟩ := id hw
      subst hx
      exact ⟨⟨x, hv, cmpSign_strcmp_zero_iff hw⟩, hI, hr⟩) (fun _ _ _ _ h => h)

/-- The `ret`'s `range(i32 0, 2)`: the `zext` of an `icmp` is `0` or `1`. -/
theorem zext_icmp_range (x : BitVec 32) : Option.all (fun r => inRange (BitVec.setWidth 32
    (BitVec.ofBool (x == 0#32))) r.fst r.snd) (some (0, 2)) = true := by
  generalize (x == 0#32) = b
  cases b <;> decide

/-- **`check_key`'s block inside the call from `s₀`**, total. -/
theorem check_key_body (s₀ : St) (p g : Ptr) (π πg : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (ad adg : BitVec 64) (h0 : ad ≠ 0) (hg0 : adg ≠ 0) :
    LTriple stL (runBM (fnBody {} keyMod (Module.call {} keyMod) 0 keyMod.f0)
        (0, #[.ptr (.val (ar s₀ p))]))
      (fun _ s _ r => InvK s₀ p g xs.length ad adg s ∧
        (ownBytes (ar s₀ p) π (Str xs) ∗ ownBytes g πg (Str secret)) r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (if xs = secret then 1 else 0))) ∧
        St.KeptR s₀ s) ∧ (ownBytes (ar s₀ p) π (Str xs) ∗ ownBytes g πg (Str secret)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hP0 : ∀ s, InvK s₀ p g xs.length ad adg s →
      PtrArgsOK s.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }]
        (ar s₀ p) := fun _ h => h.ptrArgs0 h0
  have hP1 : ∀ s, InvK s₀ p g xs.length ad adg s →
      PtrArgsOK s.mem [{ noundef := true, nonnull := true, deref := 7 }, { noundef := true }] g :=
    fun _ h => h.ptrArgs1 hg0
  refine (LTriple.runBM_total (cutK s₀ p g π πg xs ad adg) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutK] specs [ltripleL_const_global 0 g (InvK s₀ p g xs.length ad adg)
        (fun _ h => h.table), strcmp_site s₀ p g π πg xs hnz ad adg,
      ltripleL_popFrame_kept s₀ (InvK s₀ p g xs.length ad adg) (fun _ h => h.inK)]
      using InvK.top, hP0, hP1
    all_goals exact zext_icmp_range _
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

theorem rootVals_eq (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals {} keyMod.f0 {} [.ptr (.val p)] s₀ = [.ptr (.val (ar s₀ p))] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep, acts]

/-- The offset of a readable range lies within its block. -/
theorem off_le_of_range {m : Mem} {q : Ptr} {n : Nat} {k : BlockMeta}
    (hr : RangeOK (globOf m) q n) (hk : m.meta? q.blk = some k) : q.off.toNat ≤ k.size := by
  obtain ⟨⟨-, kg, hkg, -, -, hs, -⟩, -⟩ := hr
  simp only [globOf, Array.getElem?_map] at hkg
  obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hkg
  have : k' = k := Option.some.inj ((show m.meta? q.blk = some k' from hk').symm.trans hk)
  subst this
  exact Nat.le_trans (Nat.le_add_right _ _) hs

/-- The entry, run from the caller state `s₀`: `%0` rooted, inside the call, `@.str` readable. -/
theorem enter_invK (p g : Ptr) (n : Nat) (ad adg : BitVec 64) (s₀ : St)
    (hc : s₀.CallerPasses p false) (hr : RangeOK (globOf s₀.mem) p (n + 1))
    (hl : ∃ k, s₀.mem.meta? p.blk = some k ∧ k.live = .alive) (had : s₀.mem.addrOf p = some ad)
    (hb : p.blk ≠ 0) (hroot : rootsNeeded {} keyMod.f0 {} [.ptr (.val p)] = true)
    (hG : GlobK s₀ g) (hadg : s₀.mem.addrOf g = some adg) :
    InvK s₀ p g n ad adg (enterR {} 0 keyMod.f0 {} [.ptr (.val p)] s₀).2 := by
  have he := EnteredR.enter (f := 0) s₀ hroot
  have hm : (enterR {} 0 keyMod.f0 {} [.ptr (.val p)] s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct :
      (enterR {} 0 keyMod.f0 {} [.ptr (.val p)] s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  have hmeta : ∀ b, (enterR {} 0 keyMod.f0 {} [.ptr (.val p)] s₀).2.mem.meta? b =
      s₀.mem.meta? b := fun b => by simp only [Mem.meta?, hm]
  obtain ⟨kg, hkg, hkgl, hkgc⟩ := hG.const
  refine ⟨⟨he.inCall, he.frame, hm, hct⟩,
    ArgPassR.ofEntered he hc (fun _ h => List.mem_cons_of_mem _ h) rfl rfl (by root_simp [hb]),
    hr.of_blocks hm, by rw [hmeta]; exact hl, by simp only [Mem.addrOf, hmeta]; exact had,
    by rw [he.addrs]; exact hG.table, hG.range.of_blocks hm, ⟨kg, by rw [hmeta]; exact hkg, hkgl⟩,
    by simp only [Mem.addrOf, hmeta]; exact hadg, ?_⟩
  -- `@.str` is a constant: every activation lets its read pass (`St.passesAt_const`).
  have hen' : (enterR {} 0 keyMod.f0 {} [.ptr (.val p)] s₀).2.errnoAt g.blk = s₀.errnoAt g.blk :=
    StG.errnoAt_congr (by rw [he.addrs]) g.blk (by rw [hmeta])
  have hp := St.passesPtr_of_meta (s := (enterR {} 0 keyMod.f0 {} [.ptr (.val p)] s₀).2) (q := g)
    (k := kg) (by rw [hmeta]; exact hkg) false (hen' ▸ hG.errno)
  rw [hp, hG.tags]
  refine St.passesAt_const (Or.inl hkgc) ?_
  rw [he.acts]
  simp only [List.all_cons, hG.noalias, Bool.and_true]
  simp only [rootAct, List.all_eq_true, Bool.not_eq_true']
  intro x hx
  simp_all [argPairs, rootArgs, apply_ite Prod.snd]

/-- **`check_key`, called**, total, at `-O1`: from a caller state `s₀` where `check_key` is not
active (`norecurse`), whose activations let a read through `p` pass (`StG.CallerPasses p false`),
with the string `xs` (no zero byte) and its terminator readable at `p` (`RangeOK`) and owned at
any permission, and `@.str`'s constant bytes `"secret"` owned at any permission (`GlobK`), the call
returns `1` if `xs` is `"secret"` and `0` otherwise, and gives the caller its stack, blocks and
bytes back (`St.KeptR`); no run has UB or diverges. No hypothesis on `strcmp`: its call is proved
by its contract (`ltripleL_call_strcmp`), whatever value of the comparison's sign the environment
chooses. -/
theorem check_key_call (p g : Ptr) (π πg : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} keyMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧
        RangeOK (globOf s.mem) p (xs.length + 1) ∧ GlobK s g) ∧
        (ownBytes p π (Str xs) ∗ ownBytes g πg (Str secret)) r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (if xs = secret then 1 else 0))) ∧
        St.KeptR s₀ s) ∧ (ownBytes p π (Str xs) ∗ ownBytes g πg (Str secret)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_fact_of_own (fun s => (∃ k, s.mem.meta? p.blk = some k ∧ k.live = .alive) ∧
    s.mem.Wf) (fun _ c b hw hj hb _ => ?_) ?_
  · obtain ⟨b₁, b₂, hjb, hp', -⟩ := hb
    obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
    exact ⟨ownBytes_alive hc₁ hp', hw⟩
  refine ltripleL_pure_of (φ := RangeOK (globOf s₀.mem) p (xs.length + 1) ∧ GlobK s₀ g ∧
      (∃ k, s₀.mem.meta? p.blk = some k ∧ k.live = .alive) ∧ s₀.mem.Wf)
    (fun _ s _ _ ⟨⟨⟨hs, _, _, hr, hG⟩, hφ⟩, _⟩ => by subst hs; exact ⟨hr, hG, hφ⟩)
    fun ⟨hr, hG, ⟨k, hk, hkl⟩, hw⟩ => ?_
  have hb : p.blk ≠ 0 := hr.1.1
  obtain ⟨ad, had, h0⟩ := Mem.addrOf_ne_zero_of_placed hw.placed hk hb (off_le_of_range hr hk)
  obtain ⟨kg, hkg, -, -⟩ := hG.const
  obtain ⟨adg, hadg, hg0⟩ := Mem.addrOf_ne_zero_of_placed hw.placed hkg hG.range.1.1
    (off_le_of_range hG.range hkg)
  refine ltripleL_call_fn keyMod.get_f0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar s₀ p))] ∧ InvK s₀ p g xs.length ad adg s ∧
        (ownBytes p π (Str xs) ∗ ownBytes g πg (Str secret)) r)
    ((ltripleL_enterFn {} keyMod 0 [.ptr (.val p)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvK s₀ p g xs.length ad adg s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
      (ownBytes p π (Str xs) ∗ ownBytes g πg (Str secret))).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨⟨hs, hna, hc, hR, _⟩, hl, _⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded {} keyMod.f0 {} [.ptr (.val p)] = true := by root_simp [hb]
    refine (Spec.enterFnR keyMod.get_f0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.meta_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb s]
    · exact enter_invK p g xs.length ad adg s hc hR hl had hb hroot hG hadg
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact check_key_body s₀ p g π πg xs hnz ad adg h0 hg0

end


end LLVM2Lean.Tests.IR.Own.BuiltinCmp

/-! ## `memcmp`, `memchr` and `strncmp` at concrete states -/

namespace LLVM2Lean.Tests.IR.Own.BuiltinCmpArea

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  MProp

ll_def cmpMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare i32 @memcmp(ptr noundef, ptr noundef, i64 noundef) local_unnamed_addr

declare ptr @memchr(ptr noundef, i32 noundef, i64 noundef) local_unnamed_addr

declare i32 @strncmp(ptr noundef, ptr noundef, i64 noundef) local_unnamed_addr
"

/-- `"abcd"`. -/
def abcd : List (BitVec 8) := [0x61#8, 0x62#8, 0x63#8, 0x64#8]

/-- `"abce"`. -/
def abce : List (BitVec 8) := [0x61#8, 0x62#8, 0x63#8, 0x65#8]

/-- The caller's state: `"abcd"`, then `"abce"`, no activation. -/
def sC : St := { mem := globalsMem [.ints 8 abcd, .ints 8 abce] }

/-- The declarations of `memcmp`, `memchr` and `strncmp`. -/
def memcmpDecl : Decl := cmpMod.decls[0]!
def memchrDecl : Decl := cmpMod.decls[1]!
def strncmpDecl : Decl := cmpMod.decls[2]!

theorem sC_cmpOK : MemcmpArgsOK memcmpDecl (gptr 0) (gptr 1) abcd.length sC :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel),
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel)⟩

theorem sC_ncmpOK : MemcmpArgsOK strncmpDecl (gptr 0) (gptr 1) abcd.length sC :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel),
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel)⟩

theorem sC_chrOK : MemchrArgsOK memchrDecl (gptr 0) abcd.length sC :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel)⟩

/-- Both strings, owned at `sC`. -/
theorem sC_own : own (ownBytes (gptr 0) Perm.full abcd ∗ ownBytes (gptr 1) Perm.full abce) sC.mem :=
  own_sep_blockPt (by decide) (fun _ h₁ h₂ => by
      have := h₁.1.symm.trans h₂.1; simp [gptr] at this)
    (own_ownArr_of_holds (by decide +kernel)) (own_ownArr_of_holds (by decide +kernel))

/-- The first string, owned at `sC`. -/
theorem sC_own0 : own (ownBytes (gptr 0) Perm.full abcd) sC.mem :=
  own_ownArr_of_holds (by decide +kernel)

/-- `memcmp`'s contract from `sC`: `"abcd"` against `"abce"`. -/
example : Applies (ltripleL_call_memcmp (w := Who.main) (cfg := {}) (m := cmpMod) (d := 0) rfl rfl
    (by decide +kernel) (site := {}) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (gptr 0) (gptr 1) Perm.full Perm.full abcd abce rfl rfl
    [.ptr 0, .ptr 0, .int 64] sC) sC := by
  concrete_applies using sC_cmpOK, sC_own

/-- The order it returns the sign of. -/
example : Libc.cmpBytes id (cBytes abcd) (cBytes abce) = .lt := by decide

/-- `memchr`'s contract from `sC`: `'c'` in `"abcd"`. -/
example : Applies (ltripleL_call_memchr (w := Who.main) (cfg := {}) (m := cmpMod) (d := 1) rfl rfl
    (by decide +kernel) (site := {}) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (gptr 0) Perm.full abcd 0x63#32 rfl
    [.ptr 0, .int 32, .int 64] sC) sC := by
  concrete_applies using sC_chrOK, sC_own0

/-- The position it returns: byte 2. -/
example : (cBytes abcd).findIdx? (· = ((0x63#32).toNat % 256).toUInt8) = some 2 := by decide

/-- `strncmp`'s contract from `sC`: `"abcd"` against `"abce"`, 4 bytes. -/
example : Applies (ltripleL_call_strncmp (w := Who.main) (cfg := {}) (m := cmpMod) (d := 2) rfl rfl
    (by decide +kernel) (site := {}) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (gptr 0) (gptr 1) Perm.full Perm.full abcd abce rfl rfl
    [.ptr 0, .ptr 0, .int 64] sC) sC := by
  concrete_applies using sC_ncmpOK, sC_own

/-- Where it stops: after the difference, all 4 bytes. -/
example : strncmpStop (cBytes abcd) (cBytes abce) 4 = 4 := by decide


end LLVM2Lean.Tests.IR.Own.BuiltinCmpArea

/-!
## A client of the built-in `strchr`, proved at call level

```c
char *find_colon(const char *s) { return strchr(s, ':'); }
```

At `-O1` for x86-64 Linux the call stays a call of the C library's `strchr`, a built-in of the
semantics (`Libc.StrReadFn.strchr`). The IR below is written by hand in Clang's shape: the call
site's `noundef nonnull dereferenceable(1)` on the string, `':'` passed as the `int` `58`, and the
function attributes LLVM 23.1.6 infers for the declaration (`BuildLibCalls.cpp`: `nounwind`,
`willreturn`, `memory(argmem: read)`; no parameter attribute but `noundef`, since the result points
into the string). `find_colon`'s own parameter and attributes are kept plain (`ptr noundef`), so
the call is entered without roots.

**Contract** (`find_colon_call`): from a caller state `s₀` whose active functions are the module's
(`activeOK`), with the string `xs` (no zero byte) readable and its read let through (`FcArgsOK`),
the string and its NUL owned at any permission, the call returns the pointer to the first `':'` of
the string, or null if there is none (C17 7.24.5.2p2-3), the bytes owned unchanged, and the caller
keeps its stack and its blocks' records (`KeptG`); no UB, no divergence. No hypothesis: the
built-in's call is proved by its contract (`ltripleL_call_strchr`), which keeps the state exactly.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.BuiltinStrChr

ll_def fcMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local ptr @find_colon(ptr noundef %0) local_unnamed_addr #0 {
  %2 = tail call ptr @strchr(ptr noundef nonnull dereferenceable(1) %0, i32 noundef 58) #2
  ret ptr %2
}

declare ptr @strchr(ptr noundef, i32 noundef) local_unnamed_addr #1

attributes #0 = { nounwind uwtable }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read) }
attributes #2 = { nounwind }
"

/-- `':'`, as the call's `int` argument. -/
abbrev colon : BitVec 32 := 58#32

/-- Where `strchr` stops in the bytes `xs` and their NUL: the index of the first `':'`, if any. -/
abbrev colonIdx (xs : List (BitVec 8)) : Option Nat :=
  (cBytes xs ++ [0]).findIdx? (· = (colon.toNat % 256).toUInt8)

/-- The pointer `Libc.ptrAt` answers: `q` moved by the index, or null. -/
def resPtr (q : Ptr) : Option Nat → Ptr
  | some i => { q with off := q.off + BitVec.ofNat 64 i }
  | none => Ptr.null

theorem ptrAt_eq (q : Ptr) (o : Option Nat) : Libc.ptrAt q o = .ptr (.val (resPtr q o)) := by
  cases o <;> rfl

section
variable [Who]

/-- The call site's function attributes (`#2`). -/
abbrev siteC : FnAttrs := { nounwind := true }

/-- The call's argument. -/
abbrev argsC (q : Ptr) : List Val := [.ptr (.val q)]

/-- **What `find_colon`'s call asks of the caller's state**: the string readable and its read let
through (`CStrOK`). The call site's `dereferenceable(1)` follows. -/
def FcArgsOK (q : Ptr) (n : Nat) (st : St) : Prop := CStrOK q n st

/-- **The block's state inside the call of `find_colon` from `s₀`**: the caller's blocks' records
(`InCallG`), the string's facts, its block alive, its address `aq`, and the null block, which a
null result points to. -/
structure InvC (s₀ : St) (q : Ptr) (n : Nat) (aq : BitVec 64) (st : St) : Prop where
  inG : InCallG 0 s₀ st
  src : CStrOK q n st
  live : ∃ k, st.mem.meta? q.blk = some k ∧ k.live = .alive
  addr : st.mem.addrOf q = some aq
  null : (st.mem.meta? 0).isSome = true

/-- The cut map: the one block, from its entry. -/
def cutC (s₀ : St) (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (aq : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, st, _, r => ρ = (argsC q).toArray ∧ InvC s₀ q xs.length aq st ∧
      ownBytes q π (xs ++ [0#8]) r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem InvC.top {s₀ : St} {q : Ptr} {n : Nat} {aq : BitVec 64} {st : St}
    (h : InvC s₀ q n aq st) : TopFrameEmpty st.mem := h.inG.frame

/-- The call site's check of `%0`: `noundef nonnull dereferenceable(1)` with the declaration's
`noundef`. -/
theorem InvC.ptrQ {s₀ : St} {q : Ptr} {n : Nat} {aq : BitVec 64} {st : St}
    (h : InvC s₀ q n aq st) (h0 : aq ≠ 0) :
    PtrArgsOK st.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }] q :=
  ptrArgsOK_of_range (L := n + 1) rfl (Nat.le_add_left 1 n) h.src.1 h.live h.addr h0

/-- The result's block exists: the string's, or the null block. -/
theorem InvC.resMeta {s₀ : St} {q : Ptr} {n : Nat} {aq : BitVec 64} {st : St}
    (h : InvC s₀ q n aq st) (o : Option Nat) : (st.mem.meta? (resPtr q o).blk).isSome = true := by
  cases o
  · exact h.null
  · exact h.src.1.meta_isSome

/-- The call's pointer result, checked against no attribute: its block exists. -/
theorem InvC.ptrRes {s₀ : St} {q : Ptr} {n : Nat} {aq : BitVec 64} {st : St} {o : Option Nat}
    (h : InvC s₀ q n aq st) : PtrArgsOK st.mem [{}, {}] (resPtr q o) :=
  ptrArgsOK_of_meta (h.resMeta o)

/-- The function's pointer result, checked against no attribute: its block exists. -/
theorem InvC.ptrRet {s₀ : St} {q : Ptr} {n : Nat} {aq : BitVec 64} {st : St} {o : Option Nat}
    (h : InvC s₀ q n aq st) : PtrArgOK st.mem {} (resPtr q o) :=
  PtrArgOK.of_meta (h.resMeta o) rfl rfl rfl rfl

/-- **The call of `strchr` at `find_colon`'s call site**: `ltripleL_call_strchr` through
`ltripleL_call_keepTo`, the declaration's pointer check passing on an existing block
(`DeclPtrOK.of_ptrParamOK`); the state is kept, so is `InvC`. -/
theorem strchr_site (s₀ : St) (q : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (aq : BitVec 64) (tys : List Ty) (G : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} fcMod ⟨.decl 0, [.ptr (.val q), .int 32 (.val colon)], tys, siteC⟩)
      (fun _ st _ r => InvC s₀ q xs.length aq st ∧ (ownBytes q π (xs ++ [0#8]) ∗ G) r)
      (fun v _ st _ r => v = .ret (.ptr (.val (resPtr q (colonIdx xs)))) ∧
        InvC s₀ q xs.length aq st ∧ (ownBytes q π (xs ++ [0#8]) ∗ G) r)
      QE DivPost.total :=
  ltripleL_call_keepTo (R := fun t s => s = t)
    (B := fun v => v = .ret (.ptr (.val (resPtr q (colonIdx xs)))))
    (fun _ h => ⟨h.src, DeclPtrOK.of_ptrParamOK (by decide +kernel) h.src.1.meta_isSome⟩)
    (fun _ _ h hs => by subst hs; exact h)
    (fun s₁ => (ltripleL_call_strchr rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) q colon π xs hnz tys s₁).conseq
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨hv, hs⟩, hr⟩ => ⟨⟨by rw [hv, ptrAt_eq], hs⟩, hr⟩)
      (fun _ _ _ _ h => h)) G QE

/-- **`find_colon`'s block inside the call from `s₀`**, total: it returns the pointer `strchr`
answers, and the caller keeps its stack and records (`KeptG s₀`); no UB. -/
theorem find_colon_body (s₀ : St) (q : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (aq : BitVec 64) (h0 : aq ≠ 0) :
    LTriple stL (runBM (fnBody {} fcMod (Module.call {} fcMod) 0 fcMod.f0) (0, (argsC q).toArray))
      (fun _ st _ r => InvC s₀ q xs.length aq st ∧ ownBytes q π (xs ++ [0#8]) r)
      (fun v _ st _ r => (v = .ret (.ptr (.val (resPtr q (colonIdx xs)))) ∧ KeptG s₀ st) ∧
        ownBytes q π (xs ++ [0#8]) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hPq : ∀ st, InvC s₀ q xs.length aq st →
      PtrArgsOK st.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }] q :=
    fun _ h => h.ptrQ h0
  refine (LTriple.runBM_total (cutC s₀ q π xs aq) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutC] specs [strchr_site s₀ q π xs hnz aq,
      ltripleL_popFrame_keptG s₀ (InvC s₀ q xs.length aq) (fun _ h => h.inG)]
      using InvC.top, hPq, InvC.ptrRes, InvC.ptrRet
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- `find_colon`'s activation (no `memory(...)`, no rooted parameter) lets every access pass. -/
theorem act_passes (n : Nat) (T : List Root) (wr : Bool) :
    ((fcMod.f0.attrs.meet {}).act n).passes T wr = true := by
  cases wr <;> simp [Act.passes, Act.basedOn, FnAttrs.act, Act.right, Act.tracksWrites] <;>
    decide +kernel

/-- The entry, run from the caller state `s₀`: inside the call, `FcArgsOK`'s facts kept. -/
theorem enter_invC (q : Ptr) (n : Nat) (aq : BitVec 64) (s₀ : St) (hc : FcArgsOK q n s₀)
    (hl : ∃ k, s₀.mem.meta? q.blk = some k ∧ k.live = .alive)
    (ha : s₀.mem.addrOf q = some aq) (hn : (s₀.mem.meta? 0).isSome = true) :
    InvC s₀ q n aq (enterSt {} 0 (fcMod.f0.attrs.meet {}) s₀) := by
  have hroot : rootsNeeded {} fcMod.f0 {} (argsC q) = false := by root_simp
  have hi := InCallR.enter {} 0 fcMod.f0 {} (argsC q) s₀
  rw [enterR_of_unrooted s₀ hroot] at hi
  have hm : (enterSt {} 0 (fcMod.f0.attrs.meet {}) s₀).mem.blocks = s₀.mem.blocks := rfl
  have hmeta : ∀ b, (enterSt {} 0 (fcMod.f0.attrs.meet {}) s₀).mem.meta? b = s₀.mem.meta? b :=
    fun b => by simp only [Mem.meta?, hm]
  obtain ⟨hr, hps⟩ := hc
  exact ⟨InCallKept.inCallG ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩,
    ⟨hr.of_blocks hm, passesPtr_pushAct hps rfl hmeta (act_passes _ _ _)⟩,
    by rw [hmeta]; exact hl, by simp only [Mem.addrOf, hmeta]; exact ha,
    by rw [hmeta]; exact hn⟩

/-- `find_colon`, called, with the result as `resPtr`: the proof of `find_colon_call`. -/
theorem find_colon_call_res (q : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} fcMod ⟨.fn 0, argsC q, tys, {}⟩)
      (fun _ st _ r => (st = s₀ ∧ activeOK fcMod st ∧ FcArgsOK q xs.length st) ∧
        ownBytes q π (xs ++ [0#8]) r)
      (fun v _ st _ r => (v = .ret (.ptr (.val (resPtr q (colonIdx xs)))) ∧ KeptG s₀ st) ∧
        ownBytes q π (xs ++ [0#8]) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_fact_of_own (fun st => (∃ k, st.mem.meta? q.blk = some k ∧ k.live = .alive) ∧
      st.mem.Wf) (fun _ _ _ hw hj hb _ => ⟨blockPt_alive hj hb, hw⟩) ?_
  refine ltripleL_pure_of (φ := FcArgsOK q xs.length s₀ ∧
      (∃ k, s₀.mem.meta? q.blk = some k ∧ k.live = .alive) ∧ s₀.mem.Wf)
    (fun _ st _ _ ⟨⟨⟨hs, _, hc⟩, hφ⟩, _⟩ => by subst hs; exact ⟨hc, hφ⟩)
    fun ⟨hc, ⟨kq, hkq, hkql⟩, hw⟩ => ?_
  obtain ⟨aq, haq, h0⟩ := Mem.addrOf_ne_zero_of_placed hw.placed hkq hc.1.1.1
    (BuiltinCmp.off_le_of_range hc.1 hkq)
  have hn : (s₀.mem.meta? 0).isSome = true := by
    simp only [Mem.meta?, Array.getElem?_eq_getElem hw.nonnull, Option.isSome_some]
  refine ltripleL_call_fn fcMod.get_f0 _ _ _ (Ψ := fun ρ _ st _ r =>
      ρ = (argsC q).toArray ∧ InvC s₀ q xs.length aq st ∧ ownBytes q π (xs ++ [0#8]) r)
    ((ltripleL_enterFn {} fcMod 0 (argsC q) {}
      (Ψ := fun ρ _ st _ => ρ = (argsC q).toArray ∧ InvC s₀ q xs.length aq st)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
      (ownBytes q π (xs ++ [0#8]))).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o st h ⟨⟨hs, hna, _⟩, _⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded {} fcMod.f0 {} (argsC q) = false := by root_simp
    refine (Spec.enterFnR fcMod.get_f0 rfl _ _).le_wp o st h
      ⟨NorecOK.of_module rfl hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hc.1.meta_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_unrooted st hroot]
    · rw [enterR_of_unrooted st hroot]
      exact enter_invC q xs.length aq st hc ⟨kq, hkq, hkql⟩ haq hn
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact find_colon_body s₀ q π xs hnz aq h0

/-- **`find_colon`, called**, total, at `-O1`: from a caller state `s₀` whose active functions
are the module's (`activeOK`), of `FcArgsOK` (the string readable and its read let through), the
string `xs` (no zero byte) and its NUL owned at any permission, the call returns the pointer to the
first `':'` of the string, or null if there is none (C17 7.24.5.2p2-3), the bytes owned unchanged,
and the caller keeps its stack and its blocks' records (`KeptG`); no run has UB or diverges. Any
other owned memory passes the call. No hypothesis: the call of the built-in `strchr` inside is
proved (`ltripleL_call_strchr`). -/
theorem find_colon_call (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} fcMod ⟨.fn 0, argsC q, tys, {}⟩)
      (fun _ st _ r => (st = s₀ ∧ activeOK fcMod st ∧ FcArgsOK q xs.length st) ∧
        ownBytes q π (xs ++ [0#8]) r)
      (fun v _ st _ r => (v = .ret (Libc.ptrAt q ((cBytes xs ++ [0]).findIdx?
          (· = ((58#32).toNat % 256).toUInt8))) ∧ KeptG s₀ st) ∧
        ownBytes q π (xs ++ [0#8]) r)
      (fun _ _ _ _ => False) DivPost.total :=
  (find_colon_call_res q π xs hnz tys s₀).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨hv, hk⟩, hr⟩ => ⟨⟨by rw [hv, ptrAt_eq], hk⟩, hr⟩) (fun _ _ _ _ h => h)

end

end LLVM2Lean.Tests.IR.Own.BuiltinStrChr
