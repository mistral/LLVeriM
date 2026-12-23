import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.BuiltinMem
import LLVM2Lean.IR.Own.WriterCall
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.Globals
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.WriterPair

/-!
# A client of the built-in `memcpy`, proved at call level

```c
void copy_n(char *d, const char *s, size_t n) { memcpy(d, s, n); }
```

Clang 23.1.5 `-O1 -fno-builtin-memcpy` for x86-64 Linux keeps the call to the C library's
`memcpy`, a built-in of the semantics (`Libc.Fn.memcpy`): `tail call ptr @memcpy(ptr noundef %0,
ptr noundef %1, i64 noundef %2)` (without the flag Clang emits the LLVM intrinsic). `copy_n` has
no `memory(...)` and no rooted parameter, so the call is entered without roots. The IR below is
Clang's output with the metadata and every string attribute dropped (the elaborator drops them
too), so the declaration's attribute group, which held only string attributes, is gone.

**Contract** (`copy_n_call`): from a caller state `s₀` whose active functions are the module's
(`activeOK`), whose activations let a write through `d` and a read through `s` pass unchanged, with
the destination writable and the source readable for `n = |bs| ≠ 0` bytes (`MemcpyArgsOK`), the
destination's cells owned in full whatever they hold (with its block's record: the source is in
another block) and the source's bytes `bs` owned at any permission, the call returns, the
destination holds `bs`, the source is unchanged, and the caller keeps its stack and its blocks'
records (`KeptG`); no UB, no divergence.
No hypothesis: the built-in's call is proved by its contract (`ltripleL_call_memcpy`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.BuiltinMem

ll_def cpMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nounwind uwtable
define dso_local void @copy_n(ptr noundef %0, ptr noundef %1, i64 noundef %2) local_unnamed_addr #0 {
  %4 = tail call ptr @memcpy(ptr noundef %0, ptr noundef %1, i64 noundef %2) #2
  ret void
}

declare ptr @memcpy(ptr noundef, ptr noundef, i64 noundef) local_unnamed_addr

attributes #0 = { nounwind uwtable }
attributes #2 = { nobuiltin nounwind }
"

section
variable [Who]

/-- The call site's function attributes (`#2`; `nobuiltin` changes no semantics). -/
abbrev siteC : FnAttrs := { nounwind := true }

/-- The call's arguments. -/
abbrev argsC (d s : Ptr) (n : Nat) : List Val :=
  [.ptr (.val d), .ptr (.val s), .int 64 (.val (BitVec.ofNat 64 n))]

/-- **The block's state before the call**, inside the call of `copy_n` from `s₀`: the caller's
blocks' records (`InCallG`), both accesses allowed (`MemcpyArgsOK`). -/
def InvC (s₀ : St) (d s : Ptr) (n : Nat) (st : St) : Prop := InCallG 0 s₀ st ∧ MemcpyArgsOK d s n st

/-- **After the call**: the caller's records, the destination's block. -/
def InvA (s₀ : St) (d : Ptr) (st : St) : Prop :=
  InCallG 0 s₀ st ∧ (st.mem.meta? d.blk).isSome = true

/-- The cut map: the one block, from its entry. -/
def cutC (s₀ : St) (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte) (bs : List Byte) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, st, _, r => ρ = (argsC d s bs.length).toArray ∧ InvC s₀ d s bs.length st ∧
      (ownOut d bs.length f ∗ ownArr s π bs) r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem InvC.top {s₀ : St} {d s : Ptr} {n : Nat} {st : St} (h : InvC s₀ d s n st) :
    TopFrameEmpty st.mem := h.1.frame

theorem InvA.top {s₀ : St} {d : Ptr} {st : St} (h : InvA s₀ d st) : TopFrameEmpty st.mem :=
  h.1.frame

/-- The pointer arguments' call-site checks (`noundef`, with the declaration's): the blocks
exist. -/
theorem InvC.ptrD {s₀ : St} {d s : Ptr} {n : Nat} {st : St} (h : InvC s₀ d s n st) :
    PtrArgsOK st.mem [{ noundef := true }, { noundef := true }] d :=
  ptrArgsOK_of_meta (AccessOK.meta_isSome h.2.2.1)

theorem InvC.ptrS {s₀ : St} {d s : Ptr} {n : Nat} {st : St} (h : InvC s₀ d s n st) :
    PtrArgsOK st.mem [{ noundef := true }, { noundef := true }] s :=
  ptrArgsOK_of_meta (AccessOK.meta_isSome h.2.1)

/-- The call's pointer result, checked against no attribute: its block exists. -/
theorem InvA.ptrD {s₀ : St} {d : Ptr} {st : St} (h : InvA s₀ d st) :
    PtrArgsOK st.mem [{}, {}] d :=
  ptrArgsOK_of_meta h.2

/-- **The call of `memcpy` at `copy_n`'s call site**: `ltripleL_call_memcpy` through
`ltripleL_call_keepTo`, the caller's records kept (`InCallG.keptG`). -/
theorem memcpy_site (s₀ : St) (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte)
    (bs : List Byte) (hn : bs.length ≠ 0) (tys : List Ty) (G : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} cpMod ⟨.decl 0, argsC d s bs.length, tys, siteC⟩)
      (fun _ st _ r => InvC s₀ d s bs.length st ∧ ((ownOut d bs.length f ∗ ownArr s π bs) ∗ G) r)
      (fun v _ st _ r => v = .ret (.ptr (.val d)) ∧ InvA s₀ d st ∧
        ((ownArr d Perm.full bs ∗ ownArr s π bs) ∗ G) r) QE DivPost.total :=
  ltripleL_call_keepTo (fun _ h => h.2)
    (fun _ _ h hk => ⟨h.1.keptG hk, hk.meta_isSome (AccessOK.meta_isSome h.2.2.1)⟩)
    (fun s₁ => ltripleL_call_memcpy rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) d s π f bs
      hn rfl tys s₁) G QE

/-- **`copy_n`'s block inside the call from `s₀`**, total: the destination holds `bs`, the source
is unchanged, the caller keeps its stack and records (`KeptG s₀`); no UB. -/
theorem copy_n_body (s₀ : St) (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte)
    (bs : List Byte) (hn : bs.length ≠ 0) :
    LTriple stL (runBM (fnBody {} cpMod (Module.call {} cpMod) 0 cpMod.f0)
        (0, (argsC d s bs.length).toArray))
      (fun _ st _ r => InvC s₀ d s bs.length st ∧ (ownOut d bs.length f ∗ ownArr s π bs) r)
      (fun v _ st _ r => (v = .ret .unit ∧ KeptG s₀ st) ∧
        (ownArr d Perm.full bs ∗ ownArr s π bs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutC s₀ d s π f bs) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutC] specs [memcpy_site s₀ d s π f bs hn,
      ltripleL_popFrame_keptG s₀ (InvA s₀ d) (fun _ h => h.1)]
      using InvC.top, InvA.top, InvC.ptrD, InvC.ptrS, InvA.ptrD
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h


/-- An accessible range stays accessible in a memory with the same blocks. -/
theorem AccessOK.of_blocks {m m' : Mem} {q : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK (globOf m) q n a acc) (hb : m'.blocks = m.blocks) :
    AccessOK (globOf m') q n a acc := by
  have hg : (globOf m').blocks = (globOf m).blocks := by simp only [globOf, hb]
  obtain ⟨h0, k, hk, rest⟩ := h
  exact ⟨h0, k, by rw [hg]; exact hk, rest⟩

/-- `copy_n`'s activation (no `memory(...)`, no rooted parameter) lets every access pass. -/
theorem act_passes (n : Nat) (T : List Root) (wr : Bool) :
    ((cpMod.f0.attrs.meet {}).act n).passes T wr = true := by
  cases wr <;> simp [Act.passes, Act.basedOn, FnAttrs.act, Act.right, Act.tracksWrites] <;>
    decide +kernel

/-- The entry, run from the caller state `s₀`: inside the call, both accesses allowed. -/
theorem enter_invC (d s : Ptr) (n : Nat) (s₀ : St) (hc : MemcpyArgsOK d s n s₀) :
    InvC s₀ d s n (enterSt {} 0 (cpMod.f0.attrs.meet {}) s₀) := by
  have hroot : rootsNeeded {} cpMod.f0 {} (argsC d s n) = false := by root_simp
  have hi := InCallR.enter {} 0 cpMod.f0 {} (argsC d s n) s₀
  rw [enterR_of_unrooted s₀ hroot] at hi
  have hm : (enterSt {} 0 (cpMod.f0.attrs.meet {}) s₀).mem.blocks = s₀.mem.blocks := rfl
  have hmeta : ∀ b, (enterSt {} 0 (cpMod.f0.attrs.meet {}) s₀).mem.meta? b = s₀.mem.meta? b :=
    fun b => by simp only [Mem.meta?, hm]
  obtain ⟨hs, hd, hn, hps, hpd⟩ := hc
  exact ⟨InCallKept.inCallG ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩, AccessOK.of_blocks hs hm,
    AccessOK.of_blocks hd hm, hn, passesPtr_pushAct hps rfl hmeta (act_passes _ _ _),
    passesPtr_pushAct hpd rfl hmeta (act_passes _ _ _)⟩

/-- **`copy_n`, called**, total, at `-O1 -fno-builtin-memcpy`: from a caller state `s₀` whose
active functions are the module's (`activeOK`; `copy_n` is not `norecurse`, so it may be active),
whose activations let the write through `d` and the read through `s` pass unchanged, both ranges
accessible for `n = |bs|` bytes, `n ≠ 0` (`hn`, `MemcpyArgsOK`), the destination's cells owned in
full whatever they hold, with its block's record (so the source is in another block), and the
source's bytes `bs` owned at any permission, the call returns, the destination holds `bs`, the
source is unchanged, and the caller keeps its stack and its blocks' records (`KeptG`); no run has
UB or diverges. Any other owned memory passes the call. No hypothesis: the call of the built-in
`memcpy` inside is proved (`ltripleL_call_memcpy`). -/
theorem copy_n_call (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte) (bs : List Byte)
    (hn : bs.length ≠ 0) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} cpMod ⟨.fn 0, argsC d s bs.length, tys, {}⟩)
      (fun _ st _ r => (st = s₀ ∧ activeOK cpMod st ∧ MemcpyArgsOK d s bs.length st) ∧
        (ownOut d bs.length f ∗ ownArr s π bs) r)
      (fun v _ st _ r => (v = .ret .unit ∧ KeptG s₀ st) ∧
        (ownArr d Perm.full bs ∗ ownArr s π bs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_fn cpMod.get_f0 _ _ _ (Ψ := fun ρ _ st _ r =>
      ρ = (argsC d s bs.length).toArray ∧ InvC s₀ d s bs.length st ∧
        (ownOut d bs.length f ∗ ownArr s π bs) r)
    ((ltripleL_enterFn {} cpMod 0 (argsC d s bs.length) {}
      (Ψ := fun ρ _ st _ => ρ = (argsC d s bs.length).toArray ∧ InvC s₀ d s bs.length st)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
      (ownOut d bs.length f ∗ ownArr s π bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o st h ⟨hs, hna, hc⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded {} cpMod.f0 {} (argsC d s bs.length) = false := by root_simp
    refine (Spec.enterFnR cpMod.get_f0 rfl _ _).le_wp o st h
      ⟨NorecOK.of_module rfl hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta (AccessOK.meta_isSome hc.2.1) rfl rfl rfl rfl))
        (.cons (ArgOK.forEntry_ptr rfl rfl
          (PtrArgOK.of_meta (AccessOK.meta_isSome hc.1) rfl rfl rfl rfl))
          (.cons (Or.inl rfl) (.nil _ _))), trivial, ?_, ?_⟩
    · rw [enterR_of_unrooted st hroot]
    · rw [enterR_of_unrooted st hroot]
      exact enter_invC d s bs.length st hc
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact copy_n_body s₀ d s π f bs hn

end

/-! ## The contracts at concrete states

The caller's state `sC`: a writable destination block holding four zero bytes, a source block
holding `"abcd"`, no activation. `memcpy`'s contract (`ltripleL_call_memcpy`) and `copy_n`'s
(`copy_n_call`) apply there, with nothing left abstract. -/

section

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- Four zero bytes. -/
def zeros : List (BitVec 8) := [0#8, 0#8, 0#8, 0#8]

/-- `"abcd"`. -/
def abcd : List (BitVec 8) := [0x61#8, 0x62#8, 0x63#8, 0x64#8]

/-- The caller's state: the destination block, then the source block, no activation. -/
def sC : St := { mem := globalsMem [.ints 8 zeros, .ints 8 abcd] }

/-- The source's bytes. -/
abbrev srcB : List Byte := intBytes 8 abcd

theorem srcB_len : srcB.length ≠ 0 := by decide

/-- No function is active at `sC`. -/
theorem sC_activeOK : activeOK cpMod sC := fun _ h => by cases h

/-- Both accesses are allowed at `sC`. -/
theorem sC_copyOK : MemcpyArgsOK (gptr 0) (gptr 1) srcB.length sC :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The destination's cells and the source's bytes, owned at `sC`. -/
theorem sC_own : own (ownOut (gptr 0) srcB.length (arrCells (gptr 0) (intBytes 8 zeros)) ∗
    ownArr (gptr 1) Perm.full srcB) sC.mem :=
  own_sep_blockPt (by decide) (fun _ h₁ h₂ => by
      have := h₁.1.symm.trans h₂.1; simp [gptr] at this)
    (own_ownArr_of_holds (q := gptr 0) (bs := intBytes 8 zeros) (by decide +kernel))
    (own_ownArr_of_holds (by decide +kernel))

/-- `memcpy`'s contract at `copy_n`'s call site, from `sC`. -/
example : Applies (ltripleL_call_memcpy (w := Who.main) (cfg := {}) (m := cpMod) (d := 0) rfl rfl
    (site := siteC) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (gptr 0) (gptr 1) Perm.full
    (arrCells (gptr 0) (intBytes 8 zeros)) srcB srcB_len rfl [.ptr 0, .ptr 0, .int 64] sC) sC := by
  concrete_applies using sC_copyOK, sC_own

/-- `copy_n`'s contract, from `sC`. -/
example : Applies (copy_n_call (w := Who.main) (gptr 0) (gptr 1) Perm.full
    (arrCells (gptr 0) (intBytes 8 zeros)) srcB srcB_len [.ptr 0, .ptr 0, .int 64] sC) sC := by
  concrete_applies using sC_activeOK, sC_copyOK, sC_own

end

/-! ## A declaration LLVM marks `returned`

LLVM 23.1.6 infers `returned` on `memcpy`'s destination, with `noalias`, `writeonly` and
`readonly` (`BuildLibCalls.cpp`). The IR below is `copy_n`'s with that declaration and the result
returned, written by hand in Clang's shape. The call's static checks pass (`callOK`:
`builtinResult` does not judge `returned`), and the caller's `returned` check passes on the
contract's result, the destination (`retdBad_of_first`). -/

ll_def cpRetMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local ptr @copy_ret(ptr noundef %0, ptr noundef %1, i64 noundef %2) local_unnamed_addr #0 {
  %4 = tail call ptr @memcpy(ptr noundef %0, ptr noundef %1, i64 noundef %2) #2
  ret ptr %4
}

declare ptr @memcpy(ptr noalias noundef returned writeonly, ptr noalias noundef readonly captures(none), i64 noundef) local_unnamed_addr

attributes #0 = { nounwind uwtable }
attributes #2 = { nobuiltin nounwind }
"

section

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- `memcpy`'s contract at `copy_ret`'s call site, from `sC`: the `returned` declaration passes
its static checks. -/
example : Applies (ltripleL_call_memcpy (w := Who.main) (cfg := {}) (m := cpRetMod) (d := 0) rfl
    rfl (site := siteC) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (gptr 0) (gptr 1) Perm.full
    (arrCells (gptr 0) (intBytes 8 zeros)) srcB srcB_len rfl [.ptr 0, .ptr 0, .int 64] sC) sC := by
  concrete_applies using sC_copyOK, sC_own

/-- The caller's `returned` check (`callResult`) passes on the contract's result, the
destination. -/
example (d s : Ptr) (n : Nat) :
    (CalleeLate.of cpRetMod (argsC d s n) false (.decl 0)).retdBad (.ptr (.val d)) = false :=
  retdBad_of_first rfl (by decide +kernel) _ _

end

end LLVM2Lean.Tests.IR.Own.BuiltinMem

/-! ## A client: `strncpy`'s contract at a call site, from a concrete state -/

namespace LLVM2Lean.Tests.IR.Own.BuiltinStrNCopy

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.Own

ll_def snMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nounwind uwtable
define dso_local void @copy_s(ptr noundef %0, ptr noundef %1, i64 noundef %2) local_unnamed_addr #0 {
  %4 = tail call ptr @strncpy(ptr noundef %0, ptr noundef %1, i64 noundef %2) #2
  ret void
}

declare ptr @strncpy(ptr noundef, ptr noundef, i64 noundef) local_unnamed_addr

attributes #0 = { nounwind uwtable }
attributes #2 = { nobuiltin nounwind }
"

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- The call site's function attributes (`#2`; `nobuiltin` changes no semantics). -/
abbrev siteS : FnAttrs := { nounwind := true }

/-- Four zero bytes. -/
def zeros : List (BitVec 8) := [0#8, 0#8, 0#8, 0#8]

/-- `"abcd"`, without its NUL: `strncpy` of 4 bytes copies it verbatim. -/
def abcd : List (BitVec 8) := [0x61#8, 0x62#8, 0x63#8, 0x64#8]

/-- The caller's state: the destination block, then the source block, no activation. -/
def sC : St := { mem := globalsMem [.ints 8 zeros, .ints 8 abcd] }

/-- Both accesses are allowed at `sC`. -/
theorem sC_strnOK : StrNCopyOK (gptr 0) (gptr 1) abcd.length sC :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The destination's cells and the source's bytes, owned at `sC`. -/
theorem sC_own : own (ownOut (gptr 0) abcd.length (arrCells (gptr 0) (intBytes 8 zeros)) ∗
    ownBytes (gptr 1) Perm.full abcd) sC.mem :=
  own_sep_blockPt (by decide) (fun _ h₁ h₂ => by
      have := h₁.1.symm.trans h₂.1; simp [gptr] at this)
    (own_ownArr_of_holds (q := gptr 0) (bs := intBytes 8 zeros) (by decide +kernel))
    (own_ownArr_of_holds (by decide +kernel))

/-- `strncpy`'s contract at `copy_s`'s call site, from `sC`: `"abcd"` copied in full. -/
example : Applies (ltripleL_call_strncpy (w := Who.main) (cfg := {}) (m := snMod) (d := 0) rfl rfl
    rfl (site := siteS) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (gptr 0) (gptr 1) Perm.full
    (arrCells (gptr 0) (intBytes 8 zeros)) abcd (by decide) (by decide) rfl
    [.ptr 0, .ptr 0, .int 64] sC) sC := by
  concrete_applies using sC_strnOK, sC_own

end LLVM2Lean.Tests.IR.Own.BuiltinStrNCopy

/-!
## A client of the built-in `strcpy`, proved at call level

```c
char *cp(char *d, const char *s) { return strcpy(d, s); }
```

At `-O1` for x86-64 Linux the call stays a call of the C library's `strcpy`, a built-in of the
semantics (`Libc.StrWriteFn.strcpy`). The IR below is written by hand in Clang's shape: the
declaration LLVM 23.1.6 infers (`BuildLibCalls.cpp`: `returned`, `noalias` and `writeonly` on the
destination, `noalias`, `readonly` and `captures(none)` on the source), and the call site's
`noundef nonnull dereferenceable(1)` on both arguments. `cp`'s own parameters are kept plain
(`ptr noundef`), so the call is entered without roots.

**Contract** (`cp_call`): from a caller state `s₀` whose active functions are the module's
(`activeOK`), with the source string `xs` (no zero byte) readable and its read let through, the
destination's `|xs| + 1` bytes writable and the write let through, its first byte readable (the
call site's `dereferenceable(1)`) (`CpArgsOK`), the destination's cells owned in full whatever they
hold (with its block's record: the source is in another block) and the source's string owned at
any permission, the call returns `d`, the destination holds the string and its NUL, the source is
unchanged, and the caller keeps its stack and its blocks' records (`KeptG`); no UB, no divergence.
The caller's `returned` check of the result passes (`retdBad_of_first`). No hypothesis: the
built-in's call is proved by its contract (`ltripleL_call_strcpy`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.BuiltinStrCopy

ll_def cpsMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local ptr @cp(ptr noundef %0, ptr noundef %1) local_unnamed_addr #0 {
  %3 = tail call ptr @strcpy(ptr noundef nonnull dereferenceable(1) %0, ptr noundef nonnull dereferenceable(1) %1) #2
  ret ptr %3
}

declare ptr @strcpy(ptr noalias noundef returned writeonly, ptr noalias noundef readonly captures(none)) local_unnamed_addr

attributes #0 = { nounwind uwtable }
attributes #2 = { nounwind }
"

section
variable [Who]

/-- The call site's function attributes (`#2`). -/
abbrev siteS : FnAttrs := { nounwind := true }

/-- The call's arguments. -/
abbrev argsS (d s : Ptr) : List Val := [.ptr (.val d), .ptr (.val s)]

/-- **What `cp`'s call asks of the caller's state**: the source's string readable and its read let
through (`CStrOK`), the destination's `n + 1` bytes writable and the write let through, and its
first byte readable (the call site's `dereferenceable(1)`). -/
def CpArgsOK (d s : Ptr) (n : Nat) (st : St) : Prop :=
  CStrOK s n st ∧ AccessOK (globOf st.mem) d (n + 1) 1 .write ∧ st.passesPtr d true = true ∧
    RangeOK (globOf st.mem) d 1

/-- **The block's state before the call**, inside the call of `cp` from `s₀`: the caller's blocks'
records (`InCallG`), `CpArgsOK`'s facts, both blocks alive, the pointers' addresses `ad` and
`as`. -/
structure InvS (s₀ : St) (d s : Ptr) (n : Nat) (ad as : BitVec 64) (st : St) : Prop where
  inG : InCallG 0 s₀ st
  src : CStrOK s n st
  dstW : AccessOK (globOf st.mem) d (n + 1) 1 .write
  dstP : st.passesPtr d true = true
  rangeD : RangeOK (globOf st.mem) d 1
  liveD : ∃ k, st.mem.meta? d.blk = some k ∧ k.live = .alive
  liveS : ∃ k, st.mem.meta? s.blk = some k ∧ k.live = .alive
  addrD : st.mem.addrOf d = some ad
  addrS : st.mem.addrOf s = some as

/-- **After the call**: the caller's records, the destination's block. -/
def InvA (s₀ : St) (d : Ptr) (st : St) : Prop :=
  InCallG 0 s₀ st ∧ (st.mem.meta? d.blk).isSome = true

/-- The cut map: the one block, from its entry. -/
def cutS (s₀ : St) (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte)
    (xs : List (BitVec 8)) (ad as : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, st, _, r => ρ = (argsS d s).toArray ∧ InvS s₀ d s xs.length ad as st ∧
      (ownOut d (xs.length + 1) f ∗ ownBytes s π (xs ++ [0#8])) r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem InvS.top {s₀ : St} {d s : Ptr} {n : Nat} {ad as : BitVec 64} {st : St}
    (h : InvS s₀ d s n ad as st) : TopFrameEmpty st.mem := h.inG.frame

theorem InvA.top {s₀ : St} {d : Ptr} {st : St} (h : InvA s₀ d st) : TopFrameEmpty st.mem :=
  h.1.frame

/-- The call site's check of `%0`: `noundef nonnull dereferenceable(1)` with the declaration's
`noundef`. -/
theorem InvS.ptrD {s₀ : St} {d s : Ptr} {n : Nat} {ad as : BitVec 64} {st : St}
    (h : InvS s₀ d s n ad as st) (h0 : ad ≠ 0) :
    PtrArgsOK st.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }] d :=
  ptrArgsOK_of_range (L := 1) rfl (Nat.le_refl 1) h.rangeD h.liveD h.addrD h0

/-- The call site's check of `%1`, as `%0`'s. -/
theorem InvS.ptrS {s₀ : St} {d s : Ptr} {n : Nat} {ad as : BitVec 64} {st : St}
    (h : InvS s₀ d s n ad as st) (h0 : as ≠ 0) :
    PtrArgsOK st.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }] s :=
  ptrArgsOK_of_range (L := n + 1) rfl (Nat.le_add_left 1 n) h.src.1 h.liveS h.addrS h0

/-- The call's pointer result, checked against no attribute: its block exists. -/
theorem InvA.ptrD {s₀ : St} {d : Ptr} {st : St} (h : InvA s₀ d st) :
    PtrArgsOK st.mem [{}, {}] d :=
  ptrArgsOK_of_meta h.2

/-- The function's pointer result, checked against no attribute: its block exists. -/
theorem InvA.ptrRet {s₀ : St} {d : Ptr} {st : St} (h : InvA s₀ d st) : PtrArgOK st.mem {} d :=
  PtrArgOK.of_meta h.2 rfl rfl rfl rfl

/-- **The call of `strcpy` at `cp`'s call site**: `ltripleL_call_strcpy` through
`ltripleL_call_keepTo`, the declaration's pointer checks passing on existing blocks
(`DeclPtrOK.of_ptrParamOK`), the caller's records kept (`InCallG.keptG`). -/
theorem strcpy_site (s₀ : St) (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte)
    (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8) (ad as : BitVec 64) (tys : List Ty)
    (G : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} cpsMod ⟨.decl 0, argsS d s, tys, siteS⟩)
      (fun _ st _ r => InvS s₀ d s xs.length ad as st ∧
        ((ownOut d (xs.length + 1) f ∗ ownBytes s π (xs ++ [0#8])) ∗ G) r)
      (fun v _ st _ r => v = .ret (.ptr (.val d)) ∧ InvA s₀ d st ∧
        ((ownBytes d Perm.full (xs ++ [0#8]) ∗ ownBytes s π (xs ++ [0#8])) ∗ G) r)
      QE DivPost.total :=
  ltripleL_call_keepTo (fun _ h => ⟨h.src, h.dstW, h.dstP,
      DeclPtrOK.of_ptrParamOK (by decide +kernel) (AccessOK.meta_isSome h.dstW),
      DeclPtrOK.of_ptrParamOK (by decide +kernel) h.src.1.meta_isSome⟩)
    (fun _ _ h hk => ⟨h.inG.keptG hk, hk.meta_isSome (AccessOK.meta_isSome h.dstW)⟩)
    (fun s₁ => ltripleL_call_strcpy rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) d s π f xs hnz rfl tys s₁) G QE

/-- **`cp`'s block inside the call from `s₀`**, total: it returns `d`, the destination holds the
string, the source is unchanged, the caller keeps its stack and records (`KeptG s₀`); no UB. The
caller's `returned` check of the call's result passes (`retdBad_of_first`). -/
theorem cp_body (s₀ : St) (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte)
    (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8) (ad as : BitVec 64) (h0d : ad ≠ 0)
    (h0s : as ≠ 0) :
    LTriple stL (runBM (fnBody {} cpsMod (Module.call {} cpsMod) 0 cpsMod.f0)
        (0, (argsS d s).toArray))
      (fun _ st _ r => InvS s₀ d s xs.length ad as st ∧
        (ownOut d (xs.length + 1) f ∗ ownBytes s π (xs ++ [0#8])) r)
      (fun v _ st _ r => (v = .ret (.ptr (.val d)) ∧ KeptG s₀ st) ∧
        (ownBytes d Perm.full (xs ++ [0#8]) ∗ ownBytes s π (xs ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hPd : ∀ st, InvS s₀ d s xs.length ad as st →
      PtrArgsOK st.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }] d :=
    fun _ h => h.ptrD h0d
  have hPs : ∀ st, InvS s₀ d s xs.length ad as st →
      PtrArgsOK st.mem [{ noundef := true, nonnull := true, deref := 1 }, { noundef := true }] s :=
    fun _ h => h.ptrS h0s
  have hR : (CalleeLate.of cpsMod (argsS d s) false (.decl 0)).retdBad (.ptr (.val d)) = false :=
    retdBad_of_first rfl (by decide +kernel) _ _
  have hW : (CalleeLate.of cpsMod (argsS d s) false (.decl 0)).why? (.ptr (.val d)) = none :=
    why?_of_first rfl (by decide +kernel) _ _
  refine (LTriple.runBM_total (cutS s₀ d s π f xs ad as) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutS] specs [strcpy_site s₀ d s π f xs hnz ad as,
      ltripleL_popFrame_keptG s₀ (InvA s₀ d) (fun _ h => h.1)]
      using InvS.top, InvA.top, hPd, hPs, InvA.ptrD, InvA.ptrRet
    -- The caller's `returned` check of the result, left by the walk with `CalleeLate.of` unfolded.
    -- The caller's checks of the result, left by the walk with `CalleeLate.of` unfolded: the
    -- `returned` check (`retdBad_of_first`), and its diagnostic `why?`, from the walk's facts.
    all_goals first
      | exact absurd (hR.symm.trans (by assumption)) Bool.false_ne_true
      | exact absurd (hW.symm.trans (by assumption)) (by simp)
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- An accessible range stays accessible in a memory with the same blocks. -/
theorem AccessOK.of_blocks {m m' : Mem} {q : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK (globOf m) q n a acc) (hb : m'.blocks = m.blocks) :
    AccessOK (globOf m') q n a acc := by
  have hg : (globOf m').blocks = (globOf m).blocks := by simp only [globOf, hb]
  obtain ⟨h0, k, hk, rest⟩ := h
  exact ⟨h0, k, by rw [hg]; exact hk, rest⟩

/-- A readable range's offset lies within its block. -/
theorem RangeOK.off_le {m : Mem} {q : Ptr} {n : Nat} {k : BlockMeta}
    (hr : RangeOK (globOf m) q n) (hk : m.meta? q.blk = some k) : q.off.toNat ≤ k.size := by
  obtain ⟨⟨-, kg, hkg, -, -, hs, -⟩, -⟩ := hr
  simp only [globOf, Array.getElem?_map] at hkg
  obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hkg
  have : k' = k := Option.some.inj ((show m.meta? q.blk = some k' from hk').symm.trans hk)
  subst this
  exact Nat.le_trans (Nat.le_add_right _ _) hs

/-- `cp`'s activation (no `memory(...)`, no rooted parameter) lets every access pass. -/
theorem act_passes (n : Nat) (T : List Root) (wr : Bool) :
    ((cpsMod.f0.attrs.meet {}).act n).passes T wr = true := by
  cases wr <;> simp [Act.passes, Act.basedOn, FnAttrs.act, Act.right, Act.tracksWrites] <;>
    decide +kernel

/-- The entry, run from the caller state `s₀`: inside the call, `CpArgsOK`'s facts kept. -/
theorem enter_invS (d s : Ptr) (n : Nat) (ad as : BitVec 64) (s₀ : St) (hc : CpArgsOK d s n s₀)
    (hld : ∃ k, s₀.mem.meta? d.blk = some k ∧ k.live = .alive)
    (hls : ∃ k, s₀.mem.meta? s.blk = some k ∧ k.live = .alive)
    (had : s₀.mem.addrOf d = some ad) (has : s₀.mem.addrOf s = some as) :
    InvS s₀ d s n ad as (enterSt {} 0 (cpsMod.f0.attrs.meet {}) s₀) := by
  have hroot : rootsNeeded {} cpsMod.f0 {} (argsS d s) = false := by root_simp
  have hi := InCallR.enter {} 0 cpsMod.f0 {} (argsS d s) s₀
  rw [enterR_of_unrooted s₀ hroot] at hi
  have hm : (enterSt {} 0 (cpsMod.f0.attrs.meet {}) s₀).mem.blocks = s₀.mem.blocks := rfl
  have hmeta : ∀ b, (enterSt {} 0 (cpsMod.f0.attrs.meet {}) s₀).mem.meta? b = s₀.mem.meta? b :=
    fun b => by simp only [Mem.meta?, hm]
  obtain ⟨⟨hr, hps⟩, hw, hpd, hrd⟩ := hc
  exact ⟨InCallKept.inCallG ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩,
    ⟨hr.of_blocks hm, passesPtr_pushAct hps rfl hmeta (act_passes _ _ _)⟩,
    AccessOK.of_blocks hw hm, passesPtr_pushAct hpd rfl hmeta (act_passes _ _ _),
    hrd.of_blocks hm, by rw [hmeta]; exact hld, by rw [hmeta]; exact hls,
    by simp only [Mem.addrOf, hmeta]; exact had, by simp only [Mem.addrOf, hmeta]; exact has⟩

/-- **`cp`, called**, total, at `-O1`: from a caller state `s₀` whose active functions are the
module's (`activeOK`; `cp` is not `norecurse`, so it may be active), of `CpArgsOK` (the source's
string readable and its read let through, the destination's `|xs| + 1` bytes writable and the write
let through, its first byte readable), the destination's cells owned in full whatever they hold,
with its block's record (so the source is in another block), and the source's string `xs` (no zero
byte) and its NUL owned at any permission, the call returns `d`, the destination holds the string
and its NUL, the source is unchanged, and the caller keeps its stack and its blocks' records
(`KeptG`); no run has UB or diverges. Any other owned memory passes the call. No hypothesis: the
call of the built-in `strcpy` inside is proved (`ltripleL_call_strcpy`), and the caller's
`returned` check of its result passes (`retdBad_of_first`). -/
theorem cp_call (d s : Ptr) (π : Perm) (f : BlockId × Nat → Option Byte) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} cpsMod ⟨.fn 0, argsS d s, tys, {}⟩)
      (fun _ st _ r => (st = s₀ ∧ activeOK cpsMod st ∧ CpArgsOK d s xs.length st) ∧
        (ownOut d (xs.length + 1) f ∗ ownBytes s π (xs ++ [0#8])) r)
      (fun v _ st _ r => (v = .ret (.ptr (.val d)) ∧ KeptG s₀ st) ∧
        (ownBytes d Perm.full (xs ++ [0#8]) ∗ ownBytes s π (xs ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_fact_of_own (fun st => (∃ k, st.mem.meta? d.blk = some k ∧ k.live = .alive) ∧
      (∃ k, st.mem.meta? s.blk = some k ∧ k.live = .alive) ∧ st.mem.Wf)
    (fun _ c b hw hj hb _ => ?_) ?_
  · obtain ⟨b₁, b₂, hjb, hd', hs'⟩ := hb
    obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
    obtain ⟨c₂, hc₂⟩ := (ViewPart.split hjb ⟨c, hj⟩).2
    exact ⟨blockPt_alive hc₁ hd', blockPt_alive hc₂ hs', hw⟩
  refine ltripleL_pure_of (φ := CpArgsOK d s xs.length s₀ ∧
      (∃ k, s₀.mem.meta? d.blk = some k ∧ k.live = .alive) ∧
      (∃ k, s₀.mem.meta? s.blk = some k ∧ k.live = .alive) ∧ s₀.mem.Wf)
    (fun _ st _ _ ⟨⟨⟨hs, _, hc⟩, hφ⟩, _⟩ => by subst hs; exact ⟨hc, hφ⟩)
    fun ⟨hc, ⟨kd, hkd, hkdl⟩, ⟨ks, hks, hksl⟩, hw⟩ => ?_
  obtain ⟨ad, had, h0d⟩ := Mem.addrOf_ne_zero_of_placed hw.placed hkd hc.2.2.2.1.1
    (RangeOK.off_le hc.2.2.2 hkd)
  obtain ⟨as, has, h0s⟩ := Mem.addrOf_ne_zero_of_placed hw.placed hks hc.1.1.1.1
    (RangeOK.off_le hc.1.1 hks)
  refine ltripleL_call_fn cpsMod.get_f0 _ _ _ (Ψ := fun ρ _ st _ r =>
      ρ = (argsS d s).toArray ∧ InvS s₀ d s xs.length ad as st ∧
        (ownOut d (xs.length + 1) f ∗ ownBytes s π (xs ++ [0#8])) r)
    ((ltripleL_enterFn {} cpsMod 0 (argsS d s) {}
      (Ψ := fun ρ _ st _ => ρ = (argsS d s).toArray ∧ InvS s₀ d s xs.length ad as st)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
      (ownOut d (xs.length + 1) f ∗ ownBytes s π (xs ++ [0#8]))).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o st h ⟨⟨hs, hna, _⟩, _⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded {} cpsMod.f0 {} (argsS d s) = false := by root_simp
    refine (Spec.enterFnR cpsMod.get_f0 rfl _ _).le_wp o st h
      ⟨NorecOK.of_module rfl hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta (AccessOK.meta_isSome hc.2.1) rfl rfl rfl rfl))
        (.cons (ArgOK.forEntry_ptr rfl rfl
          (PtrArgOK.of_meta hc.1.1.meta_isSome rfl rfl rfl rfl)) (.nil _ _)), trivial, ?_, ?_⟩
    · rw [enterR_of_unrooted st hroot]
    · rw [enterR_of_unrooted st hroot]
      exact enter_invS d s xs.length ad as st hc ⟨kd, hkd, hkdl⟩ ⟨ks, hks, hksl⟩ had has
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact cp_body s₀ d s π f xs hnz ad as h0d h0s

end

end LLVM2Lean.Tests.IR.Own.BuiltinStrCopy

/-! ## Clients: `strcat`'s and `strncpy`'s padded contracts at call sites, from concrete states -/

namespace LLVM2Lean.Tests.IR.Own.BuiltinStrCat

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.Own

ll_def scMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nounwind uwtable
define dso_local void @cat_s(ptr noundef %0, ptr noundef %1) local_unnamed_addr #0 {
  %3 = tail call ptr @strcat(ptr noundef %0, ptr noundef %1) #2
  ret void
}

; Function Attrs: nounwind uwtable
define dso_local void @pad_s(ptr noundef %0, ptr noundef %1, i64 noundef %2) local_unnamed_addr #0 {
  %4 = tail call ptr @strncpy(ptr noundef %0, ptr noundef %1, i64 noundef %2) #2
  ret void
}

declare ptr @strcat(ptr noundef, ptr noundef) local_unnamed_addr

declare ptr @strncpy(ptr noundef, ptr noundef, i64 noundef) local_unnamed_addr

attributes #0 = { nounwind uwtable }
attributes #2 = { nobuiltin nounwind }
"

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- The call sites' function attributes (`#2`; `nobuiltin` changes no semantics). -/
abbrev siteS : FnAttrs := { nounwind := true }

/-- `strcat`'s declaration. -/
def catDecl : Decl := scMod.decls[0]!

/-- `"ab"`, without its NUL. -/
def ab : List (BitVec 8) := [0x61#8, 0x62#8]

/-- `"cd"`, without its NUL. -/
def cd : List (BitVec 8) := [0x63#8, 0x64#8]

/-- The destination's six bytes: `"ab"`, its NUL, and three zero bytes of room. -/
def abRoom : List (BitVec 8) := ab ++ [0#8] ++ [0#8, 0#8, 0#8]

/-- The caller's state for `strcat`: the destination block, then the source block holding `"cd"`
and its NUL, no activation. -/
def sC : St := { mem := globalsMem [.ints 8 abRoom, .ints 8 (cd ++ [0#8])] }

/-- `strcat`'s accesses are allowed at `sC`. -/
theorem sC_catOK : StrcatArgsOK (paramAt catDecl.paramAttrs 0) (paramAt catDecl.paramAttrs 1)
    (gptr 0) (gptr 1) ab.length cd.length sC :=
  ⟨⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
    ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel),
    DeclPtrOK.of_ptrParamOK (by decide +kernel) (by decide +kernel)⟩

/-- The destination's six cells and the source's string, owned at `sC`. -/
theorem sC_own : own (ownOut (gptr 0) abRoom.length (arrCells (gptr 0) (intBytes 8 abRoom)) ∗
    ownBytes (gptr 1) Perm.full (cd ++ [0#8])) sC.mem :=
  own_sep_blockPt (by decide) (fun _ h₁ h₂ => by
      have := h₁.1.symm.trans h₂.1; simp [gptr] at this)
    (own_ownArr_of_holds (q := gptr 0) (bs := intBytes 8 abRoom) (by decide +kernel))
    (own_ownArr_of_holds (by decide +kernel))

/-- `strcat`'s contract at `cat_s`'s call site, from `sC`: `"cd"` appended to `"ab"`. -/
example : Applies (ltripleL_call_strcat (w := Who.main) (cfg := {}) (m := scMod) (d := 0) rfl rfl
    (site := siteS) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (gptr 0) (gptr 1) Perm.full abRoom.length
    (arrCells (gptr 0) (intBytes 8 abRoom)) ab cd (by decide) (by decide)
    (strAt_arrCells _ _ _) (by decide) rfl [.ptr 0, .ptr 0] sC) sC := by
  concrete_applies using sC_catOK, sC_own

/-- The destination after the call: `"abcd"`, its NUL, then the last zero byte. -/
example : (List.range 6).map (fun i => catCells (gptr 0) ab cd (arrCells (gptr 0)
    (intBytes 8 abRoom)) ((gptr 0).blk, (gptr 0).off.toNat + i)) =
      (intBytes 8 [0x61#8, 0x62#8, 0x63#8, 0x64#8, 0#8, 0#8]).map some := by
  decide +kernel

/-- Six bytes of `0xff`: the destination of the padded copy. -/
def ones6 : List (BitVec 8) := [0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8]

/-- The caller's state for `strncpy`: the destination block, then the source block holding `"ab"`
and its NUL, no activation. -/
def sP : St := { mem := globalsMem [.ints 8 ones6, .ints 8 (ab ++ [0#8])] }

/-- `strncpy`'s accesses are allowed at `sP`: the source's three bytes read, the six written. -/
theorem sP_padOK : StrNPadOK (gptr 0) (gptr 1) ab.length 6 sP :=
  ⟨⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The destination's cells and the source's string, owned at `sP`. -/
theorem sP_own : own (ownOut (gptr 0) 6 (arrCells (gptr 0) (intBytes 8 ones6)) ∗
    ownBytes (gptr 1) Perm.full (ab ++ [0#8])) sP.mem :=
  own_sep_blockPt (by decide) (fun _ h₁ h₂ => by
      have := h₁.1.symm.trans h₂.1; simp [gptr] at this)
    (own_ownArr_of_holds (q := gptr 0) (bs := intBytes 8 ones6) (by decide +kernel))
    (own_ownArr_of_holds (by decide +kernel))

/-- `strncpy`'s padded contract at `pad_s`'s call site, from `sP`: `"ab"` and four NULs. -/
example : Applies (ltripleL_call_strncpy_pad (w := Who.main) (cfg := {}) (m := scMod) (d := 1) rfl
    rfl rfl (site := siteS) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (gptr 0) (gptr 1) Perm.full
    (arrCells (gptr 0) (intBytes 8 ones6)) ab (by decide) 6 (by decide) rfl
    [.ptr 0, .ptr 0, .int 64] sP) sP := by
  concrete_applies using sP_padOK, sP_own

/-- What the padded copy leaves: `"ab"`, then NULs to the sixth byte. -/
example : ab ++ List.replicate (6 - ab.length) 0#8 = [0x61#8, 0x62#8, 0#8, 0#8, 0#8, 0#8] := by
  decide

end LLVM2Lean.Tests.IR.Own.BuiltinStrCat
