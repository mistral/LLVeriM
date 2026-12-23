import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.BuiltinConv
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.WriterPair
import LLVM2Lean.IR.Own.WriterCall
import LLVM2Lean.IR.Own.Arr32
import LLVM2Lean.IR.Own.BuiltinMem

/-!
# A client of `strtol` that tests `errno`, proved at call level

`overflows` sets `errno` to 0, calls `strtol(s, NULL, 10)` and returns whether `errno` is then
`ERANGE` (`overflows_call`), in its module as the start link leaves it (`errLinked`). Its own
`store` and `load` of `errno` pass the effect check on the fast path (`StG.accessFree`): the
per-pointer route (`StG.passesPtr`) excludes the `errno` block. So
the block's invariant keeps `StG.accessFree` (`InvE`): `overflows` has no `memory(...)` and its
parameter no attribute that roots it, its entry keeps the caller's (`accessFree_enter`), and the
two built-ins change only the memory and the oracle's counters (`InvE.ticks`).

The block is walked by `llvm_lvcgen` with the store and the load of `errno` as owned `i32`
accesses (`ltripleL_storeErrno`, `ltripleL_loadErrno`), and the pointer result of
`__errno_location` checked against its return attributes by `Spec.checkAttrsAll_ptrArgs`, tagged
`lspec_pres` locally: the walk's table has lifts for integer and `void` results only
(`IR/Own/CallBody.lean`).

After `initModule` of the linked module, the link's `errno` object holds 0, owned in full, with
the call's facts on it (`overflows_init`): the state fact `ErrnoAt` and the guard of a store to it,
from its block's record. With the call, that is the idiom `errno = 0; strtol(…); errno == ERANGE`
from the module's initial state (`overflows_end_to_end`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  MProp MemModel

namespace LLVM2Lean.Tests.IR.Own.ErrnoClient

/- `overflows.c` (`errno = 0; strtol(s, NULL, 10); return errno == ERANGE;`), written by hand in the
form of Clang 23's `-O1` output for x86-64 Linux, not compiled; without metadata and string
attributes. -/
ll_def errMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define dso_local i32 @overflows(ptr noundef %0) local_unnamed_addr #0 {
  %2 = tail call ptr @__errno_location() #3
  store i32 0, ptr %2, align 4
  %3 = tail call i64 @strtol(ptr noundef %0, ptr noundef null, i32 noundef 10) #4
  %4 = load i32, ptr %2, align 4
  %5 = icmp eq i32 %4, 34
  %6 = zext i1 %5 to i32
  ret i32 %6
}

declare ptr @__errno_location() local_unnamed_addr #1

declare i64 @strtol(ptr noundef, ptr noundef, i32 noundef) local_unnamed_addr #2

attributes #0 = { nounwind uwtable }
attributes #1 = { mustprogress nofree nosync nounwind willreturn memory(none) }
attributes #2 = { mustprogress nofree nounwind willreturn }
attributes #3 = { nounwind willreturn memory(none) }
attributes #4 = { nounwind }
"

/-- **`overflows`'s module as the start link leaves it**, without the start function: the link's
`errno` object is its one global, local to it (`Start.linkGlobals`, `Start.errnoLocals`). The
functions and declarations keep their indices. -/
def errLinked : Module :=
  { errMod with globals := #[Start.errnoGlobal], localGlobals := [0] }

-- They are the start link's object for `errMod`, which needs one, and `Start.errnoAddr` finds it.
example : errMod.globals.size = 0 ∧ errMod.localGlobals = [] := by decide +kernel
example : Start.needsErrno errMod = true := by decide +kernel
example : (Start.linkGlobals errMod).map (·.name) = errLinked.globals.map (·.name) ∧
    Start.errnoLocals errMod = errLinked.localGlobals := by decide +kernel
example : Start.errnoAddr errLinked #[⟨1, 0, []⟩] = some ⟨1, 0, []⟩ := by decide +kernel

theorem errLinked_f0 : errLinked.funcs[0]? = some errMod.f0 := errMod.get_f0

/-- `__errno_location`'s declaration in `overflows`'s module. -/
def errnoDecl : Decl := errLinked.decls[0]?.get (by decide +kernel)

/-- `strtol`'s declaration in `overflows`'s module. -/
def strtolDecl : Decl := errLinked.decls[1]?.get (by decide +kernel)

theorem errnoDecl_eq : errLinked.decls[0]? = some errnoDecl := (Option.some_get _).symm

theorem strtolDecl_eq : errLinked.decls[1]? = some strtolDecl := (Option.some_get _).symm

/-- The call site of `__errno_location` (`#3 = { nounwind willreturn memory(none) }`). -/
abbrev siteE : FnAttrs :=
  { mem := { argmem := .none, inaccessiblemem := .none, errnomem := .none, other := .none },
    nounwind := true, willreturn := true }

/-- The call site of `strtol` (`#4 = { nounwind }`). -/
abbrev siteS : FnAttrs := { nounwind := true }

/-- The declarations are the built-ins, and their static checks pass at their call sites. -/
example : errnoDecl.builtin? = some .errnoLocation ∧
    strtolDecl.builtin? = some (.conv (.strtol false false .c17)) := by
  decide +kernel

example : callOK .errnoLocation errnoDecl siteE = true := by decide +kernel

example : callOK (.conv (.strtol false false .c17)) strtolDecl siteS = true ∧
    ptrDeclOK (paramAt strtolDecl.paramAttrs 0) = true ∧
    ptrDeclOK (paramAt strtolDecl.paramAttrs 1) = true ∧
    intParamOK (paramAt strtolDecl.paramAttrs 2) = true ∧
    envPasses (strtolDecl.attrs.meet siteS) false = true ∧
    errnoPasses (strtolDecl.attrs.meet siteS) = true := by
  decide +kernel

/-- `overflows`'s entry gives `%0` no root: no attribute of its parameter or function asks for
one. -/
theorem rootsNeeded_eq (p : Ptr) : rootsNeeded {} errMod.f0 {} [.ptr (.val p)] = false := by
  root_simp

/-! ## `overflows`, proved at call level

```c
int overflows(const char *s) { errno = 0; strtol(s, NULL, 10); return errno == ERANGE; }
```
-/

/-- **A range error of `strtol` in base 10** on the bytes `bs`: a subject whose value lies outside
`long`'s range (`Libc.strtolVal`'s flag). -/
def rangeErr (bs : List UInt8) : Bool :=
  match Libc.scanInt false 10 bs with
  | none => false
  | some (neg, mag, _) => (Libc.strtolVal false neg mag).2

theorem rangeErr_iff (bs : List UInt8) : rangeErr bs = true ↔
    ∃ neg mag k, Libc.scanInt false 10 bs = some (neg, mag, k) ∧
      (Libc.strtolVal false neg mag).2 = true := by
  unfold rangeErr
  split
  · rename_i h
    exact ⟨fun h' => absurd h' (by decide), fun ⟨_, _, _, h', _⟩ => by rw [h] at h'; cases h'⟩
  · rename_i neg mag k h
    refine ⟨fun h' => ⟨neg, mag, k, h, h'⟩, fun ⟨_, _, _, h', h''⟩ => ?_⟩
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact h''

section
variable [Who]

/-- The string's bytes with the terminator. -/
abbrev Str (xs : List (BitVec 8)) : List (BitVec 8) := xs ++ [0#8]

/-- **What the block keeps inside the call from `s₀`**: inside the call with the caller's records
(`InCallG`), no activation restricting an access (`StG.accessFree`, the route of the module's own
`errno` accesses), the string's read passing the activations and its bytes readable, the `errno`
object at block `b` and accessible to an aligned 4-byte write, the null block present (the null
argument's check). -/
structure InvE (s₀ : St) (p : Ptr) (n : Nat) (b : BlockId) (s : St) : Prop where
  inG : InCallG 0 s₀ s
  free : s.accessFree = true
  pass : s.passesPtr p false = true
  range : RangeOK (globOf s.mem) p (n + 1)
  errno : ErrnoAt s b
  acc : AccessOK (globOf s.mem) (errnoPtr b) 4 4 .write
  null : (s.mem.meta? 0).isSome = true

/-- The cut map: the one block, from its entry. -/
def cutE (s₀ : St) (p : Ptr) (π : Perm) (xs : List (BitVec 8)) (b : BlockId) (v : BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val p)] ∧ InvE s₀ p xs.length b s ∧
      (ownBytes p π (Str xs) ∗ ownErrno b v) r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem InvE.top {s₀ : St} {p : Ptr} {n : Nat} {b : BlockId} {s : St} (h : InvE s₀ p n b s) :
    TopFrameEmpty s.mem := h.inG.frame

theorem InvE.isFree {s₀ : St} {p : Ptr} {n : Nat} {b : BlockId} {s : St} (h : InvE s₀ p n b s) :
    s.accessFree = true := h.free

/-- With the `errno` object named and no activation restricting an access, no activation excludes
its write. -/
theorem errnoWritable_of_free {s : St} {b : BlockId} (hf : s.accessFree = true)
    (hE : ErrnoAt s b) : ErrnoWritable s := by
  have he : s.addrs.errno.isNone = false := by
    have h1 := hE.1
    unfold Libc.errnoHere? at h1
    split at h1
    · rw [h1]; rfl
    · cases h1
  have hall : s.acts.all (·.errnomem == .readwrite) = true := by
    simp only [StG.accessFree, he, Bool.false_or, Bool.and_eq_true] at hf
    exact hf.2.2
  have ht : s.tagged = false := by
    simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact hf.2.1.1
  unfold ErrnoWritable
  refine ⟨?_, by simp [ht]⟩
  rw [List.any_eq_false]
  intro a ha
  have := List.all_eq_true.mp hall a ha
  rw [beq_iff_eq] at this
  simp [this, Access.excludes]

/-- `InvE` survives a step that changed only the memory and the oracle's counters, the global part
kept (a built-in's call, the block's own store). -/
theorem InvE.ticks {s₀ : St} {p : Ptr} {n : Nat} {b : BlockId} {s s' : St} (h : InvE s₀ p n b s)
    (hM : MemTicksOnly s s') (hg : globOf s'.mem = globOf s.mem) : InvE s₀ p n b s' := by
  have hM' : (s.setMem s'.mem).setTicks s'.ticks = s' := hM
  have ha : s'.acts = s.acts := (congrArg (·.acts) hM'.symm : _)
  have hd : s'.addrs = s.addrs := (congrArg (·.addrs) hM'.symm : _)
  have hk := keptG_of_memTicksOnly hM hg
  have hb : (globOf s'.mem).blocks = (globOf s.mem).blocks := by rw [hg]
  refine ⟨h.inG.keptG hk, ?_, ?_, by rw [hg]; exact h.range, h.errno.congr (by rw [hd]) hb,
    by rw [hg]; exact h.acc, hk.meta_isSome h.null⟩
  · rw [← hM']
    simp only [St.accessFree_setMem, St.accessFree_setTicks]
    exact h.free
  · rw [St.passesPtr_congr (s := s) (s' := s') (q := p) ha (kind_of_globBlocks hb p.blk) _
      (by rw [hd])]
    exact h.pass

/-- **The store of `x` into the `errno` object** (`llvm_lvcgen`'s form): `errno ↦ v` becomes
`errno ↦ x`; the fact `Φ`, which gives the write guard and which a write keeping the global part
keeps, and the framed `F` pass; no error. -/
theorem ltripleL_storeErrno {b : BlockId} (Φ : St → Prop)
    (hA : ∀ s, Φ s → AccessOK (globOf s.mem) (errnoPtr b) 4 4 .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (v x : BitVec 32)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (memWrite (·.store (.int 32) (.val (errnoPtr b)) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownErrno b v ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownErrno b x ∗ F) r) QE D := by
  have h := ltripleL_storeInt_ownInts (w := 32) (q := errnoPtr b) (xs := [v]) (i := 0) (a := 4)
    (v := .int 32 (.val x)) (x := x) (by decide) (by simp) (by simp [errnoPtr]) rfl Φ
    (fun s h => by rw [Nat.zero_mul, Ptr.add_zero]; exact hA s h) hkeep F QE D
  simp only [Nat.zero_mul, Ptr.add_zero, List.set_cons_zero] at h
  exact h

/-- **The load of the `errno` object** (`llvm_lvcgen`'s form): it answers `v`; `errno ↦ v`, the
framed `F` and the fact `Φ`, which gives the access guard, are kept; no error. -/
theorem ltripleL_loadErrno {b : BlockId} (Φ : St → Prop)
    (hA : ∀ s, Φ s → AccessOK (globOf s.mem) (errnoPtr b) 4 4 .write) (v : BitVec 32)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (loadInt 32 (.val (errnoPtr b)) 4)
      (fun _ s _ r => Φ s ∧ (ownErrno b v ∗ F) r)
      (fun w _ s _ r => w = .int 32 (.val v) ∧ Φ s ∧ (ownErrno b v ∗ F) r) QE D := by
  have h := ltripleL_loadInt_ownInts (w := 32) (q := errnoPtr b) (π := Perm.full) (xs := [v])
    (i := 0) (a := 4) (by decide) (by simp) (by simp [errnoPtr]) Φ
    (fun s h => by rw [Nat.zero_mul, Ptr.add_zero]; exact AccessOK.read_of_write (hA s h)) F QE D
  simp only [Nat.zero_mul, Ptr.add_zero] at h
  exact h

/-- **The call of `__errno_location` at `overflows`'s call site**, the caller's facts kept. -/
theorem errno_site (s₀ : St) (p : Ptr) (n : Nat) (b : BlockId) (tys : List Ty) (G : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} errLinked ⟨.decl 0, [], tys, siteE⟩)
      (fun _ s _ r => InvE s₀ p n b s ∧ G r)
      (fun v _ s _ r => v = .ret (.ptr (.val (errnoPtr b))) ∧ InvE s₀ p n b s ∧ G r)
      QE DivPost.total :=
  (ltripleL_call_keep (Φ := InvE s₀ p n b) (R := fun s₁ s => s = s₁) (fun _ h => h.errno)
    (fun _ _ h hs => hs ▸ h)
    (fun s₁ => ltripleL_call_errnoLocation errnoDecl_eq (by decide +kernel) (by decide +kernel) b
      tys s₁) G QE).conseq
    (fun _ _ _ _ ⟨h, hr⟩ => ⟨h, by rw [MProp.sep_comm, MProp.sep_emp]; exact hr⟩)
    (fun _ _ _ _ _ ⟨hv, h, hr⟩ => ⟨hv, h, by rwa [MProp.sep_comm, MProp.sep_emp] at hr⟩)
    (fun _ _ _ _ h => h)

/-- **The call of `strtol(%0, NULL, 10)` at `overflows`'s call site**, the caller's facts kept:
`errno ↦ v` becomes `errno ↦ v'`, `v'` as `StrtolErrno` says. -/
theorem strtol_site (s₀ : St) (p : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (b : BlockId) (v : BitVec 32) (tys : List Ty) (G : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} errLinked ⟨.decl 1, [.ptr (.val p), .ptr (.val Ptr.null),
        .int 32 (.val 10#32)], tys, siteS⟩)
      (fun _ s _ r => InvE s₀ p xs.length b s ∧ ((ownBytes p π (Str xs) ∗ ownErrno b v) ∗ G) r)
      (fun w _ s _ r => ∃ v', ((∃ x, w = .ret (.int 64 (.val x))) ∧
          StrtolErrno false false 10 (cBytes xs) v v') ∧ InvE s₀ p xs.length b s ∧
        ((ownBytes p π (Str xs) ∗ ownErrno b v') ∗ G) r) QE DivPost.total := by
  refine (ltripleL_call_keep (Φ := InvE s₀ p xs.length b) (fun s h => ?_)
    (fun _ _ h hk => h.ticks hk.1 hk.2)
    (fun s₁ => ltripleL_call_strtol (u := false) (ll := false) (nm := .c17) (by decide)
      strtolDecl_eq (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) 10#32 (by decide) p π xs hnz b v tys s₁)
    G QE).conseq (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
  · exact ⟨⟨h.range, h.pass⟩, DeclPtrOK.of_ptrParamOK (by decide +kernel) h.range.meta_isSome,
      DeclPtrOK.of_ptrParamOK (by decide +kernel) h.null, h.errno,
      errnoWritable_of_free h.free h.errno⟩
  · rintro w _ s _ r ⟨⟨w', hw, hw'⟩, hI, a, c, hj, ⟨v', hE, hown⟩, hG⟩
    have hb : (10#32 : BitVec 32).toInt.toNat = 10 := by decide
    have hc : (Libc.StrtolName.c17 == Libc.StrtolName.isoc23) = false := by decide
    rw [hb, hc] at hE
    exact ⟨v', ⟨⟨_, by rw [hw, hw']⟩, hE⟩, hI, a, c, hj, hown, hG⟩

/-- **The value `overflows` returns**: `errno == ERANGE` after `strtol` over a 0 is a range
error (`StrtolErrno.erange_iff`). -/
theorem ret_val {bs : List UInt8} {x : BitVec 32} (h : StrtolErrno false false 10 bs 0#32 x) :
    BitVec.setWidth 32 (BitVec.ofBool (x == 34#32)) =
      if rangeErr bs = true then 1#32 else 0#32 := by
  have hi := h.erange_iff (by decide)
  have he : BitVec.ofNat 32 Libc.erange = 34#32 := by decide
  rw [he, ← rangeErr_iff] at hi
  by_cases hr : rangeErr bs = true
  · rw [hi.2 hr]; simp only [hr, ↓reduceIte]
    decide
  · rw [beq_eq_false_iff_ne.mpr fun h' => hr (hi.1 h')]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    decide

attribute [local lspec_pres] Spec.checkAttrsAll_ptrArgs in
/-- **`overflows`'s block inside the call from `s₀`**, total. -/
theorem overflows_body (s₀ : St) (p : Ptr) (π : Perm) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (b : BlockId) (v : BitVec 32) :
    LTriple stL
      (runBM (fnBody {} errLinked (Module.call {} errLinked) 0 errMod.f0) (0, #[.ptr (.val p)]))
      (fun _ s _ r => InvE s₀ p xs.length b s ∧ (ownBytes p π (Str xs) ∗ ownErrno b v) r)
      (fun w _ s _ r => (w = .ret (.int 32 (.val (if rangeErr (cBytes xs) then 1#32 else 0#32))) ∧
        KeptG s₀ s) ∧ ∃ v', StrtolErrno false false 10 (cBytes xs) 0#32 v' ∧
          (ownBytes p π (Str xs) ∗ ownErrno b v') r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hP0 : ∀ s, InvE s₀ p xs.length b s →
      PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] p :=
    fun _ h => ptrArgsOK_of_meta h.range.meta_isSome
  have hPn : ∀ s, InvE s₀ p xs.length b s →
      PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] Ptr.null :=
    fun _ h => ptrArgsOK_of_meta h.null
  refine (LTriple.runBM_total (cutE s₀ p π xs b v) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutE, errnoDecl_eq, strtolDecl_eq] specs [errno_site s₀ p xs.length b,
        ltripleL_storeErrno (InvE s₀ p xs.length b) (fun _ h => h.acc)
          (fun _ _ h hg => h.ticks rfl hg),
        strtol_site s₀ p π xs hnz b,
        ltripleL_loadErrno (InvE s₀ p xs.length b) (fun _ h => h.acc),
        ltripleL_popFrame_keptG (f := 0) s₀ (InvE s₀ p xs.length b) (fun _ h => h.inG)]
      using InvE.top, InvE.isFree, hP0, hPn
    case ret.left =>
      exact congrArg (fun y => Ret.ret (Val.int 32 (PVal.val y))) (ret_val (by assumption))
    -- The result of `__errno_location`, checked against its declared return attributes.
    all_goals
      rename_i hI _
      obtain ⟨k, hk, -⟩ := ErrnoSized.meta hI.errno.2
      exact ptrArgsOK_of_meta (by rw [show (errnoPtr b).blk = b from rfl, hk]; rfl)
        (by decide +kernel)
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The activation `overflows`'s entry pushes lets a read through any pointer pass: no
`memory(...)`, no parameter shadow. -/
theorem act_passes (n : Nat) (T : List Root) :
    ((errMod.f0.attrs.meet {}).act n).passes T false = true := by
  have hm : ((errMod.f0.attrs.meet {}).act n).mem = .readwrite :=
    (rfl : _ = ((errMod.f0.attrs.meet {}).act 0).mem).trans (by decide +kernel)
  have hid : ((errMod.f0.attrs.meet {}).act n).id = 0 := rfl
  have hp : ((errMod.f0.attrs.meet {}).act n).params = [] := rfl
  simp [Act.passes, Act.basedOn, Act.right, hm, hid, hp, Access.allows]

/-- Entering `overflows` keeps `StG.accessFree`: its activation restricts nothing. -/
theorem accessFree_enter (s : St) (h : s.accessFree = true) :
    (enterSt {} 0 (errMod.f0.attrs.meet {}) s).accessFree = true := by
  have hm : ((errMod.f0.attrs.meet {}).act s.mem.blocks.size).mem = .readwrite :=
    (rfl : _ = ((errMod.f0.attrs.meet {}).act 0).mem).trans (by decide +kernel)
  have he : ((errMod.f0.attrs.meet {}).act s.mem.blocks.size).errnomem = .readwrite :=
    (rfl : _ = ((errMod.f0.attrs.meet {}).act 0).errnomem).trans (by decide +kernel)
  have hq : ∀ m : Mem, HeapReg.quiet m = true := fun _ => rfl
  simp only [StG.accessFree, hq, Bool.true_and] at h
  show (HeapReg.quiet (pushMem {} 0 s.mem) && (!s.tagged &&
    ((errMod.f0.attrs.meet {}).act s.mem.blocks.size :: s.acts).all (·.mem == .readwrite) &&
    (s.addrs.errno.isNone ||
      ((errMod.f0.attrs.meet {}).act s.mem.blocks.size :: s.acts).all
        (·.errnomem == .readwrite)))) = true
  simp only [hq, Bool.true_and, List.all_cons, hm, he, beq_self_eq_true]
  exact h

/-- The entry, run from the caller state `s₀`: `%0` as passed (no root), inside the call, the
caller's facts on the string and the `errno` object kept. -/
theorem enter_invE (p : Ptr) (n : Nat) (b : BlockId) (s₀ : St) (hf : s₀.accessFree = true)
    (hp : s₀.passesPtr p false = true) (hr : RangeOK (globOf s₀.mem) p (n + 1))
    (hE : ErrnoAt s₀ b) (hA : AccessOK (globOf s₀.mem) (errnoPtr b) 4 4 .write)
    (h0 : (s₀.mem.meta? 0).isSome = true) :
    InvE s₀ p n b (enterSt {} 0 (errMod.f0.attrs.meet {}) s₀) := by
  have hm : (enterSt {} 0 (errMod.f0.attrs.meet {}) s₀).mem.blocks = s₀.mem.blocks := rfl
  have hmeta : ∀ c, (enterSt {} 0 (errMod.f0.attrs.meet {}) s₀).mem.meta? c = s₀.mem.meta? c :=
    fun c => by simp only [Mem.meta?, hm]
  have hg : (globOf (enterSt {} 0 (errMod.f0.attrs.meet {}) s₀).mem).blocks =
      (globOf s₀.mem).blocks := globOf_blocks_congr hm
  have hk : InCallKept 0 s₀ (enterSt {} 0 (errMod.f0.attrs.meet {}) s₀) := by
    have := InCallR.enter {} 0 errMod.f0 {} [.ptr (.val p)] s₀
    rw [enterR_of_unrooted s₀ (rootsNeeded_eq p)] at this
    exact ⟨this, enterSt_topFrameEmpty {} 0 _ s₀, hm, rfl⟩
  refine ⟨LLVM2Lean.IR.Own.InCallKept.inCallG hk, accessFree_enter s₀ hf,
    passesPtr_pushAct hp rfl hmeta (act_passes _ _) rfl,
    hr.of_blocks hm, hE.congr rfl hg, ?_, by rw [hmeta]; exact h0⟩
  unfold AccessOK at hA ⊢
  rw [hg]
  exact hA

/-- **`overflows`, called**, total, in the form of Clang 23's `-O1` output: from a caller state
`s₀` where `overflows` is not active and no activation restricts an access (`StG.accessFree`), with
the string `xs` (no zero byte) and its terminator readable at `p` (`CStrOK`) and owned at any
permission, the current thread's `errno` object at block `b` (`ErrnoAt`), accessible to an
aligned 4-byte write (`AccessOK`) and owned in full holding any `v`, and the null block present,
the call returns `1` exactly when `strtol`'s subject in base 10 is out of `long`'s range
(`rangeErr`) and `0` otherwise. After it, `errno` holds what `strtol` leaves over the 0 stored first
(`StrtolErrno`: `ERANGE` on a range error, 0 on success, 0 or `EINVAL` without a subject); the
caller's stack and blocks are kept (`KeptG`); no run has UB or diverges. -/
theorem overflows_call (p : Ptr) (π : Perm) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (b : BlockId) (v : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} errLinked ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.accessFree = true ∧ CStrOK p xs.length s ∧
        ErrnoAt s b ∧ AccessOK (globOf s.mem) (errnoPtr b) 4 4 .write ∧
        (s.mem.meta? 0).isSome = true) ∧ (ownBytes p π (Str xs) ∗ ownErrno b v) r)
      (fun w _ s _ r => (w = .ret (.int 32 (.val (if rangeErr (cBytes xs) then 1#32 else 0#32))) ∧
        KeptG s₀ s) ∧ ∃ v', StrtolErrno false false 10 (cBytes xs) 0#32 v' ∧
          (ownBytes p π (Str xs) ∗ ownErrno b v') r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_fn errLinked_f0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val p)] ∧ InvE s₀ p xs.length b s ∧ (ownBytes p π (Str xs) ∗ ownErrno b v) r)
    ((ltripleL_enterFn {} errLinked 0 [.ptr (.val p)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val p)] ∧ InvE s₀ p xs.length b s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
      (ownBytes p π (Str xs) ∗ ownErrno b v)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hf, ⟨hR, hp⟩, hE, hA, h0⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR errLinked_f0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.meta_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_unrooted s (rootsNeeded_eq p)]
    · rw [enterR_of_unrooted s (rootsNeeded_eq p)]
      exact enter_invE p xs.length b s hf hp hR hE hA h0
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact overflows_body s₀ p π xs hnz b v

/-! ## From the linked module's initial state -/

/-- **After `initModule` of `overflows`'s linked module**, from a memory of `n₀ > 0` blocks (the
null block first), outside a GPU launch: the current thread's `errno` object is block `n₀`
(`ErrnoAt`), accessible to an aligned 4-byte write (`errnoGlobal_accessOK`), and holds 0, owned in
full (`st_initModule_errno`). These are `overflows_call`'s facts on the object at `b = n₀`,
`v = 0`. -/
theorem overflows_init (hm : errLinked.wf = .ok ()) (hw : w.place = none) {n₀ : Nat}
    (hn : 0 < n₀) :
    Sound.ST (fun s => Sound.InitBase s ∧ s.mem.blocks.size = n₀) (initModule errLinked)
      (fun _ s => (ErrnoAt s n₀ ∧ AccessOK (globOf s.mem) (errnoPtr n₀) 4 4 .write) ∧
        own (ownErrno n₀ 0) s.mem) :=
  (st_initModule_errno (i := 0) hm rfl (by decide +kernel) (by decide +kernel) hw n₀).post
    fun _ _ ⟨hE, ho, hB⟩ => ⟨⟨hE, errnoGlobal_accessOK hB (show n₀ + 0 ≠ 0 by omega)⟩, ho⟩

/-- **`overflows` end to end, from the linked module's initial state**: `initModule` of the
linked module leaves the `errno` object at block `n₀` with the call's facts on it, holding 0 and
owned in full (`overflows_init`); from a caller state with those facts and that ownership, the
string's, and the null block present, the call returns `1` exactly when `strtol`'s subject is out
of `long`'s range (`overflows_call` at `b = n₀`, `v = 0`). The caller's facts stay hypotheses of
the call: no lemma chains `initModule`'s state triple with the call's, and a step between them may
hide a block (`AccessOK`). -/
theorem overflows_end_to_end (hm : errLinked.wf = .ok ()) (hw : w.place = none) {n₀ : Nat}
    (hn : 0 < n₀) :
    Sound.ST (fun s => Sound.InitBase s ∧ s.mem.blocks.size = n₀) (initModule errLinked)
      (fun _ s => (ErrnoAt s n₀ ∧ AccessOK (globOf s.mem) (errnoPtr n₀) 4 4 .write) ∧
        own (ownErrno n₀ 0) s.mem) ∧
    ∀ (p : Ptr) (π : Perm) (xs : List (BitVec 8)), (∀ x ∈ xs, x ≠ 0#8) →
    ∀ (tys : List Ty) (s₀ : St),
    LTriple stL (Module.call {} errLinked ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.accessFree = true ∧ CStrOK p xs.length s ∧
        ErrnoAt s n₀ ∧ AccessOK (globOf s.mem) (errnoPtr n₀) 4 4 .write ∧
        (s.mem.meta? 0).isSome = true) ∧ (ownBytes p π (Str xs) ∗ ownErrno n₀ 0) r)
      (fun w _ s _ r => (w = .ret (.int 32 (.val (if rangeErr (cBytes xs) then 1#32 else 0#32))) ∧
        KeptG s₀ s) ∧ ∃ v', StrtolErrno false false 10 (cBytes xs) 0#32 v' ∧
          (ownBytes p π (Str xs) ∗ ownErrno n₀ v') r)
      (fun _ _ _ _ => False) DivPost.total :=
  ⟨overflows_init hm hw hn, fun p π xs hnz tys s₀ => overflows_call p π xs hnz n₀ 0 tys s₀⟩

end

end LLVM2Lean.Tests.IR.Own.ErrnoClient
