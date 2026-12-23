import LLVM2Lean.Tests.IR.Own.Body.OutParam
import LLVM2Lean.IR.Own.OutCall
import LLVM2Lean.IR.Own.Concrete

/-!
# The call-level entry of an `initializes` callee, in body mode

`mkpt` (`LLVM2Lean/Tests/IR/Logic/Nested.lean`, Clang `-O1`) stores its two `i32` arguments through its
`initializes((0, 8))` out-parameter. Its block is walked in body mode in any module whose function
`0` it is (`blkM`, as `LLVM2Lean/Tests/IR/Own/Body/OutParam.lean`'s `blk0`: the walk never reads the
module), its body assembled (`mk_bodyM`), and its call contract follows from the body by the
library's entry for an out-parameter (`ltripleL_call_outParam_at`): `mk_localM`, and `mk_localB`
in `mkMod`, `mk_local`'s statement. A caller passing its own pointer as the out-parameter, `fill`,
is walked in body mode over that contract. Both contracts apply at concrete states
(`mk_localB_applies`, `fill_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp LLVM2Lean.Tests.IR.Logic.Nested Tests.IR.Own.Body.OutParam

namespace Tests.IR.Own.Body.OutCall

local instance : Who := Who.main

/-! ## A caller passing its pointer as the out-parameter, in body mode

`outMod` is `mkMod` with `use_pt` replaced by `fill`, which passes its own pointer argument to
`mkpt`. `mkpt`'s block and body hold in any module whose function `0` is `mkpt` (`blkM`, `mk_bodyM`,
the walk never reads the module), so its call contract does too (`mk_localM`). `fill`'s block is
walked in body mode: the call through `mk_localM` (`LTriple.bodySpecCallAtLit`, `body_call_keepE`:
the caller's facts kept across the call by `KeptG`), the destination's atom given back filled, then
the `ret` (`body_popFrame_keptG`). -/

ll_def outMod "; ModuleID = 'p1_init.c'
source_filename = \"p1_init.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

%struct.pt = type { i32, i32 }

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable
define dso_local void @mkpt(ptr nofree noundef writeonly captures(none) initializes((0, 8)) %p, i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  store i32 %a, ptr %p, align 4, !tbaa !9
  %y = getelementptr inbounds nuw i8, ptr %p, i64 4
  store i32 %b, ptr %y, align 4, !tbaa !11
  ret void
}

; a caller that passes its own pointer argument as the out-parameter
define void @fill(ptr %d, i32 %a, i32 %b) {
entry:
  call void @mkpt(ptr %d, i32 %a, i32 %b)
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nounwind }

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
!9 = !{!10, !6, i64 0}
!10 = !{!\"pt\", !6, i64 0, !6, i64 4}
!11 = !{!10, !6, i64 4}
"


/-- `outMod`'s function `0` is `mkpt`, as in `mkMod`. -/
theorem outMod_f0 : outMod.funcs[0]? = some mkMod.f0 := rfl

attribute [local irreducible] Ptr.add in
/-- **`mkpt`'s block in body mode**, at the frame `R`. -/
theorem blkM (m : Module) (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr)
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) (hnw : p.off.toNat + 8 < 2 ^ 63) (x y : BitVec 32)
    (f : BlockId × Nat → Option Byte) (R : LProp) :
    ⦃fun _ s _ => Body stL R [ownOutG m₀ 32 p 4 2 f] (MI s₀ p []) s⦄
      fnBody {} m (Module.call {} m) 0 mkMod.f0
        (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret .unit ∧ KeptG s₀ s) ∧ ownOutG m₀ 32 p 4 2 (cells2 p x y f) r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])⌝ ⊓
        cutO s₀ m₀ p x y f R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => False) (stL.get s), DivPost.total))⦄ := by
  have ho' : (p.add 4).off.toNat = p.off.toNat + 4 := py_off p hnw
  have hs : (Ty.int 32).storeSize = 4 := rfl
  have hpol1 : ∀ s, MI s₀ p [] s → PolPass (MI s₀ p (mkM1 p)) s p 4 true :=
    fun _ h => h.polW (q := p) (by simp) hb₀ rfl rfl 4
  have hpol2 : ∀ s, MI s₀ p (mkM1 p) s → PolPass (MI s₀ p (mkM2 p)) s (py p) 4 true :=
    fun _ h => h.polW (q := py p) (by simp) hb₀ (Ptr.add_tags p _) (Ptr.add_blk p _) 4
  have hroom : ∀ s, MI s₀ p (mkM1 p) s → IntsOK m₀ 32 p 4 2 .write →
      Room s.mem p ((4#64).toNat * 1) := fun s h hok =>
    (hK₀.trans h.kept).room (hok.room (by decide))
  have hG1 : ∀ s, MI s₀ p (mkM1 p) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) p (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept (hK₀.trans h.kept)).2 0 (by decide)
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hG2 : ∀ s, MI s₀ p (mkM2 p) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) (py p) (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept (hK₀.trans h.kept)).2 1 (by decide)
    exact this
  llvm_bwalk [LTriple.bodySpec0 (body_checkStore_polTo 0 (MI s₀ p []) (MI s₀ p (mkM1 p))
      DivPost.total) R [ownOutG m₀ 32 p 4 2 f],
    LTriple.bodySpecAtLit (body_store_ownOutAt (r := p) (v := .int 32 (.val x)) rfl
      (MI s₀ p (mkM1 p)) hG1 (OutInv.keep 0 s₀ 0 p _ (mkM1 p)) (by simp [Ty.admits]) rfl
      ⟨Nat.le_refl _, by omega⟩ DivPost.total) R
      [ownOutG m₀ 32 p 4 2 f] [ownOutG m₀ 32 p 4 2 (storeCells p (.int 32) (.int 32 (.val x)) f)]
      [] [] rfl rfl,
    LTriple.bodySpec0 (body_checkStore_polTo 4 (MI s₀ p (mkM1 p)) (MI s₀ p (mkM2 p))
      DivPost.total) R [ownOutG m₀ 32 p 4 2 (storeCells p (.int 32) (.int 32 (.val x)) f)],
    LTriple.bodySpecAtLit (body_store_ownOutAt (r := p.add 4) (v := .int 32 (.val y)) rfl
      (MI s₀ p (mkM2 p)) hG2 (OutInv.keep 0 s₀ 0 p _ (mkM2 p)) (by simp [Ty.admits])
      (Ptr.add_blk p _) ⟨by rw [ho']; omega, by rw [ho', hs]; omega⟩ DivPost.total) R
      [ownOutG m₀ 32 p 4 2 (storeCells p (.int 32) (.int 32 (.val x)) f)]
      [ownOutG m₀ 32 p 4 2 (cells2 p x y f)] [] [] rfl rfl,
    LTriple.bodySpec0 (body_finalizeInit_kept 0 (MI s₀ p (mkM2 p))
      (fun _ h => h.finalizeQuiet (mkM2_covers p hnw)) DivPost.total) R
      [ownOutG m₀ 32 p 4 2 (cells2 p x y f)],
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (MI s₀ p (mkM2 p)) (fun _ h => h.inG)
      DivPost.total) R [ownOutG m₀ 32 p 4 2 (cells2 p x y f)]]
    using hroom, OutInv.top
  all_goals rename_i hb
  case vc1 => exact ⟨p, rfl, hpol1 _ hb.facts⟩
  case vc2 => exact hroom _ hb.facts (hb.head_fact fun _ h => h.1)
  case vc3 => exact ⟨_, rfl, hpol2 _ hb.facts⟩
  case vc4 => exact hb.toPost1 rfl

/-- **`mkpt`'s body in any module whose function `0` it is** (`mk_bodyB` over `blkM`). -/
theorem mk_bodyM (m : Module) (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr)
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) (hnw : p.off.toNat + 8 < 2 ^ 63) (x y : BitVec 32)
    (f : BlockId × Nat → Option Byte) :
    LTriple stL (runBM (fnBody {} m (Module.call {} m) 0 mkMod.f0)
        (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)]))
      (fun _ s _ r => MI s₀ p [] s ∧ ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 p Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_body (L := stL) (Q := fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
      ownOutG m₀ 32 p 4 2 (cells2 p x y f) r) (cutO s₀ m₀ p x y f) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩).conseq
    (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
  · cases hj
    exact (blkM m s₀ m₀ hK₀ p hb₀ hnw x y f R).le_wp o s hi hb
  · rintro _ _ _ _ _ ⟨hv, hok, hr⟩
    refine ⟨hv, hok, ?_⟩
    change ownOut p (2 * (Ty.int 32).storeSize) (storeCells (py p) (.int 32) (.int 32 (.val y))
      (storeCells p (.int 32) (.int 32 (.val x)) f)) _ at hr
    rw [show 2 * (Ty.int 32).storeSize = (intBytes 32 [x, y]).length by simp [length_intBytes],
      ownOut_eq_ownArr (storeCells_i32_pair p hnw x y f)] at hr
    exact hr

/-- **`mkpt`'s call contract in any module whose function `0` it is**, from its body in body mode
(`ltripleL_call_outParam_at`, `mk_bodyM`): `mk_local`'s statement. -/
theorem mk_localM (m : Module) (hm : m.funcs[0]? = some mkMod.f0) (p : Ptr) (x y : BitVec 32)
    (tys : List Ty) (m₀ : Mem) (f : BlockId × Nat → Option Byte) (s₀ : St) :
    LTriple stL
      (Module.call {} m ⟨.fn 0, [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p true ∧ GuardsKept m₀ s.mem) ∧
        ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 p Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  obtain ⟨⟨hb, -, -, -, hlt⟩, -⟩ := id hA
  have hnw : p.off.toNat + 8 < 2 ^ 63 := by simp at hlt; omega
  have hroot : rootsNeeded {} mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] =
      true := by root_simp [hb]
  refine (ltripleL_call_outParam_at hm rfl hroot s₀
    (C := fun s => 0 ∉ s.active ∧ s.CallerPasses p true ∧ GuardsKept m₀ s.mem)
    (fun ⟨hna, _, hK⟩ => ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
      (PtrArgOK.of_meta (hK.room hA.1).blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl)
        (.cons (Or.inl rfl) (.nil _ _))), trivial⟩)
    (mkArg p s₀) .none (mkActs s₀) (fun h => h.2.1) (fun _ hc => List.mem_cons_of_mem _ hc) rfl
    rfl (by root_simp [hb]) (mk_shadow_params p hb x y s₀) fun ⟨_, _, hK₀⟩ => ?_).pre
    fun _ _ _ _ ⟨⟨hs, hC⟩, hr⟩ => ⟨⟨hs, hC⟩, hr⟩
  rw [mk_rootVals p hb x y s₀]
  exact ((mk_bodyM m s₀ m₀ hK₀ (mkArg p s₀) (hK₀.room hA.1).blk_isSome hnw x y f).pre
    fun _ _ _ _ ⟨hI, hr⟩ => ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot p _ _ _ _), hr.2⟩).post
    fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back p _ _ _ _), hr.2⟩

/-- **`mkpt`'s call contract from its body in body mode**: `mk_local`'s statement
(`LLVM2Lean/Tests/IR/Logic/Nested.lean`), `mk_localM` in `mkMod`. -/
theorem mk_localB (p : Ptr) (x y : BitVec 32) (tys : List Ty) (m₀ : Mem)
    (f : BlockId × Nat → Option Byte) (s₀ : St) :
    LTriple stL
      (Module.call {} mkMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p true ∧ GuardsKept m₀ s.mem) ∧
        ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 p Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total :=
  mk_localM mkMod mkMod.get_f0 p x y tys m₀ f s₀

/-- The measure of `fill`: one block, no jump. -/
def μF (_ : Label × Env) : Nat := 0

/-- **The facts of `fill`'s body**, inside its call (function `1`) from `s₀`: the caller's blocks
kept, `mkpt` not active, a write through `d` passing the activations, the snapshot's guards kept. -/
def FΦ (s₀ : St) (m₀ : Mem) (d : Ptr) (s : St) : Prop :=
  InCallG 1 s₀ s ∧ 0 ∉ s.active ∧ s.CallerPasses d true ∧ GuardsKept m₀ s.mem

/-- `FΦ` crosses a call that leaves `KeptG`. -/
theorem FΦ.keptG {s₀ : St} {m₀ : Mem} {d : Ptr} {s s' : St} (h : FΦ s₀ m₀ d s) (hk : KeptG s s') :
    FΦ s₀ m₀ d s' :=
  ⟨h.1.keptG hk, hk.active ▸ h.2.1, keptGStable_callerPasses d true _ _ h.2.2.1 hk,
    h.2.2.2.trans hk.guardsKept⟩

/-- The cut map of `fill`: the entry only, the destination owned whatever it holds. -/
abbrev cutF (s₀ : St) (m₀ : Mem) (d : Ptr) (x y : BitVec 32) (f : BlockId × Nat → Option Byte)
    (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val d), .int 32 (.val x), .int 32 (.val y)]) ∧
    Body stL R [ownOutG m₀ 32 d 4 2 f] (FΦ s₀ m₀ d) s

/-- **`fill`'s block in body mode**, at the frame `R`. -/
theorem blkF (s₀ : St) (m₀ : Mem) (d : Ptr) (x y : BitVec 32) (f : BlockId × Nat → Option Byte)
    (R : LProp) :
    ⦃fun _ s _ => Body stL R [ownOutG m₀ 32 d 4 2 f] (FΦ s₀ m₀ d) s⦄
      fnBody {} outMod (Module.call {} outMod) 1 outMod.f1
        (0, #[.ptr (.val d), .int 32 (.val x), .int 32 (.val y)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret .unit ∧ KeptG s₀ s) ∧ ownIntsG m₀ 32 d Perm.full .write 4 [x, y] r) (stL.get s);
      (fun j' => ⌜μF j' < μF (0, #[.ptr (.val d), .int 32 (.val x), .int 32 (.val y)])⌝ ⊓
        cutF s₀ m₀ d x y f R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => False) (stL.get s), DivPost.total))⦄ := by
  -- The callee makes no claim about its result that its caller judges (`CalleeLate`).
  have hl0 : ∀ vs, CalleeLate.of outMod vs false (.fn 0) = {} := fun _ => rfl
  llvm_bwalk [LTriple.bodySpecCallAtLit (body_call_keepE (Φ := FΦ s₀ m₀ d)
      (fun _ h => h.2) (fun _ _ h hk => h.keptG hk)
      (fun s₀' => mk_localM outMod outMod_f0 d x y _ m₀ f s₀'))
      R [ownOutG m₀ 32 d 4 2 f] [ownIntsG m₀ 32 d Perm.full .write 4 [x, y]] [] [] rfl rfl _
      (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (FΦ s₀ m₀ d) (fun _ h => h.1) DivPost.total) R
      [ownIntsG m₀ 32 d Perm.full .write 4 [x, y]]]
    using hl0
  all_goals rename_i hb
  case vc1 =>
    exact ptrArgsOK_of_meta
      (hb.facts.2.2.2.room (hb.head_fact fun _ h => h.1).1).blk_isSome
  case vc2 => exact hb.toPost1 rfl

/-- **`fill`'s body inside its call from `s₀`**: from `fill`'s facts with the destination owned
whatever it holds, the call to `mkpt` fills it with `[x, y]` and `fill` returns, giving its caller
`KeptG`; no UB, no divergence. -/
theorem fill_body (s₀ : St) (m₀ : Mem) (d : Ptr) (x y : BitVec 32)
    (f : BlockId × Nat → Option Byte) :
    LTriple stL (runBM (fnBody {} outMod (Module.call {} outMod) 1 outMod.f1)
        (0, #[.ptr (.val d), .int 32 (.val x), .int 32 (.val y)]))
      (fun _ s _ r => FΦ s₀ m₀ d s ∧ ownOutG m₀ 32 d 4 2 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 d Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutF s₀ m₀ d x y f) μF _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkF s₀ m₀ d x y f R).le_wp o s hi hb

/-! ## The contracts apply at a concrete state -/

/-- A memory with one writable global block of two `i32`s, `[5, 7]`, aligned to 4. -/
def arrMem : Mem := globalsMem [.ints 32 [5, 7] 4]

/-- The block's start. -/
def a : Ptr := gptr 0

/-- The caller: that memory, no active function, no activation. -/
def s₁ : St := { mem := arrMem }

theorem own_arr : own (ownInts 32 a Perm.full [5, 7]) arrMem := own_ownArr_of_holds (by decide +kernel)

theorem arrW : IntsOK arrMem 32 a 4 2 .write := intsOK_iff_arrW.2 (by decide +kernel)

/-- The destination's cells hold the array's bytes. -/
theorem own_dest : own (ownOutG arrMem 32 a 4 2 (arrCells a (intBytes 32 [5, 7]))) arrMem :=
  own_mono (fun _ h => ⟨arrW, by
    rw [show 2 * (Ty.int 32).storeSize = (intBytes 32 [5, 7]).length from rfl,
      ownOut_eq_ownArr (fun _ _ => rfl)]
    exact h⟩) own_arr

/-- **`mk_localB` applies at `s₁`**: `mkpt` not active, the caller's activations (none) letting a
write through `a` pass, the guards, the destination owned with its bytes. -/
theorem mk_localB_applies :
    Applies (mk_localB a 1#32 2#32 [] arrMem (arrCells a (intBytes 32 [5, 7])) s₁) s₁ :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨⟨rfl, List.not_mem_nil,
    .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true, .refl _⟩, h⟩)
    own_dest⟩

/-- The state the call of `fill` from `s₁` enters: a frame pushed, `fill`'s activation pushed. -/
abbrev sF : St :=
  (enterR {} 1 outMod.f1 {} [.ptr (.val a), .int 32 (.val 1#32), .int 32 (.val 2#32)] s₁).2

theorem sF_eq : sF = enterSt {} 1 (outMod.f1.attrs.meet {}) s₁ :=
  congrArg Prod.snd (enterR_of_unrooted s₁ (by root_simp))

theorem fΦ_sF : FΦ s₁ arrMem a sF := by
  have hk : InCallKept 1 s₁ sF :=
    ⟨InCallR.enter {} 1 outMod.f1 {} _ s₁,
      by rw [enterR_mem]; exact enterSt_topFrameEmpty {} 1 (outMod.f1.attrs.meet {}) s₁,
      by rw [enterR_mem]; rfl, by rw [enterR_mem]; rfl⟩
  refine ⟨LLVM2Lean.IR.Own.InCallKept.inCallG hk, by rw [sF_eq]; decide, ?_,
    GuardsKept.of_blocks (by rw [enterR_mem]; rfl)⟩
  rw [sF_eq]
  exact .of_untaggedFree rfl ⟨Nat.one_pos, by decide⟩ rfl true

/-- **`fill_body` applies at the state its call enters**, `fill`'s activation live. -/
theorem fill_body_applies :
    Applies (fill_body s₁ arrMem a 1#32 2#32 (arrCells a (intBytes 32 [5, 7]))) sF :=
  fun _ _ => ⟨show sF.mem.Wf by
      rw [enterR_mem]; exact (keptRel_pushMem (cfg := {}) (f := 1) (globalsMem_wf _ _) trivial).2.2,
    own_mono (fun _ h => ⟨fΦ_sF, h⟩) own_dest⟩

#print axioms mk_localM
#print axioms mk_localB
#print axioms fill_body
#print axioms mk_localB_applies
#print axioms fill_body_applies

end Tests.IR.Own.Body.OutCall
