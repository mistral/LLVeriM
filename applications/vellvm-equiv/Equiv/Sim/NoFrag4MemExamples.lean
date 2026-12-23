import Equiv.Sim.NoFrag4Mem
import Equiv.Sim.NoFrag4CodeExamples
import Equiv.Ops.HeapNotDeadF4Init

/-!
# Rule-6 instances of `NoFrag4Mem`

On the real zero-oracle `mainSetupL` run of `argc_f4.ll` (`LocalsLive4Examples.argcRun`): `main`'s
entry state `sA` (every fragment byte in block 5, `argv`'s array; `@g` is block 1), `main`'s entry
locals `lA` (`ex = some argv`), and the map `μ5` relating `argv`'s allocation 1 to block 5.

* `sA_wf`: `Mem.Wf` there (`kt_mainSetupL_wf`: module initialisation, `HeapNotDeadF4Init`, then
  `argvSetupL`'s two global blocks and writes), `noFrag4_malloc`'s `hw`.
* instance `argc_noFrag4_malloc`: `%p = malloc(16)` (block 6), binding `%p` to Vellvm's allocation
  2 at `μ5.extend 2 6 0 16` (`noFrag4_malloc_extend`);
* instances `argc_noFrag4_memset`, `argc_noFrag4_memcpy`, `argc_noFrag4_free`: then
  `memset(%p, 0, 16)`, `memcpy(%p, @g, 4)` (`hsrc` from `noFrag_block_of_global`) and `free(%p)`,
  each from the state the previous one gives;
* mutation `argc_not_noFrag4_memcpy`: `memcpy(%p, argv, 8)` copies block 5's pointer fragments into
  block 6, which `%p` points to through the map, so `NoFrag4` fails after it: `hsrc` is needed
  (block 5 has a fragment byte, `argc_not_hsrc`).
-/

namespace Equiv.Sim.NoFrag4MemExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 Equiv.Sim.NoFrag4Code Equiv.Sim.NoFrag4Mem
open Equiv.Sim.LocalsLive4Examples (mA o0 argv lA argc_noFrag4 μ5 argcRun)
open Equiv.Bridge (MemMap)

set_option autoImplicit false
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## `Mem.Wf` at `main`'s entry -/

theorem kt_allocGlobal_wf [Who] {n : Nat} (c : Nat) :
    KT (fun s : St => s.mem.Wf) (liftMem (·.allocGlobal n 8 false c) : M Ptr)
      (fun p s => s.mem.Wf ∧ ∃ k, s.mem.meta? p.blk = some k ∧ n ≤ k.size) :=
  KT.liftMem fun s hs p mm h => by
    refine ⟨hs.allocGlobal h, ?_⟩
    unfold Mem.allocGlobal at h
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
    refine ⟨_, by simp [StG.setMem, Mem.meta?]; rfl, Nat.le_refl _⟩

theorem kt_argvSetupL_wf [Who] (file : String) :
    KT (fun s : St => s.mem.Wf) (Equiv.Sim.L.argvSetupL file : M Val) (fun _ s => s.mem.Wf) := by
  unfold Equiv.Sim.L.argvSetupL
  dsimp only
  refine (ST.toKT (Sound.ST.post (Q' := fun (_ : Nat) (s : St) => s.mem.Wf) Sound.ST.chooseInt
    fun _ _ ⟨_, h, hs⟩ => by subst hs; exact h)).bind fun c => ?_
  refine (kt_allocGlobal_wf c).bind fun str => ?_
  refine (KT.memWrite (Q := fun _ (s : St) => s.mem.Wf) fun s ⟨hw, k, hk, hn⟩ m h => by
    cases h
    exact hw.writeBytes hk (by simpa using hn)).bind fun _ => ?_
  refine (ST.toKT (Sound.ST.post (Q' := fun (_ : Nat) (s : St) => s.mem.Wf) Sound.ST.chooseInt
    fun _ _ ⟨_, h, hs⟩ => by subst hs; exact h)).bind fun c => ?_
  refine (kt_allocGlobal_wf c).bind fun arr => ?_
  refine (KT.memWrite (Q := fun _ (s : St) => s.mem.Wf) fun s ⟨hw, k, hk, hn⟩ m h => by
    cases h
    exact hw.writeBytes hk (by simpa [length_encode] using hn)).bind fun _ => ?_
  exact KT.pure _ fun _ h => h

/-- **`Mem.Wf` after `main`'s set-up**, from any well-formed state without `byval` copies off the
stack (`CSInv`; `St.init` is one). -/
theorem kt_mainSetupL_wf (m : Module) (f : FnId) (file : String) :
    KT Equiv.Ops.CSInv (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL m f file : M CallTarget))
      (fun _ s => s.mem.Wf) := by
  letI : Who := Who.main
  unfold Equiv.Sim.L.mainSetupL
  refine KT.bind (R := fun _ => Equiv.Ops.CSInv)
    (Equiv.Ops.kt_initModule_copyStack (w := Who.main) m) fun _ => ?_
  refine KT.bind (R := fun _ (s : St) => s.mem.Wf)
    ((kt_argvSetupL_wf file).conseq (fun (s : St) (h : Equiv.Ops.CSInv s) => h.1)
    (fun _ _ h => h) |>.bind fun _ => KT.pure _ fun _ h => h) fun _ => ?_
  exact KT.pure _ fun _ h => h

/-- `main`'s entry state of the argc run (`argcRun`'s `sL`). -/
def sA : St :=
  match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0
      St.init with
  | .ret _ (.ok _, s) => s
  | _ => St.init

theorem sA_run : ∃ pl, (letI : Who := Who.main;
    (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sA) := by
  obtain ⟨pl, sL, hrun, -⟩ := argcRun
  refine ⟨pl, ?_⟩
  have : sA = sL := by unfold sA; rw [hrun]
  rw [this]; exact hrun

theorem sA_wf : sA.mem.Wf := by
  obtain ⟨pl, hrun⟩ := sA_run
  have := (kt_mainSetupL_wf mA 0 "todo").run (o := o0) (s := St.init)
    ⟨Mem.Wf.empty, Equiv.Ops.CopyStack.empty⟩
  rw [hrun] at this
  exact this

theorem sA_noFrag4 (μ : MemMap) : NoFrag4 μ sA (some argv) lA := by
  obtain ⟨sL, ⟨pl, hrun⟩, hN⟩ := argc_noFrag4
  obtain ⟨pl', hrun'⟩ := sA_run
  rw [hrun] at hrun'
  cases hrun'
  exact hN μ

/-! ## `malloc`, `memset`, `memcpy`, `free` -/

/-- The memory of a successful operation. -/
def okOf {α : Type} : Except Outcome α → α → α
  | .ok a, _ => a
  | .error _, d => d

theorem okOf_eq {α : Type} {e : Except Outcome α} (d : α) (h : e.toOption.isSome = true) :
    e = .ok (okOf e d) := by
  cases e with
  | ok a => rfl
  | error _ => cases h

/-- `%p`, the `malloc`'s result. -/
def p : local_id := .Name (string.ofString "p")

/-- The `malloc`'s block. -/
def q6 : Ptr := ⟨6, 0, []⟩

/-- `@g`'s block. -/
def g1 : Ptr := ⟨1, 0, []⟩

/-- `malloc(16)` on the argc entry memory: block 6. -/
def m1 : Mem := (okOf (sA.mem.malloc .malloc 16 16 true 0) (q6, Mem.empty)).2

theorem malloc_ok : sA.mem.malloc .malloc 16 16 true 0 = .ok (q6, m1) := by
  have h1 : (sA.mem.malloc .malloc 16 16 true 0).toOption.isSome = true := by decide +kernel
  have h2 : (okOf (sA.mem.malloc .malloc 16 16 true 0) (q6, Mem.empty)).1 = q6 := by
    decide +kernel
  unfold m1
  revert h1 h2
  cases sA.mem.malloc .malloc 16 16 true 0 with
  | ok r => intro _ h2; obtain ⟨a, b⟩ := r; cases h2; rfl
  | error => intro h; cases h

/-- The map after the `malloc`: Vellvm's allocation 2 onto block 6. -/
def μ1 : MemMap := μ5.extend (N.ofNat 2) q6.blk 0 16

/-- `main`'s locals after `%p = malloc(16)`: `%p` holds Vellvm's allocation 2. -/
def l1 : local_env := Maps.add p (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 2]))) lA

def s1 : St := sA.setMem m1

/-- **Instance** (`noFrag4_malloc_extend`): `NoFrag4` after `%p = malloc(16)`. -/
theorem argc_noFrag4_malloc : NoFrag4 μ1 s1 (some argv) l1 :=
  noFrag4_malloc_extend (sA_noFrag4 μ5)
    (Equiv.Bridge.MemMap.le_extend (by decide +kernel) (by decide +kernel) _ _ _) sA_wf
    malloc_ok (by decide)

/-- `memset(%p, 0, 16)`. -/
def m2 : Mem := okOf (s1.mem.memset (.val q6) (.val 0) 16) Mem.empty

theorem memset_ok : s1.mem.memset (.val q6) (.val 0) 16 = .ok m2 :=
  okOf_eq _ (by decide +kernel)

def s2 : St := s1.setMem m2

/-- **Instance** (`noFrag4_memset`). -/
theorem argc_noFrag4_memset : NoFrag4 μ1 s2 (some argv) l1 :=
  noFrag4_memset argc_noFrag4_malloc memset_ok

/-- `memcpy(%p, @g, 4)`. -/
def m3 : Mem := okOf (s2.mem.memcpy (.val q6) (.val g1) 4) Mem.empty

theorem memcpy_ok : s2.mem.memcpy (.val q6) (.val g1) 4 = .ok m3 :=
  okOf_eq _ (by decide +kernel)

def s3 : St := s2.setMem m3

theorem s2_g : s2.addrs.globals[0]? = some g1 := by decide +kernel

/-- **Instance** (`noFrag4_memcpy`, `hsrc` from `noFrag_block_of_global`): copying from `@g`. -/
theorem argc_noFrag4_memcpy : NoFrag4 μ1 s3 (some argv) l1 :=
  noFrag4_memcpy argc_noFrag4_memset memcpy_ok fun sp hsp => by
    cases hsp
    exact noFrag_block_of_global argc_noFrag4_memset s2_g

/-- `free(%p)`. -/
def m4 : Mem := okOf (s3.mem.free .malloc (.val q6)) Mem.empty

theorem free_ok : s3.mem.free .malloc (.val q6) = .ok m4 := okOf_eq _ (by decide +kernel)

/-- **Instance** (`noFrag4_free`). -/
theorem argc_noFrag4_free : NoFrag4 μ1 (s3.setMem m4) (some argv) l1 :=
  noFrag4_free argc_noFrag4_memcpy free_ok

/-! ## Mutation: a copy out of `argv`'s block -/

/-- `memcpy(%p, argv, 8)`: block 5's first 8 bytes, a pointer's fragments, into block 6. -/
def m3' : Mem := okOf (s2.mem.memcpy (.val q6) (.val ⟨5, 0, []⟩) 8) Mem.empty

theorem memcpy'_ok : s2.mem.memcpy (.val q6) (.val ⟨5, 0, []⟩) 8 = .ok m3' :=
  okOf_eq _ (by decide +kernel)

/-- `hsrc` fails for it: block 5 holds a fragment byte. -/
theorem argc_not_hsrc : ¬ ∀ o q j as, s2.mem.byteAt 5 o ≠ .frag q j as := by
  intro h
  have hb : (match s2.mem.byteAt 5 0 with | .frag .. => true | _ => false) = true := by
    decide +kernel
  revert hb
  cases e : s2.mem.byteAt 5 0 with
  | frag q j as => exact fun _ => h 0 q j as e
  | _ => simp

/-- **Mutation** (`hsrc` is needed): after `memcpy(%p, argv, 8)`, block 6, which `%p` points to
through `μ1`, holds a fragment byte, so `NoFrag4` fails, though it held before the copy. -/
theorem argc_not_noFrag4_memcpy : NoFrag4 μ1 s2 (some argv) l1 ∧
    s2.mem.memcpy (.val q6) (.val ⟨5, 0, []⟩) 8 = .ok m3' ∧
    ¬ NoFrag4 μ1 (s2.setMem m3') (some argv) l1 := by
  refine ⟨argc_noFrag4_memset, memcpy'_ok, fun h => ?_⟩
  have hb : (match m3'.byteAt 6 0 with | .frag .. => true | _ => false) = true := by
    decide +kernel
  revert hb
  cases e : m3'.byteAt 6 0 with
  | frag q j as =>
    intro _
    exact (h 6 0 q j as e).2 p _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by decide +kernel) _ .base
      (Z.ofInt 16) (N.ofNat 2) 0 rfl (by simp [μ1, Equiv.Bridge.MemMap.extend, q6])
  | _ => simp

end Equiv.Sim.NoFrag4MemExamples
