import Equiv.Ops.MemInvInitF4
import Equiv.Ops.HeapNotDeadInit

/-!
# LLVM2Lean's entry state: fragment bytes and heap blocks

The byte-level facts behind `GlueF4.NoFragG` and `NoHeap` at `@main`'s entry, below `GlueF4` so that
the glue's `e1ok_main0_F4`/`e1ok_main_argc_F4` can discharge their `hlock` premises
(`NoFragG s1`, `Equiv.Ops.NoHeap s1.mem`) themselves. The fragment lemmas from
`Whole/NoFrag4Call.lean` keep the `NoFragG` forms `noFragG_of_initModule`/`noFragG_of_mainSetupL`
and keep these names (`Equiv.Whole.NoFrag4Call` namespace).

* `noFrag_of_initModule`: after `initModule` at F4 no byte is a pointer fragment.
* `frag_of_mainSetupL`: after `mainSetupL m f "todo"` every fragment byte is in `argv`'s array
  block, which is newer than every global's block.
* `noHeap_mainSetupL_run`: `mainSetupL`'s end state has no heap block (`initModule`'s
  `kt_initModule_noHeap`, then `argvSetupL`'s two `allocGlobal`s and two `writeBytes`).
-/

open Vellvm.Syntax.DynamicTypes
open Equiv.Ops.MemInvInitF4 (ModF4)
open LLVM2Lean FVM
open LLVM2Lean.IR (St Ptr Who M Module FnId CallTarget)

set_option autoImplicit false

namespace Equiv.Whole.NoFrag4Call

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite in
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `allocGlobal` adds a block record and writes no byte. -/
theorem allocGlobal_byteAt {m m' : LLVM2Lean.IR.Mem} {size al c : Nat} {ro u : Bool}
    {sp : LLVM2Lean.IR.AddrSpace} {r : LLVM2Lean.IR.Region} {p : Ptr}
    (h : m.allocGlobal size al ro c u sp r = .ok (p, m')) (b : LLVM2Lean.IR.BlockId) (o : Nat) :
    m'.byteAt b o = m.byteAt b o := by
  unfold LLVM2Lean.IR.Mem.allocGlobal at h
  obtain ⟨x, -, rfl, rfl⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok h
  rfl

/-- The string's bytes (`argvSetupL`'s first write) are data bytes. -/
theorem strBytes_noFrag (file : String) :
    ∀ x ∈ Equiv.Ops.MemInvLateExamples.strBytes file, ∀ q j as, x ≠ .frag q j as := by
  intro x hx q j as h
  simp only [Equiv.Ops.MemInvLateExamples.strBytes, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  cases h

/-- **After `initModule` at F4 no byte is a pointer fragment** (`MemInvInitF4.side_L`: every
global's type is byte-sized, `ModF4.ok`). -/
theorem noFrag_of_initModule {qv : Vellvm.Syntax.CFG.mcfg dtyp} {m : Module}
    (hM : ModF4 qv m) {o : Orc} {sL : St}
    (hrun : (letI : Who := Who.main; (LLVM2Lean.IR.initModule m : M Unit)).run o St.init =
      .ret [] (.ok (), sL)) :
    ∀ b o q j as, sL.mem.byteAt b o ≠ .frag q j as := by
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ :=
    Equiv.Ops.MemInvInitF4.initModule_run_inv (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  exact (Equiv.Ops.MemInvInitF4.side_L hM hG hF hI).2.2

/-- **After `mainSetupL m f "todo"` every fragment byte is in `argv`'s array** `pl.blk`, and that
block is newer than every global's block. -/
theorem frag_of_mainSetupL {qv : Vellvm.Syntax.CFG.mcfg dtyp} {m : Module}
    (hM : ModF4 qv m) {f : FnId} {o : Orc} {sL : St} {pl : Ptr}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    (∀ b o q j as, sL.mem.byteAt b o = .frag q j as → b = pl.blk) ∧
      ∀ (g : Nat) (pg : Ptr), sL.addrs.globals[g]? = some pg → pg.blk < pl.blk := by
  obtain ⟨ps, mG, mC, mI, hG, hF, hps, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    Equiv.Ops.MemInvInitF4.mainSetupL_run_inv (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  obtain ⟨-, -, hnf⟩ := Equiv.Ops.MemInvInitF4.side_L hM hG hF hI
  obtain ⟨-, hs1, -, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e1
  obtain ⟨hp2, -, -, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e2
  have hpl : pl.blk = mI.blocks.size + 1 := by
    rw [hp2]; exact hs1
  refine ⟨fun b o q j as h => ?_, fun g pg hpg => ?_⟩
  · rw [e3, LLVM2Lean.IR.Mem.byteAt_writeBytes] at h
    split at h
    · rename_i hb; exact hb.1.symm
    · rw [allocGlobal_byteAt e2] at h
      have h1 := Equiv.Ops.writeBytes_noFrag m1 str.blk 0 _ (strBytes_noFrag "todo") b o q j as h
      rw [allocGlobal_byteAt e1] at h1
      exact absurd h1 (hnf b o q j as)
  · letI : Who := Who.main
    obtain ⟨hlen, hszG, -, hpi⟩ := hG.blocks
    have hFC := (Equiv.Ops.MemInvInitF4.FChain.meta?_old hF).1
    have hIC : mI.blocks = mC.blocks := hI.blocks_eq
    rw [← Array.getElem?_toList, hps] at hpg
    obtain ⟨hgl, rfl⟩ := List.getElem?_eq_some_iff.mp hpg
    obtain ⟨hp', x, hpi', -⟩ := hpi g (hlen ▸ hgl)
    have hblk : (ps[g]'hgl).blk = LLVM2Lean.IR.Mem.empty.blocks.size + g := by
      have : ps[g]'hgl = ps[g]'hp' := rfl
      rw [this, hpi']
    have hIs : mI.blocks.size = mC.blocks.size := by rw [hIC]
    have hg' : g < m.globals.toList.length := hlen ▸ hgl
    rw [hblk, hpl, hIs]
    have h1 : LLVM2Lean.IR.Mem.empty.blocks.size + g < mG.blocks.size := by rw [hszG]; omega
    exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le h1 hFC)

end Equiv.Whole.NoFrag4Call

namespace Equiv.Ops

open LLVM2Lean.IR LLVM2Lean.IR.CallKept

/-- `argvSetupL` keeps `NoHeap`: it allocates two global blocks and writes bytes. -/
theorem kt_argvSetupL_noHeap [Who] (file : String) :
    KT (fun s : St => NoHeap s.mem) (Sim.L.argvSetupL file : M Val) (fun _ s => NoHeap s.mem) := by
  unfold Sim.L.argvSetupL
  dsimp only
  have hc : KT (fun s : St => NoHeap s.mem) (chooseInt : M Nat) (fun _ s => NoHeap s.mem) :=
    ST.toKT (Sound.ST.post (Q' := fun (_ : Nat) (s : St) => NoHeap s.mem) Sound.ST.chooseInt
      fun _ _ ⟨_, h, hs⟩ => by subst hs; exact h)
  have ha : ∀ n c, KT (fun s : St => NoHeap s.mem) (liftMem (·.allocGlobal n 8 false c) : M Ptr)
      (fun _ s => NoHeap s.mem) := fun _ _ =>
    KT.liftMem fun _ hs _ _ hm => NoHeap.allocGlobal hs hm
  have hw : ∀ b bs, KT (fun s : St => NoHeap s.mem)
      (memWrite fun mm => .ok (mm.writeBytes b 0 bs) : M Unit) (fun _ s => NoHeap s.mem) :=
    fun _ _ => KT.memWrite fun _ hs _ h => by
      cases h; exact fun b k fam hk => hs b k fam (by simpa using hk)
  refine hc.bind fun _ => (ha _ _).bind fun _ => (hw _ _).bind fun _ => hc.bind fun _ =>
    (ha _ _).bind fun _ => (hw _ _).bind fun _ => KT.pure _ fun _ h => h

/-- **No heap block at `@main(i32, ptr)`'s entry**: a returning `mainSetupL` run from `St.init`
ends in a memory without heap blocks (`e1ok_main_argc_F4`'s `hlock` premise). -/
theorem noHeap_mainSetupL_run (m : Module) {f : FnId} {file : String} {o : Orc} {l : List Event}
    {s : St} {ct : CallTarget}
    (h : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret l (.ok ct, s)) :
    NoHeap s.mem := by
  letI : Who := Who.main
  have hk : KT NHInv (Sim.L.mainSetupL m f file : M CallTarget) (fun _ s => NoHeap s.mem) := by
    unfold Sim.L.mainSetupL
    refine KT.bind (R := fun _ => NHInv) (kt_initModule_noHeap (w := Who.main) m) fun _ => ?_
    refine KT.bind (R := fun _ (s : St) => NoHeap s.mem)
      (KT.bind (R := fun _ (s : St) => NoHeap s.mem)
        ((kt_argvSetupL_noHeap file).conseq (fun (s : St) (h : NHInv s) => h.2) (fun _ _ h => h))
        fun _ => KT.pure _ fun _ h => h) fun _ => ?_
    exact KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) ⟨Mem.Wf.empty, NoHeap.empty⟩
  rw [h] at this
  exact this

end Equiv.Ops
