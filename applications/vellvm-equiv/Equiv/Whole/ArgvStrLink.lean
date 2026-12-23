import Equiv.Whole.ArgvStrStep

/-!
# The `sb` link (step (iii))

Step (i)'s `ArgvStrEq sb` (`mainSetupL_strEq`) takes the string block as `sb = s1.mem.blocks.size`,
where `s1` is `initModule`'s state. Step (ii)'s `accessBlk_ne_str6` / `opdBlk_ne_str6` take it as
the block of `ι.blockOf (N.ofNat 2)`. This file proves that the two are the same block at `@main`'s
entry map.

The two allocation orders run in opposite directions:

* L's `argvSetupL` (Sim/LCfg.lean) allocates the string first, at block `s1.mem.blocks.size`, and the
  pointer array second, at `s1.mem.blocks.size + 1` (`ArgvStrEq.argvSetupL_high`);
* Vellvm's `allocate_args` (Vellvm/Semantics/TopLevel.lean) allocates the pointer array first (id 1)
  and the string second (id 2).

So the map sends id 2 to L's **first** `argv` block. `MemF6InitF6.memInv_init_F4_argc_back'` reads
this off `argv_pair_mapped_eq`'s map (`μ.extend 2 str.blk 16 _` then `.extend 1 arr.blk 8 _`) as
`b + 2 = sL.mem.blocks.size`; `sL_size` below says `sL.mem.blocks.size = s1.mem.blocks.size + 2`.

`memF6_init_argc_ext'` is `memF6_init_argc_ext` with the same conjunct, at the same `μ0`, so the
link holds at the map that `MemF6` is stated for.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops.MemInvInitF4

/-- **`argvSetupL "todo"` adds two blocks**: after `mainSetupL`'s run, L's memory has two blocks more
than after `initModule`'s run. -/
theorem sL_size {m : Module} {f : FnId} {o : Orc} {sL s1 : St} {pl : Ptr} {l : List Event}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1)) :
    sL.mem.blocks.size = s1.mem.blocks.size + 2 := by
  letI : Who := Who.main
  obtain ⟨s1', hi', ha⟩ := Equiv.Whole.MemF6InitF6.mainSetupL_split hrun
  rw [hi] at hi'
  cases hi'
  have := (argvSetupL_inv s1.mem s1.addrs).run (o := o) (s := s1) ⟨rfl, rfl⟩
  rw [ha] at this
  obtain ⟨-, pl', c', c2', str', m1', mB', -, e1', e2', e3'⟩ := this
  obtain ⟨-, hsz1, -, -⟩ := allocGlobal_eq e1'
  obtain ⟨-, hsz2, -, -⟩ := allocGlobal_eq e2'
  rw [e3', LLVM2Lean.IR.Mem.blocks_writeBytes, hsz2, LLVM2Lean.IR.Mem.blocks_writeBytes, hsz1]

/-- **The `sb` link**: if the entry map sends `argv`'s string (id 2) to the block two below the
newest after `mainSetupL "todo"` (`memF6_init_argc_ext'`'s last conjunct), then it sends it to
`s1.mem.blocks.size`, which is `ArgvStrEq`'s `sb` in `mainSetupL_strEq`. -/
theorem blockOf2_eq_sb {m : Module} {f : FnId} {o : Orc} {sL s1 : St} {pl : Ptr} {l : List Event}
    {ι : Equiv.Bridge.PtrMap}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1))
    (h : ∃ b, ι.blockOf (N.ofNat 2) = some (b, Z.ofInt 16) ∧ b + 2 = sL.mem.blocks.size) :
    ι.blockOf (N.ofNat 2) = some (s1.mem.blocks.size, Z.ofInt 16) := by
  obtain ⟨b, hb, hs⟩ := h
  rw [sL_size hrun hi] at hs
  rw [hb, Nat.add_right_cancel hs]

end Equiv.Whole.ArgvStrEq
