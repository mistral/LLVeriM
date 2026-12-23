import Equiv.Whole.StartLinkRoomUChain

/-!
# `ExtractAlloca4` (the chain's extraction at an `alloca`)

`extractAlloca4 : ExtractAlloca4`, that is `ChainStmt4 → EntryExists4 → reachL_lockPairAt_stmt`.

Route: `EntryExists4` gives a setting `ChainSetting4 p ws m lm file f args o F genv` from RoomU's
premises; `ChainStmt4` gives `ChainF4 … oU xU` at the reached `xU`. At `xU.1 = .exec (.fn fr) st`,
`ChainAt4`'s fn arm is `FrameF4At … fr xU.2`: a `MidF4R` at `fr.blk`, a prefix `isp` of length
`fr.pc`, registers `fr.env`. `HeadF1` (`m.funcs[cl.f]? = some cl.fn`, `cl.f = fr.fn`) and
`MidBlockF4At` (`cl.fn.blocks[fr.blk]? = some b'`) make the block the one of the hypotheses, so
`b'.insts[isp.length]?` is the `alloca`. `extractAllocaMid` then gives the conclusion,
with `MidF4R`'s `Reach4 p F x`. No premise beyond the statement's.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

/-- **The extraction at an `alloca`** from the chain and the entry. -/
theorem extractAlloca4 : ExtractAlloca4 := by
  intro hC hE p m lm file f args o hH hA oU hL xU fr st fn b t cw count al sd hR hx hf hb hi
  obtain ⟨ws, F, genv, hS⟩ := hE p m lm file f args o hH hA
  obtain ⟨μ, x, lk, hctx, hAt⟩ := hC p ws m lm file f args o F genv hS oU hL xU hR
  obtain ⟨c1, s⟩ := xU
  simp only at hx
  subst hx
  obtain ⟨⟨cv, cl, isp, _, hclf, hlen, hmid⟩, _⟩ := hAt
  obtain ⟨_, d, w, b', isr, hH1, _, _, _, hMB, _, hR4⟩ := hmid
  have hfn : cl.fn = fn := by
    have h1 := hH1.1
    rw [hclf, hf] at h1
    exact (Option.some.inj h1).symm
  have hb' : b' = b := by
    obtain ⟨_, _, _, _, _, hblk, _⟩ := hMB
    rw [hfn, hb] at hblk
    exact (Option.some.inj hblk).symm
  subst hb'
  have hi' : b'.insts[isp.length]? = some (.alloca t cw count al sd) := by rw [hlen]; exact hi
  obtain ⟨id, dt, anns, md, c, hc, hn, hcw, hco, hss, hal, hmr, hwf, hsb, hnc⟩ :=
    extractAllocaMid p ws m F genv oU μ w d cv cl x fr.blk b' isp isr fr.env s t cw count al sd
      hctx.2.1 hH1 hMB hi'
  exact ⟨F, x, μ, id, dt, anns, md, c, hR4, hc, hn, hcw, hco, hss, hal, hmr, hwf, hsb, hnc⟩

end Equiv.Whole.StartLinkRoomUChain
