import Equiv.Whole.F6TypingLocalsFit

/-!
# `retVoid`

`RetVoidLeaf`: under `CorrP` on F4/F5, if a reachable block of a definition `d` ends in `ret void`,
every call site of `d`'s name is at `void`. The route is the one `callTyOk_of` takes for `ret dt e`:
- The block is labelled (`reachB_labelled`), so `Corr` relates its terminator (`TermRel`). There
  `ret void` is only `TermRel.retVoid`, which says the function's return type is `void`.
- `SiteOk` (`siteOk_of`, with `tyOk_of_corrP`'s variadic and intrinsic facts) relates the call
  site's type to the same return type, and `TyRel t .void` forces `t = void`.
-/

namespace Equiv.Whole.F6Typing

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open LLVM2Lean.IR (Module Func)
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Bridge (TyRel)

set_option autoImplicit false

/-- A type related to `void` is `void`. -/
theorem tyRel_void {t : dtyp} (h : TyRel t .void) : t = DTYPE_Base DTYPE_Void := by
  cases h; rfl

/-- `ret void` is related only by `TermRel.retVoid`, at return type `void`. -/
theorem ret_void_of_termRel {m : Module} {bs : List Equiv.Corr.VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {src : block_id} {ret : LLVM2Lean.IR.Ty} {t : LLVM2Lean.IR.Term}
    (h : Equiv.Corr.TermRel m bs w sc src ret .TERM_Ret_void t) : ret = .void := by
  cases h; assumption

/-- **A reachable `ret void` makes the return type `void`** (`TermRel.retVoid`). -/
theorem ret_void_of_reach {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : Equiv.Corr.FuncRel m w d fn) {b : block dtyp} (hb : b ∈ reachB (df_instrs d))
    (ht : b.blk_term.1.2 = TERM_Ret_void) : fn.ty.ret = .void := by
  obtain ⟨l, hvb⟩ := reachB_labelled hR b hb
  obtain ⟨bl, hbl⟩ := block_of_vblockOf hR hvb
  obtain ⟨vb', hvb', sc0, -, -, -, -, -, hTR⟩ := Equiv.Whole.Scope.blockRel_at hR hbl
  rw [hvb] at hvb'; cases hvb'
  rw [ht] at hTR
  exact ret_void_of_termRel hTR

/-- **`SiteOk` on F4/F5 under `CorrP`**: `tyOk_of_corrP`'s variadic and intrinsic facts. -/
theorem siteOk_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m)
    {ws : List FnWit} (hcw : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) :
    SiteOk (Equiv.Corr.lower p) m := by
  rcases hp with hp | hp
  · have hd := Equiv.Corr.lower_F4 p hp
    have hb := Equiv.Corr.bodyF4L_of_corr hc.1 hd
    exact siteOk_of hcw (fun fn hfn => noVa_of_body (.inl hb) hfn)
      (Equiv.Corr.f4frD?_notIntr hd) (callSites_from hcw)
  · have hd := Equiv.Corr.lower_F5 p hp
    have hb := Equiv.Corr.bodyF5L_of_corr hc.1 hd
    exact siteOk_of hcw (fun fn hfn => noVa_of_body (.inr hb) hfn)
      (f5D_notIntr hd) (callSites_from hcw)

/-- **`RetVoidLeaf`**: a callee with a reachable `ret void` is called at `void`. -/
theorem retVoid : RetVoidLeaf := by
  intro p m hc hp d hd b hb ht g t ts hs hg
  obtain ⟨ws, hcw⟩ := hc.1
  have hS := siteOk_of_corrP hc hcw hp
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
  obtain ⟨w, fn, -, hf, hR, -⟩ := fn_of_def hcw hk
  have hret := ret_void_of_reach hR hb ht
  obtain ⟨hty, -⟩ := hS _ hs k fn hf (by rw [← hg]; exact hR.name)
  rw [hret] at hty
  exact tyRel_void hty

end Equiv.Whole.F6Typing
