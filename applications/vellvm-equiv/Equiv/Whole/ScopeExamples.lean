import Equiv.Whole.Scope
import Equiv.Corr.Examples

/-!
# An instance of the scope lemmas: `phi2.ll`

```
define i32 @main() {
entry:
  br label %h
h:                                   ; label 1, idom entry (0)
  %i = phi i32 [0, %entry], [%i1, %h]
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 2
  br i1 %c, label %h, label %e
e:                                   ; label 2, idom h (1)
  ret i32 %i1
}
```

The witness is the checker's (`inferWits`), and `CorrWith` holds for it by `decide +kernel`.
`of_corrWith` then gives the premises of `Equiv.Whole.Scope`, and the lemmas are instantiated at the
edge `h → e`. The target's scope is all of the source's scope (`inherit = 3`), and the locals
`%i, %i1, %c` are distinct.
-/

namespace Equiv.Whole.ScopeExamples

open Equiv.Corr Equiv.Corr.Examples Equiv.Whole.Scope

/-- The checker's witnesses for `phi2.ll`. -/
def phi2W : List FnWit :=
  match inferWits phi2V phi2M with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_phi2 : CorrWith phi2W phi2V phi2M :=
  corrWith?_sound (by
    have h : (corrWith? phi2W phi2V phi2M).toBool = true := by decide +kernel
    revert h; cases corrWith? phi2W phi2V phi2M <;> simp [Except.toBool])

theorem funcs_size : phi2M.funcs.size = 1 := by decide +kernel

def mainFn : LLVM2Lean.IR.Func := phi2M.funcs[0]'(by rw [funcs_size]; decide)

theorem mainFn_get : phi2M.funcs[0]? = some mainFn := Array.getElem?_eq_getElem _

theorem blocks_size : mainFn.blocks.size = 3 := by decide +kernel

theorem phi2W_length : phi2W.length = 1 := by decide +kernel

/-- The scope of `h`'s terminator, from the witness: `%i, %i1, %c`. -/
theorem scope_h : (phi2W[0]'(by rw [phi2W_length]; decide)).scopes[1]? = some
    [some (.Name (string.ofString "i")), some (.Name (string.ofString "i1")),
     some (.Name (string.ofString "c"))] := by decide +kernel

/-- **Instance.** At the edge `h → e` (`e`'s idom is `h`), the target's scope is the source's whole
scope (`jump_scope` with `inherit = 3`), its length is `endCtx`'s size (`scope_length`), and its
locals are distinct (`scope_nodup`). -/
theorem phi2_h_to_e :
    ∃ d w sc tb vb, FuncRel phi2M w d mainFn ∧ w.scopes[1]? = some sc ∧ mainFn.blocks[2]? = some tb ∧
      tb.inherit = 3 ∧ vblockOf w d 2 = some vb ∧
      w.scopes[2]? = some (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some ++
        codeSlots vb.blk_code) ∧
      sc.length = (mainFn.endCtx 1).size ∧ (sc.filterMap id).Nodup := by
  obtain ⟨d, w, -, -, hR, hW⟩ := of_corrWith corrWith_phi2 mainFn_get
  have hb1 : mainFn.blocks[1]? = some (mainFn.blocks[1]'(by rw [blocks_size]; decide)) :=
    Array.getElem?_eq_getElem _
  have htb : mainFn.blocks[2]? = some (mainFn.blocks[2]'(by rw [blocks_size]; decide)) :=
    Array.getElem?_eq_getElem _
  obtain ⟨sc, hs⟩ := scope_exists hR hb1
  obtain ⟨vb, hvb, hsc⟩ := jump_scope hR hW hs htb (p := 1) (by decide +kernel) (by decide +kernel)
  exact ⟨d, w, sc, _, vb, hR, hs, htb, by decide +kernel, hvb, hsc, scope_length hR hW hs,
    scope_nodup hR hW hs⟩

/-- **Mutation.** A scope with two slots swapped is not the witness's scope; with a duplicated
local it would also fail `scope_nodup`'s conclusion. -/
theorem scope_h_mut : (phi2W[0]'(by rw [phi2W_length]; decide)).scopes[1]? ≠ some
    [some (.Name (string.ofString "i")), some (.Name (string.ofString "c")),
     some (.Name (string.ofString "i1"))] := by decide +kernel

theorem dup_not_nodup : ¬ ([some (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "i")),
    some (.Name (string.ofString "i"))].filterMap id).Nodup := by decide +kernel

end Equiv.Whole.ScopeExamples
