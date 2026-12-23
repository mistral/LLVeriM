import LLVM2Lean.IR.CallKept.Local
import LLVM2Lean.IR.Own.Ret

/-!
# A defined function's call as a local triple: its entry, then its body

`Module.call` of a defined function is its entry (`enterFn`: the checks, the activation, the
roots, the frame's push) then the `runBM` of its body (`Module.call_fn`). The entry keeps the view
(`viewK_enterFn`, by the walk of `viewK_initFn`), so any whole-state triple of it is a local one
with any owned frame (`ltripleL_enterFn`, through `ltripleL_ofViewK`); a contract is then the
entry's triple and the body's local triple (`ltripleL_call_fn`). A caller's pointer argument
whose block exists passes the call's checks on `plain` attribute records (`ptrArgsOK_of_meta`).

These rules read `IR/CallKept` (the view walk), which the ownership library sits above.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.CallKept

section
variable {w : Who}

/-- **Entering a variadic definition keeps the view** (`enterVa`): the note taken, the `byval`
copies read, `enterFn0`, the layout recorded on the activation. -/
theorem viewK_enterVa (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    ViewK Env (enterVa cfg m f args site : M Env) := by
  unfold LLVM2Lean.IR.enterVa LLVM2Lean.IR.enterFn0
  repeat' (first
    | with_reducible exact viewK_func? _ _
    | with_reducible exact viewK_vaTakeCall
    | with_reducible exact viewK_vaPrep _ _ _
    | with_reducible exact viewK_checkAttrs _ _ _
    | with_reducible exact viewK_enterActive _ _
    | with_reducible exact viewK_pushAct _
    | with_reducible exact viewK_bindRoots _ _ _ _
    | with_reducible exact viewK_pushFrameB _ _
    | view_struct
    | view_leaf)

/-- **Entering a defined function keeps the view** (`enterFn`), on every path. -/
theorem viewK_enterFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    ViewK Env (enterFn cfg m f args site : M Env) := by
  unfold LLVM2Lean.IR.enterFn LLVM2Lean.IR.enterFn0
  repeat' (first
    | with_reducible exact viewK_func? _ _
    | with_reducible exact viewK_checkAttrs _ _ _
    | with_reducible exact viewK_enterActive _ _
    | with_reducible exact viewK_pushAct _
    | with_reducible exact viewK_bindRoots _ _ _ _
    | with_reducible exact viewK_pushFrameB _ _
    | with_reducible exact viewK_enterVa _ _ _ _ _
    | view_struct
    | view_leaf)

/-- **The entry of a defined function, as a local triple**: any whole-state triple of it, with any
owned frame. -/
theorem ltripleL_enterFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs)
    {Φ : SemM.Assn St Event} {Ψ : Env → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop} {D : DivPost Event}
    (ht : Triple (enterFn cfg m f args site : M Env) Φ Ψ (EΦ, D)) (F : LProp) :
    LTriple stL (enterFn cfg m f args site : M Env) (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_ofViewK (viewK_enterFn cfg m f args site) ht F

/-- **A defined function's call from its entry and its body**, as local triples
(`Module.call_fn`). -/
theorem ltripleL_call_fn {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) (args : List Val) (tys : List Ty) (site : FnAttrs)
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Ψ : Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hE : LTriple stL (enterFn cfg m f args site : M Env) P Ψ QE D)
    (hB : ∀ ρ, LTriple stL (runBM (fnBody cfg m (Module.call cfg m) f fn) (0, ρ)) (Ψ ρ) Q QE
      D) :
    LTriple stL (Module.call cfg m ⟨.fn f, args, tys, site⟩) P Q QE D := by
  rw [Module.call_fn cfg m hf args tys site]
  exact LTriple.bind hE hB

/-- **A call's pointer argument whose block exists** passes its checks on `plain` attribute records
(`PtrArgsOK`: `noundef` at most, `PtrArgsOK.plain_iff`): it has an address. -/
theorem ptrArgsOK_of_meta {m : Mem} {as : List ParamAttrs} {q : Ptr}
    (h : (m.meta? q.blk).isSome = true) (ha : as.all (·.plain) = true := by rfl) :
    PtrArgsOK m as q := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  exact (PtrArgsOK.plain_iff ha).2 ⟨k.addr + q.off, by simp [Mem.addrOf, hk]⟩

end

end LLVM2Lean.IR.Own
