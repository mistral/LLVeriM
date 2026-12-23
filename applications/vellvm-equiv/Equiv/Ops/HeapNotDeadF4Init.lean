import Equiv.Ops.HeapNotDeadInit
import Equiv.Ops.HeapNotDeadF4

/-!
# `CopyStack` at the initial state

The second invariant of `heapNotDead_step` (`HeapNotDeadF4.lean`) holds after module initialisation
(`initModule` from `Mem.empty`): its allocations (`allocGlobal`, `allocFunc`) mark no block as a
`byval` copy, `initGlobal` writes bytes only (environment bytes, `chooseEnvs`, for a global without an
initialiser, `IR/Sem/Run.lean:172-175`), and `Const.eval` keeps every block's static fields
(`GRel.static`; the kind and the copy mark among them). The proof is `HeapNotDeadInit.lean`'s for
`NoHeap`, with `CopyStack` in its place.

* `copyStack_initModule_run`: the state a returning `initModule` run from `Mem.empty` ends in.
* `heapNotDead_copyStack_initModule_run`: `Mem.Wf`, `HeapNotDead` and `CopyStack` there, the three
  invariant premises of `heapNotDead_step`. Initialisation's allocations satisfy its side condition
  (`allocNotDeadHeap_allocGlobal`, `allocNotDeadHeap_allocFunc`).
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.IR.CallKept LLVM2Lean.IR.MemInst
open Std.WP Lean.Order FVM Sound SemM

namespace CopyStack

theorem allocFunc {m m' : Mem} {c : Nat} {u l : Bool} {p : Ptr} (h : CopyStack m)
    (hm : m.allocFunc c u l = .ok (p, m')) : CopyStack m' :=
  h.alloc hm

theorem allocGlobal {m m' : Mem} {size align c : Nat} {ro u : Bool} {sp : AddrSpace} {r : Region}
    {p : Ptr} (h : CopyStack m) (hm : m.allocGlobal size align ro c u sp r = .ok (p, m')) :
    CopyStack m' :=
  h.alloc hm

end CopyStack

section
variable {w : Who}

/-- The invariant of module initialisation, for `CopyStack`. -/
def CSInv (s : St) : Prop := s.mem.Wf ∧ CopyStack s.mem

/-- **`x` keeps `Mem.Wf ∧ CopyStack`** on every run that returns. -/
def CSK (α : Type) (x : M α) : Prop := KT CSInv x (fun _ => CSInv)

instance CSK.closed : Closed CSK where
  pure a := KT.pure a fun _ h => h
  bind hx hf := KT.bind hx hf

/-- A step that keeps the view and `CallKept` keeps `CopyStack`: the view keeps the set of blocks,
`CallKept` the kind and the copy mark of each (both static fields). -/
theorem CSK.of_view_keeps {α : Type} {x : M α} (hv : ViewK α x) (hk : Keeps x) : CSK α x := by
  refine KT.intro fun s₀ ⟨hw, hn⟩ => ?_
  have h2 := (kt_of_viewK hv s₀.mem).conseq (P' := (· = s₀))
    (fun s hs => by subst hs; exact ⟨hw, rfl, rfl⟩) (fun _ _ h => h)
  refine (KT.and (hk s₀) h2).conseq (fun _ h => h) fun _ s ⟨hck, hvw⟩ => ⟨hvw.1, ?_⟩
  intro b k hb hcp
  have hi := congrFun hvw.2.2 b
  cases h0 : s₀.mem.meta? b with
  | none => simp [infoOf, hb, h0] at hi
  | some k0 =>
    have h0' : s₀.mem.blocks[b]? = some k0 := h0
    have hg0 : (globOf s₀.mem).blocks[b]? = some (normLive k0) := by
      simp [globOf, Array.getElem?_map, h0']
    obtain ⟨k', hk', hs, -⟩ := hck.grel.static b _ hg0
    have hb' : s.mem.blocks[b]? = some k := hb
    have hg : (globOf s.mem).blocks[b]? = some (normLive k) := by
      simp [globOf, Array.getElem?_map, hb']
    rw [hg] at hk'; cases hk'
    have hkk : k.kind = k0.kind := congrArg Fixed.kind hs
    have hkc : k.copy = k0.copy := congrArg Fixed.copy hs
    rw [hkk]
    exact hn b k0 h0 (hkc ▸ hcp)

theorem CSK.memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ mm mm', mm.Wf → CopyStack mm → f mm = .ok mm' → mm'.Wf ∧ CopyStack mm') :
    CSK Unit (IR.memWrite f) :=
  KT.memWrite fun _ h _ hm => hf _ _ h.1 h.2 hm

theorem CSK.liftMem {α : Type} {f : Mem → Except Outcome (α × Mem)}
    (hf : ∀ mm a mm', mm.Wf → CopyStack mm → f mm = .ok (a, mm') → mm'.Wf ∧ CopyStack mm') :
    CSK α (IR.liftMem f) :=
  KT.liftMem fun _ h _ _ hm => hf _ _ _ h.1 h.2 hm

theorem CSK.chooseInt : CSK Nat (chooseInt : M Nat) :=
  ST.toKT (ST.chooseInt.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)

theorem CSK.modify {f : St → St} (hf : ∀ s, (f s).mem = s.mem) : CSK Unit (modify f) :=
  KT.modify fun s h => by unfold CSInv; rw [hf]; exact h

theorem CSK.bind {α β : Type} {x : M α} {f : α → M β} (hx : CSK α x) (hf : ∀ a, CSK β (f a)) :
    CSK β (x >>= f) :=
  Closed.bind hx hf

/-- `n` environment answers (`chooseEnvs`, which `initModule` reads for a global without an
initialiser in LLVM2Lean, `IR/Sem/Run.lean`): they bump the tick counter only. -/
theorem CSK.chooseEnvs : ∀ n, CSK (List Nat) (chooseEnvs n : M (List Nat))
  | 0 => by unfold IR.chooseEnvs; exact Closed.pure _
  | n + 1 => by
    unfold IR.chooseEnvs
    exact CSK.bind (ST.toKT (ST.chooseEnv.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)) fun _ =>
      CSK.bind (CSK.chooseEnvs n) fun _ => Closed.pure _

theorem CSK.unsupported {α : Type} (s : String) : CSK α (IR.unsupported s) := KT.unsupported s

theorem CSK.forIn_list {β γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (hf : ∀ x b, CSK (ForInStep β) (f x b)) : CSK β (forIn xs b f) :=
  KT.forIn_list (fun _ => CSInv) fun x _ b => hf x b

theorem csk_allocCode (n : Nat) (u : Nat → Bool) : CSK _ (IR.allocCode n u : M _) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  repeat' (first
    | with_reducible refine CSK.forIn_list fun _ _ => ?_
    | with_reducible refine CSK.bind ?_ fun _ => ?_
    | simp only [access_mem, memAccess]
    | with_reducible exact Closed.pure _
    | with_reducible exact CSK.chooseInt
    | (refine CSK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.allocFunc hm⟩)
    | split
    | dsimp only)

/-- **Module initialisation keeps `Mem.Wf ∧ CopyStack`** (`initModule`). -/
theorem kt_initModule_copyStack (m : Module) : CSK Unit (IR.initModule m : M Unit) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  repeat' (first
    | with_reducible refine CSK.forIn_list fun _ _ => ?_
    | with_reducible refine CSK.bind ?_ fun _ => ?_
    | with_reducible exact Closed.pure _
    | with_reducible exact CSK.unsupported _
    | with_reducible exact CSK.chooseInt
    | with_reducible exact CSK.chooseEnvs _
    | with_reducible exact csk_allocCode _ _
    | with_reducible exact CSK.of_view_keeps (viewK_constEval _) (keeps_constEval _)
    | ((with_reducible refine CSK.modify ?_) <;> (intro _; rfl))
    | (refine CSK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.allocGlobal hm⟩)
    | (refine CSK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.allocFunc hm⟩)
    | (with_reducible refine CSK.memWrite fun _ _ h hn hm => ⟨h.initGlobal hm, hn.initGlobal hm⟩)
    | simp only [access_mem, memAccess]
    | split
    | dsimp only)

/-- **`CopyStack` at the start of the run**: a returning `initModule` run from `Mem.empty` ends in
a well-formed memory whose copy-marked blocks (none) are stack blocks. -/
theorem copyStack_initModule_run (m : Module) {o : Orc} {l : List Event} {s : St}
    (h : (IR.initModule m : M Unit).run o { mem := Mem.empty } = .ret l (.ok (), s)) :
    s.mem.Wf ∧ CopyStack s.mem := by
  have := (kt_initModule_copyStack (w := w) m).run (o := o) (s := { mem := Mem.empty })
    ⟨Mem.Wf.empty, CopyStack.empty⟩
  rw [h] at this
  exact this

/-- **The premises of `heapNotDead_step` at the start of the run**: `Mem.Wf`, `HeapNotDead` and
`CopyStack` after a returning `initModule` run from `Mem.empty`. -/
theorem heapNotDead_copyStack_initModule_run (m : Module) {o : Orc} {l : List Event} {s : St}
    (h : (IR.initModule m : M Unit).run o { mem := Mem.empty } = .ret l (.ok (), s)) :
    s.mem.Wf ∧ HeapNotDead s.mem ∧ CopyStack s.mem :=
  ⟨(copyStack_initModule_run (w := w) m h).1, heapNotDead_initModule_run (w := w) m h,
    (copyStack_initModule_run (w := w) m h).2⟩

end

end Equiv.Ops
