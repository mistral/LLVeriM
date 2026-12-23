import Equiv.Ops.HeapNotDead
import LLVM2Lean.IR.CallKept.Local
import LLVM2Lean.IR.CallKept.Ops

/-!
# `HeapNotDead` at the initial state

LLVM2Lean's machine starts from `Mem.empty` after module initialisation (`initModule`,
`../../llvm2lean/LLVM2Lean/IR/Sem/Run.lean`): it allocates the globals' blocks
(`allocGlobal`, kind `.global`/`.const`) and the code blocks (`allocFunc`, kind `.func`), sets the
address table, evaluates the initialisers (`Const.eval`) and writes them (`initGlobal`); a global
without an initialiser gets environment bytes (`chooseEnvs`, LLVM2Lean `IR/Sem/Run.lean`). None of
these makes a heap block, so after it **no block is a heap block** (`NoHeap`), which gives
`HeapNotDead` (`HeapNotDead.of_noHeap`).

* `kt_initModule_noHeap`: `initModule` keeps `Mem.Wf ∧ NoHeap`, mirroring `wfK_initModule`
  (`IR/CallKept/Local.lean`). `Const.eval` makes no block (its `ViewK` keeps `infoOf`, so the set of
  blocks) and keeps the kind of every block (its `Keeps` keeps the static fields, `GRel.static`).
* `heapNotDead_initModule_run`: the state a returning `initModule` run from `Mem.empty` ends in.
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.IR.CallKept LLVM2Lean.IR.MemInst
open Std.WP Lean.Order FVM Sound SemM

/-- **No block is a heap block.** -/
def NoHeap (m : Mem) : Prop := ∀ b k fam, m.meta? b = some k → k.kind ≠ .heap fam

theorem HeapNotDead.of_noHeap {m : Mem} (h : NoHeap m) : HeapNotDead m :=
  fun b k fam hk hkind => absurd hkind (h b k fam hk)

namespace NoHeap

theorem empty : NoHeap Mem.empty := by
  intro b k fam hk hkind
  simp only [Mem.empty, Mem.meta?] at hk
  match b, hk with
  | 0, hk => cases hk; simp [BlockMeta.null] at hkind

/-- An allocation of a non-heap block. -/
theorem alloc {m m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (h : NoHeap m)
    (hk : ∀ fam, kind ≠ .heap fam) (hm : m.alloc size align kind live c u l sp r cp = .ok (p, m')) :
    NoHeap m' := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok hm
  intro b k fam hb
  rw [Mem.meta?_push] at hb
  split at hb
  · cases hb; exact hk fam
  · exact h b k fam hb

theorem allocFunc {m m' : Mem} {c : Nat} {u l : Bool} {p : Ptr} (h : NoHeap m)
    (hm : m.allocFunc c u l = .ok (p, m')) : NoHeap m' :=
  h.alloc (by simp) hm

theorem allocGlobal {m m' : Mem} {size align c : Nat} {ro u : Bool} {sp : AddrSpace} {r : Region}
    {p : Ptr} (h : NoHeap m) (hm : m.allocGlobal size align ro c u sp r = .ok (p, m')) :
    NoHeap m' :=
  h.alloc (by intro fam; split <;> simp) hm

theorem initGlobal {m m' : Mem} {b : BlockId} {t : Ty} {v : Val} (h : NoHeap m)
    (hm : m.initGlobal b t v = .ok m') : NoHeap m' := by
  unfold Mem.initGlobal at hm
  split at hm
  · cases hm
  split at hm
  · split at hm
    · cases hm; exact fun b k fam hk => h b k fam (by simpa using hk)
    · cases hm
  · cases hm

end NoHeap

section
variable {w : Who}

/-- The invariant of module initialisation. -/
def NHInv (s : St) : Prop := s.mem.Wf ∧ NoHeap s.mem

/-- **`x` keeps `Mem.Wf ∧ NoHeap`** on every run that returns. -/
def NHK (α : Type) (x : M α) : Prop := KT NHInv x (fun _ => NHInv)

instance NHK.closed : Closed NHK where
  pure a := KT.pure a fun _ h => h
  bind hx hf := KT.bind hx hf

/-- A `ViewK` step, as a state triple from its view. -/
theorem kt_of_viewK {α : Type} {x : M α} (hx : ViewK α x) (m₀ : Mem) :
    KT (fun s => ViewAt m₀ s) x (fun _ s => ViewAt m₀ s) :=
  KT.of_run fun o s hs => by
    have := (hx m₀).le_wp o s [] hs
    change wp x _ (_, _) o s [] at this
    rw [SemM.wp_eq] at this
    split <;> simp_all

/-- A step that keeps the view and `CallKept` keeps `NoHeap`: the view keeps the set of blocks,
`CallKept` the kind of each. -/
theorem NHK.of_view_keeps {α : Type} {x : M α} (hv : ViewK α x) (hk : Keeps x) : NHK α x := by
  refine KT.intro fun s₀ ⟨hw, hn⟩ => ?_
  have h2 := (kt_of_viewK hv s₀.mem).conseq (P' := (· = s₀))
    (fun s hs => by subst hs; exact ⟨hw, rfl, rfl⟩) (fun _ _ h => h)
  refine (KT.and (hk s₀) h2).conseq (fun _ h => h) fun _ s ⟨hck, hvw⟩ => ⟨hvw.1, ?_⟩
  intro b k fam hb hkind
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
    have : k.kind = k0.kind := congrArg Fixed.kind hs
    exact hn b k0 fam h0 (this ▸ hkind)

theorem NHK.memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ mm mm', mm.Wf → NoHeap mm → f mm = .ok mm' → mm'.Wf ∧ NoHeap mm') :
    NHK Unit (IR.memWrite f) :=
  KT.memWrite fun _ h _ hm => hf _ _ h.1 h.2 hm

theorem NHK.liftMem {α : Type} {f : Mem → Except Outcome (α × Mem)}
    (hf : ∀ mm a mm', mm.Wf → NoHeap mm → f mm = .ok (a, mm') → mm'.Wf ∧ NoHeap mm') :
    NHK α (IR.liftMem f) :=
  KT.liftMem fun _ h _ _ hm => hf _ _ _ h.1 h.2 hm

theorem NHK.chooseInt : NHK Nat (chooseInt : M Nat) :=
  ST.toKT (ST.chooseInt.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)

theorem NHK.modify {f : St → St} (hf : ∀ s, (f s).mem = s.mem) : NHK Unit (modify f) :=
  KT.modify fun s h => by unfold NHInv; rw [hf]; exact h

theorem NHK.bind {α β : Type} {x : M α} {f : α → M β} (hx : NHK α x) (hf : ∀ a, NHK β (f a)) :
    NHK β (x >>= f) :=
  Closed.bind hx hf

/-- `n` environment answers (`chooseEnvs`, which `initModule` reads for a global without an
initialiser in LLVM2Lean, `IR/Sem/Run.lean`): they bump the tick counter only. -/
theorem NHK.chooseEnvs : ∀ n, NHK (List Nat) (chooseEnvs n : M (List Nat))
  | 0 => by unfold IR.chooseEnvs; exact Closed.pure _
  | n + 1 => by
    unfold IR.chooseEnvs
    exact NHK.bind (ST.toKT (ST.chooseEnv.post fun _ _ ⟨_, h, hs⟩ => hs ▸ h)) fun _ =>
      NHK.bind (NHK.chooseEnvs n) fun _ => Closed.pure _

theorem NHK.unsupported {α : Type} (s : String) : NHK α (IR.unsupported s) := KT.unsupported s

theorem NHK.forIn_list {β γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (hf : ∀ x b, NHK (ForInStep β) (f x b)) : NHK β (forIn xs b f) :=
  KT.forIn_list (fun _ => NHInv) fun x _ b => hf x b

theorem nhk_allocCode (n : Nat) (u : Nat → Bool) : NHK _ (IR.allocCode n u : M _) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  repeat' (first
    | with_reducible refine NHK.forIn_list fun _ _ => ?_
    | with_reducible refine NHK.bind ?_ fun _ => ?_
    | simp only [access_mem, memAccess]
    | with_reducible exact Closed.pure _
    | with_reducible exact NHK.chooseInt
    | (refine NHK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.allocFunc hm⟩)
    | split
    | dsimp only)

/-- **Module initialisation keeps `Mem.Wf ∧ NoHeap`** (`initModule`). -/
theorem kt_initModule_noHeap (m : Module) : NHK Unit (IR.initModule m : M Unit) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  repeat' (first
    | with_reducible refine NHK.forIn_list fun _ _ => ?_
    | with_reducible refine NHK.bind ?_ fun _ => ?_
    | with_reducible exact Closed.pure _
    | with_reducible exact NHK.unsupported _
    | with_reducible exact NHK.chooseInt
    | with_reducible exact NHK.chooseEnvs _
    | with_reducible exact nhk_allocCode _ _
    | with_reducible exact NHK.of_view_keeps (viewK_constEval _) (keeps_constEval _)
    | ((with_reducible refine NHK.modify ?_) <;> (intro _; rfl))
    | (refine NHK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.allocGlobal hm⟩)
    | (refine NHK.liftMem fun _ _ _ h hn hm => ⟨h.alloc hm, hn.allocFunc hm⟩)
    | (with_reducible refine NHK.memWrite fun _ _ h hn hm => ⟨h.initGlobal hm, hn.initGlobal hm⟩)
    | simp only [access_mem, memAccess]
    | split
    | dsimp only)

/-- **No heap block is dead at the start of the run**: a returning `initModule` run from
`Mem.empty` ends in a well-formed memory without heap blocks. -/
theorem noHeap_initModule_run (m : Module) {o : Orc} {l : List Event} {s : St}
    (h : (IR.initModule m : M Unit).run o { mem := Mem.empty } = .ret l (.ok (), s)) :
    s.mem.Wf ∧ NoHeap s.mem := by
  have := (kt_initModule_noHeap (w := w) m).run (o := o) (s := { mem := Mem.empty })
    ⟨Mem.Wf.empty, NoHeap.empty⟩
  rw [h] at this
  exact this

theorem heapNotDead_initModule_run (m : Module) {o : Orc} {l : List Event} {s : St}
    (h : (IR.initModule m : M Unit).run o { mem := Mem.empty } = .ret l (.ok (), s)) :
    HeapNotDead s.mem :=
  HeapNotDead.of_noHeap (noHeap_initModule_run (w := w) m h).2

end

end Equiv.Ops
