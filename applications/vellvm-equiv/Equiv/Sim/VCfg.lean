import Equiv.Sim.VInstr

/-!
# The CFG and function layer, Vellvm side

Builds on `Equiv/Sim/VInstr.lean`, whose instruction and block lemmas hold for any `Runner`.

* **Function bodies.** `excRunner r K` runs a function body under `run_exc` (as
  `denote_function` does), followed by the caller's continuation `K`. It is a `Runner` whenever
  `r` is one, so every instruction and block lemma applies inside a callee and inside `@main`.
* **CFG.** One round of `denote_ocfg_map`'s `iter` is one block:
  - `Run_ocfg_jump`: a block that jumps continues with the target, behind the `Tau` that `iter`
    puts on every jump;
  - `Run_ocfg_ret`: a block that returns ends the graph with its value;
  - `Run_ocfg_none`: a target outside the graph leaves it.

  `block_step` assembles one block's step from `VRun_block` and a terminator lemma.
* **Divergence.** `ObsV_div_of_TauTo`: a run in which, from some point on, each step reaches the
  next one through at least one `Tau` shows `.div` with the empty output. `ObsV_div_of_blocks`
  instantiates it to an infinite sequence of jumping blocks, which is the shape of a diverging F0
  or F1 run (F0 and F1 have no output). `ObsV_TauTo_div` is `ObsV_TauTo` for `.div`: leading
  `Tau`s delay the output chain but keep its limit (`Out.SameLimit`, what `Agree` compares).

These are tool equations, not equivalence statements; only `ObsV_div_of_TauTo` and
`ObsV_div_of_blocks` and `ObsV_TauTo_div` speak about `ObsV`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Vellvm.Utils.StringUtil (Show)
open Vellvm.Syntax.RawIdMaps Vellvm.Syntax.CFG
set_option autoImplicit false
namespace Equiv.Sim.VInstr

theorem TauTo.tau_left {E : Type → Type} {R : Type} {t u : itree E R} (h : TauTo t (Tau u)) : TauTo t u :=
  h.trans (.tau (.refl u))

/-- `TauTo t u` is "`t` is `u` under `n` `Tau`s" for some `n`. -/
theorem TauTo.is_tau {E : Type → Type} {R : Type} {t u : itree E R} (h : TauTo t (Tau u)) :
    ∃ t', t = Tau t' ∧ TauTo t' u := by
  cases h with
  | refl => exact ⟨u, rfl, .refl u⟩
  | tau h' => exact ⟨_, rfl, h'.tau_left⟩

/-- A `TauTo` to a `Tau` starts with a `Tau`, and either it is that one or more remain. -/
theorem TauTo.cases_tau {E : Type → Type} {R : Type} {t u : itree E R} (h : TauTo t (Tau u)) :
    ∃ t', t = Tau t' ∧ (t' = u ∨ TauTo t' (Tau u)) := by
  cases h with
  | refl => exact ⟨u, rfl, .inl rfl⟩
  | tau h' => exact ⟨_, rfl, .inr h'⟩

section RunSec
variable [Pa : Params]
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Function bodies: `run_exc` -/

/-- A local read is not an exception. -/
@[simp] theorem exc_of_event_lrE (x : raw_id) : exc_of_event (lrE x) = none := rfl
/-- A local write is not an exception. -/
@[simp] theorem exc_of_event_lwE (x : raw_id) (v : dvalue) : exc_of_event (lwE x v) = none := rfl

/-- `raiseUB` in `CFGtop`, as the event it triggers: any continuation (from `Empty`) gives it. -/
theorem raiseUB_eq_vis {X : Type} (m : string) (k : Empty → CFGtop X) :
    Vis (subevent (ThrowUB (print_msg m))) k = (raiseUB m : CFGtop X) := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_ret_l]
  congr 1; funext x; exact nomatch x

theorem run_exc_raiseUB {A : Type} (m : string) : run_exc (raiseUB m : CFGtop A) = raiseUB m := by
  conv => lhs; rw [← raiseUB_eq_vis m (fun x => nomatch x)]
  rw [run_exc_vis]
  exact raiseUB_eq_vis m _

/-- **A function body under `run_exc`, then the caller's continuation `K`**, is a runner when the
caller's runner `r` is: the body's local reads and writes, `Tau`s and undefined behaviour are
the caller's, one `Tau` later. -/
def excRunner {R O A : Type} (r : Runner R O) (K : exc ⊕ A → CFGtop R) : Runner A O where
  run t s := r.run (ITree.bind (run_exc t) K) s
  tau t s := by simp only [run_exc_tau, bind_tau, r.tau]
  read x k s v h := by
    rw [run_exc_vis, exc_of_event_lrE]
    simp only [bind_vis]
    refine (r.read x _ s v h).trans ?_
    simp only [bind_tau, r.tau]
    exact .tau (.refl _)
  write x v k s := by
    rw [run_exc_vis, exc_of_event_lwE]
    simp only [bind_vis]
    refine (r.write x v _ s).trans ?_
    simp only [bind_tau, r.tau]
    exact .tau (.refl _)
  gread x k s v h := by
    rw [run_exc_vis]
    simp only [exc_of_event, glE, bind_vis]
    refine (r.gread x _ s v h).trans ?_
    simp only [bind_tau, r.tau]
    exact .tau (.refl _)
  ub m s := by
    rw [run_exc_raiseUB]
    have : (ITree.bind (raiseUB m : CFGtop (exc ⊕ A)) K) = raiseUB m := bind_void _ _
    rw [this, r.ub]
  ctx := r.ctx
  call c k s y s' h := by
    rw [run_exc_vis]
    simp only [exc_of_event, bind_vis]
    refine (r.call c _ s y s' h).trans ?_
    simp only [bind_tau, r.tau]
    exact .tau (.refl _)
  mem e k s σ' x h := by
    rw [run_exc_vis]
    simp only [exc_of_event, memE, bind_vis]
    refine (r.mem e _ s σ' x h).trans ?_
    simp only [bind_tau, r.tau]
    exact .tau (.refl _)
  intr t f args va fam hf hfam k s σ' x h := by
    rw [run_exc_vis]
    simp only [exc_of_event, intrE, bind_vis]
    refine (r.intr t f args va fam hf hfam _ s σ' x h).trans ?_
    simp only [bind_tau, r.tau]
    exact .tau (.refl _)
  stack e k s ls' x h := by
    rw [run_exc_vis]
    simp only [exc_of_event, stkE, bind_vis]
    refine (r.stack e _ s ls' x h).trans ?_
    simp only [bind_tau, r.tau]
    exact .tau (.refl _)

/-- **`excRunner` keeps the memory-UB law** (`VInstr.MemUbLaw`). -/
theorem MemUbLaw.exc {R O A : Type} {r : Runner R O} (h : MemUbLaw r) (K : exc ⊕ A → CFGtop R) :
    MemUbLaw (excRunner r K) := by
  intro X e k s msg hm
  show TauTo (r.run (ITree.bind (run_exc (Vis (memE e) k)) K) s) _
  rw [run_exc_vis]
  simp only [exc_of_event, memE, bind_vis]
  exact (h e _ s msg hm).trans (.of_eq rfl)

/-- **`excRunner` keeps the intrinsic-UB law** (`VInstr.IntrUbLaw`). -/
theorem IntrUbLaw.exc {R O A : Type} {r : Runner R O} (h : IntrUbLaw r) (K : exc ⊕ A → CFGtop R) :
    IntrUbLaw (excRunner r K) := by
  intro t f args va fam hf hfam k s msg hm
  show TauTo (r.run (ITree.bind (run_exc (Vis (intrE (Intrinsic t f args va)) k)) K) s) _
  rw [run_exc_vis]
  simp only [exc_of_event, intrE, bind_vis]
  exact (h t f args va fam hf hfam _ s msg hm).trans (.of_eq rfl)

/-! ## Control-flow graphs -/

/-- **One block**: its phis and code (`VRun_block`), then its terminator (one of the
`VRun_term_*` lemmas, given as `ht`). -/
theorem block_step {R O : Type} (r : Runner R O) (b : block dtyp) (f : block_id) (va : Option _)
    (s : FusedS) (vs : List (local_id × dvalue)) (l' : local_env) (res : block_id ⊕ dvalue) (s' : FusedS)
    (hφ : phiVals (locals s) f (blk_phis b) = some vs)
    (hc : codeLocals (addAll (locals s) vs) (blk_code b) = some l')
    (ht : ∀ k : block_id ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_terminator (blk_term b)) k) (withLocals s l')) (r.run (k res) s'))
    (k : block_id ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_block b f va) k) s) (r.run (k res) s') :=
  (VRun_block r b f va k s vs l' hφ hc).trans (ht k)

/-- **A jump**: the block `b` at `s` in the graph, entered from `f`, jumps to `tgt`; the graph
goes on at `tgt`, entered from `s`, after one more `Tau`. -/
theorem Run_ocfg_jump {R O : Type} (r : Runner R O) (bmap : rmap (block dtyp)) (va : Option _)
    (f s tgt : block_id) (b : block dtyp) (hb : RM.find s bmap = some b) (st st' : FusedS)
    (hblk : ∀ k : block_id ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_block b f va) k) st) (r.run (k (.inl tgt)) st'))
    (K : (block_id × block_id) ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_ocfg_map bmap va (f, s)) K) st)
      (Tau (r.run (ITree.bind (denote_ocfg_map bmap va (s, tgt)) K) st')) := by
  rw [denote_ocfg_map_some bmap va f s b hb, bind_bind]
  refine (hblk _).trans (.of_eq ?_)
  simp only [bind_tau, r.tau]

/-- **A return**: the block returns `v`; the graph ends with it. -/
theorem Run_ocfg_ret {R O : Type} (r : Runner R O) (bmap : rmap (block dtyp)) (va : Option _)
    (f s : block_id) (b : block dtyp) (hb : RM.find s bmap = some b) (st st' : FusedS) (v : dvalue)
    (hblk : ∀ k : block_id ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_block b f va) k) st) (r.run (k (.inr v)) st'))
    (K : (block_id × block_id) ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_ocfg_map bmap va (f, s)) K) st) (r.run (K (.inr v)) st') := by
  rw [denote_ocfg_map_some bmap va f s b hb, bind_bind]
  refine (hblk _).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-- **Leaving the graph**: the target is not one of its blocks. -/
theorem Run_ocfg_none {R O : Type} (r : Runner R O) (bmap : rmap (block dtyp)) (va : Option _)
    (f s : block_id) (hb : RM.find s bmap = none) (st : FusedS)
    (K : (block_id × block_id) ⊕ dvalue → CFGtop R) :
    r.run (ITree.bind (denote_ocfg_map bmap va (f, s)) K) st = r.run (K (.inl (f, s))) st := by
  rw [denote_ocfg_map_none bmap va f s hb, bind_ret_l]

/-- **A function's graph**, entered at its `init` block: when the graph returns `v` (for any
continuation, as `Run_ocfg_ret` gives), so does the function's graph. -/
theorem Run_cfg_ret {R O : Type} (r : Runner R O) (bmap : rmap (block dtyp)) (c : cfg dtyp) (va : Option _)
    (st st' : FusedS) (v : dvalue)
    (h : ∀ K' : (block_id × block_id) ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_ocfg_map bmap va (init c, init c)) K') st) (r.run (K' (.inr v)) st'))
    (K : dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_cfg_map bmap c va) K) st) (r.run (K v) st') := by
  rw [denote_cfg_map_eq, bind_bind]
  refine (h _).trans (.of_eq ?_)
  simp only [bind_ret_l]

end RunSec
end Equiv.Sim.VInstr

/-! ## Divergence -/

namespace Equiv.Sim.VInstr
open Equiv
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory

/-- The tree under one `Tau` (itself if it is not a `Tau`). -/
def untau (t : V.Tree) : V.Tree :=
  match observe t with
  | .TauF t' => t'
  | _ => t

@[simp] theorem untau_Tau (t : V.Tree) : untau (Tau t) = t := by simp [untau, observe_Tau]

theorem pathOut_empty (k : Nat) : V.pathOut (fun _ => ({} : Out)) k = {} := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [V.pathOut, ih]; rfl

/-- **Divergence by guarded steps.** If `t` reaches `X 0` through `Tau`s, and each `X i` reaches
`X (i + 1)` through at least one `Tau`, then `t` diverges without output. -/
theorem ObsV_div_of_TauTo (t : V.Tree) (X : Nat → V.Tree) (h0 : TauTo t (X 0))
    (h : ∀ i, TauTo (X i) (Tau (X (i + 1)))) :
    ObsV t (.div fun _ => .ok {}) := by
  let ts : Nat → V.Tree := fun k => Nat.repeat untau k t
  have inv : ∀ k, ∃ i, TauTo (ts k) (Tau (X (i + 1))) := by
    intro k
    induction k with
    | zero => exact ⟨0, h0.trans (h 0)⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨t', ht', hrest⟩ := hi.cases_tau
      have hk : ts (k + 1) = t' := by
        show untau (ts k) = t'
        rw [ht', untau_Tau]
      rw [hk]
      rcases hrest with rfl | h'
      · exact ⟨i + 1, h (i + 1)⟩
      · exact ⟨i, h'⟩
  have hnode : ∀ k, V.node (ts k) = .inl ({}, ts (k + 1)) := by
    intro k
    obtain ⟨i, hi⟩ := inv k
    obtain ⟨t', ht', -⟩ := hi.is_tau
    have hk : ts (k + 1) = untau (ts k) := rfl
    rw [hk, ht', untau_Tau, V.node_Tau]
  have := ObsV.div (t := t) ts (fun _ => {}) rfl hnode
  simpa only [pathOut_empty] using this

/-- **An infinite run of jumping blocks diverges.** `t` reaches the graph `bmap` at block
`s 0`, entered from `f 0`, in state `st 0`; for each `i`, the block at `s i` is in the graph and,
entered from `f i` in state `st i`, jumps to `s (i + 1)` in state `st (i + 1)`; and
`f (i + 1) = s i`. Then `t` diverges without output. -/
theorem ObsV_div_of_blocks {R : Type} (r : Runner R (FusedS × dvalue)) (bmap : rmap (block dtyp))
    (va : Option _) (K : (block_id × block_id) ⊕ dvalue → CFGtop R)
    (f s : Nat → block_id) (b : Nat → block dtyp) (st : Nat → FusedS) (t : V.Tree)
    (h0 : TauTo t (r.run (ITree.bind (denote_ocfg_map bmap va (f 0, s 0)) K) (st 0)))
    (hf : ∀ i, f (i + 1) = s i)
    (hb : ∀ i, RM.find (s i) bmap = some (b i))
    (hblk : ∀ i (k : block_id ⊕ dvalue → CFGtop R),
      TauTo (r.run (ITree.bind (denote_block (b i) (f i) va) k) (st i))
        (r.run (k (.inl (s (i + 1)))) (st (i + 1)))) :
    ObsV t (.div fun _ => .ok {}) := by
  refine ObsV_div_of_TauTo t (fun i => r.run (ITree.bind (denote_ocfg_map bmap va (f i, s i)) K) (st i)) h0 ?_
  intro i
  have := Run_ocfg_jump r bmap va (f i) (s i) (s (i + 1)) (b i) (hb i) (st i) (st (i + 1)) (hblk i) K
  simpa only [hf] using this

/-! ### Transport of divergence along `Tau`s -/

/-- A divergence's chain is defined at every step. -/
theorem ObsV_div_ok {t : V.Tree} {c : Nat → Except Scope Out} (h : ObsV t (.div c)) :
    ∀ k, ∃ o, c k = .ok o := by
  cases h with
  | div ts ws _ _ => exact fun k => ⟨_, rfl⟩

/-- The chain `c` delayed by one step (with no output on the first one). -/
def shiftOut (c : Nat → Except Scope Out) : Nat → Except Scope Out
  | 0 => .ok {}
  | k + 1 => c k

/-- A `Tau` in front of a diverging tree delays its chain by one step. -/
theorem ObsV_Tau_div {u : V.Tree} {c : Nat → Except Scope Out} (h : ObsV u (.div c)) :
    ObsV (Tau u) (.div (shiftOut c)) := by
  cases h with
  | div ts ws h0 hs =>
    let ts' : Nat → V.Tree := fun i => match i with | 0 => Tau u | i + 1 => ts i
    let ws' : Nat → Out := fun i => match i with | 0 => {} | i + 1 => ws i
    have hp : ∀ k, V.pathOut ws' (k + 1) = V.pathOut ws k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => show V.pathOut ws' (k + 1) ++ ws k = _; rw [ih]; rfl
    have e : (fun k => (.ok (V.pathOut ws' k) : Except Scope Out)) = shiftOut (fun k => .ok (V.pathOut ws k)) := by
      funext k; cases k with
      | zero => rfl
      | succ k => simp only [shiftOut, hp]
    rw [← e]
    refine ObsV.div ts' ws' rfl ?_
    intro i
    cases i with
    | zero => show V.node (Tau u) = _; rw [V.node_Tau, ← h0]
    | succ i => exact hs i

theorem Out.SameLimit_shiftOut {c : Nat → Except Scope Out} (hc : ∀ k, ∃ o, c k = .ok o) :
    Out.SameLimit (shiftOut c) c := by
  intro b
  constructor
  · rintro ⟨k, o, hk, hb⟩
    cases k with
    | zero =>
      cases hk
      obtain ⟨o', ho'⟩ := hc 0
      refine ⟨0, o', ho', ?_⟩
      obtain ⟨h1, h2⟩ := hb
      have e1 : b.out = [] := List.prefix_nil.mp h1
      have e2 : b.err = [] := List.prefix_nil.mp h2
      exact ⟨e1 ▸ List.nil_prefix, e2 ▸ List.nil_prefix⟩
    | succ k => exact ⟨k, o, hk, hb⟩
  · rintro ⟨k, o, hk, hb⟩
    exact ⟨k + 1, o, hk, hb⟩

/-- **`ObsV_TauTo` for divergence.** If `t` reaches `u` through `Tau`s and `u` diverges with
chain `c`, then `t` diverges with a chain that is defined everywhere and has the same limit as
`c` (it is `c` delayed by the skipped `Tau`s, which emit nothing). This is the comparison that
`Agree` makes on `.div` (`Out.SameLimit`). -/
theorem ObsV_TauTo_div {t u : V.Tree} (h : TauTo t u) {c : Nat → Except Scope Out}
    (hu : ObsV u (.div c)) :
    ∃ c', ObsV t (.div c') ∧ (∀ k, ∃ o, c' k = .ok o) ∧ Out.SameLimit c' c := by
  induction h with
  | refl => exact ⟨c, hu, ObsV_div_ok hu, fun _ => Iff.rfl⟩
  | tau _ ih =>
    obtain ⟨c', h', hok, hl⟩ := ih hu
    have h'' := ObsV_Tau_div h'
    exact ⟨_, h'', ObsV_div_ok h'', fun b => (Out.SameLimit_shiftOut hok b).trans (hl b)⟩

end Equiv.Sim.VInstr
