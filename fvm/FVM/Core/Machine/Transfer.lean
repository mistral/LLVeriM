import Std.WP
import FVM.Core.Machine.Frame

/-!
# Contract transfer: big-step contracts hold on the machine

Contracts are proved on the big step `callBig`, the reference semantics (`vcgen`, `@[spec]`
lemmas, fixpoint induction). The machine gets them by rewriting with `runM_eq_denM`: the transfer
is an *equation*, so it holds for every program logic at once (partial or total correctness,
eventful divergence, any exception postcondition), stated here with `Std.WP` triples for any
`WPMonad` that also has the order instances of the machine.

* `transfer_nil`: a contract on `callBig F c` is a contract on the machine started on `c`;
* `transfer_cons`, `transfer_call`: a call above suspended frames composes the callee's contract
  with a contract on the machine's continuation (`Triple.bind`);
* `transfer_ret`, `transfer_ret_cons`: a frame-local contract of a suspended frame is stated on its
  big-step continuation `contBig` (or a whole stack on `resumeBig`) and transfers to the machine at
  a `ret` configuration;
* `transfer_exec`, `transfer_exec_nil`: a contract on a frame's activation (the frame loop);
* `transfer`: the general form, any configuration, through `denM`; and the converses (`_iff`).

Transfer thus holds from every stack and for suspended frames
(docs: machine layer, "FVM.Core.Machine.Transfer").
-/

open Lean.Order Std.WP

namespace FVM

variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] [BindAdm m]
variable {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
variable {C Fr R : Type} (F : FrameSem m C Fr R) {P : Pred} {Q : R → Pred} {E : EPred}

/-- **Transfer, general form**: a contract on the big-step meaning of a configuration is a contract
on the machine run from it. -/
theorem transfer (s : MState C Fr R) (h : Triple (denM F s) P Q E) : Triple (runM F s) P Q E := by
  rwa [runM_eq_denM]

/-- `transfer` both ways: the machine run from `s` and its big-step meaning `denM F s` are equal
(`runM_eq_denM`), so they meet the same triples, and a triple can be proved or refuted on either. -/
theorem transfer_iff (s : MState C Fr R) : Triple (runM F s) P Q E ↔ Triple (denM F s) P Q E := by
  rw [runM_eq_denM]

/-- **A big-step contract is a machine contract from an empty stack**
(docs: machine layer, "FVM.Core.Machine.Transfer"): the last step of the proof pipeline
(docs: machine layer, "Path compression and the proof pipeline"). -/
theorem transfer_nil (c : C) (h : Triple (callBig F c) P Q E) :
    Triple (runM F (.call c [])) P Q E := by
  rwa [runM_call_nil]

/-- `transfer_nil` both ways: started on `c` with an empty stack, the machine meets exactly the
triples of the big-step call `callBig F c` (`runM_call_nil`). -/
theorem transfer_nil_iff (c : C) :
    Triple (runM F (.call c [])) P Q E ↔ Triple (callBig F c) P Q E := by
  rw [runM_call_nil]

/-- **A call above any stack**: the callee's big-step contract, then a contract on the machine's
continuation `resumeM F st` for every result the callee may return. -/
theorem transfer_call (c : C) (st : List Fr) {Q' : R → Pred} (hc : Triple (callBig F c) P Q' E)
    (hk : ∀ r, Triple (resumeM F st r) (Q' r) Q E) : Triple (runM F (.call c st)) P Q E := by
  rw [runM_call]; exact Triple.bind _ _ Q' hc hk

/-- **Modular transfer at a non-empty stack** (docs: machine layer, "FVM.Core.Machine.Transfer"):
callee contract, then the suspended frames, run by the machine. -/
theorem transfer_cons (c : C) (susp : Fr) (st : List Fr) {Q' : R → Pred}
    (hc : Triple (callBig F c) P Q' E) (hk : ∀ r, Triple (runM F (.ret r (susp :: st))) (Q' r) Q E) :
    Triple (runM F (.call c (susp :: st))) P Q E :=
  transfer_call F c (susp :: st) hc hk

/-- **A contract on a stack of suspended frames**, stated on its big-step meaning `resumeBig`, is a
contract on the machine at a `ret` configuration. -/
theorem transfer_ret (r : R) (st : List Fr) (h : Triple (resumeBig F st r) P Q E) :
    Triple (runM F (.ret r st)) P Q E := by
  rwa [runM_eq_denM, denM_ret]

/-- **A frame-local contract of a suspended frame**: the contract of `susp` receiving `r`, on its
big-step continuation `contBig` (resume, then finish the activation by the big step), composed
with the rest of the stack, run by the machine. -/
theorem transfer_ret_cons (r : R) (susp : Fr) (st : List Fr) {Q' : R → Pred}
    (hs : Triple (contBig F susp r) P Q' E) (hk : ∀ r', Triple (resumeM F st r') (Q' r') Q E) :
    Triple (runM F (.ret r (susp :: st))) P Q E := by
  rw [runM_eq_denM, denM_ret, resumeBig_cons, ← resumeM_eq_resumeBig]
  exact Triple.bind _ _ Q' hs hk

/-- A contract on a running frame's activation (its frame loop, callees by the big step), then
the machine's continuation, is a contract on the machine at that frame. -/
theorem transfer_exec (fr : Fr) (st : List Fr) {Q' : R → Pred}
    (h : Triple (iter (bigStep F (callBig F)) fr) P Q' E)
    (hk : ∀ r, Triple (resumeM F st r) (Q' r) Q E) : Triple (runM F (.exec fr st)) P Q E := by
  rw [runM_exec]; exact Triple.bind _ _ Q' h hk

/-- A contract on a frame's activation is a contract on the machine at that frame, empty stack. -/
theorem transfer_exec_nil (fr : Fr) (h : Triple (iter (bigStep F (callBig F)) fr) P Q E) :
    Triple (runM F (.exec fr [])) P Q E := by
  rwa [runM_exec_nil]

omit [BindAdm m] in
/-- The machine's continuation on the empty stack returns its argument. -/
theorem triple_resumeM_nil (r : R) (h : P ⊑ Q r) : Triple (resumeM F [] r) P Q E := by
  rw [resumeM, runM_ret_nil]; exact Triple.pure r h

end FVM
