import FVM.Libraries.Memory.Product.Lift
import FVM.Core.Memory.Pres
import FVM.Tests.Core.Memory.Prog

/-!
# Tests of `FVM.Libraries.Memory.Product.Lift`

Two toy memories as the language state, each reached by its own lens, and both by their pair. The
core's triple of a store then a trap (`FVM.Tests.Core.Memory.Prog`, `store_then_trap`), proved
once for any lens, is lifted from either memory to the pair (`LTriple.inl`, `LTriple.inr`), the
program kept off the other memory by `MemPres.memOp_disjoint`. Framed with a cell of the other
memory, the lifted triple keeps that cell across the trap: the two hypotheses of the lifts can be
met at a concrete monad, and instance search finds the product model.
-/

namespace FVM.Tests.Memory.Product

open FVM FVM.Memory MProp FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Prog
open scoped FVM.Memory.Product

/-- The first of two toy memories. -/
def fstL : Lens (TM × TM) TM :=
  ⟨Prod.fst, fun m s => (m, s.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The second of two toy memories. -/
def sndL : Lens (TM × TM) TM :=
  ⟨Prod.snd, fun m s => (s.1, m), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem fstL_sndL : LensDisjoint fstL sndL := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Both memories, through one lens. -/
def bothL : Lens (TM × TM) (TM × TM) := Lens.pair fstL sndL fstL_sndL fun _ _ _ => rfl

/-- The store then the trap, in the memory that `L` reaches. -/
abbrev storeTrap {ε : Type} (L : Lens (TM × TM) TM) (ι : TErr → ε) (l : Nat × Nat) (b o : Nat) :
    SemM ε (TM × TM) Unit Nat :=
  memOp L ι (.store l 5) >>= fun _ => memOp L ι (.loadChecked (b, o))

/-- **The store and the trap in the first memory, lifted to the pair**, with a cell `l'` of the
second memory framed: the error assertion still owns it, unchanged. -/
example {ε : Type} (ι : TErr → ε) (l l' : Nat × Nat) (x y b o n : Nat) (p : Perm) (h : n ≤ o)
    (D : DivPost Unit) :
    LTriple bothL (storeTrap fstL ι l b o)
      (fun _ _ _ => (cellPt l' Perm.full y).inr ∗ (cellPt l Perm.full x ∗ recPt b p n).inl)
      (fun _ _ _ _ => (cellPt l' Perm.full y).inr ∗ MProp.inl fun _ => False)
      (fun e _ _ => (cellPt l' Perm.full y).inr ∗
        MProp.inl fun r => e = ι .trap ∧ (cellPt l Perm.full 5 ∗ recPt b p n) r) D :=
  (LTriple.inl (hd := fstL_sndL) (hc := fun _ _ _ => rfl)
    (MemPres.bind (MemPres.memOp_disjoint fstL_sndL ι _)
      fun _ => MemPres.memOp_disjoint fstL_sndL ι _)
    (store_then_trap fstL ι l x b o n p h D)).frame _

/-- **The same in the second memory**, lifted by `LTriple.inr`, with a cell of the first memory
framed. -/
example {ε : Type} (ι : TErr → ε) (l l' : Nat × Nat) (x y b o n : Nat) (p : Perm) (h : n ≤ o)
    (D : DivPost Unit) :
    LTriple bothL (storeTrap sndL ι l b o)
      (fun _ _ _ => (cellPt l' Perm.full y).inl ∗ (cellPt l Perm.full x ∗ recPt b p n).inr)
      (fun _ _ _ _ => (cellPt l' Perm.full y).inl ∗ MProp.inr fun _ => False)
      (fun e _ _ => (cellPt l' Perm.full y).inl ∗
        MProp.inr fun r => e = ι .trap ∧ (cellPt l Perm.full 5 ∗ recPt b p n) r) D :=
  (LTriple.inr (hd := fstL_sndL) (hc := fun _ _ _ => rfl)
    (MemPres.bind (MemPres.memOp_disjoint fstL_sndL.symm ι _)
      fun _ => MemPres.memOp_disjoint fstL_sndL.symm ι _)
    (store_then_trap sndL ι l x b o n p h D)).frame _

/-- Two parts of one memory are read in the product part by part. -/
example (l : Nat × Nat) (x b n : Nat) (p : Perm) :
    ((cellPt l Perm.full x ∗ recPt b p n).inl :
        MProp (Nat ⊕ Nat) ((Nat × Nat) ⊕ (Nat × Nat)) (Nat ⊕ Nat) (Nat ⊕ Nat)) =
      (cellPt l Perm.full x).inl ∗ (recPt b p n).inl :=
  inl_sep _ _

end FVM.Tests.Memory.Product
