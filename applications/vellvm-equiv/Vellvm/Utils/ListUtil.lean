/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.NArith.BinNat
import Stdlib.Lists.List

/-!
# Lists (Rocq: `Vellvm.Utils.ListUtil`)

The definitions of `ListUtil.v` that the closure needs (the 33 of the extracted `ListUtil.ml`),
ported literally in the source order, and `FORALL`, a proposition that `DynamicTypes.NO_VOID`
needs. The file's other definitions (`maximumByOpt`, `Zseq`, `Nseq`, `split_every_pos`, `zip`,
`map_option`, `sequence`, `foldM`, …) and its lemmas are not in the closure.

Notes on the port:
* Rocq's `rev_append l l'` is `List.reverseAux l l'`, `fold_left f l a` is `List.foldl f a l`,
  `fold_right f a l` is `List.foldr f a l`; `1 + x` on `N` is
  `N.add (Npos xH) x`.
* `In_cons_dec` and `FORALL_dec` are lemmas proved with `Qed` whose result is a `sumbool`: the
  extraction keeps their computational content, which these definitions are. `In_cons_dec`'s
  `{a = x} + {In a xs}` is a `PSum`, `FORALL_dec`'s `{P} + {~P}` a `Decidable`.
* The monadic functions take Lean's `Monad` for ExtLib's, at `m : Type → Type v` (Rocq's
  `Variable m : Type -> Type`), so that `m` may be `itree E`, whose results live in `Type 1`;
  `map_monad` at `m : Type w → Type v`, `B : Type w` (Rocq's universes are cumulative), for
  `TopLevel.denote_vellvm`, which maps to `function_denotation`s (`Type 1`). Same definition.
  `x <- c;; k` is `bind c (fun x => k)` and `c;; k` is `bind c (fun _ => k)`, written out.
-/

universe u v w

namespace Vellvm.Utils.ListUtil

/-! ## Standard library things in `N` rather than `nat` (Rocq: `Module N`) -/

namespace N

/-- `acc` plus the length of `l` (Rocq: `N.length_h`). -/
def length_h {A : Type u} (l : List A) (acc : _root_.N) : _root_.N :=
  match l with
  | [] => acc
  | _ :: l => length_h l (_root_.N.add (Npos xH) acc)

/-- The length of a list, in `N` (Rocq: `N.length`). -/
def length {A : Type u} (l : List A) : _root_.N :=
  length_h l N0

/-- `rev_loop_acc f n i acc` is `f (i+(n-1)) :: … :: f (i+1) :: f i :: acc`
(Rocq: `N.rev_loop_acc`). -/
def rev_loop_acc {A : Type u} (f : _root_.N → A) (n : _root_.N) : _root_.N → List A → List A :=
  _root_.N.recursion
    (fun _ acc => acc)
    (fun _ rec i acc => rec (_root_.N.add (Npos xH) i) (f i :: acc))
    n

end N

/-- The worker of `concat_acc` (Rocq: `concat_acc_go`). -/
def concat_acc_go {A : Type u} (ls : List (List A)) (acc : List A) : List A :=
  match ls with
  | [] => acc
  | l :: ls => concat_acc_go ls (List.reverseAux l acc)

/-- Tail-safe analogue of `List.concat` (Rocq: `concat_acc`). -/
def concat_acc {A : Type u} (ls : List (List A)) : List A :=
  List.reverseAux (concat_acc_go ls []) []

/-- The worker of `map_acc` (Rocq: `map_acc_go`). -/
def map_acc_go {A : Type u} {B : Type v} (f : A → B) (l : List A) (acc : List B) : List B :=
  match l with
  | [] => List.reverseAux acc []
  | a :: l => map_acc_go f l (f a :: acc)

/-- Tail-safe analogue of `List.map` (Rocq: `map_acc`). -/
def map_acc {A : Type u} {B : Type v} (f : A → B) (l : List A) : List B :=
  map_acc_go f l []

/-! ## Standard lemmas over standard lists (Rocq: `Section Standard`) -/

section Standard

/-- An element of `x :: xs` is `x` or in `xs` (Rocq: `In_cons_dec`, a lemma proved with `Qed`;
its computational content is `EQDEC a x`). -/
def In_cons_dec {A : Type u} (a x : A) (xs : List A) (EQDEC : ∀ x y : A, Decidable (x = y))
    (H : a ∈ x :: xs) : PSum (a = x) (a ∈ xs) :=
  match EQDEC a x with
  | isTrue h => .inl h
  | isFalse h => .inr ((List.mem_cons.mp H).resolve_left h)

/-- `map` with the membership of each element (Rocq: `map_In`, `Defined` by `induction l`). -/
def map_In {A : Type u} {B : Type v} : (l : List A) → (f : (x : A) → x ∈ l → B) → List B
  | [], _ => []
  | a :: l, f => f a List.mem_cons_self :: map_In l (fun x H => f x (List.mem_cons_of_mem a H))

/-- `acc + 2 * n`, by a tail loop (Rocq: `nat_double_acc`). -/
def nat_double_acc (n : Nat) (acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => nat_double_acc k (Nat.succ (Nat.succ acc))

/-- `2 * n` (Rocq: `nat_double`). -/
def nat_double (n : Nat) : Nat := nat_double_acc n 0

/-- `Pos.to_nat`, without deep recursion (Rocq: `pos_to_nat_safe`). -/
def pos_to_nat_safe (p : positive) : Nat :=
  match p with
  | xH => Nat.succ 0
  | xO p' => nat_double (pos_to_nat_safe p')
  | xI p' => Nat.succ (nat_double (pos_to_nat_safe p'))

/-- `N.to_nat`, without deep recursion (Rocq: `N_to_nat_safe`). -/
def N_to_nat_safe (n : _root_.N) : Nat :=
  match n with
  | N0 => 0
  | Npos p => pos_to_nat_safe p

/-- The worker of `seq_map_acc` (Rocq: `seq_map_acc_go`). -/
def seq_map_acc_go {A : Type u} (f : _root_.N → A) (acc : List A) (cur : _root_.N)
    (remaining : Nat) : List A :=
  match remaining with
  | 0 => List.reverseAux acc []
  | k + 1 => seq_map_acc_go f (f cur :: acc) (_root_.N.succ cur) k

/-- Tail-safe analogue of `map f (Nseq start len)` (Rocq: `seq_map_acc`). -/
def seq_map_acc {A : Type u} (f : _root_.N → A) (start : _root_.N) (len : Nat) : List A :=
  seq_map_acc_go f [] start len

/-- The worker of `repeat_acc` (Rocq: `repeat_acc_go`). -/
def repeat_acc_go {A : Type u} (x : A) (acc : List A) (remaining : Nat) : List A :=
  match remaining with
  | 0 => List.reverseAux acc []
  | k + 1 => repeat_acc_go x (x :: acc) k

/-- Tail-safe analogue of `repeat` (Rocq: `repeat_acc`). -/
def repeat_acc {A : Type u} (x : A) (n : Nat) : List A :=
  repeat_acc_go x [] n

/-- Drop `n` elements (Rocq: `drop`). -/
def drop {A : Type u} (n : _root_.N) (l : List A) : List A :=
  match l with
  | [] => []
  | _ :: xs =>
    if _root_.N.eqb N0 n
    then l
    else drop (_root_.N.pred n) xs

/-- Take `n` elements (Rocq: `take`). -/
def take {A : Type u} (n : _root_.N) (l : List A) : List A :=
  match l with
  | [] => []
  | x :: xs =>
    if _root_.N.eqb N0 n
    then []
    else x :: take (_root_.N.pred n) xs

/-- `n` copies of `x` (Rocq: `repeatN`). -/
def repeatN {X : Type u} (n : _root_.N) (x : X) : List X :=
  _root_.N.recursion
    []
    (fun _ xs => x :: xs)
    n

/-- The worker of `zip_acc` (Rocq: `zip_acc_go`). -/
def zip_acc_go {X : Type u} {Y : Type v} (acc : List (X × Y)) (xs : List X) (ys : List Y) :
    List (X × Y) :=
  match xs, ys with
  | [], _ | _, [] => List.reverseAux acc []
  | x :: xs', y :: ys' => zip_acc_go ((x, y) :: acc) xs' ys'

/-- Tail-safe analogue of `zip` (Rocq: `zip_acc`). -/
def zip_acc {X : Type u} {Y : Type v} (xs : List X) (ys : List Y) : List (X × Y) :=
  zip_acc_go [] xs ys

/-- Rocq: `zip3`; Rocq's `X * Y * Z` is `(X × Y) × Z`. -/
def zip3 {X : Type u} {Y : Type v} {Z : Type w} (xs : List X) (ys : List Y) (zs : List Z) :
    List ((X × Y) × Z) :=
  match xs, ys, zs with
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | x :: xs, y :: ys, z :: zs => ((x, y), z) :: zip3 xs ys zs

end Standard

/-! ## `find` and `filter` with a partial map for a predicate (Rocq: `Section FINDOPTION`) -/

section FINDOPTION

variable {A : Type u} {B : Type v}

/-- The first defined image (Rocq: `find_option`). -/
def find_option (f : A → Option B) (l : List A) : Option B :=
  match l with
  | [] => none
  | x :: xs =>
    match f x with
    | none => find_option f xs
    | some b => some b

/-- The defined images (Rocq: `filter_option`). -/
def filter_option (f : A → Option B) (l : List A) : List B :=
  match l with
  | [] => []
  | x :: xs =>
    match f x with
    | none => filter_option f xs
    | some y => y :: filter_option f xs

end FINDOPTION

/-! ## A version of `Forall` usable in recursive functions (Rocq: `Section FORALL`) -/

section FORALL

/-- `P` holds of every element (Rocq: `FORALL`, not in the closure: a proposition, which
`DynamicTypes.NO_VOID` is defined with). -/
def FORALL {A : Type u} (P : A → Prop) (l : List A) : Prop :=
  List.foldr (fun x b => P x ∧ b) True l

/-- Decide `FORALL P l` from deciders of `P` on the elements (Rocq: `FORALL_dec`, a lemma proved
with `Qed` by `induction l`; its computational content decides the head, then the tail). -/
def FORALL_dec {A : Type u} (P : A → Prop) :
    (l : List A) → (H : ∀ a, a ∈ l → Decidable (P a)) → Decidable (FORALL P l)
  | [], _ => isTrue trivial
  | a :: l, HD =>
    let H := HD a List.mem_cons_self
    let HX : ∀ a0, a0 ∈ l → Decidable (P a0) := fun a0 HI => HD a0 (List.mem_cons_of_mem a HI)
    match H with
    | isTrue p =>
      match FORALL_dec P l HX with
      | isTrue q => isTrue ⟨p, q⟩
      | isFalse n => isFalse (fun C => n C.2)
    | isFalse n => isFalse (fun C => n C.1)

end FORALL

/-! ## Monadic computations and lists (Rocq: `Section monad`) -/

section monad

variable {m : Type → Type v} [Monad m]

/-- Rocq: `monad_fold_right`. -/
def monad_fold_right {A : Type u} {B : Type} (f : B → A → m B) (l : List A) (b : B) : m B :=
  match l with
  | [] => pure b
  | x :: xs =>
    bind (monad_fold_right f xs b) (fun r =>
    f r x)

/-- Rocq: `map_monad` (a `fix loop` over the list). Its monad and results may live in any
universe (`m : Type w → Type v`), as Rocq's do by cumulativity: `TopLevel.denote_vellvm` maps over
the functions of a program to `function_denotation`s, in `Type 1`. -/
def map_monad {m : Type w → Type v} [Monad m] {A : Type u} {B : Type w} (f : A → m B) :
    List A → m (List B)
  | [] => pure []
  | a :: l' =>
    bind (f a) (fun b =>
    bind (map_monad f l') (fun bs =>
    pure (b :: bs)))

/-- Run `f` on each element, discarding the results (Rocq: `loop_monad`). -/
def loop_monad {A : Type u} {B : Type} (f : A → m B) (l : List A) : m Unit :=
  match l with
  | [] => pure ()
  | a :: l' => bind (f a) (fun _ => loop_monad f l')

/-- Value-collecting analogue of `loop_monad` (Rocq: `map_monad_acc`, whose `fix loop` is
`map_monad_acc.loop`). -/
def map_monad_acc {A : Type u} {B : Type} (f : A → m B) (l : List A) : m (List B) :=
  let rec loop (acc : List B) (l : List A) : m (List B) :=
    match l with
    | [] => pure (List.reverseAux acc [])
    | a :: l' => bind (f a) (fun b => loop (b :: acc) l')
  loop [] l

/-- The worker of `seq_map_monad_acc` (Rocq: `seq_map_monad_acc_go`). -/
def seq_map_monad_acc_go {A : Type} (f : _root_.N → m A) (acc : List A) (cur : _root_.N)
    (remaining : Nat) : m (List A) :=
  match remaining with
  | 0 => pure (List.reverseAux acc [])
  | k + 1 => bind (f cur) (fun a => seq_map_monad_acc_go f (a :: acc) (_root_.N.succ cur) k)

/-- Monadic counterpart of `seq_map_acc` (Rocq: `seq_map_monad_acc`). -/
def seq_map_monad_acc {A : Type} (f : _root_.N → m A) (start : _root_.N) (len : Nat) :
    m (List A) :=
  seq_map_monad_acc_go f [] start len

/-- Evaluate a two-argument function over a list of pairs (Rocq: `vec_loop`). -/
def vec_loop {A : Type u} {B : Type w} {C : Type} (f : A → B → m C) (elts : List (A × B)) :
    m (List C) :=
  monad_fold_right (fun acc (p : A × B) =>
                      match p with
                      | (e1, e2) =>
                        bind (f e1 e2) (fun val =>
                        pure (val :: acc)))
    elts []

end monad

end Vellvm.Utils.ListUtil
