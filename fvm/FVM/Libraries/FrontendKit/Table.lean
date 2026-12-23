/-!
# Literal tables checked by the kernel

Provisional: until a language relies on it, a release may change this module without an alias
(`CONTRIBUTING.md`, "Stability tiers"). A proof file states facts about the literal tables of its
program: no name is declared twice,
every name an entry uses is declared, the value a name is declared with. `decide +kernel` proves
such a fact by running its `Decidable` instance in the kernel, and the time goes into how the data
is represented, not into the size of the proof: the kernel unfolds a string literal to the list of
its characters, and each comparison of two strings encodes both to UTF-8 before comparing their
bytes.

This module moves the comparisons to numbers, whose arithmetic and comparisons are built into the
kernel:

* `stringCode`, a string's UTF-8 bytes read as the digits of a number in base 257, each byte one
  more than its value, injective (`stringCode_inj`), so that facts about codes are facts about the
  strings;
* `CodedTable`, a table whose keys are codes, and its lookup `CodedTable.lookup`, equal to
  `List.lookup` on the table it codes (`CodedTable.lookup_ofList`) and to a search by key on any
  list (`CodedTable.find?_eq_lookup`);
* `pairwiseB`, `nodupB` and `memB`, Boolean checks on lists by structural recursion (`pairwiseB`
  directly, the other two through it and `List.any`), the last two on numbers by `Nat.beq`, each
  true exactly when its proposition holds (`pairwiseB_iff`, `nodupB_iff`, `memB_iff`), with the
  forms on coded strings (`nodupB_map_stringCode_iff`, `memB_map_stringCode_iff`).

A language's checker of a table is a `Bool` function on the coded table, written with these, and
its soundness theorem, proved once from their lemmas; a table's fact is then the theorem applied to
`by decide +kernel`, which runs the checker in the kernel (never `native_decide`, which would add an
axiom). Coding pays only where a string would be compared many times, such as the pairs of a table's
keys, coded once, or lookups in a coded literal, which the language proves equal to its table's
coded form once and which holds no string at all. One lookup through `CodedTable.ofList`, or one
membership test on keys that the kernel codes, codes every key it passes, and costs as much as
comparing them as strings, or more. The tests, `FVM.Tests.FrontendKit.Table`, record timings (docs:
front-end toolkit, "Tables checked by the kernel").

**Credits.** A checker proved sound once and run by the kernel is proof by reflection (docs:
credits, "The front-end toolkit").
-/

namespace FVM.FrontendKit

/-! ## Strings as numbers -/

/-- **Bytes as a number**: bytes as the digits of a number in base 257, the first byte lowest and
each byte `b` as the digit `b + 1`: no digit is `0`, so that lists of different lengths have
different numbers. -/
def bytesCode : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 1 + 257 * bytesCode bs

theorem bytesCode_inj : ∀ {as bs : List UInt8}, bytesCode as = bytesCode bs → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [bytesCode] at h; omega
  | _ :: _, [], h => by simp only [bytesCode] at h; omega
  | a :: as, b :: bs, h => by
    simp only [bytesCode] at h
    have ha : a.toNat < 256 := a.toNat_lt
    have hb : b.toNat < 256 := b.toNat_lt
    have hs : bytesCode as = bytesCode bs := by omega
    rw [UInt8.toNat_inj.mp (by omega : a.toNat = b.toNat), bytesCode_inj hs]

/-- **A string's code**: its UTF-8 bytes as a number (`bytesCode`). The kernel computes it from a
literal by encoding the literal once; two codes then compare as numbers. -/
def stringCode (s : String) : Nat := bytesCode s.toByteArray.data.toList

/-- **Different strings have different codes.** -/
theorem stringCode_inj {s t : String} (h : stringCode s = stringCode t) : s = t := by
  obtain ⟨⟨⟨as⟩⟩, _⟩ := s
  obtain ⟨⟨⟨bs⟩⟩, _⟩ := t
  cases (bytesCode_inj h : as = bs)
  rfl

@[simp] theorem stringCode_eq_iff {s t : String} : stringCode s = stringCode t ↔ s = t :=
  ⟨stringCode_inj, congrArg stringCode⟩

/-! ## Coded tables -/

/-- **A coded table**: a table whose keys are codes (`stringCode`), so that a lookup compares
numbers. A language proves a table's coded form equal to a literal once, and every lookup in it
then compares the looked-up code with the keys, up to the first match, by `Nat.beq` alone. -/
abbrev CodedTable (α : Type _) := List (Nat × α)

namespace CodedTable

/-- **A table, coded**: the table `l` with its keys coded. -/
def ofList {α : Type _} (l : List (String × α)) : CodedTable α :=
  l.map fun e => (stringCode e.1, e.2)

/-- **A lookup by code**: the value of the first entry whose key is the code `n`, as
`List.lookup` gives it. -/
def lookup {α : Type _} (n : Nat) : CodedTable α → Option α
  | [] => none
  | e :: es => bif Nat.beq n e.1 then some e.2 else lookup n es

/-- **A coded lookup is a lookup by string.** -/
theorem lookup_ofList {α : Type _} (k : String) (l : List (String × α)) :
    (ofList l).lookup (stringCode k) = l.lookup k := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, v⟩ := e
    by_cases h : k = a
    · subst h
      simp [ofList, lookup, List.lookup]
    · have h1 : Nat.beq (stringCode k) (stringCode a) = false :=
        Bool.eq_false_iff.2 fun hb => h (stringCode_inj (Nat.eq_of_beq_eq_true hb))
      have h2 : (k == a) = false := by simpa using h
      simp only [ofList, List.map_cons, lookup, h1, Bool.cond_false] at ih ⊢
      simp [List.lookup, h2, ih]

/-- The keys of a coded table are the codes of the table's keys. The form in which a checker's
soundness proof meets them: `nodupB_map_stringCode_iff` and `memB_map_stringCode_iff` read it. -/
theorem map_fst_ofList {α : Type _} (l : List (String × α)) :
    (ofList l).map (·.1) = (l.map (·.1)).map stringCode := by
  simp [ofList]

/-- **A search by key is a coded lookup**: on any list whose entries have a string key `key` and
a value `val`, the value of the first entry with key `k`. -/
theorem find?_eq_lookup {β α : Type _} (key : β → String) (val : β → α) (k : String) :
    ∀ l : List β, (l.find? fun e => key e == k).map val =
      lookup (stringCode k) (l.map fun e => (stringCode (key e), val e))
  | [] => rfl
  | e :: es => by
    by_cases h : key e = k
    · simp [lookup, h]
    · have h1 : Nat.beq (stringCode k) (stringCode (key e)) = false :=
        Bool.eq_false_iff.2 fun hb => h (stringCode_inj (Nat.eq_of_beq_eq_true hb)).symm
      simp only [List.map_cons, lookup, h1, Bool.cond_false]
      simp [h, find?_eq_lookup key val k es]

end CodedTable

/-! ## Boolean checks on lists -/

/-- **Every two entries in order**: whether `r` holds of every two entries of a list, the first
before the second: the Boolean that decides `List.Pairwise`, by structural recursion, so that the
kernel runs it without the `Decidable` instances of the proposition. -/
def pairwiseB {α : Type _} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (r a) && pairwiseB r as

@[simp] theorem pairwiseB_iff {α : Type _} {r : α → α → Bool} {l : List α} :
    pairwiseB r l = true ↔ l.Pairwise fun a b => r a b = true := by
  induction l with
  | nil => simp [pairwiseB]
  | cons a as ih => simp [pairwiseB, ih, List.pairwise_cons]

/-- **No number twice**: the Boolean that decides `List.Nodup` on numbers, by `Nat.beq`. -/
def nodupB (l : List Nat) : Bool := pairwiseB (fun a b => !Nat.beq a b) l

@[simp] theorem nodupB_iff {l : List Nat} : nodupB l = true ↔ l.Nodup := by
  simp [nodupB, List.Nodup, Bool.eq_false_iff]

/-- **A number among others**: the Boolean that decides membership in a list of numbers, by
`Nat.beq`. -/
def memB (n : Nat) (l : List Nat) : Bool := l.any (Nat.beq n)

@[simp] theorem memB_iff {n : Nat} {l : List Nat} : memB n l = true ↔ n ∈ l := by
  simp [memB]

/-- **No string twice, by codes.** -/
theorem nodupB_map_stringCode_iff {l : List String} :
    nodupB (l.map stringCode) = true ↔ l.Nodup := by
  simp [List.Nodup, List.pairwise_map]

/-- **A string among others, by codes.** -/
theorem memB_map_stringCode_iff {k : String} {l : List String} :
    memB (stringCode k) (l.map stringCode) = true ↔ k ∈ l := by
  simp

end FVM.FrontendKit
