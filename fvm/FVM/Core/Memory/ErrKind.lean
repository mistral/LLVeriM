/-!
# Error kinds: what a triple by kind does with an error

Every error that a language or a memory model returns is mapped to one of four kinds (docs: memory
layer, "Error kinds"). The kind decides what a triple by kind (an exception postcondition or an
error assertion by kind, `kindEPost` and `kindQE` in the program logic) does with an error that ends
a run: it excludes `ub` and `unsupported` by preconditions, so it proves safety for them, and lets a
run end with `trap` or `exhausted` (`ErrKind.allowed`). The memory model's error classifier
(`MemModel.kind`) and the error classifiers of the languages built on it all map to this type, so it
lives in a module of its own, which the memory interface imports.

A termination claim counts more kinds bad than a triple by kind does (docs: effects layer, "Proving
termination"): an exhausted resource too, else a loop that allocates at every round terminates by
running out of room. It lets a run end in `trap` only (`ErrKind.allowedTerm`), and the error
assertion for termination (`termQE`, `FVM.Core.Memory.ProgTerm`) follows it.

Holds `ErrKind`, `ErrKind.allowed`, and the two facts that an argument for the absence of `ub`
uses: `ErrKind.ne_ub_of_allowed` and `ErrKind.ne_unsupported_of_allowed`; `ErrKind.allowedTerm`,
the kinds that a termination claim allows, with `ErrKind.allowedTerm_iff` (exactly `trap`),
`ErrKind.allowed_of_allowedTerm` and `ErrKind.ne_exhausted_of_allowedTerm`.

**The rule.** `ub` is undefined behaviour of the program: what the language's definition specifies
as undefined, over-approximated where the language states it (a deviation that adds undefined
behaviour is sound). An ill-formed program, which the definition gives no meaning, and a failure of
the model itself (a state the model does not expect, a check of the semantics' own invariants that
fails) are not `ub`: they have the kind `unsupported`, where the semantics makes no claim. Neither
is blamed on the program as undefined behaviour, and a triple by kind still excludes both. A
definition may instead make certain ill-formed programs undefined, such as one with an instruction
whose operands share a register they must not share, or one that combines two mechanisms the
definition keeps apart; the language's error classifier then gives such a program's error the kind
`ub`. `unsupported` stays the kind of an ill-formed program that the definition gives no meaning.
-/

namespace FVM.Memory

/-- The kinds to which every model and every language maps its errors. The kind decides what a
triple by kind does with an error: it excludes `ub` and `unsupported` by preconditions, and lets a
run end in `trap` or `exhausted` (`ErrKind.allowed`). Faults that a language returns as values
are answers, not errors. -/
inductive ErrKind where
  /-- undefined behaviour of the program, as the language's definition specifies it, an ill-formed
  program included where the definition makes it undefined, over-approximated where the language
  states it: a run that reaches it may do anything, so a triple by kind excludes it by
  preconditions -/
  | ub
  /-- a defined end of the run other than its normal end, such as a fault that the language
  defines to stop the run, or an exit; a triple may accept it -/
  | trap
  /-- an allowed resource failure, such as memory or stack exhausted -/
  | exhausted
  /-- the semantics makes no claim (a construct, or a combination of operations, outside what the
  model describes, an ill-formed program that the definition gives no meaning, or a failure of the
  model itself): excluded by preconditions like `ub`, but not undefined behaviour -/
  | unsupported
  deriving DecidableEq, Repr

/-- The kinds that a triple by kind lets a run end in: `trap` and `exhausted`. -/
def ErrKind.allowed : ErrKind → Bool
  | .trap | .exhausted => true
  | .ub | .unsupported => false

/-- A run that ends in an allowed kind did not end in undefined behaviour: what an argument for
the absence of `ub` concludes from a triple that allows only `trap` and `exhausted`. -/
theorem ErrKind.ne_ub_of_allowed {k : ErrKind} (h : k.allowed = true) : k ≠ .ub := by
  rintro rfl; cases h

/-- A run that ends in an allowed kind did not end where the semantics makes no claim. -/
theorem ErrKind.ne_unsupported_of_allowed {k : ErrKind} (h : k.allowed = true) :
    k ≠ .unsupported := by
  rintro rfl; cases h

/-- The kinds that a termination claim lets a run end in: `trap` only. Besides `ub` and
`unsupported`, it counts `exhausted` bad: a run that allocates at every round would otherwise
terminate by running out of room. -/
def ErrKind.allowedTerm : ErrKind → Bool
  | .trap => true
  | .ub | .exhausted | .unsupported => false

/-- The kinds that a termination claim allows are exactly `trap`. -/
theorem ErrKind.allowedTerm_iff {k : ErrKind} : k.allowedTerm = true ↔ k = .trap := by
  cases k <;> decide

/-- A kind that a termination claim allows, a triple by kind allows too. -/
theorem ErrKind.allowed_of_allowedTerm {k : ErrKind} (h : k.allowedTerm = true) :
    k.allowed = true := by
  rw [ErrKind.allowedTerm_iff.1 h]; rfl

/-- A run that ends in a kind that a termination claim allows did not exhaust a resource. -/
theorem ErrKind.ne_exhausted_of_allowedTerm {k : ErrKind} (h : k.allowedTerm = true) :
    k ≠ .exhausted := by
  rintro rfl; cases h

end FVM.Memory
