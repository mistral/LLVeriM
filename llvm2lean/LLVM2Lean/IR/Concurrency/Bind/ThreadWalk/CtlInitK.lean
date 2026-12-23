import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlInit

/-!
# The globals' blocks have the global kinds (`ctl_init_globalsK`)

`ctl_init_globalsKind`: after the set-up (`entrySetup`), every address in the globals' table is in a
block that is not `null` and not a stack block. The register-pointer invariant (`RegPtrs.lean`'s
`GlobalsKind`) separates a stack block a register holds from every global by the block's kind
alone, with no count of blocks to keep; `ctl_init_globalsK` adds `ctl_init_globals`'s
last two facts, the form the links use. The set-up's `initModule` allocates each global with
`CReq.allocGlobal`, which the guessing heap serves by `GThread.alloc` at kind `.const` or
`.global` (`Guess.lean`, `gOwn`), and a block id gives back the fixed fields it is made from
(`BlockId.fixed_ofFixed`), its kind among them (`alloc_kind`, `ht_allocGlobalK`). The rest of
the set-up leaves the table it wrote: code blocks and labels before it, then constant evaluation
and the initialisers' writes, which keep the address table (`CI.AN`, `CtlInit.lean`'s walk).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR.ThreadWalk

namespace CIK

/-- **A global's block**: not `null` and not a stack block (`GlobalsKind`'s body at one
pointer). -/
def GlobK (p : Ptr) : Prop := p.blk ≠ 0 ∧ p.blk.fixed.kind ≠ .stack

/-- A fact that does not mention the state holds after any run that ends without a fault. -/
theorem ht_const {pick : Pick} {α : Type} {x : MG (GMem pick) α} (R : Prop) :
    HT (fun _ => R) x (fun _ _ => R) :=
  fun _ _ _ _ _ hp _ => hp

section Init
variable {pick : Pick} [Who]

/-- **A block the thread part allocates has the kind asked for**: its id encodes the fixed
fields `GThread.alloc` built, the kind among them, and is not `null`. -/
theorem alloc_kind {g g' : GThread pick} {size align : Nat} {kind : Kind} {live : Live} {c : Nat}
    {u l : Bool} {sp : AddrSpace} {rg : Region} {cp : Bool} {p : Ptr}
    (h : g.alloc size align kind live c u l sp rg cp = .ok (p, g')) :
    p.blk ≠ 0 ∧ p.blk.fixed.kind = kind := by
  unfold GThread.alloc at h
  cases hp : gPlace (Concurrency.Tid.enc Who.tid) g.bump size (max align 1) c with
  | none => rw [hp] at h; cases h
  | some xb =>
    obtain ⟨x, bump⟩ := xb
    rw [hp] at h
    dsimp only at h
    split at h
    · rename_i hk
      split at h
      · cases h
        exact ⟨BlockId.ofFixed_ne_null _ _, by rw [BlockId.fixed_ofFixed _ hk]⟩
      · cases h
    · cases h

/-- **A global's allocation** over the guessing heap gives a global's block: the thread part
allocates it at kind `.const` (a constant) or `.global`, never `.stack`. -/
theorem ht_allocGlobalK (size align c : Nat) (ro u : Bool) (sp : AddrSpace) (rg : Region)
    {kept : Bool} :
    HT (fun _ : StG (GMem pick) => True)
      (LHeap.access ‹Who› (.allocGlobal size align ro c u sp rg kept)) (fun p _ => GlobK p) := by
  have hal : HT (fun _ : StG (GMem pick) => True)
      (gAlloc pick (CReq.allocGlobal size align ro c u sp rg kept)) (fun p _ => GlobK p) := by
    unfold gAlloc kAccess
    refine HT.bind (Q := fun p _ => GlobK p) ?_ fun q =>
      HT.bind (ht_const (GlobK q)) fun _ => HT.pure' fun _ h => h
    unfold liftG
    refine HT.get_bind fun s _ => ?_
    cases hg : (gOwn (pick := pick) (CReq.allocGlobal size align ro c u sp rg kept) s.mem.mem) with
    | error e =>
      simp only [IR.liftExcept]
      exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
    | ok pg =>
      obtain ⟨p, g⟩ := pg
      change GThread.alloc s.mem.mem size align (if ro then .const else .global) .alive c u
        false sp rg = _ at hg
      obtain ⟨h0, hk⟩ := alloc_kind hg
      simp only [IR.liftExcept, pure_bind]
      refine HT.bind HT.modify' fun _ => HT.pure' fun _ _ => ⟨h0, ?_⟩
      rw [hk]
      split <;> simp
  have hacc : HT (fun _ : StG (GMem pick) => True)
      (gAccess pick (CReq.allocGlobal size align ro c u sp rg kept)) (fun p _ => GlobK p) := by
    cases kept
    · exact hal
    · show HT _ (gAllocKept pick _) _
      unfold gAllocKept
      exact HT.bind hal fun p =>
        HT.bind (ht_const (GlobK p)) fun _ => HT.pure' fun _ h => h
  rw [access_gmem]
  unfold gOrdered gRoots
  refine HT.bind (Q := fun p _ => GlobK p) ?_ fun v =>
    HT.bind (ht_const (GlobK v)) fun _ => HT.pure' fun _ h => h
  refine HT.bind (ht_gGrp (pick := pick) _) fun g₀ => ?_
  refine HT.bind (Q := fun p _ => GlobK p) hacc fun p => ?_
  refine HT.bind (ht_gGrp (pick := pick) _) fun g₁ => ?_
  exact HT.bind (ht_const (GlobK p)) fun _ => HT.pure' fun _ h => h

/-- **The set-up's globals are global blocks** (`initModule`): the table it writes is the array
of the globals' allocations, and the walk after the write keeps the address table. -/
theorem ht_initModule_globalsK (m : Module) :
    HT (fun _ => True) (initModule (H := GMem pick) m)
      (fun _ s => ∀ p ∈ s.addrs.globals.toList, GlobK p) := by
  unfold initModule
  split
  · exact HT.throw'
  · refine HT.bind (Q := fun ps _ => ∀ p ∈ ps.toList, GlobK p) ?_ fun globals => ?_
    · rw [← Array.forIn_toList]
      refine HT.pre (ht_forIn_list (fun (ps : Array Ptr) (_ : StG (GMem pick)) =>
        ∀ p ∈ ps.toList, GlobK p) (fun g ps => ?_) _ _) fun _ _ => by simp
      dsimp only
      refine HT.bind (ht_const _) fun c => ?_
      refine HT.bind (Q := fun p _ => (∀ q ∈ ps.toList, GlobK q) ∧ GlobK p)
        (HT.pre (HT.const_and _ (ht_allocGlobalK _ _ _ _ _ _ _)) fun _ h => ⟨h, trivial⟩)
        fun p => ?_
      refine HT.pure' fun _ h => ?_
      intro q hq
      change q ∈ (ps.push p).toList at hq
      rw [Array.toList_push] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact h.1 q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        exact h.2
    · refine HT.bind (ht_const _) fun funcs => ?_
      refine HT.bind (ht_const _) fun decls => ?_
      dsimp only
      refine HT.bind (ht_const _) fun blocks => ?_
      refine HT.bind HT.modify' fun _ => ?_
      refine HT.pre (P' := fun s => (fun A : Addrs × Nat × Nat × List Nat =>
          ∀ p ∈ A.1.globals.toList, GlobK p) (CI.AN s)) ?_
        fun s ⟨s0, h0, hs⟩ => by subst hs; exact h0
      refine HT.bind (HT.mono' (CI.ht_an ?_ fun A : Addrs × Nat × Nat × List Nat =>
          ∀ p ∈ A.1.globals.toList, GlobK p) fun _ s h => h) fun _ => HT.pure' fun s h => h
      semwalk (disch := rfl)

end Init

end CIK

section InitStep
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **The globals' blocks have the global kinds** (`ctl_init_globalsKind`): after the root's set-up,
every address in the globals' table is in a block that is not `null` and not a stack block (the
body of `GlobalsKind`), so no stack block a register holds is a global's. -/
theorem ctl_init_globalsKind (hsp : m.spawns = true) (hi : i = .root) {f : FnId}
    {args : List Val} :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ =>
      ∀ (g : GlobalId) (p : Ptr), s₁.addrs.globals[g]? = some p →
        p.blk ≠ 0 ∧ p.blk.fixed.kind ≠ .stack := by
  refine StepCtl.mono (?_ : StepCtl pick m i _ st₀ fun _ s₁ =>
    ∀ p ∈ s₁.addrs.globals.toList, CIK.GlobK p) fun _ s h g p hg => h p ?_
  · refine stepCtl_of hsp ?_
    letI : Who := Who.ofTid i
    unfold tstepT
    refine HT.bind HT.any fun _ => ?_
    dsimp only
    rw [map_eq_pure_bind]
    refine HT.bind (Q := fun _ s => ∀ p ∈ s.addrs.globals.toList, CIK.GlobK p) ?_
      fun _ => HT.pure' fun _ h => h
    rw [initStep_eq _ hi]; unfold entrySetup
    refine HT.bind (Q := fun _ s => ∀ p ∈ s.addrs.globals.toList, CIK.GlobK p) ?_
      fun _ => HT.pure' fun _ h => h
    exact HT.bind (@CIK.ht_initModule_globalsK pick Who.main m) fun _ => HT.pure' fun _ h => h
  · obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hg
    rw [← heq]
    simp

/-- **The root's set-up's globals, with their kinds** (`ctl_init_globalsK`, the form `Mix.lean`
uses): the globals' blocks have the global kinds (`ctl_init_globalsKind`), every global of the module has
an address and no two share a block (`ctl_init_globals`'s last two conjuncts). -/
theorem ctl_init_globalsK (hsp : m.spawns = true) (hi : i = .root) {f : FnId} {args : List Val} :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ =>
      (∀ (g : GlobalId) (p : Ptr), s₁.addrs.globals[g]? = some p →
        p.blk ≠ 0 ∧ p.blk.fixed.kind ≠ .stack) ∧
      (∀ g < m.globals.size, (s₁.addrs.globals[g]?).isSome) ∧
      ∀ (g g' : GlobalId) (p p' : Ptr), s₁.addrs.globals[g]? = some p →
        s₁.addrs.globals[g']? = some p' → p.blk = p'.blk → g = g' :=
  fun o x l nx s₁ hr =>
    ⟨ctl_init_globalsKind hsp hi o x l nx s₁ hr, (ctl_init_globals hsp hi o x l nx s₁ hr).2⟩

end InitStep

end LLVM2Lean.IR.ThreadWalk
