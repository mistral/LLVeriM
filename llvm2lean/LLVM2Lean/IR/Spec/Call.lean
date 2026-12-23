import LLVM2Lean.IR.Spec.Block
import LLVM2Lean.IR.Spec.Mem
import FVM.Core.Effects.Contracts
import FVM.Core.Machine.Contracts
import FVM.Core.Trace.Partial
import FVM.Core.Trace.Step

/-!
# Contracts of LLVM functions

(docs: program logic, "Function contracts"; semantics, "The LLVM frame")

A function contract is a `Triple` on `Module.call cfg m ⟨.fn f, args, tys, site⟩`, the big-step call
(contracts live on the big step; docs: program logic, "Function contracts"). It is proved from the
function's body (`Module.call_of_body_argsR`, `Module.call_of_body_unrooted`): entering the function
(`enterFn`) is discharged once, by side conditions decided on the literal module (`entryOKr`), and
leaves the body's `runBM` from block 0 in the entered state. Registered as `@[spec]`, the contract
is used at call sites without unfolding the callee (the Core's `SemM.spec_of_contract` at `M`;
`spec_of_contract_rel_total`). A body is proved by its cut map (the Core's
`SemM.runBM_partial_entry`). Recursion: the Core's `callBig_rec_partial`/`callBig_rec_total` at
`sem cfg m`, with the body run at the approximant (`init_iter_fn`).

This is the whole-state route. Most proofs walk the body over owned memory instead, as local
triples through `stL` (`IR/Own`, `ltripleL_call_of_body`), and read the result back as such a
contract (`llvm_from_native`, `IR/Own/Bridge.lean`).
-/

open Lean.Order Std.WP

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

/-! ## Entering a function -/

/-- An argument that entry passes through: an integer, plain attributes, defined under
`noundef`. -/
def argOK (v : Val) (a : ParamAttrs) : Bool :=
  match v with
  | .int _ x => a.plain && !(a.noundef && x matches .poison)
  | _ => false

theorem checkAttrs_of_argOK (what : String) {a : ParamAttrs} {v : Val} (h : argOK v a = true) :
    checkAttrs what a v = pure v := by
  cases v with
  | int w x =>
    simp only [argOK, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [checkAttrs_int_eq what h.1]
    cases x <;> simp_all [Val.hasPoison]
  | _ => simp [argOK] at h

/-- The side conditions of entering function `fn` with `args` from call-site attributes `site`
that are decided on the literal module: no `norecurse` anywhere (so the `norecurse` stack never
raises UB), the arity, every argument passed through (`argOK`), and a function that is not
variadic (whose entry also lays out its areas, `enterVa`). -/
def entryOK (m : Module) (fn : Func) (args : List Val) (site : FnAttrs) : Bool :=
  !site.norecurse && m.funcs.toList.all (fun g => !g.attrs.norecurse) &&
    (fn.attrs.meet site).unchecked.isNone &&
    args.length == fn.ty.params.length &&
    (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).all
      (fun p => argOK p.1 p.2) &&
    !fn.ty.varargs

/-- An argument that `argOK` passes has no `byval` attribute (`ParamAttrs.plain`). -/
theorem byval_of_argOK {v : Val} {a : ParamAttrs} (h : argOK v a = true) : a.byval = none := by
  cases v <;> simp_all [argOK, ParamAttrs.plain]

/-- The state condition of entering: every active function is a function of the module (the
`norecurse` stack only holds what `initFn` pushed). -/
def activeOK (m : Module) (s : St) : Prop := ∀ g ∈ s.active, g < m.funcs.size

/-- The memory after pushing function `f`'s frame: the unbounded push, which `Mem.pushFrameB` is
when the frame has room (`pushFrameB_of_room`). -/
def pushMem (cfg : SemCfg) (f : FnId) (mem : Mem) : Mem :=
  { mem.pushFrame with used := mem.used + cfg.cost.push f,
                       peak := max mem.peak (mem.used + cfg.cost.push f) }

/-- The state after entering function `f` with (definition and call-site) attributes `a`: its
frame pushed, its activation and the activation's limits recorded. -/
def enterSt (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) : St :=
  ((s.setActive (f :: s.active)).setActs (a.act s.mem.blocks.size :: s.acts)).setMem
    (pushMem cfg f s.mem)

/-- Clearing the attributes checked on the activation keeps `plain`. -/
theorem ParamAttrs.plain_forEntry {a : ParamAttrs} (h : a.plain = true) : a.forEntry.plain = true := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn⟩ := a
  simp only [ParamAttrs.plain, ParamAttrs.forEntry, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h ⊢
  simp_all

theorem argOK_forEntry {v : Val} {a : ParamAttrs} (h : argOK v a = true) :
    argOK v a.forEntry = true := by
  cases v with
  | int w x =>
    simp only [argOK, Bool.and_eq_true] at h ⊢
    exact ⟨ParamAttrs.plain_forEntry h.1, h.2⟩
  | _ => simp [argOK] at h

theorem mapM_checkAttrs_of_argOK :
    ∀ (ps : List (Val × ParamAttrs)), ps.all (fun p => argOK p.1 p.2) = true →
      (ps.mapM fun (v, a) => checkAttrs "parameter" a.forEntry v : M (List Val)) =
        pure (ps.map (·.1))
  | [], _ => rfl
  | (v, a) :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.mapM_cons, checkAttrs_of_argOK _ (argOK_forEntry h.1),
      mapM_checkAttrs_of_argOK ps h.2]

theorem map_fst_zip_append (args : List Val) (as : List ParamAttrs) :
    (args.zip (as ++ List.replicate args.length ({} : ParamAttrs))).map (·.1) = args := by
  apply List.map_fst_zip; simp

/-- With no argument needing a root (`needsRoot`), `bindRoots` returns the arguments, the state
unchanged: a root-free call (the conservative
extension). -/
theorem bindRoots_of_none {cfg : SemCfg} {eff : MemEffects} {ps : List ParamAttrs}
    {args : List Val}
    (h : ∀ x ∈ args.zip (ps ++ List.replicate args.length ({} : ParamAttrs)),
      needsRoot cfg eff.argKinds x.1 x.2 = false) :
    bindRoots cfg eff ps args = pure args := by
  have hany : (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).any
      (fun (v, a) => needsRoot cfg eff.argKinds v a) = false :=
    List.any_eq_false.mpr fun x hx => by simpa using h x hx
  simp only [bindRoots, hany]
  rfl

/-- An integer argument needs no root. -/
theorem needsRoot_of_argOK {cfg : SemCfg} {k : Bool} {v : Val} {a : ParamAttrs}
    (h : argOK v a = true) : needsRoot cfg k v a = false := by
  cases v <;> simp_all [argOK, needsRoot]

/-- The `norecurse` cycle check passes when no function of the module is `norecurse` and every
function on the cycle exists. -/
theorem forIn_norecurse {m : Module} (hm : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true) :
    ∀ (L : List FnId), (∀ g ∈ L, g < m.funcs.size) →
      (forIn L PUnit.unit fun (g : FnId) _ => do
          let fn ← m.func? g
          if fn.attrs.norecurse = true then
            ub s!"norecurse: {fn.name} is on a cycle of the call graph (LLVM localises its globals)"
          pure (ForInStep.yield PUnit.unit) : M PUnit) = pure PUnit.unit
  | [], _ => rfl
  | g :: L, hL => by
    have hg : g < m.funcs.size := hL g (List.mem_cons_self ..)
    have hn : m.funcs[g].attrs.norecurse = false := by
      have := List.all_eq_true.mp hm _ (Array.getElem_mem_toList hg); simpa using this
    simp only [List.forIn_cons, func?_of (Array.getElem?_eq_getElem hg), pure_bind, hn,
      Bool.false_eq_true, ↓reduceIte]
    exact forIn_norecurse hm L fun g' h' => hL g' (List.mem_cons_of_mem _ h')

theorem Spec.getM (Q : St → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (get : M St) (fun o s h => Q s o s h) Q E :=
  ⟨fun o s h hq => (M.wp_of_run (x := (get : M St)) (o := o) (s := s) rfl Q E h).symm ▸ hq⟩

/-- **The `norecurse` stack at entry**: with no `norecurse` function in the module, entering `f`
only records its activation. -/
theorem Spec.enterActive {m : Module} (hm : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (f : FnId) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (enterActive m f) (fun o s h => activeOK m s ∧ Q () o (s.setActive (f :: s.active)) h)
      Q E := by
  refine Triple.bind (get : M St) _ (fun s₀ o s h => s = s₀ ∧ activeOK m s ∧
      Q () o (s.setActive (f :: s.active)) h) ?_ fun s₀ => ?_
  · exact ⟨fun o s h hq => (Spec.getM _ E).le_wp o s h ⟨rfl, hq⟩⟩
  · refine ⟨fun o s h ⟨hs, hact, hq⟩ => ?_⟩
    subst hs
    have hL : ∀ g ∈ s.active.reverse.dropWhile (· != f), g < m.funcs.size :=
      fun g hg => hact g (List.mem_reverse.mp ((List.dropWhile_sublist _).subset hg))
    rw [forIn_norecurse hm _ hL, pure_bind]
    exact (Spec.popActive (fun _ => Q ()) E).le_wp o s h |> fun _ =>
      (M.wp_of_run (x := (modify fun s => s.setActive (f :: s.active) : M Unit)) (o := o) (s := s)
        rfl Q E h).symm ▸ hq

/-- **The activation's limits at entry**: with no unchecked attribute, `pushAct` records them. -/
theorem Spec.pushAct {a : FnAttrs} (ha : a.unchecked = none) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (pushAct a) (fun o s h => Q () o (s.setActs (a.act s.mem.blocks.size :: s.acts)) h)
      Q E := by
  refine ⟨fun o s h hq => ?_⟩
  have : (IR.pushAct a).run o s =
      .ret [] (.ok (), s.setActs (a.act s.mem.blocks.size :: s.acts)) := by
    simp only [IR.pushAct, ha]; rfl
  exact (M.wp_of_run this Q E h).symm ▸ hq

/-! ### Room for a frame under a stack budget -/

/-- **Room for function `f`'s frame** in memory `mem`: under a stack budget `b`, the frame's charge
fits (`mem.used + cfg.cost.push f ≤ b`); without a budget, `True` (by definition, so `trivial`
proves it at `{}`). -/
def FrameRoom (cfg : SemCfg) (f : FnId) (mem : Mem) : Prop :=
  match cfg.budget with
  | none => True
  | some b => mem.used + cfg.cost.push f ≤ b

/-- **Room for `f`'s frame in every state of `P`** (`FrameRoom`), the room an entry rule's
precondition gives; `True` without a budget. -/
def RoomFor (cfg : SemCfg) (f : FnId) (P : SemM.Assn St Event) : Prop :=
  match cfg.budget with
  | none => True
  | some _ => ∀ o s h, P o s h → FrameRoom cfg f s.mem

/-- **Room for `f`'s frame in every caller state meeting `C`** (`FrameRoom`), for the entry rules
relative to the caller's state; `True` without a budget. -/
def RoomOn (cfg : SemCfg) (f : FnId) (C : St → Prop) : Prop :=
  match cfg.budget with
  | none => True
  | some _ => ∀ s, C s → FrameRoom cfg f s.mem

/-- A frame push with room for it is the unbounded push (`pushMem`). -/
theorem pushFrameB_of_room {cfg : SemCfg} {mem : Mem} {f : FnId} (h : FrameRoom cfg f mem) :
    mem.pushFrameB cfg f = .ok (pushMem cfg f mem) := by
  cases hb : cfg.budget with
  | none => simp [Mem.pushFrameB, Mem.charge, hb, pushMem, Mem.pushFrame]
  | some b =>
    simp only [FrameRoom, hb] at h
    simp [Mem.pushFrameB, Mem.charge, hb, pushMem, Mem.pushFrame, h]

/-- Under a budget `b`, room for the frame is the charge fitting. -/
theorem FrameRoom.of_budget {cfg : SemCfg} {b : Nat} (hb : cfg.budget = some b) {f : FnId}
    {mem : Mem} (h : mem.used + cfg.cost.push f ≤ b) : FrameRoom cfg f mem := by
  simp only [FrameRoom, hb]
  exact h

theorem RoomFor.intro {cfg : SemCfg} {f : FnId} {P : SemM.Assn St Event}
    (h : ∀ o s h, P o s h → FrameRoom cfg f s.mem) : RoomFor cfg f P := by
  unfold RoomFor
  split
  · trivial
  · exact h

theorem RoomFor.frameRoom {cfg : SemCfg} {f : FnId} {P : SemM.Assn St Event} (h : RoomFor cfg f P)
    {o : Orc} {s : St} {t : List Event} (hp : P o s t) : FrameRoom cfg f s.mem := by
  revert h
  unfold RoomFor
  cases hb : cfg.budget with
  | none => intro _; simp [FrameRoom, hb]
  | some b => intro h; exact h o s t hp

theorem RoomOn.frameRoom {cfg : SemCfg} {f : FnId} {C : St → Prop} (h : RoomOn cfg f C) {s : St}
    (hc : C s) : FrameRoom cfg f s.mem := by
  revert h
  unfold RoomOn
  cases hb : cfg.budget with
  | none => intro _; simp [FrameRoom, hb]
  | some b => intro h; exact h s hc

/-- Room on the caller states of `C` is room in every state of a precondition that implies `C`. -/
theorem RoomOn.roomFor {cfg : SemCfg} {f : FnId} {C : St → Prop} {P : SemM.Assn St Event}
    (h : RoomOn cfg f C) (hP : ∀ o s t, P o s t → C s) : RoomFor cfg f P :=
  RoomFor.intro fun _ _ _ hp => h.frameRoom (hP _ _ _ hp)

/-- **Pushing `f`'s frame with room for it, then returning `ρ`**: the unbounded push. -/
theorem run_pushFrameB_pure {cfg : SemCfg} {f : FnId} {s : St} (h : FrameRoom cfg f s.mem)
    (ρ : Env) (o : Orc) :
    (memWrite (·.pushFrameB cfg f) >>= fun _ => (pure ρ : M Env)).run o s =
      .ret [] (.ok ρ, s.setMem (pushMem cfg f s.mem)) := by
  have he : (memWrite (·.pushFrameB cfg f) >>= fun _ => (pure ρ : M Env)).run o s =
      (memWrite (fun _ => s.mem.pushFrameB cfg f) >>= fun _ => (pure ρ : M Env)).run o s := rfl
  rw [he, pushFrameB_of_room h]
  rfl

theorem all_zip_append {α β : Type} (P : α × β → Bool) (rest : List β) :
    ∀ (xs : List α) (ys : List β), (xs.zip (ys ++ rest)).all P = true → (xs.zip ys).all P = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, all_zip_append P rest xs ys h.2⟩

/-- `enterFn` under the decided side conditions: the norecurse stack, the frame push. -/
theorem enterFn_eq {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOK m fn args site = true) :
    enterFn cfg m f args site =
      (enterActive m f >>= fun _ => pushAct (fn.attrs.meet site) >>= fun _ =>
        memWrite (·.pushFrameB cfg f) >>= fun _ => pure args.toArray) := by
  simp only [entryOK, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsite, hm⟩, -⟩, hlen⟩, hargs⟩, hva⟩ := hok
  have hroots : bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args = pure args :=
    bindRoots_of_none fun x hx => needsRoot_of_argOK (List.all_eq_true.mp hargs x hx)
  have hc : (args.length = fn.ty.params.length) ↔ True := iff_true_intro hlen
  simp only [enterFn, enterFn0, func?_of hf, pure_bind, hsite, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hc, mapM_checkAttrs_of_argOK _ hargs, map_fst_zip_append, hroots, hva]
  simp [Env.jump]

/-- **Entering a function**: from a state whose active functions exist and with room for the
function's frame (`FrameRoom`, `True` without a stack budget), `enterFn` returns the arguments as
the entry environment, in the entered state (`enterSt`). -/
theorem Spec.enterFn {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOK m fn args site = true)
    (Q : Env → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (enterFn cfg m f args site)
      (fun o s h => activeOK m s ∧ FrameRoom cfg f s.mem ∧
        Q args.toArray o (enterSt cfg f (fn.attrs.meet site) s) h) Q E := by
  have hm : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [entryOK, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hun : (fn.attrs.meet site).unchecked = none := by
    simp only [entryOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok; exact hok.1.1.1.2
  rw [enterFn_eq hf hok]
  let a := fn.attrs.meet site
  refine Triple.bind _ _ (fun _ o s h => FrameRoom cfg f s.mem ∧ Q args.toArray o
      ((s.setActs (a.act s.mem.blocks.size :: s.acts)).setMem (pushMem cfg f s.mem)) h)
    ⟨fun o s h ⟨ha, hb, hq⟩ => (Spec.enterActive hm f (fun _ o s h => FrameRoom cfg f s.mem ∧
      Q args.toArray o
        ((s.setActs (a.act s.mem.blocks.size :: s.acts)).setMem (pushMem cfg f s.mem)) h) E).le_wp
        o s h ⟨ha, hb, hq⟩⟩
    fun _ => ?_
  refine Triple.bind _ _ (fun _ o s h => FrameRoom cfg f s.mem ∧
      Q args.toArray o (s.setMem (pushMem cfg f s.mem)) h)
    ⟨fun o s h hq => (Spec.pushAct hun (fun _ o s h => FrameRoom cfg f s.mem ∧
      Q args.toArray o (s.setMem (pushMem cfg f s.mem)) h) E).le_wp o s h hq⟩
    fun _ => ⟨fun o s h ⟨hb, hq⟩ => ?_⟩
  exact (M.wp_of_run (run_pushFrameB_pure hb args.toArray o) Q E h).symm ▸ hq

/-! ## Entering with pointer arguments -/

/-- Attributes of a pointer argument whose entry this logic decides: none that gives the argument
a "based on" root (`ParamAttrs.rooted` at `SemCfg.relaxed`, `noalias` not checked exactly:
`readonly`/`writeonly`/`readnone`, `nofree`/`nofreeobj`, `captures`, `initializes`), so that
`bindRoots` does nothing
(`ArgOK.noRoot`); full capture is required separately because address-only restrictions are
rootless but still unchecked at the boundary (`ParamAttrs.unchecked_of_ptrOK`); and no `range`.
The entry check itself (`checkAttrs`) reads `noundef`, `nonnull`, `align` and
`dereferenceable(_or_null)` (`PtrArgOK`). -/
def ParamAttrs.ptrOK (a : ParamAttrs) : Bool :=
  !a.rooted SemCfg.relaxed && a.range.isNone && !a.rangeEmpty && a.captures == .all

/-- `ptrOK` excludes the attributes rejected at the boundary, including rootless address capture. -/
theorem ParamAttrs.unchecked_of_ptrOK {a : ParamAttrs} (h : a.ptrOK = true) :
    a.unchecked = none := by
  simp only [ParamAttrs.ptrOK, ParamAttrs.rooted, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_iff_eq] at h
  simp [ParamAttrs.unchecked, h]

/-- **The memory side of a pointer argument's entry check** (`checkAttrs`): its block exists (so its
address is known, else the pointer is poison), the address is not 0 under `nonnull`, the pointer
meets the alignment rule `Mem.alignedAt` under `align k` (the same rule loads and stores check, so
a caller's `align` fact is a callee's access alignment), and the first `max deref derefOrNull`
bytes are readable (`Mem.check`, the `dereferenceable` frame), unless the pointer is null under
`dereferenceable_or_null` alone. Null here is `Ptr.null` (block 0, offset 0, no root), one of the
nulls `checkDeref` accepts (it also accepts block 0 at offset 0 with roots, and `.noprov 0`); a
null without provenance (`inttoptr`, a null read from zeroed memory) is not a `Ptr` and is outside
`ArgOK`. -/
def PtrArgOK (m : Mem) (a : ParamAttrs) (p : Ptr) : Prop :=
  (∃ ad, m.addrOf p = some ad ∧ (a.nonnull = true → ad ≠ 0) ∧
    ∀ k, a.align = some k → m.alignedAt (.val p) k = true) ∧
  (max a.deref a.derefOrNull = 0 ∨ (a.deref = 0 ∧ p = Ptr.null) ∨
    ∃ k, m.check p (max a.deref a.derefOrNull) 1 .read = .ok k)

/-- `checkAttrs` on a pointer with provenance, under `ptrOK` attributes and `PtrArgOK`: the
pointer, the state unchanged. -/
theorem wp_checkAttrs_ptr (what : String) {a : ParamAttrs} (ha : a.ptrOK = true) (p : Ptr)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hp : PtrArgOK s.mem a p) (hq : Q (.ptr (.val p)) o s h) :
    wp (checkAttrs what a (.ptr (.val p))) Q E o s h := by
  have hunc := ParamAttrs.unchecked_of_ptrOK ha
  simp only [ParamAttrs.ptrOK, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true']
    at ha
  obtain ⟨⟨⟨-, hr⟩, hre⟩, -⟩ := ha
  obtain ⟨⟨ad, had, hnn, hal⟩, hd⟩ := hp
  unfold checkAttrs
  simp only [hunc, hr, hre, Option.map_none, Bool.false_eq_true, ↓reduceIte, Val.noFPClass_ptr]
  simp only [ValMd.applyPoison, ValMd.applyLeaf_ptr_mem, getMem_mem, bind_assoc, pure_bind]
  rw [M.wp_get_bind]
  have c1 : (a.nonnull && ad == 0) = false := by
    cases hn : a.nonnull
    · rfl
    · simpa using hnn hn
  have c2 : Option.all (fun x => s.mem.alignedRun (.val p) x) a.align = true := by
    cases hk : a.align with
    | none => rfl
    | some k => simpa using Mem.alignedRun_of_alignedAt (hal k hk)
  simp only [PPtr.addr?_val, had, c1, c2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind,
    Val.hasPoison, Bool.and_false]
  rcases hd with hd | ⟨hd0, hnull⟩ | ⟨k, hk⟩
  · simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [M.wp_pure]; exact hq
  · by_cases hz : max a.deref a.derefOrNull = 0
    · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]; rw [M.wp_pure]; exact hq
    · subst hnull
      simp only [hd0, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, ite_self, Ptr.null]
      rw [M.wp_pure]; exact hq
  · by_cases hz : max a.deref a.derefOrNull = 0
    · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]; rw [M.wp_pure]; exact hq
    · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
      split
      · rw [M.wp_pure]; exact hq
      · simp only [checkDerefBytes_mem, memRead, getMem_mem, bind_assoc, pure_bind]
        rw [M.wp_get_bind]
        simp only [hk, Except.map, Except.mapError, liftExcept_ok, pure_bind]
        rw [M.wp_pure]; exact hq

/-- **Boundary attributes on a pointer** (`nonnull`, `align`, `dereferenceable(_or_null)`,
`noundef`): the pointer, under the memory condition `PtrArgOK`, a VC. -/
@[spec] theorem Spec.checkAttrs_ptr (what : String) {a : ParamAttrs} (ha : a.ptrOK = true) (p : Ptr)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAttrs what a (.ptr (.val p)))
      ((fun _ s _ => PtrArgOK s.mem a p) ⊓ Q (.ptr (.val p))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkAttrs_ptr what ha p Q E o s h hp.1 hp.2⟩

/-- An argument that entry passes through, in memory `m`: an integer (`argOK`), or a pointer with
provenance under `ptrOK` attributes and `PtrArgOK`. Pointers without provenance (`.noprov`) are not
covered. -/
def ArgOK (m : Mem) (v : Val) (a : ParamAttrs) : Prop :=
  argOK v a = true ∨ (a.ptrOK = true ∧ ∃ p, v = .ptr (.val p) ∧ PtrArgOK m a p)

/-- Every argument passes its entry check in memory `m`. -/
def ArgsOK (m : Mem) (ps : List (Val × ParamAttrs)) : Prop := ∀ x ∈ ps, ArgOK m x.1 x.2

/-- An argument that entry passes through needs no root when the activation's `memory(...)` does
not tell `argmem` apart and its parameter's `noalias` is not checked exactly (no `noalias`, or the
check off). -/
theorem ArgOK.noRoot {cfg : SemCfg} {m : Mem} {v : Val} {a : ParamAttrs} (h : ArgOK m v a)
    (hna : (cfg.noaliasExact && a.noalias) = false) : needsRoot cfg false v a = false := by
  rcases h with h | ⟨h, p, rfl, -⟩
  · exact needsRoot_of_argOK h
  · simp only [ParamAttrs.ptrOK, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hr : a.rooted cfg = false := by
      have h0 := h.1.1.1
      simp only [ParamAttrs.rooted, hna, Bool.false_and, Bool.or_false] at h0 ⊢
      exact h0
    simp [LLVM2Lean.IR.needsRoot, hr]

theorem ParamAttrs.ptrOK_forEntry {a : ParamAttrs} (h : a.ptrOK = true) : a.forEntry.ptrOK = true := by
  simp only [ParamAttrs.ptrOK, ParamAttrs.rooted, ParamAttrs.forEntry, Bool.and_eq_true] at h ⊢
  simp_all

/-- **The entry checks of the arguments**: under `ArgsOK`, the arguments, the state unchanged. -/
theorem Spec.mapM_checkAttrs (Q : List Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    ∀ ps : List (Val × ParamAttrs),
    Triple (ps.mapM fun (v, a) => checkAttrs "parameter" a.forEntry v)
      (fun o s h => ArgsOK s.mem ps ∧ Q (ps.map (·.1)) o s h) Q E
  | [] => ⟨fun o s h hp => by simp only [List.mapM_nil]; rw [M.wp_pure]; exact hp.2⟩
  | (v, a) :: ps => by
    simp only [List.mapM_cons]
    refine Triple.bind _ _ (fun b o s h => b = v ∧ ArgsOK s.mem ps ∧ Q (v :: ps.map (·.1)) o s h)
      ⟨fun o s h ⟨hargs, hq⟩ => ?_⟩ fun b => ?_
    · have hok : ArgOK s.mem v a := hargs _ (List.mem_cons_self ..)
      have hrest : ArgsOK s.mem ps := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
      rcases hok with hint | ⟨hp, p, rfl, hpa⟩
      · rw [checkAttrs_of_argOK _ (argOK_forEntry hint), M.wp_pure]; exact ⟨rfl, hrest, hq⟩
      · exact wp_checkAttrs_ptr _ (ParamAttrs.ptrOK_forEntry hp) p _ E o s h hpa ⟨rfl, hrest, hq⟩
    · refine Triple.bind _ _ (fun bs o s h => b = v ∧ bs = ps.map (·.1) ∧ Q (v :: ps.map (·.1)) o s h)
        ⟨fun o s h ⟨hb, hrest, hq⟩ => (Spec.mapM_checkAttrs _ E ps).le_wp o s h ⟨hrest, hb, rfl, hq⟩⟩
        fun bs => ⟨fun o s h ⟨hb, hbs, hq⟩ => ?_⟩
      subst hb hbs; rw [M.wp_pure]; exact hq

/-- The side conditions of entering that are decided on the literal module, for arguments of any
kind: as `entryOK` without the per-argument check, which becomes the state condition `ArgsOK`; and
no "based on" root (`bindRoots`): a `memory(...)` that does not tell `argmem` apart
(`MemEffects.argKinds`), and no
`noalias` parameter that is checked exactly (the check off, or no `noalias` parameter: an `-O0`
function under `SemCfg.exact`). A `byval` parameter is allowed: its copy is the caller's, charged
by the call (`chargeCopies`) before the callee is entered. -/
def entryOKp (cfg : SemCfg) (m : Module) (fn : Func) (args : List Val) (site : FnAttrs) : Bool :=
  !site.norecurse && m.funcs.toList.all (fun g => !g.attrs.norecurse) &&
    (fn.attrs.meet site).unchecked.isNone && args.length == fn.ty.params.length &&
    !(fn.attrs.meet site).mem.argKinds &&
    (!cfg.noaliasExact || fn.paramAttrs.all (!·.noalias)) && !fn.ty.varargs

/-- Under `entryOKp`'s `noalias` conjunct, no argument's parameter (the callee's, `{}` past their
end) has a `noalias` that is checked exactly. -/
theorem noalias_off_of_entryOKp {cfg : SemCfg} {ps : List ParamAttrs} {args : List Val}
    (h : (!cfg.noaliasExact || ps.all (!·.noalias)) = true) :
    ∀ x ∈ args.zip (ps ++ List.replicate args.length ({} : ParamAttrs)),
      (cfg.noaliasExact && x.2.noalias) = false := by
  rintro ⟨v, a⟩ hx
  have ha := (List.of_mem_zip hx).2
  cases hc : cfg.noaliasExact
  · rfl
  · simp only [hc, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.not_eq_true'] at h
    show (true && a.noalias) = false
    rcases List.mem_append.mp ha with hp | hr
    · simpa using h _ hp
    · obtain rfl := List.eq_of_mem_replicate hr; rfl

/-- The end of entering a function, after the argument checks: the `norecurse` stack, the
activation's limits, the frame push, with room for the frame (`FrameRoom`). -/
theorem Spec.enterTail {cfg : SemCfg} {m : Module} {f : FnId} {a : FnAttrs}
    (hm : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true) (hun : a.unchecked = none)
    (ρ : Env) (Q : Env → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.enterActive m f >>= fun _ => LLVM2Lean.IR.pushAct a >>= fun _ =>
        memWrite (·.pushFrameB cfg f) >>= fun _ => (pure ρ : M Env))
      (fun o s h => activeOK m s ∧ FrameRoom cfg f s.mem ∧ Q ρ o (enterSt cfg f a s) h) Q E := by
  refine Triple.bind _ _ (fun _ o s h => FrameRoom cfg f s.mem ∧ Q ρ o
      ((s.setActs (a.act s.mem.blocks.size :: s.acts)).setMem (pushMem cfg f s.mem)) h)
    ⟨fun o s h ⟨ha, hb, hq⟩ => (Spec.enterActive hm f (fun _ o s h => FrameRoom cfg f s.mem ∧
      Q ρ o ((s.setActs (a.act s.mem.blocks.size :: s.acts)).setMem (pushMem cfg f s.mem)) h)
        E).le_wp o s h ⟨ha, hb, hq⟩⟩
    fun _ => ?_
  refine Triple.bind _ _ (fun _ o s h => FrameRoom cfg f s.mem ∧
      Q ρ o (s.setMem (pushMem cfg f s.mem)) h)
    ⟨fun o s h hq => (Spec.pushAct hun (fun _ o s h => FrameRoom cfg f s.mem ∧
      Q ρ o (s.setMem (pushMem cfg f s.mem)) h) E).le_wp o s h hq⟩
    fun _ => ⟨fun o s h ⟨hb, hq⟩ => ?_⟩
  exact (M.wp_of_run (run_pushFrameB_pure hb ρ o) Q E h).symm ▸ hq

/-- **Entering a function with pointer arguments** (the B1 proofs' calls needed it): from a state
whose active functions exist, whose memory passes the arguments' checks (`ArgsOK`: `PtrArgOK` for
each pointer) and has room for the function's frame (`FrameRoom`, `True` without a stack budget),
`enterFn` returns the arguments as the entry environment, in the entered state. -/
theorem Spec.enterFn_args {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOKp cfg m fn args site = true)
    (Q : Env → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.enterFn cfg m f args site)
      (fun o s h => activeOK m s ∧
        ArgsOK s.mem (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))) ∧
        FrameRoom cfg f s.mem ∧ Q args.toArray o (enterSt cfg f (fn.attrs.meet site) s) h) Q E := by
  simp only [entryOKp, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨⟨⟨⟨hsite, hm⟩, hun⟩, hlen⟩, hkinds⟩, hna⟩, hva⟩ := hok
  have hna := noalias_off_of_entryOKp (args := args) hna
  have hc : (args.length = fn.ty.params.length) ↔ True := iff_true_intro hlen
  have heq : LLVM2Lean.IR.enterFn cfg m f args site =
      ((args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).mapM
        (fun (v, a) => checkAttrs "parameter" a.forEntry v) >>= fun args' =>
        LLVM2Lean.IR.enterActive m f >>= fun _ => LLVM2Lean.IR.pushAct (fn.attrs.meet site) >>= fun _ =>
        bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args' >>= fun args' =>
        memWrite (·.pushFrameB cfg f) >>= fun _ =>
        pure (Env.jump #[] 0 args')) := by
    simp only [LLVM2Lean.IR.enterFn, LLVM2Lean.IR.enterFn0, func?_of hf, pure_bind, hsite, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, hc, hva]
  rw [heq]
  refine Triple.bind _ _ (fun args' o s h => args' = args ∧
      bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args = pure args ∧ activeOK m s ∧
      FrameRoom cfg f s.mem ∧ Q args.toArray o (enterSt cfg f (fn.attrs.meet site) s) h)
    ⟨fun o s h ⟨hact, hargs, hb, hq⟩ => (Spec.mapM_checkAttrs _ E _).le_wp o s h ⟨hargs, ?_⟩⟩
    fun args' => ⟨fun o s h ⟨hargs', hroots, hact, hb, hq⟩ => ?_⟩
  · refine ⟨map_fst_zip_append args fn.paramAttrs, ?_, hact, hb, hq⟩
    refine bindRoots_of_none fun x hx => ?_
    rw [hkinds]
    exact (hargs x hx).noRoot (hna x hx)
  subst args'
  rw [show (fun (_ : PUnit) => (bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args >>=
        fun args' => memWrite (·.pushFrameB cfg f) >>= fun _ =>
        (pure (Env.jump #[] 0 args') : M Env))) =
        fun _ => memWrite (·.pushFrameB cfg f) >>= fun _ => pure args.toArray from by
      funext _; rw [hroots, pure_bind]; simp [Env.jump]]
  exact (Spec.enterTail hm hun args.toArray Q E).le_wp o s h ⟨hact, hb, hq⟩

/-- A pointer argument with no attribute but `noundef`: its block exists. -/
theorem PtrArgOK.of_meta {m : Mem} {a : ParamAttrs} {p : Ptr} (hk : (m.meta? p.blk).isSome = true)
    (hn : a.nonnull = false) (hal : a.align = none) (hd : a.deref = 0) (hdn : a.derefOrNull = 0) :
    PtrArgOK m a p := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  refine ⟨⟨k.addr + p.off, by simp [Mem.addrOf, hk], by simp [hn], by simp [hal]⟩, Or.inl ?_⟩
  simp [hd, hdn]

/-- Entering keeps the blocks and the contents: every points-to of the caller holds in the
entered state (`IntArr.congr`). -/
@[simp] theorem enterSt_blocks (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) :
    (enterSt cfg f a s).mem.blocks = s.mem.blocks := rfl

@[simp] theorem enterSt_contents (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) :
    (enterSt cfg f a s).mem.contents = s.mem.contents := rfl

/-- The entered function's frame owns no block yet. -/
theorem enterSt_topFrameEmpty (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) :
    TopFrameEmpty (enterSt cfg f a s).mem := ⟨_, _, rfl, rfl⟩

/-! ## Call sites -/

/-- The static checks of a direct call to the defined function `g`, decided on the literal
module (by `rfl`): no unmodelled return attribute, the call's type is `g`'s, no call-site
`initializes`, not a varargs call, the call site's ABI attributes are `g`'s (`abiMismatch`), and no
argument the call refuses by its attributes (`argsRefusal?`, `siteAddrRefusal?`,
`siteDeadRefusal?`). -/
def directOK (m : Module) (g : FnId) (fty : FnTy) (args : List Arg) (ra : ParamAttrs) : Bool :=
  ra.unchecked.isNone && (match m.funcs[g]? with | some fn => fn.ty == fty | none => false) &&
    args.all (fun a => a.attrs.initializes.isEmpty) && !fty.varargs &&
    (match m.funcs[g]? with
      | some fn => (abiMismatch (args.map (·.attrs)) ra (fn.paramAttrs.map ParamAttrs.valueChecks)
          fn.retAttrs fty.params.length).isNone &&
        (argsRefusal? (fn.paramAttrs.map ParamAttrs.valueChecks) 0 args).isNone &&
        (siteAddrRefusal? 0 args).isNone && (siteDeadRefusal? true false fn.paramAttrs 0 args).isNone
      | none => false)

/-- **A direct call to a defined function**: its arguments, then the call target. The static
checks are a side condition decided on the literal module. -/
@[spec] theorem Spec.beginCall_defined (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env)
    (g : FnId) (fty : FnTy) (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind)
    (md : ValMd) (cc : Option CallConv) (h : directOK m g fty args ra = true)
    (Q : CallTarget ⊕ Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (beginCall cfg m fn ρ ⟨.defined g, fty, args, attrs, ra, tk, md, cc⟩)
      (wp (do
          let vs ← evalCallArgs cfg
            (Call.copyCharge ⟨.defined g, fty, args, attrs, ra, tk, md, cc⟩ cfg) ρ
            ((m.funcs[g]?.map (·.paramAttrs.map ParamAttrs.valueChecks)).getD []) 0 args
          pure (Sum.inl ⟨.fn g, vs, args.map (·.ty), attrs⟩) : M (CallTarget ⊕ Val)) Q E) Q E := by
  apply triple_of_eq
  simp only [directOK, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hra, hty⟩, hini⟩, hva⟩, habi⟩ := h
  have hany : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
    List.any_eq_false.mpr fun a ha => by simp [List.all_eq_true.mp hini a ha]
  cases hg : m.funcs[g]? with
  | none => simp [hg] at hty
  | some fn =>
    simp only [hg, beq_iff_eq] at hty
    simp only [hg, Bool.and_eq_true, Option.isNone_iff_eq_none] at habi
    obtain ⟨⟨⟨habi, hargs⟩, hsite⟩, hdead⟩ := habi
    simp only [beginCall, hra, hany, Callee.resolve, codeTy, Code.paramAttrs, Code.retAttrs,
      func?_of hg, pure_bind, hty, beq_self_eq_true, ↓reduceIte, Option.map_some,
      Option.getD_some, Bool.false_eq_true, hva, habi, abiMismatchReads_none habi, hargs, hsite,
      Code.envDecl, Code.declParams, hg, Bool.not_false, hdead, Option.orElse_none,
      Option.isSome_none, vaNoteCall, Bool.true_or, Code.returnsTwice, Call.targetRefusal?,
      Call.refusal?, bne_self_eq_false, Bool.false_and, Code.siteAttrs]

/-- The attribute fold of `checkAttrsAll` on a pointer with provenance whose block exists, under
`plain` sources (no `nonnull`, `align`, `range`): the pointer, the state unchanged. -/
theorem wp_foldlM_plain_ptr {β : Type} (p : Ptr) {ad : BitVec 64} (k : Val → M β)
    (Q : β → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (had : s.mem.addrOf p = some ad) :
    ∀ as : List ParamAttrs, as.all (·.plain) = true →
      wp ((as.foldlM (init := Val.ptr (.val p)) fun v a =>
        ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
          ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass)) >>= k) Q E o s h =
        wp (k (.ptr (.val p))) Q E o s h
  | [], _ => by simp
  | a :: as, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨-, -, -, hr, hre, hnn, hal⟩ := ParamAttrs.of_plain ha.1
    simp only [List.foldlM_cons, bind_assoc, hre, hnn, hal, Bool.false_eq_true, ↓reduceIte,
      Val.noFPClass_ptr, ValMd.applyPoison, ValMd.applyLeaf_ptr_mem, getMem_mem, pure_bind]
    rw [M.wp_get_bind]
    simp only [PPtr.addr?_val, had, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.all_none,
      Bool.not_true, pure_bind]
    exact wp_foldlM_plain_ptr p k Q E o s h had as ha.2

/-- **One boundary check on a pointer** with provenance, `plain` attribute sources and no
metadata: the pointer, if its block exists (else the attribute fold makes it poison, which
`noundef` turns into UB). -/
theorem wp_checkAttrsAll_ptr (what : String) {as : List ParamAttrs} (ha : as.all (·.plain) = true)
    (p : Ptr) (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hk : ∃ ad, s.mem.addrOf p = some ad) (hq : Q (.ptr (.val p)) o s h)
    {pend : Bool} :
    wp (checkAttrsAll what as {} (.ptr (.val p)) pend) Q E o s h := by
  obtain ⟨ad, had⟩ := hk
  obtain ⟨hd, hn⟩ := foldl_deref_plain as 0 ha
  have hb : as.any (fun a => a.byval.isSome) = false := List.any_eq_false.mpr fun a h => by
    simp [ParamAttrs.byval_of_plain (List.all_eq_true.mp ha a h)]
  unfold checkAttrsAll
  rw [forIn_plain_yield _ (fun a h => by simp [(ParamAttrs.of_plain h).1]) as ha, pure_bind,
    wp_foldlM_plain_ptr p _ Q E o s h had as ha]
  simp only [ValMd.applyPoison, ValMd.applyLeaf_ptr_mem, getMem_mem, bind_assoc, pure_bind]
  rw [M.wp_get_bind]
  simp only [PPtr.addr?_val, had, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.all_none,
    Bool.not_true, pure_bind, Val.hasPoison, Bool.and_false, hd, hn, checkDeref, hb,
    Nat.max_self, ne_eq, not_true_eq_false, Bool.or_false, decide_false]
  rw [M.wp_pure]; exact hq

/-- **Boundary attributes of several sources on a pointer** (a call's pointer argument, under
`plain` attributes: `noundef` at most): the pointer, with its block's existence as the call's
VC. -/
@[spec] theorem Spec.checkAttrsAll_ptr (what : String) (as : List ParamAttrs) (p : Ptr)
    (ha : as.all (·.plain) = true) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) {pend : Bool} :
    Triple (checkAttrsAll what as {} (.ptr (.val p)) pend)
      ((fun _ s _ => ∃ ad, s.mem.addrOf p = some ad) ⊓ Q (.ptr (.val p))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkAttrsAll_ptr what ha p Q E o s h hp.1 hp.2⟩

/-- The static checks of a call to an intrinsic, decided on the literal call (by `rfl`): no
unmodelled return attribute, no call-site `memory(...)`/`nofree`/`speculatable`, not a `tail`
call of an intrinsic that accesses memory or of `llvm.va_start` (whose frame hiding this spec
does not model), no
call-site `initializes`, no call-site ABI attribute (`abiMismatch`: an intrinsic has none), no
argument the call refuses by its attributes (`argsRefusal?`), and no call-site `writable` or `byval`
(`unsupported`). -/
def intrinsicOK (i : Intrinsic) (fty : FnTy) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind)
    (args : List Arg) : Bool :=
  ra.unchecked.isNone && !(attrs.mem != {} || attrs.nofree || attrs.speculatable) &&
    !((tk == .tail || tk == .musttail) && (i.accessesMemory || i == .vaStart)) &&
    args.all (fun a => a.attrs.initializes.isEmpty) &&
    (abiMismatch (args.map (·.attrs)) ra [] {} fty.params.length).isNone &&
    (argsRefusal? [] 0 args).isNone &&
    args.all (fun a => !(a.attrs.writable || a.attrs.byval.isSome))

/-- **A call to an intrinsic** (`llvm.smax`, …): its arguments, the intrinsic, then the result's
checks, inline (an intrinsic is not an activation). The static checks are a side condition
decided on the literal call. -/
@[spec] theorem Spec.beginCall_intrinsic (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env)
    (i : Intrinsic) (fty : FnTy) (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs)
    (tk : TailKind) (md : ValMd) (cc : Option CallConv)
    (h : intrinsicOK i fty attrs ra tk args = true)
    (Q : CallTarget ⊕ Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (beginCall cfg m fn ρ ⟨.intrinsic i, fty, args, attrs, ra, tk, md, cc⟩)
      (wp (do
          let vs ← evalCallArgs cfg 0 ρ [] 0 args
          let v ← Intrinsic.exec i vs fty cfg
          return Sum.inr
            (← LLVM2Lean.IR.callResult ⟨.intrinsic i, fty, args, attrs, ra, tk, md, cc⟩ {} vs v) :
          M (CallTarget ⊕ Val)) Q E) Q E := by
  apply triple_of_eq
  simp only [intrinsicOK, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hra, hat⟩, hhide₀⟩, hini⟩, habi⟩, hargs⟩, hwb⟩ := h
  have hsplit : ∀ a b c : Bool, (a && (b || c)) = false → (a && b) = false ∧ (a && c) = false := by
    decide
  obtain ⟨hhide, hva⟩ := hsplit _ _ _ hhide₀
  have hany : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
    List.any_eq_false.mpr fun a ha => by simp [List.all_eq_true.mp hini a ha]
  have hwb' : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
    List.any_eq_false.mpr fun a ha => by
      have := List.all_eq_true.mp hwb a ha
      simp_all
  simp only [beginCall, vaTailTag, Call.intrinsicWriteRefusal?, Call.intrinsicRefusal?,
    Call.refusal?, hra, hat, hhide, hva, hany, habi, abiMismatchReads_none habi, hargs, hwb',
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  simp_all

/-! ## Contracts as call-site specs -/

/-- Partial correctness: no outcome of any kind (UB, `unsupported`, ill-formed, exhausted, `exit`,
trap); divergence allowed, a `mustprogress` violation (UB, not an outcome) included. -/
abbrev EF : SemM.EPost Outcome St Event := ((fun _ _ _ => False), DivPost.partial)

/-- Total correctness and UB-freedom: no outcome and no divergence. -/
abbrev ET : SemM.EPost Outcome St Event := ((fun _ _ _ => False), DivPost.total)

/-- **A relational total-correctness contract as a call-site spec**: the Core's
`SemM.spec_of_contract_rel` with `DivPost.total` on both sides. -/
theorem spec_of_contract_rel_total {α : Type} {x : M α} {P : SemM.Assn St Event} {R : α}
    {Rel : St → St → Prop}
    (h : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h) (fun r _ s _ => r = R ∧ Rel s₀ s)
      ((fun _ _ _ => False), DivPost.total))
    (Q : α → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple x (P ⊓ fun o s _ => ∀ s' h', Rel s s' → Q R o s' h') Q (EU, DivPost.total) :=
  SemM.spec_of_contract_rel h Q EU _ (fun _ _ _ h => h.elim) (fun _ h => h)

/-- Weakening the result condition of a total-correctness triple: the consequence rule
(`Triple.entails_wp_of_post`). -/
theorem total_mono {P : SemM.Assn St Event} {c : M Ret} {Q₁ Q₂ : Ret → Prop}
    (h : Triple c P (fun r _ _ _ => Q₁ r) ET) (hq : ∀ r, Q₁ r → Q₂ r) :
    Triple c P (fun r _ _ _ => Q₂ r) ET :=
  ⟨h.entails_wp_of_post fun r _ _ _ => hq r⟩

/-- **A total-correctness result forces every partial-correctness postcondition**: from a
precondition `P` that some state `s₀` meets, the run from `s₀` returns `r₁` (total correctness),
so a postcondition `Q` proved for the same program from `P` holds of `r₁`
(`SemM.total_forces_at` at the zero oracle and the empty history). -/
theorem total_forces_at {P : SemM.Assn St Event} {c : M Ret} {r₁ : Ret} {Q : Ret → Prop}
    (s₀ : St) (hs : P Orc.zero s₀ [])
    (h₁ : Triple c P (fun r _ _ _ => r = r₁) ET)
    (h₂ : Triple c P (fun r _ _ _ => Q r) EF) : Q r₁ :=
  SemM.total_forces_at Orc.zero s₀ [] hs h₁ h₂

/-- **An outcome refutes every partial-correctness, outcome-free postcondition**: the run from a
state `s₀` meeting `P` ends in an outcome (e.g. UB) and never returns, so no outcome-free
contract from `P` can hold (`SemM.outcome_refutes_at` at the zero oracle and the empty
history). -/
theorem outcome_refutes_at {P : SemM.Assn St Event} {c : M Ret} {U : Outcome → Prop}
    {Q : Ret → Prop} (s₀ : St) (hs : P Orc.zero s₀ [])
    (h₁ : Triple c P (fun _ _ _ _ => False) ((fun o _ _ => U o), DivPost.total))
    (h₂ : Triple c P (fun r _ _ _ => Q r) EF) : False :=
  SemM.outcome_refutes_at Orc.zero s₀ [] hs h₁ h₂

/-! ## Contracts from bodies -/

/-- The entered state's frame stack is not empty: the exit's frame pop succeeds. -/
@[simp] theorem enterSt_frames (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) :
    (enterSt cfg f a s).mem.frames = { usedAt := s.mem.used } :: s.mem.frames := rfl

@[simp] theorem enterSt_active (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) :
    (enterSt cfg f a s).active = f :: s.active := rfl

@[simp] theorem enterSt_acts (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s : St) :
    (enterSt cfg f a s).acts = a.act s.mem.blocks.size :: s.acts := rfl

/-! ## Calls that keep the caller's state -/

/-- **What a call that allocates, frees and writes nothing leaves of its caller's state `s`**: the
blocks, their contents and the frames, the activations and the active functions, the root flag
(`tagged`) and the stack usage (`Mem.used`, which the frame pop restores from the frame's `usedAt`,
`popFrame_used`). The stack's high-water mark (`Mem.peak`) may have grown, and nothing is said of
the next activation id (`St.nextAct`: it may even drop; `St.StackKept` says it only grows). A
contract stating it (through `spec_of_contract_rel_total`) keeps every fact of the caller about
memory across the call (`IntArr.congr`). -/
structure St.Kept (s s' : St) : Prop where
  blocks : s'.mem.blocks = s.mem.blocks
  contents : s'.mem.contents = s.mem.contents
  frames : s'.mem.frames = s.mem.frames
  acts : s'.acts = s.acts
  active : s'.active = s.active
  tagged : s'.tagged = s.tagged
  used : s'.mem.used = s.mem.used
  /-- The running thread's `errno` object (`Addrs.errno`), as in `St.GlobKept`. -/
  errno : s'.addrs.errno = s.addrs.errno

/-- **The frame pop restores the stack usage** the frame recorded at its push (`Frame.usedAt`). -/
theorem popFrame_used {m m' : Mem} (h : m.popFrame = .ok m') :
    m.frames.head?.map (·.usedAt) = some m'.used := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · cases h; simp_all

theorem St.Kept.accessFree {s s' : St} (h : St.Kept s s') (hen : s'.addrs.errno = s.addrs.errno :=
    by errno_free) :
    s'.accessFree = s.accessFree := by
  simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and, h.tagged, h.acts, hen]

@[simp] theorem St.untaggedFree_setMem (s : St) (m : Mem) :
    (s.setMem m).untaggedFree = s.untaggedFree := rfl

theorem St.Kept.untaggedFree {s s' : St} (h : St.Kept s s') :
    s'.untaggedFree = s.untaggedFree := by
  simp only [StG.untaggedFree, h.acts]

theorem St.Kept.activeOK {m : Module} {s s' : St} (h : St.Kept s s') (ha : activeOK m s) :
    activeOK m s' := fun g hg => ha g (h.active ▸ hg)

/-- **Inside a call from `s₀` that has allocated, freed and written nothing yet**: one frame and
one activation above the caller's, the caller's blocks and contents, no new root, the new frame
recording the caller's stack usage (which its pop restores, `popFrame_used`). -/
structure InCall (s₀ s : St) : Prop where
  frames : s.mem.frames.tail = s₀.mem.frames
  blocks : s.mem.blocks = s₀.mem.blocks
  contents : s.mem.contents = s₀.mem.contents
  acts : s.acts.tail = s₀.acts
  active : s.active.tail = s₀.active
  tagged : s.tagged = s₀.tagged
  usedAt : s.mem.frames.head?.map (·.usedAt) = some s₀.mem.used
  /-- The running thread's `errno` object (`Addrs.errno`), as in `St.Kept`. -/
  errno : s.addrs.errno = s₀.addrs.errno

theorem InCall.enter (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s₀ : St) :
    InCall s₀ (enterSt cfg f a s₀) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A call that keeps the state keeps the caller inside its own call. -/
theorem InCall.kept {s₀ s s' : St} (h : InCall s₀ s) (hk : St.Kept s s') : InCall s₀ s' :=
  ⟨hk.frames ▸ h.frames, hk.blocks ▸ h.blocks, hk.contents ▸ h.contents, hk.acts ▸ h.acts,
    hk.active ▸ h.active, hk.tagged ▸ h.tagged, hk.frames ▸ h.usedAt, hk.errno.trans h.errno⟩

/-- **The `ret` of a call that kept the state**: popping a frame that owns no block gives the
caller's state back, as `St.Kept` sees it. -/
theorem InCall.exit {s₀ s : St} {m : Mem} (h : InCall s₀ s) (ht : TopFrameEmpty s.mem)
    (hp : s.mem.popFrame = .ok m) :
    St.Kept s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) := by
  obtain ⟨hb, hc⟩ := popFrame_of_empty ht hp
  exact ⟨hb.trans h.blocks, hc.trans h.contents, (Logic.popFrame_frames hp).trans h.frames,
    h.acts, h.active, h.tagged, Option.some.inj ((popFrame_used hp).symm.trans h.usedAt), h.errno⟩

/-- **The state of a function without `alloca`** from entry to exit, around the facts `A` about
memory (typically the points-to of its arguments): its frame owns no block, and no active function
restricts an access based on none of its parameters (`StG.untaggedFree`), so that an access through
an untagged pointer changes nothing, whatever roots exist elsewhere in the
run. -/
def NoAllocaFrame (A : Mem → Prop) (s : St) : Prop :=
  A s.mem ∧ TopFrameEmpty s.mem ∧ s.untaggedFree = true

/-- Entering a function with no `memory(...)` attribute keeps `untaggedFree`: its activation
grants `readwrite` and has no shadow yet. -/
theorem untaggedFree_enterSt {cfg : SemCfg} {f : FnId} {s : St} (h : s.untaggedFree = true)
    (a : FnAttrs) (ha : a.mem = {}) : (enterSt cfg f a s).untaggedFree = true := by
  simp only [StG.untaggedFree, enterSt, StG.setMem, StG.setActs, StG.setActive, List.all_cons] at h ⊢
  rw [h, Bool.and_true]
  simp [FnAttrs.act, ha, MemEffects.uniform?, Act.tracksWrites]

/-! ## Entering with "based on" roots (default `-O1`)

Clang's default `-O1` infers, on pointer parameters, the attributes that give the argument a "based
on" root (`readonly`, `writeonly`, `nofree`, `captures(none)`, …, `ParamAttrs.rooted`), and on
functions `memory(argmem: …)` (which roots every pointer argument, `needsRoot`) and `norecurse`.
The rules above exclude them (`ParamAttrs.ptrOK`, `entryOKp`); the rules below take them: the body
starts in the state `bindRoots` leaves (`enterR`), which the characterisation lemmas compute on a
literal attribute list (`rootArgs_cons_root`, …), so that a proof about a literal module pays no VC
for them. -/

/-- The arguments of a call paired with the callee's parameter attributes, `{}` past their end: the
pairs that the entry checks and `bindRoots` read. -/
abbrev argPairs (ps : List ParamAttrs) (args : List Val) : List (Val × ParamAttrs) :=
  args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))

/-- The "based on" shadow `rootArgs` makes for argument `i`, a pointer `q` with attributes `a`: the
access attributes, `nofree`, `noalias` under the
exact check only, and the `initializes` ranges as block offsets (`initializes`,
`LangRef c46feed:1867-1886`). -/
def ParamShadow.ofArg (cfg : SemCfg) (i : Nat) (q : Ptr) (a : ParamAttrs) : ParamShadow :=
  { idx := i, blk := q.blk, readonly := a.readonly, writeonly := a.writeonly,
    readnone := a.readnone, nofree := a.nofree, nofreeobj := a.nofreeobj,
    noalias := cfg.noaliasExact && a.noalias,
    derefRead := cfg.noaliasExact && a.noalias && (a.deref != 0 || a.derefOrNull != 0),
    inits := a.initializes.map fun (lo, hi) =>
      ((q.off + BitVec.ofInt 64 lo).toNat, (hi - lo).toNat),
    dead := a.deadOnReturn || a.deadOnUnwind, wrote := a.entryWrite q.off.toNat,
    addr := a.captures.address, retAddr := a.capturesRetAddr }

@[simp] theorem rootArgs_nil (cfg : SemCfg) (k : Bool) (acts : List Act) (act i : Nat) :
    rootArgs cfg k acts act i [] = ([], []) := rfl

/-- A pointer argument that needs a root gets `arg act i keep`, `keep` from its `captures`
(`Captures.keep`), after the roots of ended activations are pruned (`Ptr.pruneRoots`), and a
shadow (`ParamShadow.ofArg`). -/
theorem rootArgs_cons_root (cfg : SemCfg) (k : Bool) (acts : List Act) (act i : Nat) (q : Ptr)
    (a : ParamAttrs) (rest : List (Val × ParamAttrs)) (h : needsRoot cfg k (.ptr (.val q)) a = true) :
    rootArgs cfg k acts act i ((.ptr (.val q), a) :: rest) =
      (.ptr (.val { q.pruneRoots acts with tags := .arg act i a.captures.keep :: (q.pruneRoots acts).tags })
          :: (rootArgs cfg k acts act (i + 1) rest).1,
        ParamShadow.ofArg cfg i q a :: (rootArgs cfg k acts act (i + 1) rest).2) := by
  simp only [rootArgs, h, ite_true]; rfl

/-- An argument that needs no root is passed as it is, without a shadow. -/
theorem rootArgs_cons_noRoot (cfg : SemCfg) (k : Bool) (acts : List Act) (act i : Nat) (v : Val)
    (a : ParamAttrs) (rest : List (Val × ParamAttrs)) (h : needsRoot cfg k v a = false) :
    rootArgs cfg k acts act i ((v, a) :: rest) =
      (v :: (rootArgs cfg k acts act (i + 1) rest).1, (rootArgs cfg k acts act (i + 1) rest).2) := by
  cases v with
  | ptr p =>
    cases p with
    | val q => simp only [rootArgs, h, Bool.false_eq_true, ite_false]
    | _ => rfl
  | _ => rfl

/-- An integer argument is passed as it is (`needsRoot` holds of pointers only). -/
@[simp] theorem rootArgs_cons_int (cfg : SemCfg) (k : Bool) (acts : List Act) (act i w : Nat)
    (x : PVal w) (a : ParamAttrs) (rest : List (Val × ParamAttrs)) :
    rootArgs cfg k acts act i ((.int w x, a) :: rest) =
      (.int w x :: (rootArgs cfg k acts act (i + 1) rest).1,
        (rootArgs cfg k acts act (i + 1) rest).2) := rfl

/-- A pointer without roots keeps none after pruning. -/
@[simp] theorem Ptr.pruneRoots_of_tags_nil {q : Ptr} (h : q.tags = []) (acts : List Act) :
    q.pruneRoots acts = q := by
  obtain ⟨b, o, t⟩ := q
  simp only at h; subst h; rfl

/-- A pointer into a block other than the null block needs a root when the activation's
`memory(...)` tells `argmem` apart (`k`) or an attribute of its parameter consults one. -/
theorem needsRoot_ptr (cfg : SemCfg) (k : Bool) (q : Ptr) (a : ParamAttrs) :
    needsRoot cfg k (.ptr (.val q)) a = (q.blk != 0 && (k || a.rooted cfg)) := rfl

/-- An integer argument never gets a root. -/
@[simp] theorem needsRoot_int (cfg : SemCfg) (k : Bool) (w : Nat) (x : PVal w) (a : ParamAttrs) :
    needsRoot cfg k (.int w x) a = false := rfl

/-- A `memory(...)` that tells `argmem` apart for a call (`MemEffects.rootKinds`) roots no more
than one that tells it apart at all (`MemEffects.argKinds`): `needsRoot` grows with its flag. -/
theorem needsRoot_mono {cfg : SemCfg} {k k' : Bool} {v : Val} {a : ParamAttrs}
    (hk : k = true → k' = true) (h : needsRoot cfg k v a = true) : needsRoot cfg k' v a = true := by
  unfold needsRoot at h ⊢
  split at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, h.2.imp_left hk⟩
  · cases h

/-- An argument that needs no root under `argKinds` needs none under `rootKinds`. -/
theorem any_needsRoot_rootKinds {cfg : SemCfg} {eff : MemEffects} {b : Bool}
    {ps : List (Val × ParamAttrs)} (h : ps.any (fun (v, a) => needsRoot cfg eff.argKinds v a) = false) :
    ps.any (fun (v, a) => needsRoot cfg (eff.rootKinds b) v a) = false :=
  List.any_eq_false.mpr fun x hx hr =>
    absurd (needsRoot_mono MemEffects.argKinds_of_rootKinds hr)
      (by simpa using List.any_eq_false.mp h x hx)

/-- Changing the memory keeps whether an argument points to the `errno` object. -/
@[simp] theorem St.errnoArg_setMem (s : St) (m : Mem) (args : List Val) :
    (s.setMem m).errnoArg args = s.errnoArg args := rfl

/-- **`bindRoots` as a function of the state** (`bindRoots_run`): the arguments it returns and the
state it leaves. When some argument needs a root (`needsRoot`, with the `memory(...)` flag
`MemEffects.rootKinds` at the call: whether an argument points to the `errno` object,
`StG.errnoArg`), the top activation gets the id `s.nextAct` and the shadows `rootArgs` builds,
`nextAct` grows by one and `tagged` is set; otherwise nothing changes, and no id is taken. -/
def bindRootsSt (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val)
    (s : St) : List Val × St :=
  if (argPairs ps args).any (fun (v, a) => needsRoot cfg (eff.rootKinds (s.errnoArg args)) v a) then
    match s.acts with
    | top :: rest =>
      let r := rootArgs cfg (eff.rootKinds (s.errnoArg args)) s.acts s.nextAct 0 (argPairs ps args)
      (r.1, { s with acts := { top with id := s.nextAct, params := r.2 } :: rest,
                     nextAct := s.nextAct + 1, tagged := true })
    | [] => (args, s)
  else (args, s)

theorem bindRoots_run (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val)
    (o : Orc) (s : St) :
    (bindRoots cfg eff ps args).run o s =
      .ret [] (.ok (bindRootsSt cfg eff ps args s).1, (bindRootsSt cfg eff ps args s).2) := by
  unfold bindRoots bindRootsSt
  by_cases h : (argPairs ps args).any (fun (v, a) => needsRoot cfg eff.argKinds v a)
  · simp only [argPairs] at h
    simp only [h, ↓reduceIte]
    rw [SemM.run_bind]
    show (T.ret [] (Except.ok s, s) >>= _) = _
    rw [T.ret_bind, T.prepend_nil]
    by_cases h₂ : (argPairs ps args).any
        (fun (v, a) => needsRoot cfg (eff.rootKinds (s.errnoArg args)) v a)
    · simp only [argPairs] at h₂
      simp only [h₂, ite_true]
      rcases s with ⟨_, _, _, _, _, _ | ⟨_, _⟩, _, _, _, _⟩ <;> rfl
    · simp only [argPairs, Bool.not_eq_true] at h₂
      simp only [h₂, Bool.false_eq_true, ite_false]; rfl
  · simp only [argPairs, Bool.not_eq_true] at h
    simp only [any_needsRoot_rootKinds h, h, Bool.false_eq_true, ite_false]; rfl

/-- **The roots at entry**: `bindRoots` returns and leaves what `bindRootsSt` computes. -/
theorem Spec.bindRoots {cfg : SemCfg} {eff : MemEffects} {ps : List ParamAttrs} {args : List Val}
    (Q : List Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.bindRoots cfg eff ps args)
      (fun o s h => Q (bindRootsSt cfg eff ps args s).1 o (bindRootsSt cfg eff ps args s).2 h)
      Q E :=
  ⟨fun o s h hq => (M.wp_of_run (bindRoots_run cfg eff ps args o s) Q E h).symm ▸ hq⟩

theorem bindRootsSt_setMem (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) (s : St) (m : Mem) :
    bindRootsSt cfg eff ps args (s.setMem m) =
      ((bindRootsSt cfg eff ps args s).1, (bindRootsSt cfg eff ps args s).2.setMem m) := by
  unfold bindRootsSt
  rw [St.errnoArg_setMem]
  split
  · rcases s with ⟨_, _, _, _, _, _ | ⟨_, _⟩, _, _, _, _⟩ <;> rfl
  · rfl

@[simp] theorem bindRootsSt_mem (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) (s : St) : (bindRootsSt cfg eff ps args s).2.mem = s.mem := by
  unfold bindRootsSt
  split
  · rcases s with ⟨_, _, _, _, _, _ | ⟨_, _⟩, _, _, _, _⟩ <;> rfl
  · rfl

/-! ### The `norecurse` stack -/

/-- **Entering `f` in state `s` closes no cycle of the call graph through a `norecurse` function**
(`enterActive`; LangRef `norecurse`, "the function never occurs inside a cycle in the dynamic call
graph", `LangRef c46feed:2521-2523`): every function from the outermost activation of `f` to the top
of the stack (`St.active`, innermost first) is a function of `m` that is not `norecurse`. When `f`
is not active the cycle is empty: `NorecOK.of_not_mem`, the fact a caller of a `norecurse` function
discharges; when no function of `m` is `norecurse`, it is `activeOK` (`NorecOK.of_module`, the rule
of `entryOK`). -/
def NorecOK (m : Module) (f : FnId) (s : St) : Prop :=
  ∀ g ∈ s.active.reverse.dropWhile (· != f), ∃ fn, m.funcs[g]? = some fn ∧ fn.attrs.norecurse = false

/-- A function that is not active closes no cycle. -/
theorem NorecOK.of_not_mem {m : Module} {f : FnId} {s : St} (h : f ∉ s.active) : NorecOK m f s := by
  intro g hg
  have hnil : ∀ L : List FnId, f ∉ L → L.dropWhile (· != f) = [] := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x L ih =>
      intro hx
      have hxf : x ≠ f := fun he => hx (he ▸ List.mem_cons_self ..)
      simp only [List.dropWhile_cons, bne_iff_ne, ne_eq, hxf, not_false_eq_true, ↓reduceIte]
      exact ih fun hm => hx (List.mem_cons_of_mem _ hm)
  rw [hnil _ (fun hm => h (List.mem_reverse.mp hm))] at hg
  exact absurd hg (List.not_mem_nil)

/-- With no `norecurse` function in `m` and every active function in `m`, no cycle matters. -/
theorem NorecOK.of_module {m : Module} {f : FnId} {s : St}
    (hm : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true) (ha : activeOK m s) :
    NorecOK m f s := by
  intro g hg
  have hlt : g < m.funcs.size :=
    ha g (List.mem_reverse.mp ((List.dropWhile_sublist _).subset hg))
  refine ⟨m.funcs[g], Array.getElem?_eq_getElem hlt, ?_⟩
  have := List.all_eq_true.mp hm _ (Array.getElem_mem_toList hlt); simpa using this

theorem forIn_norecOK {m : Module} :
    ∀ (L : List FnId), (∀ g ∈ L, ∃ fn, m.funcs[g]? = some fn ∧ fn.attrs.norecurse = false) →
      (forIn L PUnit.unit fun (g : FnId) _ => do
          let fn ← m.func? g
          if fn.attrs.norecurse = true then
            ub s!"norecurse: {fn.name} is on a cycle of the call graph (LLVM localises its globals)"
          pure (ForInStep.yield PUnit.unit) : M PUnit) = pure PUnit.unit
  | [], _ => rfl
  | g :: L, hL => by
    obtain ⟨fn, hg, hn⟩ := hL g (List.mem_cons_self ..)
    simp only [List.forIn_cons, func?_of hg, pure_bind, hn, Bool.false_eq_true, ↓reduceIte]
    exact forIn_norecOK L fun g' h' => hL g' (List.mem_cons_of_mem _ h')

/-- **The `norecurse` stack at entry, `norecurse` functions allowed**: under `NorecOK`, entering
`f` only records its activation. -/
theorem Spec.enterActiveR {m : Module} (f : FnId) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.enterActive m f)
      (fun o s h => NorecOK m f s ∧ Q () o (s.setActive (f :: s.active)) h)
      Q E := by
  refine Triple.bind (get : M St) _ (fun s₀ o s h => s = s₀ ∧ NorecOK m f s ∧
      Q () o (s.setActive (f :: s.active)) h) ?_ fun s₀ => ?_
  · exact ⟨fun o s h hq => (Spec.getM _ E).le_wp o s h ⟨rfl, hq⟩⟩
  · refine ⟨fun o s h ⟨hs, hn, hq⟩ => ?_⟩
    subst hs
    rw [forIn_norecOK _ hn, pure_bind]
    exact (M.wp_of_run (x := (modify fun s => s.setActive (f :: s.active) : M Unit)) (o := o)
      (s := s) rfl Q E h).symm ▸ hq

/-! ### The entry rule -/

/-- The side conditions of entering function `fn` with roots that are decided on the literal module
and call: a call-site `norecurse` only on a `norecurse` function (`init`), no unchecked function
attribute (`FnAttrs.unchecked`), the arity. Unlike `entryOKp`, any `memory(...)` and
`norecurse` functions are allowed: the first is recorded in the activation (`FnAttrs.act`), the
second is the state condition `NorecOK`. Any configuration too: under the exact `noalias` check
(`SemCfg.noaliasExact`) a `noalias` parameter's shadow keeps a ledger (`ParamShadow.ofArg`), which
the access specs carry (`ArgNA`, `Spec/Mem.lean`); otherwise `noalias` stays an assumption on the
caller (docs: attributes and operand bundles, "noalias as a caller assumption"). -/
def entryOKr (_cfg : SemCfg) (fn : Func) (args : List Val) (site : FnAttrs) : Bool :=
  !(site.norecurse && !fn.attrs.norecurse) && (fn.attrs.meet site).unchecked.isNone &&
    args.length == fn.ty.params.length && !fn.ty.varargs

/-- Clearing the attributes checked on the activation twice is clearing them once. -/
@[simp] theorem ParamAttrs.forEntry_forEntry (a : ParamAttrs) : a.forEntry.forEntry = a.forEntry :=
  rfl

/-- **The arguments pass their entry checks** (`checkAttrs` of `ParamAttrs.forEntry`) in memory
`m`: the attributes checked on the activation (`readonly`, `nofree`, `captures`, …) are not checked
at entry, so each argument is `ArgOK` under the rest (`noundef`, `nonnull`, `align`,
`dereferenceable`). -/
def ArgsOKr (m : Mem) (ps : List (Val × ParamAttrs)) : Prop :=
  ArgsOK m (ps.map fun x => (x.1, x.2.forEntry))

/-- A pointer argument whose parameter has no `range` passes its entry check under `PtrArgOK`. -/
theorem ArgOK.forEntry_ptr {m : Mem} {a : ParamAttrs} {p : Ptr} (hr : a.range = none)
    (hre : a.rangeEmpty = false) (hp : PtrArgOK m a p) : ArgOK m (.ptr (.val p)) a.forEntry :=
  Or.inr ⟨by simp [ParamAttrs.ptrOK, ParamAttrs.rooted, ParamAttrs.forEntry, hr, hre],
    p, rfl, hp⟩

private theorem zip_append_replicate {α β : Type} (d : β) :
    ∀ (l : List α) (ps : List β) (n k : Nat), l.length ≤ ps.length + n → l.length ≤ ps.length + k →
    l.zip (ps ++ List.replicate n d) = l.zip (ps ++ List.replicate k d)
  | [], _, _, _, _, _ => by simp
  | _ :: l, _ :: ps, n, k, hn, hk => by
    simp only [List.cons_append, List.zip_cons_cons]
    rw [zip_append_replicate d l ps n k (by simp at hn; omega) (by simp at hk; omega)]
  | _ :: l, [], n + 1, k + 1, hn, hk => by
    simp only [List.nil_append, List.replicate_succ, List.zip_cons_cons]
    simpa using zip_append_replicate d l [] n k (by simp at hn; omega) (by simp at hk; omega)
  | _ :: _, [], 0, _, hn, _ => by simp at hn
  | _ :: _, [], _ + 1, 0, _, hk => by simp at hk

/-- `argPairs` argument by argument (the parameters padded with `{}` past their end). -/
theorem argPairs_cons (a : ParamAttrs) (ps : List ParamAttrs) (v : Val) (vs : List Val) :
    argPairs (a :: ps) (v :: vs) = (v, a) :: argPairs ps vs := by
  simp only [argPairs, List.length_cons, List.cons_append, List.zip_cons_cons]
  rw [zip_append_replicate {} vs ps (vs.length + 1) vs.length (by omega) (by omega)]

theorem ArgsOKr.nil (m : Mem) (ps : List ParamAttrs) : ArgsOKr m (argPairs ps []) := by
  simp [ArgsOKr, ArgsOK, argPairs]

/-- **The entry checks argument by argument**: on a literal call, `ArgsOKr` is one `ArgOK` per
argument (`ArgOK.forEntry_ptr` for a pointer, `Or.inl rfl` for an integer), closed by
`ArgsOKr.nil`. -/
theorem ArgsOKr.cons {m : Mem} {a : ParamAttrs} {ps : List ParamAttrs} {v : Val} {vs : List Val}
    (h : ArgOK m v a.forEntry) (hs : ArgsOKr m (argPairs ps vs)) :
    ArgsOKr m (argPairs (a :: ps) (v :: vs)) := by
  intro x hx
  simp only [argPairs_cons, List.map_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact h
  · exact hs x hx

theorem mapM_checkAttrs_forEntry :
    ∀ ps : List (Val × ParamAttrs),
      ((ps.map fun x => (x.1, x.2.forEntry)).mapM
          fun (v, a) => checkAttrs "parameter" a.forEntry v : M (List Val)) =
        ps.mapM fun (v, a) => checkAttrs "parameter" a.forEntry v
  | [] => rfl
  | (v, a) :: ps => by
    simp only [List.map_cons, List.mapM_cons, ParamAttrs.forEntry_forEntry,
      mapM_checkAttrs_forEntry ps]

/-- **The entry checks of the arguments, attributes with roots allowed**: under `ArgsOKr`, the
arguments, the state unchanged. -/
theorem Spec.mapM_checkAttrsR (Q : List Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) (ps : List (Val × ParamAttrs)) :
    Triple (ps.mapM fun (v, a) => checkAttrs "parameter" a.forEntry v)
      (fun o s h => ArgsOKr s.mem ps ∧ Q (ps.map (·.1)) o s h) Q E := by
  have h := Spec.mapM_checkAttrs (w := w) Q E (ps.map fun x => (x.1, x.2.forEntry))
  rw [mapM_checkAttrs_forEntry, List.map_map] at h
  exact h

/-- **The state a function is entered in, with roots**: entering `fn` (function `f`) with `args`
from call-site attributes `site` in state `s` (`initFn`): `f` active, the activation of the
attributes `fn.attrs.meet site` (`FnAttrs.act`), the frame pushed, then the roots (`bindRootsSt`): the arguments the body receives and the state
it starts in. Characterised by `enterR_of_rooted` (some argument needs a root) and
`enterR_of_unrooted`. -/
def enterR (cfg : SemCfg) (f : FnId) (fn : Func) (site : FnAttrs) (args : List Val) (s : St) :
    List Val × St :=
  bindRootsSt cfg (fn.attrs.meet site).mem fn.paramAttrs args
    (enterSt cfg f (fn.attrs.meet site) s)

/-- **Entering a function whose arguments get roots** (the B2 proofs of default `-O1` code needed
it): from a state where entering closes no `norecurse` cycle (`NorecOK`), whose memory passes the
arguments' boundary checks (`ArgsOKr`) and has room for the function's frame (`FrameRoom`, `True`
without a stack budget), `enterFn` returns the arguments `bindRoots` makes, as the entry
environment, in the entered state (`enterR`). -/
theorem Spec.enterFnR {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOKr cfg fn args site = true)
    (Q : Env → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.enterFn cfg m f args site)
      (fun o s h => NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
        FrameRoom cfg f s.mem ∧
        Q (enterR cfg f fn site args s).1.toArray o (enterR cfg f fn site args s).2 h) Q E := by
  simp only [entryOKr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨hsite, hun⟩, hlen⟩, hva⟩ := hok
  have hc : (args.length = fn.ty.params.length) ↔ True := iff_true_intro hlen
  let a := fn.attrs.meet site
  have heq : LLVM2Lean.IR.enterFn cfg m f args site =
      ((argPairs fn.paramAttrs args).mapM
        (fun (v, a) => checkAttrs "parameter" a.forEntry v) >>= fun args' =>
        LLVM2Lean.IR.enterActive m f >>= fun _ => LLVM2Lean.IR.pushAct a >>= fun _ =>
        LLVM2Lean.IR.bindRoots cfg a.mem fn.paramAttrs args' >>= fun args' =>
        memWrite (·.pushFrameB cfg f) >>= fun _ =>
        pure (Env.jump #[] 0 args')) := by
    simp only [LLVM2Lean.IR.enterFn, LLVM2Lean.IR.enterFn0, func?_of hf, pure_bind, hsite,
      Bool.false_eq_true, ↓reduceIte, hc, hva]
    rfl
  rw [heq]
  -- after the checks the state is the caller's; then the chain of `enterSt`, with the roots
  refine Triple.bind _ _ (fun args' o s h => args' = args ∧ NorecOK m f s ∧ FrameRoom cfg f s.mem ∧
      Q (enterR cfg f fn site args s).1.toArray o (enterR cfg f fn site args s).2 h)
    ⟨fun o s h ⟨hn, hargs, hb, hq⟩ => (Spec.mapM_checkAttrsR _ E _).le_wp o s h
      ⟨hargs, map_fst_zip_append args fn.paramAttrs, hn, hb, hq⟩⟩
    fun args' => ⟨fun o s h ⟨hargs', hn, hb, hq⟩ => ?_⟩
  subst args'
  let R3 : List Val → SemM.Assn St Event := fun l o s h =>
    FrameRoom cfg f s.mem ∧ Q (Env.jump #[] 0 l) o (s.setMem (pushMem cfg f s.mem)) h
  have t3 : ∀ l, Triple (memWrite (·.pushFrameB cfg f) >>= fun _ =>
      (pure (Env.jump #[] 0 l) : M Env)) (R3 l) Q E := fun l =>
    ⟨fun o s h ⟨hb, hq⟩ => (M.wp_of_run (run_pushFrameB_pure hb _ o) Q E h).symm ▸ hq⟩
  have t2 := Triple.bind _ _ R3
    (Spec.bindRoots (cfg := cfg) (eff := a.mem) (ps := fn.paramAttrs) (args := args) R3 E) t3
  have t1 := Triple.bind _ _ _ (Spec.pushAct (w := w) hun _ E) fun _ => t2
  have t0 := Triple.bind _ _ _ (Spec.enterActiveR (m := m) f _ E) fun _ => t1
  refine t0.le_wp o s h ⟨hn, ?_⟩
  have he : enterR cfg f fn site args s =
      ((bindRootsSt cfg a.mem fn.paramAttrs args
          ((s.setActive (f :: s.active)).setActs (a.act s.mem.blocks.size :: s.acts))).1,
        (bindRootsSt cfg a.mem fn.paramAttrs args
          ((s.setActive (f :: s.active)).setActs (a.act s.mem.blocks.size :: s.acts))).2.setMem
          (pushMem cfg f s.mem)) :=
    bindRootsSt_setMem ..
  have hj : ∀ l : List Val, Env.jump #[] 0 l = l.toArray := fun l => by simp [Env.jump]
  rw [he] at hq
  simp only [R3, bindRootsSt_mem, St.mem_setActs, St.mem_setActive, hj, St.acts_setActive]
  exact ⟨hb, hq⟩

/-! ### The entered state -/

/-- `readwrite` restricts nothing: meeting with it changes no right. -/
theorem Access.meet_readwrite (x : Access) : x.meet .readwrite = x := by cases x <;> rfl

/-- **A call site without function attributes** adds nothing to the callee's (`FnAttrs.meet`): the
common case, which a literal proof rewrites first. -/
theorem FnAttrs.meet_default (a : FnAttrs) : a.meet {} = a := by
  obtain ⟨⟨am, im, em, om⟩, mp, nu, wr, nr, nf, ns, nc, sp, nrec⟩ := a
  simp only [FnAttrs.meet, MemEffects.meet, Access.meet_readwrite, Bool.or_false,
    List.filter_nil, List.append_nil, Option.or_none]

/-- Some argument of a call of `fn` from call-site attributes `site` needs a root (`needsRoot`):
`bindRoots` then takes an activation id. With a pointer argument outside the null block, it holds
under a `memory(...)` that tells `argmem` apart, or a rooted attribute of the parameter
(`ParamAttrs.rooted`): the default `-O1` case. -/
def rootsNeeded (cfg : SemCfg) (fn : Func) (site : FnAttrs) (args : List Val) : Bool :=
  (argPairs fn.paramAttrs args).any fun (v, a) =>
    needsRoot cfg (fn.attrs.meet site).mem.argKinds v a

/-- **The top activation of a function entered with roots** (`bindRoots`): the activation of the
attributes `fn.attrs.meet site` (`FnAttrs.act`: the `memory(...)` rights, `nofree`, `nosync`, the
mark `s.mem.blocks.size`, nothing written yet), with the id `s.nextAct` and the shadows `rootArgs`
makes, one per rooted argument (`ParamShadow.ofArg`). -/
def rootAct (cfg : SemCfg) (fn : Func) (site : FnAttrs) (args : List Val) (s : St) : Act :=
  { (fn.attrs.meet site).act s.mem.blocks.size with
    id := s.nextAct,
    params := (rootArgs cfg (fn.attrs.meet site).mem.argKinds
      ((fn.attrs.meet site).act s.mem.blocks.size :: s.acts) s.nextAct 0
      (argPairs fn.paramAttrs args)).2 }

/-- **The arguments a function entered with roots receives**: each rooted pointer argument carries
the root `arg s.nextAct i keep` of its position `i` (`rootArgs_cons_root`). -/
def rootVals (cfg : SemCfg) (fn : Func) (site : FnAttrs) (args : List Val) (s : St) : List Val :=
  (rootArgs cfg (fn.attrs.meet site).mem.argKinds
    ((fn.attrs.meet site).act s.mem.blocks.size :: s.acts) s.nextAct 0
    (argPairs fn.paramAttrs args)).1

/-- **The state entered with roots, exactly**, when the `memory(...)` flag the call reads
(`MemEffects.rootKinds`, with whether an argument points to the `errno` object, `StG.errnoArg`) is
`argKinds` (`hk`): the arguments `rootVals`, `f` active, the top activation `rootAct` (id
`s.nextAct`) above the caller's, the next id `s.nextAct + 1`, the root flag set, the frame
pushed. -/
theorem enterR_of_rootedAt {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} (s : St) (h : rootsNeeded cfg fn site args = true)
    (hk : (fn.attrs.meet site).mem.rootKinds (s.errnoArg args) =
      (fn.attrs.meet site).mem.argKinds) :
    enterR cfg f fn site args s =
      (rootVals cfg fn site args s,
        { enterSt cfg f (fn.attrs.meet site) s with
          acts := rootAct cfg fn site args s :: s.acts, nextAct := s.nextAct + 1, tagged := true }) := by
  simp only [rootsNeeded] at h
  have he : (enterSt cfg f (fn.attrs.meet site) s).errnoArg args = s.errnoArg args := rfl
  simp only [enterR, bindRootsSt, he, hk, h, ↓reduceIte]
  rfl

/-- **The state entered with roots, exactly**: the
arguments `rootVals`, `f` active, the top activation `rootAct` (id `s.nextAct`) above the caller's,
the next id `s.nextAct + 1`, the root flag set, the frame pushed. `hk`, decided on the attributes
(`by rfl` on a literal function): the `memory(...)` roots the arguments whether or not one points
to the `errno` object (`MemEffects.rootKinds_eq`); it fails only for one that gives `argmem` the
right of `other` and some access `errnomem` does not have, such as
`memory(readwrite, errnomem: none)` (`enterR_of_rootedAt` then). -/
theorem enterR_of_rooted {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    (s : St) (h : rootsNeeded cfg fn site args = true)
    (hk : (fn.attrs.meet site).mem.rootKinds false = (fn.attrs.meet site).mem.argKinds := by rfl) :
    enterR cfg f fn site args s =
      (rootVals cfg fn site args s,
        { enterSt cfg f (fn.attrs.meet site) s with
          acts := rootAct cfg fn site args s :: s.acts, nextAct := s.nextAct + 1, tagged := true }) :=
  enterR_of_rootedAt s h (MemEffects.rootKinds_eq hk _)

/-- With no argument needing a root (an integer, a null pointer, …), entering is `enterSt`: no id is
taken, the arguments pass unchanged. -/
theorem enterR_of_unrooted {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} (s : St) (h : rootsNeeded cfg fn site args = false) :
    enterR cfg f fn site args s = (args, enterSt cfg f (fn.attrs.meet site) s) := by
  simp only [rootsNeeded] at h
  simp only [enterR, bindRootsSt, any_needsRoot_rootKinds h, Bool.false_eq_true, ite_false]

/-- **The state entered, rooted or not**: `enterSt` with the arguments unchanged, or, with the
shadows `ps` of some arguments' roots, the top activation of the attributes with the id
`s.nextAct`, the next id `s.nextAct + 1` and the root flag set. -/
theorem enterR_cases (cfg : SemCfg) (f : FnId) (fn : Func) (site : FnAttrs) (args : List Val)
    (s : St) :
    enterR cfg f fn site args s = (args, enterSt cfg f (fn.attrs.meet site) s) ∨
      ∃ vs ps, enterR cfg f fn site args s =
        (vs, { enterSt cfg f (fn.attrs.meet site) s with
          acts := { (fn.attrs.meet site).act s.mem.blocks.size with id := s.nextAct, params := ps } ::
            s.acts, nextAct := s.nextAct + 1, tagged := true }) := by
  unfold enterR bindRootsSt
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

@[simp] theorem enterR_mem (cfg : SemCfg) (f : FnId) (fn : Func) (site : FnAttrs) (args : List Val)
    (s : St) : (enterR cfg f fn site args s).2.mem = pushMem cfg f s.mem :=
  bindRootsSt_mem ..

@[simp] theorem enterR_active (cfg : SemCfg) (f : FnId) (fn : Func) (site : FnAttrs)
    (args : List Val) (s : St) : (enterR cfg f fn site args s).2.active = f :: s.active := by
  rcases enterR_cases cfg f fn site args s with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl

theorem enterR_acts_tail (cfg : SemCfg) (f : FnId) (fn : Func) (site : FnAttrs) (args : List Val)
    (s : St) : (enterR cfg f fn site args s).2.acts.tail = s.acts := by
  rcases enterR_cases cfg f fn site args s with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl

@[simp] theorem rootAct_id (cfg : SemCfg) (fn : Func) (site : FnAttrs) (args : List Val) (s : St) :
    (rootAct cfg fn site args s).id = s.nextAct := rfl

@[simp] theorem rootAct_mem (cfg : SemCfg) (fn : Func) (site : FnAttrs) (args : List Val) (s : St) :
    (rootAct cfg fn site args s).mem = ((fn.attrs.meet site).act s.mem.blocks.size).mem := rfl

@[simp] theorem rootAct_argmem (cfg : SemCfg) (fn : Func) (site : FnAttrs) (args : List Val)
    (s : St) :
    (rootAct cfg fn site args s).argmem = ((fn.attrs.meet site).act s.mem.blocks.size).argmem := rfl

@[simp] theorem rootAct_written (cfg : SemCfg) (fn : Func) (site : FnAttrs) (args : List Val)
    (s : St) : (rootAct cfg fn site args s).written = [] := rfl

open Lean Parser Tactic in
/-- **The entry with roots of a literal function on literal arguments**, by `simp`: whether some
argument gets a root (`rootsNeeded`), the arguments the body receives (`rootVals`), the entered
activation and what it lets through (`rootAct`, `Act.passesArg`, `Act.admitsArg`,
`Act.marksArg`), on the attributes of a literal module. `root_simp [h, …]` adds facts, such as a
pointer's block not being the null block and the roots the caller's pointer carries. -/
syntax "root_simp" (" [" withoutPosition(term,*) "]")? : tactic

open Lean in
macro_rules
  | `(tactic| root_simp $[[$ts,*]]?) => do
    let given : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ←
      ((ts.map (·.getElems)).getD #[]).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    let entry : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[
      ← `(Lean.Parser.Tactic.simpLemma| rootsNeeded), ← `(Lean.Parser.Tactic.simpLemma| rootVals),
      ← `(Lean.Parser.Tactic.simpLemma| rootAct), ← `(Lean.Parser.Tactic.simpLemma| argPairs),
      ← `(Lean.Parser.Tactic.simpLemma| rootArgs), ← `(Lean.Parser.Tactic.simpLemma| needsRoot_ptr),
      ← `(Lean.Parser.Tactic.simpLemma| needsRoot_int),
      ← `(Lean.Parser.Tactic.simpLemma| Captures.keep),
      ← `(Lean.Parser.Tactic.simpLemma| FnAttrs.meet_default),
      ← `(Lean.Parser.Tactic.simpLemma| FnAttrs.act),
      ← `(Lean.Parser.Tactic.simpLemma| MemEffects.uniform?),
      ← `(Lean.Parser.Tactic.simpLemma| Act.passesArg),
      ← `(Lean.Parser.Tactic.simpLemma| Act.admitsArg),
      ← `(Lean.Parser.Tactic.simpLemma| Act.marksArg),
      ← `(Lean.Parser.Tactic.simpLemma| Access.allows),
      ← `(Lean.Parser.Tactic.simpLemma| Act.tracksWrites),
      ← `(Lean.Parser.Tactic.simpLemma| ParamAttrs.rooted)]
    `(tactic| simp [$(given ++ entry),*])

/-! ### Inside a call entered with roots, and its exit -/

/-- **What a call leaves of its caller's state besides the blocks and their contents**: the frames,
the activations, the active functions and the stack usage (`Mem.used`, which the frame pop restores
from the frame's `usedAt`, `popFrame_used`) are the caller's again, and the root flag (`tagged`)
only grows: a callee whose parameters carry roots (`bindRoots`) sets it. Nothing is said of the next
activation id (neither does `St.Kept`, which lets it drop; `St.StackKept` adds that it only grows)
nor of the stack's high-water mark (`Mem.peak`). The blocks and contents are what the callee left:
its contract says it (`St.WritesOnly`, `St.KeptR`).

Activations equal: an activation of an outer caller that tracks its writes (`Act.tracksWrites`,
`Act.noteWrite`) and does not exempt the block would record the callee's writes, so contracts stated
with it are for callers whose activations note none of the callee's writes: any caller of a callee
that writes nothing (a read notes nothing), a caller that tracks no write (`StG.untaggedFree`, or
`StG.CallerPasses q true` for the callee's writes through `q`), or one whose own `alloca` the callee
writes (`Act.exempt`). A writing callee under a caller that tracks those writes is out of reach
(docs: limits, "Open gaps of the program logic"). The one definition of the global part that
`St.StackKept`, `St.KeptR` and the modifies clauses (`Spec/Modifies.lean`) share. -/
structure St.GlobKept (s₀ s : St) : Prop where
  frames : s.mem.frames = s₀.mem.frames
  acts : s.acts = s₀.acts
  active : s.active = s₀.active
  tagged : s₀.tagged = true → s.tagged = true
  used : s.mem.used = s₀.mem.used
  /-- The running thread's `errno` object (`Addrs.errno`): no step of a body changes the address
  table, and the activations judge accesses to that block under `errnomem` (`StG.errnoAt`). -/
  errno : s.addrs.errno = s₀.addrs.errno

namespace St.GlobKept

theorem refl (s : St) : St.GlobKept s s := ⟨rfl, rfl, rfl, id, rfl, rfl⟩

theorem trans {s₁ s₂ s₃ : St} (h₁ : St.GlobKept s₁ s₂) (h₂ : St.GlobKept s₂ s₃) :
    St.GlobKept s₁ s₃ :=
  ⟨h₂.frames.trans h₁.frames, h₂.acts.trans h₁.acts, h₂.active.trans h₁.active,
    fun h => h₂.tagged (h₁.tagged h), h₂.used.trans h₁.used, h₂.errno.trans h₁.errno⟩

theorem untaggedFree {s₀ s : St} (h : St.GlobKept s₀ s) : s.untaggedFree = s₀.untaggedFree := by
  simp only [StG.untaggedFree, h.acts]

theorem activeOK {m : Module} {s₀ s : St} (h : St.GlobKept s₀ s) (ha : activeOK m s₀) :
    activeOK m s := fun g hg => ha g (h.active ▸ hg)

/-- `St.Kept` (the state but for memory equal) keeps the global part. -/
theorem of_kept {s₀ s : St} (h : St.Kept s₀ s) : St.GlobKept s₀ s :=
  ⟨h.frames, h.acts, h.active, fun ht => h.tagged ▸ ht, h.used, h.errno⟩

end St.GlobKept

/-- **The caller's global part, seen from inside a call**: one frame, one activation and one active
function above the caller's, the root flag only grown, the new frame recording the caller's stack
usage at its push (`usedAt`, which the pop restores, `popFrame_used`). The global part of the states
inside a call (`InCallR`, and `InCallW` of the modifies clauses); popping the frame gives
`St.GlobKept` (`St.GlobAbove.exit`). -/
structure St.GlobAbove (s₀ s : St) : Prop where
  frames : s.mem.frames.tail = s₀.mem.frames
  acts : s.acts.tail = s₀.acts
  active : s.active.tail = s₀.active
  tagged : s₀.tagged = true → s.tagged = true
  usedAt : s.mem.frames.head?.map (·.usedAt) = some s₀.mem.used
  /-- The running thread's `errno` object, as in `St.GlobKept`. -/
  errno : s.addrs.errno = s₀.addrs.errno

namespace St.GlobAbove

/-- A call inside the call that keeps the global part keeps the state inside the call. -/
theorem kept {s₀ s s' : St} (h : St.GlobAbove s₀ s) (hk : St.GlobKept s s') : St.GlobAbove s₀ s' :=
  ⟨hk.frames ▸ h.frames, hk.acts ▸ h.acts, hk.active ▸ h.active, fun h0 => hk.tagged (h.tagged h0),
    hk.frames ▸ h.usedAt, hk.errno.trans h.errno⟩

/-- **The `ret`** (`leave`): popping the frame (`Mem.popFrame`; the activation and the function
leave `St.acts` and `St.active`) gives the caller its global part back. -/
theorem exit {s₀ s : St} {m : Mem} (h : St.GlobAbove s₀ s) (hp : s.mem.popFrame = .ok m) :
    St.GlobKept s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) :=
  ⟨(Logic.popFrame_frames hp).trans h.frames, h.acts, h.active, h.tagged,
    Option.some.inj ((popFrame_used hp).symm.trans h.usedAt), h.errno⟩

end St.GlobAbove

/-- **What a call leaves of its caller's stack**: the global part (`St.GlobKept`: frames,
activations, active functions and stack usage the caller's again, roots only grown), and activation
ids only taken (`nextAct` only grows, so ids stay fresh, `StG.IdsBelow`): the relation of a callee
entered with roots, which takes an id. -/
structure St.StackKept (s₀ s : St) : Prop extends St.GlobKept s₀ s where
  nextAct : s₀.nextAct ≤ s.nextAct

theorem St.StackKept.refl (s : St) : St.StackKept s s := ⟨.refl s, Nat.le_refl _⟩

theorem St.StackKept.trans {s₁ s₂ s₃ : St} (h₁ : St.StackKept s₁ s₂) (h₂ : St.StackKept s₂ s₃) :
    St.StackKept s₁ s₃ :=
  ⟨h₁.toGlobKept.trans h₂.toGlobKept, Nat.le_trans h₁.nextAct h₂.nextAct⟩

/-- **What a call entered with roots that allocates, frees and writes nothing leaves**: the
caller's stack (`St.StackKept`: the next activation id only grows, which `St.Kept` does not say)
and its blocks and contents (`St.Kept` without the root flag's equality, which entering with roots
breaks: it sets the flag).

**Not for a reader that escapes a caller block.** The blocks are equal, escape flag included, so a
callee that runs `ptrtoint` on a caller pointer (Clang `-O1`'s pointer difference `e - b` in a
`memory(argmem: read)` function) or makes an external call (which marks the blocks the environment
can name escaped, `Addrs.named`) does not meet it. Such a reader is stated with the modifies clause
of the empty write set,
`St.WritesOnlyR []` (`Spec/Modifies.lean`: metadata kept up to the escape flag, every byte kept),
which every `St.KeptR` contract also gives (`St.KeptR.writesOnlyR`): its body keeps `InCallKept`
up to the escape, then `InCallWR f []` (`InCallKept.inCallWR`, `InCallWR.expose`), and exits by
`InCallWR.exit`. Its callers keep their facts by the frame lemmas (`IntArr.writesOnly` with
`WSet.Avoids.nil`) and `StG.CallerPasses.writesOnlyR`. `St.KeptR` stays the stronger relation of the
readers that do not escape, whose callers use the equalities directly (`IntArr.congr`,
`St.KeptR.kind`). -/
structure St.KeptR (s₀ s : St) : Prop extends St.StackKept s₀ s where
  blocks : s.mem.blocks = s₀.mem.blocks
  contents : s.mem.contents = s₀.mem.contents

/-- The activation ids are fresh: every live activation's id is below `nextAct`, which is not `0`
(`St.nextAct` starts at `1`). It holds at the program's start (`StG.IdsBelow.of_acts_nil`: no
activation), entering with roots keeps it (`StG.IdsBelow.enterR`), and so does a call that keeps
the stack (`StG.IdsBelow.stackKept`; a contract stated with `St.Kept` alone does not say it, as it
lets `nextAct` drop). A rooted body needs it of its caller: the new root `arg s.nextAct i keep` is
then based on no outer activation's parameter. -/
def StG.IdsBelow (s : StG Mem) : Prop := 0 < s.nextAct ∧ ∀ b ∈ s.acts, b.id < s.nextAct

/-- **A state without activation** whose next id is not `0`: the program's start, `St.init`
(`Sem/Exec.lean`, where `runSetup` begins: no activation, `nextAct = 1`), for which
`StG.IdsBelow.of_acts_nil rfl Nat.one_pos` proves `StG.IdsBelow St.init`
(`LLVM2Lean/Tests/IR/Logic/Entry.lean`; the logic does not import the executable driver). -/
theorem StG.IdsBelow.of_acts_nil {s : St} (h : s.acts = []) (hn : 0 < s.nextAct) : s.IdsBelow :=
  ⟨hn, fun b hb => by rw [h] at hb; cases hb⟩

theorem StG.IdsBelow.stackKept {s₀ s : St} (h : s₀.IdsBelow) (hk : St.StackKept s₀ s) :
    s.IdsBelow :=
  ⟨Nat.lt_of_lt_of_le h.1 hk.nextAct, fun b hb =>
    Nat.lt_of_lt_of_le (h.2 b (hk.acts ▸ hb)) hk.nextAct⟩

/-- The new top activation's id is fresh: no outer activation has it. -/
theorem StG.IdsBelow.rootAct_ne {s : St} (h : s.IdsBelow) (cfg : SemCfg) (fn : Func)
    (site : FnAttrs) (args : List Val) :
    (rootAct cfg fn site args s).id ≠ 0 ∧ ∀ b ∈ s.acts, b.id ≠ (rootAct cfg fn site args s).id :=
  ⟨Nat.pos_iff_ne_zero.mp h.1, fun b hb => Nat.ne_of_lt (h.2 b hb)⟩

/-- **Inside a call of `f` from `s₀` entered with roots**: one frame, one activation and one active
function above the caller's (`St.GlobAbove`), the active one `f`, roots and ids only grown. The
memory and the top activation (its writes, `Act.written`) are the body's: its cut map says them. -/
structure InCallR (f : FnId) (s₀ s : St) : Prop extends St.GlobAbove s₀ s where
  top : s.active.head? = some f
  nextAct : s₀.nextAct ≤ s.nextAct

/-- The active functions inside the call: `f` above the caller's. -/
theorem InCallR.active_eq {f : FnId} {s₀ s : St} (h : InCallR f s₀ s) :
    s.active = f :: s₀.active := by
  have ht := h.top
  have ha := h.active
  revert ht ha
  cases s.active <;> simp_all

theorem InCallR.enter (cfg : SemCfg) (f : FnId) (fn : Func) (site : FnAttrs) (args : List Val)
    (s₀ : St) : InCallR f s₀ (enterR cfg f fn site args s₀).2 := by
  rcases enterR_cases cfg f fn site args s₀ with h | ⟨_, _, h⟩ <;> rw [h]
  · exact ⟨⟨rfl, rfl, rfl, id, rfl, rfl⟩, rfl, Nat.le_refl _⟩
  · exact ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, Nat.le_succ _⟩

/-- A call that keeps the stack keeps the caller inside its own call. -/
theorem InCallR.kept {f : FnId} {s₀ s s' : St} (h : InCallR f s₀ s) (hk : St.StackKept s s') :
    InCallR f s₀ s' :=
  ⟨h.toGlobAbove.kept hk.toGlobKept, hk.active ▸ h.top, Nat.le_trans h.nextAct hk.nextAct⟩

/-- A call that keeps the state (`St.Kept`, an old-style contract) keeps the caller inside its own
call, given that the next activation id did not drop (`hn`: `St.Kept` does not say it, so its user
supplies it; `St.StackKept` contracts do, `InCallR.kept`). -/
theorem InCallR.keptOld {f : FnId} {s₀ s s' : St} (h : InCallR f s₀ s) (hk : St.Kept s s')
    (hn : s.nextAct ≤ s'.nextAct) : InCallR f s₀ s' :=
  h.kept ⟨.of_kept hk, hn⟩

/-- **The `ret` of a call entered with roots** (`leave`): popping the frame (`Mem.popFrame`; the
activation and `f` leave `St.acts` and `St.active`) gives the caller its stack back
(`St.StackKept`), with the memory the body left, popped. -/
theorem InCallR.exit {f : FnId} {s₀ s : St} {m : Mem} (h : InCallR f s₀ s)
    (hp : s.mem.popFrame = .ok m) :
    St.StackKept s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) :=
  ⟨h.toGlobAbove.exit hp, h.nextAct⟩

/-- **The `ret` of a call entered with roots whose frame owns no block**: the caller's blocks and
contents are those the body left (`popFrame_of_empty`). With a body that wrote and freed nothing,
`St.KeptR`. -/
theorem InCallR.exit_kept {f : FnId} {s₀ s : St} {m : Mem} (h : InCallR f s₀ s)
    (ht : TopFrameEmpty s.mem) (hp : s.mem.popFrame = .ok m) (hb : s.mem.blocks = s₀.mem.blocks)
    (hc : s.mem.contents = s₀.mem.contents) :
    St.KeptR s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) := by
  obtain ⟨hb', hc'⟩ := popFrame_of_empty ht hp
  exact { h.exit hp with blocks := hb'.trans hb, contents := hc'.trans hc }

/-- **Inside a call of `f` from `s₀` entered with roots, before any write, allocation or free**:
inside the call (`InCallR`), the new frame owning no block, the caller's blocks and contents as they
were. A body that only reads keeps it to its `ret`, which gives the caller `St.KeptR`
(`InCallKept.exit`); a call that keeps the state keeps it (`InCallKept.keptR`). A body that escapes
a caller block (`ptrtoint`, `StG.expose`) leaves it there for `InCallWR f []`
(`InCallKept.inCallWR`, `Spec/Modifies.lean`), which admits the escape: see `St.KeptR`. -/
structure InCallKept (f : FnId) (s₀ s : St) : Prop where
  inCall : InCallR f s₀ s
  frame : TopFrameEmpty s.mem
  blocks : s.mem.blocks = s₀.mem.blocks
  contents : s.mem.contents = s₀.mem.contents

/-- The `ret` (`InCallR.exit_kept`): the caller's stack, blocks and contents back. -/
theorem InCallKept.exit {f : FnId} {s₀ s : St} {m : Mem} (h : InCallKept f s₀ s)
    (hp : s.mem.popFrame = .ok m) :
    St.KeptR s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) :=
  h.inCall.exit_kept h.frame hp h.blocks h.contents

/-- A callee that keeps the state (`St.KeptR`) keeps its caller inside its call. -/
theorem InCallKept.keptR {f : FnId} {s₀ s s' : St} (h : InCallKept f s₀ s) (hk : St.KeptR s s') :
    InCallKept f s₀ s' :=
  ⟨h.inCall.kept hk.toStackKept, h.frame.of_frames hk.frames, hk.blocks.trans h.blocks,
    hk.contents.trans h.contents⟩

/-- **The facts of the state a function is entered in with roots** (`enterR_of_rooted`) that a body
proof starts from: inside the call (`InCallR`), the new frame empty, the top activation exactly
`rootAct` above the caller's, the root flag set, one id taken, and the caller's blocks with their
metadata (entering pushes a frame and makes no block; the exemptions of `StG.passesPtr` read the
blocks' kinds, `EnteredR.meta_eq`). -/
structure EnteredR (cfg : SemCfg) (f : FnId) (fn : Func) (site : FnAttrs) (args : List Val)
    (s₀ s : St) : Prop where
  inCall : InCallR f s₀ s
  frame : TopFrameEmpty s.mem
  acts : s.acts = rootAct cfg fn site args s₀ :: s₀.acts
  tagged : s.tagged = true
  nextAct : s.nextAct = s₀.nextAct + 1
  meta_eq : ∀ b, s.mem.meta? b = s₀.mem.meta? b
  /-- Entering keeps the address table, the `errno` object's included. -/
  addrs : s.addrs = s₀.addrs

theorem EnteredR.enter {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    (s₀ : St) (h : rootsNeeded cfg fn site args = true)
    (hk : (fn.attrs.meet site).mem.rootKinds false = (fn.attrs.meet site).mem.argKinds := by rfl) :
    EnteredR cfg f fn site args s₀ (enterR cfg f fn site args s₀).2 := by
  have hi := InCallR.enter cfg f fn site args s₀
  have ht : TopFrameEmpty (enterR cfg f fn site args s₀).2.mem := by
    rw [enterR_mem]; exact enterSt_topFrameEmpty cfg f (fn.attrs.meet site) s₀
  rw [enterR_of_rooted s₀ h hk] at hi ht ⊢
  exact ⟨hi, ht, rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- **What the specs of accesses through a rooted pointer consume** (`Spec/Mem.lean`), at the entry
of a body entered with roots from a caller `s₀` whose activations restrict no unbased access
(`StG.untaggedFree`) and whose ids are fresh (`StG.IdsBelow`): the top activation `a = rootAct …`
above the caller's, its id not `0` and no outer activation's, the outer activations restricting
nothing, and the root flag set. -/
theorem EnteredR.top {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    {s₀ s : St} (h : EnteredR cfg f fn site args s₀ s) (hfree : s₀.untaggedFree = true)
    (hids : s₀.IdsBelow) :
    s.acts = rootAct cfg fn site args s₀ :: s₀.acts ∧ (rootAct cfg fn site args s₀).id ≠ 0 ∧
      (s.setActs s₀.acts).untaggedFree = true ∧
      s₀.acts.all (·.id != (rootAct cfg fn site args s₀).id) = true ∧ s.tagged = true := by
  obtain ⟨h0, hne⟩ := hids.rootAct_ne cfg fn site args
  refine ⟨h.acts, h0, hfree, List.all_eq_true.mpr fun b hb => ?_, h.tagged⟩
  simpa using hne b hb

/-- **`ArgPass` at the entry of a body entered with roots** (`EnteredR`), from a caller whose
activations restrict no unbased access and whose ids are fresh (`EnteredR.top`): for the argument
rooted at parameter `i` (`arg s₀.nextAct i keep`) and an access the entered activation lets pass. -/
theorem ArgPass.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s)
    (hfree : s₀.untaggedFree = true) (hids : s₀.IdsBelow) {i : Nat} {w : Bool} {p : Ptr}
    {keep : Keep} (hp : p.tags = [.arg s₀.nextAct i keep])
    (hpa : (rootAct cfg fn site args s₀).passesArg i w = true) : ArgPass i w p s :=
  have ⟨hs, ha, hu, hid, _⟩ := he.top hfree hids
  ⟨_, _, keep, hs, by simpa using hp, ha, hu, hid, hpa⟩

/-- **`ArgNote` at the entry of a body entered with roots** (as `ArgPass.ofEntered`). -/
theorem ArgNote.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s)
    (hfree : s₀.untaggedFree = true) (hids : s₀.IdsBelow) {i : Nat} {p : Ptr}
    {keep : Keep} (hp : p.tags = [.arg s₀.nextAct i keep])
    (hpa : (rootAct cfg fn site args s₀).admitsArg i = true) : ArgNote i p s :=
  have ⟨hs, ha, hu, hid, ht⟩ := he.top hfree hids
  ⟨ht, _, _, keep, hs, by simpa using hp, ha, hu, hid, hpa⟩

/-- Entering with roots keeps the ids fresh. -/
theorem StG.IdsBelow.enterR {s : St} (h : s.IdsBelow) (cfg : SemCfg) (f : FnId) (fn : Func)
    (site : FnAttrs) (args : List Val) : (LLVM2Lean.IR.enterR cfg f fn site args s).2.IdsBelow := by
  rcases enterR_cases cfg f fn site args s with hr | ⟨_, _, hr⟩ <;> rw [hr]
  · refine ⟨h.1, fun b hb => ?_⟩
    simp only [enterSt_acts, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact h.1
    · exact h.2 b hb
  · refine ⟨Nat.succ_pos _, fun b hb => ?_⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.2 b hb)

/-- **An activation entered without a root keeps the ids fresh**: its id is `0` (`FnAttrs.act`), and
`nextAct` only grows (`InCallR.nextAct`): what a body entered by `Module.call_of_body_unrooted`
(`main`, `memory(none)`) gives a rooted callee (`StG.CallerPasses`). -/
theorem idsBelow_of_enter {s₀ s : St} {a : FnAttrs} {mark : Nat}
    (hs : s.acts = a.act mark :: s₀.acts) (hn : s₀.nextAct ≤ s.nextAct) (hids : s₀.IdsBelow) :
    s.IdsBelow := by
  refine ⟨Nat.lt_of_lt_of_le hids.1 hn, fun b hb => ?_⟩
  rw [hs] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.lt_of_lt_of_le hids.1 hn
  · exact Nat.lt_of_lt_of_le (hids.2 b hb) hn

/-! ### Contracts from bodies, with roots -/

/-- **A contract of a defined function whose arguments get roots, from its body** (default `-O1`),
with any `memory(...)`, `norecurse` functions and the rooted parameter attributes. The entry
conditions are on the caller's state (`NorecOK`, `ArgsOKr`, and room for the frame in `P`,
`RoomFor`); the body runs from every caller state `s₀` meeting `P`, in the arguments and the state
entering leaves there (`enterR`, exactly; `enterR_of_rooted` computes them). -/
theorem Module.call_of_body_argsR {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    {args : List Val} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) {P : SemM.Assn St Event} (hroom : RoomFor cfg f P)
    {Q : Ret → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (hP : ∀ o s h, P o s h → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args))
    (hbody : ∀ s₀, Triple (runBM (fnBody cfg m (Module.call cfg m) f fn)
        (0, (enterR cfg f fn site args s₀).1.toArray))
      (fun o s h => P o s₀ h ∧ s = (enterR cfg f fn site args s₀).2) Q E) :
    Triple (Module.call cfg m ⟨.fn f, args, tys, site⟩) P Q E := by
  rw [Module.call_fn cfg m hf args tys site]
  refine Triple.bind _ _ (fun ρ o s' h => ∃ s₀, P o s₀ h ∧ ρ = (enterR cfg f fn site args s₀).1.toArray ∧
      s' = (enterR cfg f fn site args s₀).2)
    ⟨fun o s h hp => (Spec.enterFnR hf hok _ E).le_wp o s h
      ⟨(hP o s h hp).1, (hP o s h hp).2, hroom.frameRoom hp, s, hp, rfl, rfl⟩⟩
    fun ρ => ⟨fun o s h ⟨s₀, hp, hρ, hs⟩ => hρ ▸ (hbody s₀).le_wp o s h ⟨hp, hs⟩⟩

/-- **A contract of a function whose arguments get no root**, in a module that may have
`norecurse` functions and under any `memory(...)` (default `-O1` on a function of integers, or a
pointer argument that is null), its body free to `alloca` (the facts below describe the entry only:
the new frame owns no block yet), with the entry conditions `entryOKr` and `NorecOK`. No argument
needs a root (`rootsNeeded` false), so entering is `enterSt`: the body runs in the arguments,
inside the call from `s₀` (`InCall`, the
root flag and the ids unchanged; `InCallR`, which survives calls of rooted callees, `St.StackKept`),
with the activation of the attributes on top; it exits through `InCall.exit` (`St.Kept`) or, after
rooted calls, `InCallR.exit`. The activation's `memory(...)` still restricts the body's accesses
(`StG.untaggedFree` fails for a `memory(...)` other than the default): `C` carries the caller's facts
for the body's effect specs. -/
theorem Module.call_of_body_unrooted {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    {args : List Val} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) {C : St → Prop} (hroom : RoomOn cfg f C)
    (hnr : rootsNeeded cfg fn site args = false) {A : Mem → Prop}
    (hA : ∀ mem, A mem → A (pushMem cfg f mem))
    (hargs : ∀ mem, A mem → ArgsOKr mem (argPairs fn.paramAttrs args))
    (s₀ : St) {Q : Ret → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (hbody : C s₀ → Triple (runBM (fnBody cfg m (Module.call cfg m) f fn) (0, args.toArray))
      (fun _ s _ => A s.mem ∧ TopFrameEmpty s.mem ∧ InCall s₀ s ∧ InCallR f s₀ s ∧
        s.acts = (fn.attrs.meet site).act s₀.mem.blocks.size :: s₀.acts) Q E) :
    Triple (Module.call cfg m ⟨.fn f, args, tys, site⟩)
      (fun _ s _ => s = s₀ ∧ NorecOK m f s ∧ C s ∧ A s.mem) Q E := by
  refine Module.call_of_body_argsR hf hok (hroom.roomFor fun _ _ _ hs => hs.2.2.1)
    (fun _ s _ hs => ⟨hs.2.1, hargs _ hs.2.2.2⟩)
    fun s₁ => ⟨fun o s h ⟨⟨hs₁, _, hc, ha⟩, he⟩ => ?_⟩
  subst hs₁ he
  have hi := InCallR.enter cfg f fn site args s₁
  rw [enterR_of_unrooted s₁ hnr] at hi ⊢
  exact (hbody hc).le_wp o _ h ⟨hA _ ha, enterSt_topFrameEmpty .., InCall.enter .., hi, rfl⟩

/-- The old entry conditions imply the new ones: `entryOKp` (no `norecurse` anywhere, a
`memory(...)` that does not tell `argmem` apart, no `noalias` checked exactly) is a special case of
`entryOKr`. -/
theorem entryOKr_of_entryOKp {cfg : SemCfg} {m : Module} {fn : Func} {args : List Val}
    {site : FnAttrs} (h : entryOKp cfg m fn args site = true) : entryOKr cfg fn args site = true := by
  simp only [entryOKp, entryOKr, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hs, -⟩, hu⟩, hl⟩, -⟩, -⟩, hva⟩ := h
  simp [hs, hu, hl, hva]

/-! ### The end of an activation: `initializes` and `writeonly` -/

/-- **The memory `finalizeInit i` leaves** in state `s`: the top activation's shadow of parameter
`i`, if it has one, finalized (`ParamShadow.finalize`: the bytes of its `initializes` ranges that no
store based on the parameter marked become poison, unless the block was freed). A `writeonly`
parameter needs nothing at the end: its rule (reads before the activation's own writes are poison,
`Act.unreadAt`) lives in the activation's `written`, which the frame pop drops. -/
def finalizeMem (i : Nat) (s : St) : Mem :=
  match s.acts.head? with
  | some a =>
    match a.params.find? (·.idx == i) with
    | some pr => pr.finalize s.mem
    | none => s.mem
  | none => s.mem

/-- **No byte of a range left unmarked**, whatever the block's size (`ParamShadow.exitGaps`): the
return of shadow `pr` neither judges (`checkFinalize`) nor writes (`ParamShadow.finalize`), in any
memory (`ParamShadow.Quiet.quietIn`). -/
def ParamShadow.Quiet (pr : ParamShadow) : Prop := ∀ size, pr.exitGaps size = []

/-- **Shadow `pr`'s return neither judges nor writes in memory `mm`** (`checkFinalize`,
`ParamShadow.finalize`): its block has no record, or is freed (both do nothing there), or no byte
of a range that lies in the block is left unmarked (`ParamShadow.exitGaps` at the block's size).
Bytes of a range past the block are never marked (a store there is UB) and never poisoned. -/
def ParamShadow.QuietIn (pr : ParamShadow) (mm : Mem) : Prop :=
  ∀ k, mm.meta? pr.blk = some k → (k.live == .freed) = true ∨ pr.exitGaps k.size = []

/-- A shadow quiet whatever the block's size is quiet in every memory. -/
theorem ParamShadow.Quiet.quietIn {pr : ParamShadow} (h : pr.Quiet) (mm : Mem) : pr.QuietIn mm :=
  fun k _ => .inr (h k.size)

/-- A shadow whose block has no record is quiet. -/
theorem ParamShadow.QuietIn.of_none {pr : ParamShadow} {mm : Mem} (h : mm.meta? pr.blk = none) :
    pr.QuietIn mm :=
  fun k hk => by rw [h] at hk; cases hk

/-- A shadow whose block is freed is quiet. -/
theorem ParamShadow.QuietIn.of_freed {pr : ParamShadow} {mm : Mem} {k : BlockMeta}
    (hk : mm.meta? pr.blk = some k) (hf : k.live = .freed) : pr.QuietIn mm :=
  fun k' hk' => by
    rw [hk] at hk'
    cases hk'
    exact .inl (by rw [hf]; rfl)

/-- **Parameter `i`'s return is quiet** in state `s`: every shadow of it in the top activation is,
in `s`'s memory (`ParamShadow.QuietIn`), so `finalizeInit i x` changes nothing and is never UB
(`Spec.finalizeInit`). The marks covering every range give it (`ParamShadow.quiet_of_covered`), as
do a freed block (`ParamShadow.QuietIn.of_freed`) and a block without a record. -/
def FinalizeQuiet (i : Nat) (s : St) : Prop :=
  ∀ a ∈ s.acts.head?, ∀ pr ∈ a.params, pr.idx = i → pr.QuietIn s.mem

/-- **A quiet shadow's return writes nothing** in memory `mm` (`ParamShadow.finalize` is the
identity there). -/
theorem ParamShadow.QuietIn.finalize {pr : ParamShadow} {mm : Mem} (h : pr.QuietIn mm) :
    pr.finalize mm = mm := by
  unfold ParamShadow.finalize
  split
  · rename_i k hm
    split
    · rfl
    · rename_i hf
      have hk := List.flatMap_eq_nil_iff.mp ((h k hm).resolve_left hf)
      refine foldl_of_fixed (fun r hr mm' => ?_) mm
      obtain ⟨st, len⟩ := r
      have hr' := List.flatMap_eq_nil_iff.mp (hk _ hr)
      refine foldl_of_fixed (fun on hon mm'' => ?_) mm'
      obtain ⟨o, n⟩ := on
      have hg := hr' _ hon
      dsimp only at hg ⊢
      rw [hg]
      rfl
  · rfl

/-- **A shadow quiet whatever the block's size writes nothing** (`ParamShadow.QuietIn.finalize`). -/
theorem ParamShadow.Quiet.finalize {pr : ParamShadow} (h : pr.Quiet) (mm : Mem) :
    pr.finalize mm = mm :=
  (h.quietIn mm).finalize

/-- **`initializes` at the return, every byte of every range marked**: the shadow is quiet
(`ParamShadow.Quiet`), as `ParamShadow.finalize_of_covered` writes nothing. Ranges that do not wrap
modulo `2^64`; `marked` sorted by start, as `ivInsert` keeps it (`IvSorted`). -/
theorem ParamShadow.quiet_of_covered {pr : ParamShadow}
    (hs : pr.marked.Pairwise (fun u v => u.1 ≤ v.1))
    (h : ∀ r ∈ pr.inits, r.1 + r.2 ≤ 2 ^ 64 ∧
      ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y pr.marked = true) : pr.Quiet := by
  intro size
  refine List.flatMap_eq_nil_iff.mpr fun r hr => ?_
  obtain ⟨st, len⟩ := r
  obtain ⟨h3, hc⟩ := h _ hr
  refine List.flatMap_eq_nil_iff.mpr fun on hon => ?_
  obtain ⟨o, n⟩ := on
  obtain ⟨g1, g2, -⟩ := mem_initializesRuns h3 hon
  simp only at hc g1 g2
  exact ivGaps_eq_nil hs (fun y h1 h2 => hc y (by omega) (by omega))

/-- **A quiet shadow's return judges nothing** (`checkFinalize`): no unmarked run, so no effect
check, whatever the state. -/
theorem checkFinalize_quiet {pr : ParamShadow} (h : pr.Quiet) (x : Option Val) :
    (checkFinalize pr x : M Unit) = pure () := by
  unfold checkFinalize
  split
  · refine SemM.ext fun o s => ?_
    rw [SemM.run_bind]
    show (T.ret [] (Except.ok s, s) >>= _) = _
    simp only [T.ret_bind, T.prepend_nil]
    split
    · split
      · rename_i k _
        rw [h k.size]
        simp only [List.isEmpty_nil, ↓reduceIte, ite_self]
      · rfl
    · rfl
  · rfl

/-- **A return quiet in the state's memory asks no limit** (`StG.exitAt` is `.write`): there is
nothing to write (`ParamShadow.QuietIn`), so the write that `finalizeInit` goes on to is the
identity. -/
theorem exitAt_quietIn {pr : ParamShadow} {s : St} (h : pr.QuietIn s.mem) (x : Option Val)
    {own : Bool} : s.exitAt pr x own = .write := by
  unfold StG.exitAt
  split
  · split
    · rename_i k hk
      rcases h k hk with hf | hg
      · simp [hf]
      · simp [hg]
    · rfl
  · rfl

/-- **A return quiet in the state's memory judges nothing** (`checkFinalize`): its block has no
record or is freed, or no unmarked run lies in it (`ParamShadow.QuietIn`). -/
theorem checkFinalize_run_quietIn {pr : ParamShadow} (x : Option Val) (o : Orc) {s : St}
    (h : pr.QuietIn s.mem) : (checkFinalize pr x : M Unit).run o s = .ret [] (.ok (), s) := by
  unfold checkFinalize
  split
  · rw [SemM.run_bind]
    show (T.ret [] (Except.ok s, s) >>= _) = _
    simp only [T.ret_bind, T.prepend_nil]
    split
    · split
      · rename_i k hk
        rcases h k hk with hf | hg
        · simp only [hf, ↓reduceIte]
          rfl
        · rw [hg]
          simp only [List.isEmpty_nil, ↓reduceIte, ite_self]
          rfl
      · rfl
    · rfl
  · rfl

/-- **`initializes` at a normal return** (`exitParams`; `LangRef c46feed:1885-1886`: the bytes not
marked "initialized" get an undef value, here poison), its effect check (`checkFinalize`) left out:
where the return is quiet (`FinalizeQuiet`: every byte of every range within the block marked, as
each out-parameter proof has it, or the block freed), it judges nothing and the memory is `finalizeMem i s`, which is `s.mem`
(`FinalizeQuiet.finalizeMem`). A return that poisons a byte is judged as a store through the
argument; the effect check's own specs then apply to `checkFinalize`. -/
@[spec] theorem Spec.finalizeInit (i : Nat) (x : Option Val) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.finalizeInit i x)
      (fun o s h => FinalizeQuiet i s ∧ Q () o (s.setMem (finalizeMem i s)) h) Q E :=
  ⟨fun o s h ⟨hz, hq⟩ => by
    unfold LLVM2Lean.IR.finalizeInit
    rw [M.wp_get_bind]
    unfold finalizeMem at hq
    cases hh : s.acts.head? with
    | none => simp only [hh] at hq ⊢; rw [M.wp_pure]; exact hq
    | some a =>
      cases hf : a.params.find? (·.idx == i) with
      | none => simp only [hh, hf] at hq ⊢; rw [M.wp_pure]; exact hq
      | some pr =>
        simp only [hh, hf] at hq ⊢
        have hQ := hz a (by simp [hh]) pr (List.mem_of_find?_eq_some hf)
          (by simpa using List.find?_some hf)
        rw [exitAt_quietIn hQ x]
        dsimp only
        rw [M.wp_bind_of_run (checkFinalize_run_quietIn x o hQ)]
        exact (M.wp_of_run (x := (memWrite fun mm => .ok (pr.finalize mm) : M Unit)) (o := o)
          (s := s) rfl Q E h).symm ▸ hq⟩

/-! ### The marks of an out-parameter's shadow, across its setter's stores

A setter of an `initializes` out-parameter (`mkpt(struct pt *p, int a, int b)`, Clang `-O1`:
`writeonly captures(none) initializes((0, 8))`) returns without writing (`finalizeMem i s = s.mem`)
when its stores marked the ranges (`ParamShadow.finalize_of_marked`). Its cut map therefore tracks
the shadow of the parameter (`StG.shadow?`), which each store through it marks
(`St.shadow?_markWriteVia`), under any caller that lets the write pass (`ArgMark`); the state
stays inside the call (`InCallWR.markWriteVia`, `Spec/Modifies.lean`). -/

/-- **The shadow of parameter `i` in the top activation**, if it has one: what `finalizeMem i`
finalizes (`finalizeMem_of_shadow?`). -/
def StG.shadow? (s : StG Mem) (i : Nat) : Option ParamShadow :=
  s.acts.head?.bind fun a => a.params.find? (·.idx == i)

@[simp] theorem St.shadow?_setMem (s : St) (m : Mem) (i : Nat) :
    (s.setMem m).shadow? i = s.shadow? i := rfl

theorem St.shadow?_of_acts {s : St} {a : Act} {rest : List Act} (hs : s.acts = a :: rest)
    (i : Nat) : s.shadow? i = a.params.find? (·.idx == i) := by
  simp [StG.shadow?, hs]

/-- **`finalizeMem` writes nothing when every shadow of parameter `i` in the top activation writes
nothing** (`ArgMarked.finalize`: the stores marked every `initializes` byte). -/
theorem finalizeMem_of_all {i : Nat} {s : St}
    (h : ∀ a ∈ s.acts.head?, ∀ pr ∈ a.params, pr.idx = i → pr.finalize s.mem = s.mem) :
    finalizeMem i s = s.mem := by
  unfold finalizeMem
  split
  · rename_i a ha
    split
    · rename_i pr hpr
      exact h a ha pr (List.mem_of_find?_eq_some hpr) (by simpa using List.find?_some hpr)
    · rfl
  · rfl

/-- **A quiet return writes nothing** (`FinalizeQuiet`). -/
theorem FinalizeQuiet.finalizeMem {i : Nat} {s : St} (h : FinalizeQuiet i s) :
    finalizeMem i s = s.mem :=
  finalizeMem_of_all fun a ha pr hpr hi => (h a ha pr hpr hi).finalize

/-- `finalizeMem` at the shadow `StG.shadow?` gives. -/
theorem finalizeMem_of_shadow? {i : Nat} {s : St} {pr : ParamShadow} (h : s.shadow? i = some pr) :
    finalizeMem i s = pr.finalize s.mem := by
  simp only [StG.shadow?] at h
  cases hh : s.acts.head? with
  | none => rw [hh] at h; cases h
  | some a =>
    rw [hh, Option.bind_some] at h
    simp only [finalizeMem, hh, h]

theorem ParamShadow.idx_markWrite (pr : ParamShadow) (aid : Nat) (T : List Root) (b : BlockId)
    (x n : Nat) : (pr.markWrite aid T b x n).idx = pr.idx := by
  unfold ParamShadow.markWrite; split <;> rfl

/-- **A store through an out-parameter's pointer marks its bytes in the parameter's shadow**
(`LangRef c46feed:1867-1886`: "If the byte is stored with a non-volatile, non-atomic write, mark it
as initialized"): under any caller that lets the write pass (`ArgMark`), a write of `n` bytes
through `q` (`p`'s roots, into the shadow's block, which exists) inserts `[q.off, q.off + n)` into
the shadow's marks (`ivInsert`), when the parameter has `initializes` ranges. -/
theorem St.shadow?_markWriteVia {s : St} {i : Nat} {p : Ptr} (h : ArgMark i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hk : (s.mem.meta? q.blk).isSome = true) {pr : ParamShadow} (hpr : s.shadow? i = some pr)
    (hpb : q.blk = pr.blk) (hin : pr.inits ≠ []) (n : Nat) :
    (s.markWriteVia ρ lvl n).shadow? i =
      some { pr with marked := ivInsert q.off.toNat (q.off.toNat + n) pr.marked } := by
  obtain ⟨-, a, rest, keep, T, hs, hp, -, -, -, -, -⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  rw [St.shadow?_of_acts hs] at hpr
  have hidx : pr.idx = i := by simpa using List.find?_some hpr
  have hnw : ∀ c : Act, (c.noteWrite Mem.since q.blk k q.off.toNat n).params = c.params := fun c => by
    unfold Act.noteWrite; split <;> rfl
  simp only [StG.markWriteVia, hρ, StG.markWriteAt, hk, StG.shadow?, St.acts_setActs, hs,
    List.map_cons, List.head?_cons, Option.bind_some, hnw, Act.markWrite, List.find?_map]
  have he : ((fun x => x.idx == i) ∘ ParamShadow.markWrite a.id q.tags q.blk q.off.toNat n) =
      (·.idx == i) := funext fun x => by simp [ParamShadow.idx_markWrite]
  rw [he, hpr, Option.map_some]
  congr 1
  have hc : (q.tags.any (Root.isArg a.id pr.idx) && q.blk == pr.blk && !pr.inits.isEmpty) =
      true := by
    simp [hq, hp, hidx, hpb, Root.isArg, hin]
  simp only [ParamShadow.markWrite, hc, ↓reduceIte]

/-! ### Entering from a caller whose activations restrict (nested `-O1` calls)

`EnteredR.top` asks the caller's activations to restrict nothing (`StG.untaggedFree`). An `-O1`
caller restricts: `twice(const int *a)` calling `sum(a, n)`, both `memory(argmem: read)`; `main`,
`memory(none)`, passing a constant array to `sum`; `local_sum`, `memory(none)`, passing its own
`alloca` to `fill` and `sum`. Its activation keeps judging every access its callee makes (docs:
attributes and operand bundles, "Limits on the callee"), through the roots its own pointer carries,
or exempts it (its own `alloca`s and its callees', constants read: `LangRef c46feed:2341-2344`,
`Act.exempt`). What suffices of the caller, for a rooted callee's accesses through its pointer
argument `q`, is that they pass the caller's activations (`StG.CallerPasses`): the callee's own
judgement adds a root of a fresh id, which the caller's activations do not see
(`Act.passesAt_cons_foreign`). A body carries that verdict in its cut map as `ArgPassR` (`ArgNoteR`
for a store its activation notes). -/

/-- A call that keeps the stack keeps the verdict on every access (`StG.passes` reads the
activations only). -/
theorem St.StackKept.passes {s₀ s : St} (h : St.StackKept s₀ s) (T : List Root) (w : Bool) :
    s.passes T w = s₀.passes T w := by
  simp only [StG.passes, h.acts]

theorem Root.below_mono {n n' : Nat} (h : n ≤ n') {r : Root} (hr : r.below n = true) :
    r.below n' = true := by
  cases r with
  | arg x i k =>
    simp only [Root.below, decide_eq_true_eq] at hr ⊢
    exact Nat.lt_of_lt_of_le hr h
  | inr lo hi => rfl
  | env => rfl
  | mask o g => rfl

/-- **What suffices of a rooted callee's caller state `s`** for the callee's accesses through the
pointer argument `q` (writes when `w`), for a caller whose activations may restrict. The ids are
fresh (`StG.IdsBelow`), `q`'s roots name taken ids only
(`Root.below`), and the caller's activations let the access through `q` pass (`StG.passesPtr`: by
their roots on `q`, their `argmem` right and shadow, by their right on other memory, or by exempting
`q`'s block, `LangRef c46feed:2341-2344`). An unattributed caller meets it with an untagged pointer
(`StG.CallerPasses.of_untaggedFree`); an `-O1` caller with its own parameter's pointer
(`StG.CallerPasses.ofEntered`, at any depth; `StG.CallerPasses.top` when the callers above it
restrict nothing), its own `alloca` (`StG.CallerPasses.stack`), a constant it lets be read
(`StG.CallerPasses.const`) or a global its right on other memory allows (`StG.CallerPasses.untagged`).
Calls keep it (`StG.CallerPasses.keptR`, `StG.CallerPasses.writesOnlyR`). -/
def StG.CallerPasses (q : Ptr) (w : Bool) (s : StG Mem) : Prop :=
  s.IdsBelow ∧ q.tags.all (Root.below s.nextAct) = true ∧ s.passesPtr q w = true

/-- `StG.CallerPasses` reads the ids, the activations and the kind of `q`'s block: a state that
keeps them (the same state with its frame hidden, `Mem.setFrameHidden`) keeps it. -/
theorem StG.CallerPasses.congr {s s' : St} {q : Ptr} {w : Bool} (h : s.CallerPasses q w)
    (he : s'.acts = s.acts) (hn : s'.nextAct = s.nextAct)
    (hk : (s'.mem.meta? q.blk).map (·.kind) = (s.mem.meta? q.blk).map (·.kind))
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    s'.CallerPasses q w := by
  obtain ⟨⟨h0, hb⟩, hr, hp⟩ := h
  refine ⟨⟨by rw [hn]; exact h0, fun b hb' => by rw [hn]; exact hb b (he ▸ hb')⟩,
    by rw [hn]; exact hr, ?_⟩
  rw [St.passesPtr_congr he hk _ hen]
  exact hp

theorem StG.CallerPasses.of_untaggedFree {s : St} {q : Ptr} (hu : s.untaggedFree = true)
    (hids : s.IdsBelow) (hq : q.tags = []) (w : Bool) (hen : s.errnoAt q.blk = false := by
        errno_free) :
    s.CallerPasses q w :=
  ⟨hids, by simp [hq],
    St.passesPtr_of_passes (by rw [hq]; exact St.passes_nil_of_untaggedFree hu w) hen⟩

/-- **An `-O1` caller passing its own parameter's pointer** (`q.tags = [arg b.id j k]`, `b` its
activation on top, the activations below restricting nothing): `StG.CallerPasses` when `b` lets the
access through its parameter (`Act.passesArg`). Under callers that restrict (`main` calling an
`-O1` `twice` calling `sum`), `StG.CallerPasses.ofEntered` from the body's entry. -/
theorem StG.CallerPasses.top {s : St} {b : Act} {rest : List Act} (hs : s.acts = b :: rest)
    (hids : s.IdsBelow) {q : Ptr} {j : Nat} {k : Keep} (hq : q.tags = [.arg b.id j k])
    (hb : b.id ≠ 0) (hu : (s.setActs rest).untaggedFree = true)
    (hid : rest.all (·.id != b.id) = true) {w : Bool} (hp : b.passesArg j w = true)
    (hen : s.errnoAt q.blk = false := by errno_free) : s.CallerPasses q w := by
  have hT : q.tags.all (Root.ofAct b.id) = true := by simp [hq, Root.ofAct]
  refine ⟨hids, ?_, St.passesPtr_of_passes (St.passes_top hs hT (Act.all_laxFor_of_ne hT
    (Act.all_lax_ne_of_untaggedFree hu hid)) (by rw [hq, Act.passes_arg hb]; exact hp)) hen⟩
  have := hids.2 b (hs ▸ List.mem_cons_self)
  simp [hq, Root.below, this]

/-- **An `-O1` caller passing its own `alloca`** (`local_sum(int n) { int buf[16]; fill(buf, 16,
n); return sum(buf, 16); }`, `memory(none)`): a pointer with no root to a stack block that each of
the caller's activations lets pass or exempts as made while it runs (`Act.passesStack`;
`Logic.alloca_stack` gives the block, the next id, and its kind). -/
theorem StG.CallerPasses.stack {s : St} {q : Ptr} (hids : s.IdsBelow) (hq : q.tags = [])
    {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) (hst : k.kind = .stack)
    (h : s.acts.all (Act.passesStack q.blk) = true) (w : Bool) (hen : s.errnoAt q.blk = false := by
        errno_free) :
    s.CallerPasses q w :=
  ⟨hids, by simp [hq], by rw [St.passesPtr_of_meta hk _ hen, hq]; exact St.passesAt_stack hst h w⟩

/-- **An `-O1` caller passing a constant to be read** (`main` passing `@__const.main.a` to `sum`
under `memory(none)`): a pointer with no root to a block of kind `const` (or `func`), which every
activation exempts for a read. -/
theorem StG.CallerPasses.const {s : St} {q : Ptr} (hids : s.IdsBelow) (hq : q.tags = [])
    {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) (hc : k.kind = .const ∨ k.kind = .func)
    (hna : s.acts.all (fun a => a.params.all (!·.noalias)) = true) (hen : s.errnoAt q.blk = false :=
        by errno_free) :
    s.CallerPasses q false :=
  ⟨hids, by simp [hq], by rw [St.passesPtr_of_meta hk _ hen, hq]; exact St.passesAt_const hc hna⟩

/-- **A caller passing a pointer with no root that each of its activations lets through by its
right on other memory** (`Act.passesNone`, which `rfl` closes on a literal activation): Clang
`-O1`'s `gsum`, `memory(read, argmem: none)`, passing the mutable global `@g_arr` to `sum`, where
the block is neither the caller's `alloca` (`.stack`) nor a constant (`.const`) and the caller's
activation restricts (`StG.untaggedFree` fails). -/
theorem StG.CallerPasses.untagged {s : St} {q : Ptr} (hids : s.IdsBelow) (hq : q.tags = [])
    {w : Bool} (h : s.acts.all (Act.passesNone w) = true) (hen : s.errnoAt q.blk = false := by
        errno_free) :
    s.CallerPasses q w :=
  ⟨hids, by simp [hq], St.passesPtr_of_passes (hen := hen) (by
    simp only [StG.passes, hq, List.all_nil, Bool.true_and]
    exact List.all_eq_true.mpr fun a ha => by
      rw [Act.passes_nil]; exact List.all_eq_true.mp h a ha)⟩

/-- **A call that keeps the stack and the kind of `q`'s block** (a callee that keeps the blocks,
`St.KeptR`: `StG.CallerPasses.keptR`, or their metadata up to the escape flag, `St.WritesOnlyR`:
`StG.CallerPasses.writesOnlyR`, `Spec/Modifies.lean`) keeps what the next callee needs of its
caller: `total2` calling `sum` twice, `local_sum` calling `fill` then `sum`. -/
theorem StG.CallerPasses.stackKept {s s' : St} {q : Ptr} {w : Bool} (h : s.CallerPasses q w)
    (hk : St.StackKept s s')
    (hm : (s'.mem.meta? q.blk).map (·.kind) = (s.mem.meta? q.blk).map (·.kind))
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    s'.CallerPasses q w :=
  ⟨h.1.stackKept hk, List.all_eq_true.mpr fun r hr =>
      Root.below_mono hk.nextAct (List.all_eq_true.mp h.2.1 r hr),
    (St.passesPtr_congr hk.acts hm w hen).trans h.2.2⟩

/-- A callee that keeps the blocks (`St.KeptR`) keeps their kinds, which `StG.passesPtr` reads. -/
theorem St.KeptR.kind {s₀ s : St} (h : St.KeptR s₀ s) (b : BlockId) :
    (s.mem.meta? b).map (·.kind) = (s₀.mem.meta? b).map (·.kind) := by
  simp only [Mem.meta?, h.blocks]

/-- **A call of a callee that keeps the state** (`St.KeptR`: `sum`, `second`) keeps what the next
callee needs of its caller. -/
theorem StG.CallerPasses.keptR {s s' : St} {q : Ptr} {w : Bool} (h : s.CallerPasses q w)
    (hk : St.KeptR s s') (hen : s'.addrs.errno = s.addrs.errno := by errno_free) : s'.CallerPasses q
        w :=
  h.stackKept hk.toStackKept (hk.kind q.blk) hen

/-- **The facts a body entered with roots from any caller with fresh ids gets** (`EnteredR.top`
without `StG.untaggedFree`): the top activation `rootAct` above the caller's, its id not `0` and no
outer activation's, the root flag set. -/
theorem EnteredR.fresh {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    {s₀ s : St} (h : EnteredR cfg f fn site args s₀ s) (hids : s₀.IdsBelow) :
    s.acts = rootAct cfg fn site args s₀ :: s₀.acts ∧
      (rootAct cfg fn site args s₀).id ≠ 0 ∧
      s₀.acts.all (·.id != (rootAct cfg fn site args s₀).id) = true ∧ s.tagged = true := by
  obtain ⟨h0, hne⟩ := hids.rootAct_ne cfg fn site args
  exact ⟨h.acts, h0, List.all_eq_true.mpr fun b hb => by simpa using hne b hb, h.tagged⟩

/-- Inside a body entered with roots, the ids are still fresh (its own is `s₀.nextAct`). -/
theorem EnteredR.idsBelow {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (h : EnteredR cfg f fn site args s₀ s)
    (hids : s₀.IdsBelow) : s.IdsBelow := by
  refine ⟨by rw [h.nextAct]; exact Nat.succ_pos _, fun b hb => ?_⟩
  rw [h.nextAct]
  rw [h.acts, List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hids.2 b hb)

/-- The roots of a pointer whose roots name taken ids only, pruned, name no fresh id. -/
theorem Ptr.pruneRoots_not_ofAct {q : Ptr} {n : Nat} (h : q.tags.all (Root.below n) = true)
    (acts : List Act) : (q.pruneRoots acts).tags.any (Root.ofAct n) = false :=
  List.any_eq_false.mpr fun r hr => by
    have hb := List.all_eq_true.mp h r (List.mem_filter.mp hr).1
    simp [Root.ofAct_eq_false_of_below hb]

/-- The caller's verdict on its pointer `q`, moved to the entered state: the body's argument `p`
has `q`'s block and its pruned roots, the activations below the new one are the caller's, the
blocks' metadata the caller's (`EnteredR.meta_eq`). -/
theorem EnteredR.outer {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) {q : Ptr} {w : Bool}
    (hq : s₀.passesPtr q w = true) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {p : Ptr}
    (hpb : p.blk = q.blk) :
    (s.setActs s₀.acts).passesPtr { p with tags := (q.pruneRoots acts).tags } w = true := by
  rw [St.passesPtr_congr (s := s₀) (s' := s.setActs s₀.acts)
      (q := { p with tags := (q.pruneRoots acts).tags }) rfl
      (by simp only [St.mem_setActs]; rw [he.meta_eq]) _ (congrArg (·.errno) he.addrs),
    St.passesPtr_of_blk_tags _ (q' := { p with tags := (q.pruneRoots acts).tags })
      (q := q.pruneRoots acts) hpb rfl]
  exact St.passesPtr_pruneRoots hq hacts

/-- **`ArgPassR` at the entry of a body entered with roots from any caller that lets the access
through its pointer `q` pass** (`StG.CallerPasses`): for the argument `p` the body receives at
parameter `i` (`q`'s block, `q`'s roots pruned over activations `acts` that include the caller's,
under `arg s₀.nextAct i keep`: `rootVals`) and an access the entered activation lets pass.
`ArgPass.ofEntered` is the unattributed caller's case. -/
theorem ArgPassR.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) {q : Ptr} {w : Bool}
    (hc : s₀.CallerPasses q w) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {i : Nat}
    {keep : Keep} {p : Ptr} (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags)
    (hpb : p.blk = q.blk) (hpa : (rootAct cfg fn site args s₀).passesArg i w = true) :
    ArgPassR i w p s := by
  obtain ⟨hs, h0, hfresh, -⟩ := he.fresh hc.1
  exact ⟨_, _, keep, (q.pruneRoots acts).tags, hs, by rw [rootAct_id]; exact hpt, h0,
    by rw [rootAct_id]; exact Ptr.pruneRoots_not_ofAct hc.2.1 acts, hfresh, hpa,
    he.outer hc.2.2 hacts hpb⟩

/-- **A rooted caller passes its own parameter's pointer on, at any depth** (an `-O1` `twice`
calling `sum`, `add_then_sum` calling `add_all`, under callers that restrict): in a body entered
with roots from a caller whose activations let the access through `q` pass (`StG.CallerPasses q w`),
the pointer `p` the body received (`q`'s block, `q`'s roots pruned, under the new root
`arg s₀.nextAct i keep`: `rootVals`) meets `StG.CallerPasses p w` when the entered activation lets
the access through its parameter `i` pass (`Act.passesArg`): the ids stay fresh
(`EnteredR.idsBelow`), `p`'s roots name taken ids, and the access passes (`ArgPassR.ofEntered`).
`StG.CallerPasses.top` is the case where the body's own callers restrict nothing. -/
theorem StG.CallerPasses.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) {q : Ptr} {w : Bool}
    (hc : s₀.CallerPasses q w) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {i : Nat}
    {keep : Keep} {p : Ptr} (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags)
    (hpb : p.blk = q.blk) (hpa : (rootAct cfg fn site args s₀).passesArg i w = true) :
    s.CallerPasses p w := by
  refine ⟨he.idsBelow hc.1, List.all_eq_true.mpr fun r hr => ?_,
    (ArgPassR.ofEntered he hc hacts hpt hpb hpa).passesPtr rfl rfl⟩
  rw [hpt, List.mem_cons] at hr
  rw [he.nextAct]
  rcases hr with rfl | hr
  · simp [Root.below]
  · exact Root.below_mono (Nat.le_succ _)
      (List.all_eq_true.mp hc.2.1 r (List.mem_filter.mp hr).1)

/-- **`ArgNoteR` at the entry of a body entered with roots from any caller that lets a write
through its pointer `q` pass** (`StG.CallerPasses q true`: `reset`, `memory(argmem: readwrite)`,
passing its own parameter's pointer to `fill`; `local_sum` passing its own `alloca`): for a
`writeonly` parameter `i` the entered activation notes the write through (`Act.admitsArg`). -/
theorem ArgNoteR.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) {q : Ptr}
    (hc : s₀.CallerPasses q true) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {i : Nat}
    {keep : Keep} {p : Ptr} (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags)
    (hpb : p.blk = q.blk) (hpa : (rootAct cfg fn site args s₀).admitsArg i = true) :
    ArgNoteR i p s := by
  obtain ⟨hs, h0, hfresh, ht⟩ := he.fresh hc.1
  exact ⟨ht, _, _, keep, (q.pruneRoots acts).tags, hs, by rw [rootAct_id]; exact hpt, h0,
    by rw [rootAct_id]; exact Ptr.pruneRoots_not_ofAct hc.2.1 acts, hfresh, hpa,
    he.outer hc.2.2 hacts hpb⟩

/-- **`ArgNA` at the entry of a body entered with roots under the exact `noalias` check**
(`SemCfg.exact`), from any caller whose activations let the access through its pointer `q` pass
(`StG.CallerPasses`): for the argument `p` the body receives at parameter `i` (as
`ArgPassR.ofEntered`) and an access the entered activation admits through that parameter, its
`noalias` ledgers included (`Act.admitsArgNA`: at entry every ledger is empty, so `root_simp
[Act.admitsArgNA, naWithin, …]` with the blocks' inequalities decides it). The access specs
`Spec.checkInstEffect_load_na` and `_store_na` consume it (`ArgNA.effectNA`). -/
theorem ArgNA.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) {q : Ptr} {w : Bool}
    (hc : s₀.CallerPasses q w) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {i : Nat}
    {keep : Keep} {p : Ptr} (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags)
    (hpb : p.blk = q.blk) (hpa : (rootAct cfg fn site args s₀).admitsArgNA i p.blk w = true) :
    ArgNA i w p s := by
  obtain ⟨hs, h0, hfresh, ht⟩ := he.fresh hc.1
  exact ⟨ht, _, _, keep, (q.pruneRoots acts).tags, hs, by rw [rootAct_id]; exact hpt, h0,
    by rw [rootAct_id]; exact Ptr.pruneRoots_not_ofAct hc.2.1 acts, hfresh, hpa,
    St.passesOnPtr_of_passesPtr (he.outer hc.2.2 hacts hpb)⟩

/-- **`ArgMark` at the entry of a body entered with roots from any caller that lets a write
through its pointer `q` pass** (`StG.CallerPasses q true`), for an out-parameter `i` (`initializes`,
possibly `writeonly`) the entered activation marks the write through (`Act.marksArg`). -/
theorem ArgMark.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) {q : Ptr}
    (hc : s₀.CallerPasses q true) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {i : Nat}
    {keep : Keep} {p : Ptr} (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags)
    (hpb : p.blk = q.blk) (hpa : (rootAct cfg fn site args s₀).marksArg i = true) :
    ArgMark i p s := by
  obtain ⟨hs, h0, hfresh, ht⟩ := he.fresh hc.1
  exact ⟨ht, _, _, keep, (q.pruneRoots acts).tags, hs, by rw [rootAct_id]; exact hpt, h0,
    by rw [rootAct_id]; exact Ptr.pruneRoots_not_ofAct hc.2.1 acts, hfresh, hpa,
    he.outer hc.2.2 hacts hpb⟩

/-- **An access through parameter `i`'s pointer inside a body entered from a restricting caller**:
the caller's pointer was `q`, whose access passes the caller (`StG.CallerPasses`); the body's pointer
carries `q`'s roots, pruned (`Ptr.pruneRoots` over activations `acts` that include the caller's),
under its own root `arg s₀.nextAct i keep`. The access passes the body's state when the callee's
activation lets it through its parameter (`Act.passesArg`). With `EffectOK.of_passesPtr`, the VC of
`Spec.checkInstEffect_load_ok`; `ArgPassR.ofEntered` packs it for a cut map. -/
theorem EnteredR.passes {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    {s₀ s : St} (h : EnteredR cfg f fn site args s₀ s) {q : Ptr} {w : Bool}
    (hc : s₀.CallerPasses q w) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts)
    {i : Nat} {keep : Keep} (hp : (rootAct cfg fn site args s₀).passesArg i w = true) :
    s.passesPtr
      { q.pruneRoots acts with tags := .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags } w =
      true :=
  (ArgPassR.ofEntered (p := { q.pruneRoots acts with
    tags := .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags }) h hc hacts rfl rfl hp).passesPtr
    rfl rfl

/-- **A store through a `writeonly` parameter `i`'s pointer inside a body entered from a caller
that lets the write pass** (`fill` from `reset`): the entered
activation notes it (`Act.admitsArg`), the caller's do not. With `EffectNoted`'s definition, the
VC of `Spec.checkInstEffect_store_noted`; `ArgNoteR.ofEntered` packs it for a cut map. -/
theorem EnteredR.admits {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    {s₀ s : St} (h : EnteredR cfg f fn site args s₀ s) {q : Ptr} (hc : s₀.CallerPasses q true)
    {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {i : Nat} {keep : Keep}
    (hp : (rootAct cfg fn site args s₀).admitsArg i = true) :
    s.admitsWritePtr
      { q.pruneRoots acts with tags := .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags } =
      true := by
  obtain ⟨hs, h0, hfresh, -⟩ := h.fresh hc.1
  exact St.admitsWritePtr_enter (s₀ := s.setActs s₀.acts)
    (q := { q.pruneRoots acts with tags := (q.pruneRoots acts).tags }) hs
    (St.admitsWritePtr_of_passesPtr (h.outer hc.2.2 hacts rfl))
    (by rw [rootAct_id]; exact Ptr.pruneRoots_not_ofAct hc.2.1 acts) h0 hfresh hp rfl
    (by rw [rootAct_id]) rfl rfl

end LLVM2Lean.IR
