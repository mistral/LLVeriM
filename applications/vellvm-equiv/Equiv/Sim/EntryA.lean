import LLVM2Lean
import Equiv.Sim.LCfg

/-! # Entry at pointer-free arguments

LLVM2Lean's `entryOK` (`IR/Spec/Call.lean`) passes an argument only through `argOK`, which admits
integers alone. By-value aggregate and vector parameters need more: an argument with no
parameter attribute (`{}`) whose top level carries no pointer (`Val.ptrFreeTop`) passes
`checkAttrs` unchanged and needs no root (`needsRoot`), so the entry is as quiet as `entryOK`'s.

* `argOKa`, `entryOKa`: `argOK` and `entryOK` with that second case.
* `entryOKa_of_entryOK`: the weakening; glue keeps using `entryOK_F1`.
* `run_enterFn_norecA`: `L.run_enterFn_norec` under `entryOKa`.
* `entryOKa_F2`: the analogue of `L.entryOK_F1`, at pointer-free arguments.
-/

open LLVM2Lean FVM LLVM2Lean.IR Lean.Order

namespace Equiv.Sim.L

/-- A value with no pointer at the top level or among a vector's lanes: `checkAttrs {}`'s metadata
(`ValMd.applyPoison`) looks only there. -/
def Val.ptrFreeTop : Val → Bool
  | .ptr _ => false
  | .vec ls => ls.all fun l => !(l matches .ptr _)
  | _ => true

/-- `argOK`, or no attribute at a pointer-free value. -/
def argOKa (v : Val) (a : ParamAttrs) : Bool :=
  argOK v a || (a == {} && Val.ptrFreeTop v)

/-- `entryOK` with `argOKa` for `argOK`. -/
def entryOKa (m : Module) (fn : Func) (args : List Val) (site : FnAttrs) : Bool :=
  !site.norecurse && m.funcs.toList.all (fun g => !g.attrs.norecurse) &&
    (fn.attrs.meet site).unchecked.isNone &&
    args.length == fn.ty.params.length &&
    (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).all
      (fun p => argOKa p.1 p.2) &&
    !fn.ty.varargs

theorem entryOKa_of_entryOK {m : Module} {fn : Func} {args : List Val} {site : FnAttrs}
    (h : entryOK m fn args site = true) : entryOKa m fn args site = true := by
  simp only [entryOK, entryOKa, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨h1, fun x hx => by simp [argOKa, h2 x hx]⟩, h3⟩

section
variable {w : Who}

theorem applyLeaf_empty_int (n : Nat) (x : PVal n) :
    (ValMd.applyLeaf {} (.int n x) : M Val) = pure (.int n x) := by
  cases x <;> rfl

theorem mapM_applyLeaf_empty : ∀ ls : List Val, ls.all (fun l => !(l matches .ptr _)) = true →
    (ls.mapM (ValMd.applyLeaf {}) : M (List Val)) = pure ls
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hl : (ValMd.applyLeaf {} l : M Val) = pure l := by
      cases l with
      | int n x => exact applyLeaf_empty_int n x
      | ptr p => simp at h
      | _ => rfl
    simp [List.mapM_cons, hl, mapM_applyLeaf_empty ls h.2]

theorem checkAttrs_empty_ptrFree (what : String) {v : Val} (h : Val.ptrFreeTop v = true) :
    (checkAttrs what {} v : M Val) = pure v := by
  have hap : (ValMd.applyPoison { range := none, nonnull := false, align := none } v : M Val) =
      pure v := by
    cases v with
    | int n x => exact applyLeaf_empty_int n x
    | ptr p => simp [Val.ptrFreeTop] at h
    | vec ls =>
      simp only [ValMd.applyPoison]
      rw [show ({ range := none, nonnull := false, align := none } : ValMd) = {} from rfl,
        mapM_applyLeaf_empty ls h]
      rfl
    | _ => rfl
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp only [Option.map_none, Val.noFPClass_none, Bool.false_eq_true, ↓reduceIte]
  rw [show ({ range := none, nonnull := false, align := none } : ValMd) = {} from rfl] at hap
  simp [hap]

theorem checkAttrs_of_argOKa (what : String) {a : ParamAttrs} {v : Val} (h : argOKa v a = true) :
    (checkAttrs what a.forEntry v : M Val) = pure v := by
  simp only [argOKa, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨rfl, h⟩
  · exact checkAttrs_of_argOK what (argOK_forEntry h)
  · exact checkAttrs_empty_ptrFree what h

theorem mapM_checkAttrs_of_argOKa :
    ∀ (ps : List (Val × ParamAttrs)), ps.all (fun p => argOKa p.1 p.2) = true →
      (ps.mapM fun (v, a) => checkAttrs "parameter" a.forEntry v : M (List Val)) =
        pure (ps.map (·.1))
  | [], _ => rfl
  | (v, a) :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.mapM_cons, checkAttrs_of_argOKa _ h.1, mapM_checkAttrs_of_argOKa ps h.2]

end

theorem needsRoot_of_argOKa {cfg : SemCfg} {k : Bool} {v : Val} {a : ParamAttrs}
    (h : argOKa v a = true) : needsRoot cfg k v a = false := by
  simp only [argOKa, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨-, h⟩
  · exact needsRoot_of_argOK h
  · cases v <;> simp_all [Val.ptrFreeTop, needsRoot]

section
variable [Who]

/-- `enterFn_eq` under `entryOKa`. -/
theorem enterFn_eqA {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOKa m fn args site = true) :
    enterFn cfg m f args site =
      (enterActive m f >>= fun _ => pushAct (fn.attrs.meet site) >>= fun _ =>
        memWrite (·.pushFrameB cfg f) >>= fun _ => pure args.toArray) := by
  simp only [entryOKa, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsite, hm⟩, -⟩, hlen⟩, hargs⟩, hva⟩ := hok
  have hroots : bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args = pure args :=
    bindRoots_of_none fun x hx => needsRoot_of_argOKa (List.all_eq_true.mp hargs x hx)
  have hc : (args.length = fn.ty.params.length) ↔ True := iff_true_intro hlen
  simp only [enterFn, enterFn0, func?_of hf, pure_bind, hsite, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hc, mapM_checkAttrs_of_argOKa _ hargs, map_fst_zip_append, hroots, hva]
  simp [Env.jump]

variable {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {o : Orc}

/-- **Entering a defined function, at any depth**, under `entryOKa` (`L.run_enterFn_norec`). -/
theorem run_enterFn_norecA {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOKa m fn args site = true)
    {s : St} (ha : NorecOK m f s) (hr : FrameRoom cfg f s.mem) :
    (enterFn cfg m f args site).run o s =
      .ret [] (.ok args.toArray, enterSt cfg f (fn.attrs.meet site) s) := by
  have hun : (fn.attrs.meet site).unchecked = none := by
    simp only [entryOKa, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok; exact hok.1.1.1.2
  rw [enterFn_eqA hf hok]
  unfold enterActive pushAct
  simp only [hun, bind_assoc]
  rw [run_bind_ret (run_get o s)]
  simp only [forIn_norecOK _ ha, pure_bind]
  rw [run_bind_ret (run_modify _ o s), run_bind_ret (run_access_actMark _ o _),
    run_bind_ret (run_modify _ o _)]
  have hr' : FrameRoom cfg f (((s.setActive (f :: s.active)).setActs
      ((fn.attrs.meet site).act (s.setActive (f :: s.active)).mem.blocks.size ::
        (s.setActive (f :: s.active)).acts)).mem) := hr
  rw [run_pushFrameB_pure hr']
  rfl

/-- **A call of a defined function that returns**, under `entryOKa` (`L.run_call_ret`). -/
theorem run_call_retA {args : List Val} {tys : List Ty} (hf : m.funcs[f]? = some fn)
    (hok : entryOKa m fn args {} = true) {s s₂ : St}
    (ha : NorecOK m f s) (hr : FrameRoom cfg f s.mem) {l : List Event}
    {v : Val}
    (hbody : (runBM (fnBody cfg m (Module.call cfg m) f fn) (0, args.toArray)).run o
      (enterSt cfg f (fn.attrs.meet {}) s) = .ret l (.ok (.ret v), s₂)) :
    (Module.call cfg m ⟨.fn f, args, tys, {}⟩).run o s = .ret l (.ok (.ret v), s₂) := by
  rw [Module.call_fn cfg m hf, run_bind_ret (run_enterFn_norecA hf hok ha hr)]; exact hbody

omit [Who] in
/-- **Entry cannot fail at an F2 signature**: `L.entryOK_F1` at pointer-free arguments. -/
theorem entryOKa_F2 {args : List Val} {site : FnAttrs}
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true) (hsn : site.norecurse = false)
    (hsp : (fn.attrs.meet site).speculatable = false) (hlen : args.length = fn.ty.params.length)
    (hpf : ∀ v ∈ args, Val.ptrFreeTop v = true) (hpa : fn.paramAttrs.all (· == {}) = true)
    (hva : fn.ty.varargs = false) :
    entryOKa m fn args site = true := by
  have hz : ∀ p ∈ args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)),
      argOKa p.1 p.2 = true := by
    rintro ⟨v, a⟩ hp
    obtain ⟨hv, ha⟩ := List.of_mem_zip hp
    have : a = {} := by
      rcases List.mem_append.1 ha with ha | ha
      · simpa using List.all_eq_true.1 hpa a ha
      · exact List.eq_of_mem_replicate ha
    subst this
    simp [argOKa, hpf v hv]
  have hz' := List.all_eq_true.2 hz
  simp only [entryOKa, hsn, hnr, FnAttrs.unchecked, hsp, hz', hva]
  simp [hlen]

end

end Equiv.Sim.L
