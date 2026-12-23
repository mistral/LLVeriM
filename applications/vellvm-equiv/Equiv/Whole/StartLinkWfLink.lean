import LLVM2Lean.IR.Sem.Libc.Start
import LLVM2Lean.IR.Syntax.Sound
open LLVM2Lean.IR FVM.FrontendKit

/-!
# The start link passes the checker: the FVM side

For `Equiv.Whole.StartLinkWf.linkWith_check` (`StartLinkWfProof.lean`). FVM proves only
`link_wf` (`Start.link`'s result is well formed, Start.lean:446); here the converse for the modules
`Start.link` sees from an `InF6fr` program, through `link_check_of_shape`:

* `Ext`/`LExt`: `Start.linkWith m main start sc` is `m` with globals, declarations and one function
  appended (`linkGlobals`, the start declarations, `start`); every `*.wf` check of `m`
  (Const/Opd/Call/Inst/Block/Global/Func) survives the extension (`*_ext`), and `LExt.wf` assembles
  `Module.wf` of the extension from `m.wf`, `m.target = .x86` and the added parts' checks, spaces,
  casts, accesses and calls.
* `Shape m`: every global is defined (`Global.declared = false`) and every declaration is one of
  the built-ins `malloc`, `free`, `puts`, `putchar` (`Decl.builtin?`). Under `Shape`: `readsEnv`,
  `needsEnviron`, `declaresLibState` are false, `envGlobals m sc = []`, `linkGlobals` is `m.globals`
  plus `errnoGlobal` when `needsErrno m`, and `startOps m main` is `[]` or `[argc, argv]`.
* `startFunc_A`/`startFunc_B`: `@main` at `i32 ()` or `i32 (i32, ptr)` gives the start function,
  well formed (`startA_wf`/`startB_wf`); `errnoGlobal_ok`.
-/

namespace Equiv.Whole.StartLinkWf


/-- `m'` extends `m`: its globals, declarations and definitions start with `m`'s. -/
structure Ext (m m' : Module) : Prop where
  g : ∀ (i : Nat) (x : Global), m.globals[i]? = some x → m'.globals[i]? = some x
  d : ∀ (i : Nat) (x : Decl), m.decls[i]? = some x → m'.decls[i]? = some x
  f : ∀ (i : Nat) (x : Func), m.funcs[i]? = some x → m'.funcs[i]? = some x

theorem Ext.gsize {m m'} (h : Ext m m') {i} (hi : i < m.globals.size) : i < m'.globals.size := by
  have := h.g i m.globals[i] (by simp [hi]); exact (Array.getElem?_eq_some_iff.mp this).1
theorem Ext.dsize {m m'} (h : Ext m m') {i} (hi : i < m.decls.size) : i < m'.decls.size := by
  have := h.d i m.decls[i] (by simp [hi]); exact (Array.getElem?_eq_some_iff.mp this).1
theorem Ext.fsize {m m'} (h : Ext m m') {i} (hi : i < m.funcs.size) : i < m'.funcs.size := by
  have := h.f i m.funcs[i] (by simp [hi]); exact (Array.getElem?_eq_some_iff.mp this).1

mutual
theorem Const.wf_ext {m m'} (h : Ext m m') : ∀ c : Const, c.wf m = true → c.wf m' = true
  | .int .., hc | .poison _, hc | .undef _, hc | .zero _, hc | .null _, hc => by simp [Const.wf] at hc ⊢ <;> exact hc
  | .global g as, hc => by
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    obtain ⟨hlt, hsp⟩ := hc
    refine ⟨h.gsize hlt, ?_⟩
    rw [h.g g m.globals[g] (by simp [hlt])]; simpa [hlt] using hsp
  | .func f, hc => by simp only [Const.wf, decide_eq_true_eq] at hc ⊢; exact h.fsize hc
  | .extern d, hc => by simp only [Const.wf, decide_eq_true_eq] at hc ⊢; exact h.dsize hc
  | .blockaddr f l, hc => by
    simp only [Const.wf] at hc ⊢
    cases hf : m.funcs[f]? with
    | none => simp [hf] at hc
    | some fn => rw [hf] at hc; rw [h.f f fn hf]; exact hc
  | .vec elt lanes, hc => by
    simp only [Const.wf, Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1, Const.allOfTy_ext h elt lanes hc.2⟩
  | .arr elt elts, hc => by
    simp only [Const.wf, Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1, Const.allOfTy_ext h elt elts hc.2⟩
  | .struct _ fs, hc => by
    simp only [Const.wf] at hc ⊢; exact Const.allWf_ext h fs hc
  | .bin op fl w a b, hc => by
    simp only [Const.wf, Bool.and_eq_true] at hc ⊢
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, ha⟩, h2⟩, hb⟩, h3⟩ := hc
    exact ⟨⟨⟨⟨⟨h0, h1⟩, Const.wf_ext h a ha⟩, h2⟩, Const.wf_ext h b hb⟩, h3⟩
  | .cast op fl src dst c, hc => by
    simp only [Const.wf, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, Const.wf_ext h c hc.1.2⟩, hc.2⟩
  | .gep fl srcTy base idxs, hc => by
    simp only [Const.wf, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨⟨⟨⟨hc.1.1.1.1.1, Const.wf_ext h base hc.1.1.1.1.2⟩, hc.1.1.1.2⟩,
      Const.allInt_ext h idxs hc.1.1.2⟩, hc.1.2⟩, hc.2⟩
theorem Const.allOfTy_ext {m m'} (h : Ext m m') (t : Ty) : ∀ cs : List Const,
    Const.allOfTy m t cs = true → Const.allOfTy m' t cs = true
  | [], _ => rfl
  | c :: cs, hc => by
    simp only [Const.allOfTy, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨Const.wf_ext h c hc.1.1, hc.1.2⟩, Const.allOfTy_ext h t cs hc.2⟩
theorem Const.allWf_ext {m m'} (h : Ext m m') : ∀ cs : List Const,
    Const.allWf m cs = true → Const.allWf m' cs = true
  | [], _ => rfl
  | c :: cs, hc => by
    simp only [Const.allWf, Bool.and_eq_true] at hc ⊢
    exact ⟨Const.wf_ext h c hc.1, Const.allWf_ext h cs hc.2⟩
theorem Const.allInt_ext {m m'} (h : Ext m m') : ∀ cs : List Const,
    Const.allInt m cs = true → Const.allInt m' cs = true
  | [], _ => rfl
  | c :: cs, hc => by
    simp only [Const.allInt, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨Const.wf_ext h c hc.1.1, hc.1.2⟩, Const.allInt_ext h cs hc.2⟩
end

theorem Opd.check_ext {m m'} (h : Ext m m') {Γ o t} (hc : Opd.check m Γ o t = .ok ()) :
    Opd.check m' Γ o t = .ok () := by
  cases o with
  | loc l => exact hc
  | const c =>
    simp only [Opd.check, Check.req_eq_ok, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨Const.wf_ext h c hc.1.1, hc.1.2⟩, hc.2⟩

theorem Opd.checkAll_ext {m m'} (h : Ext m m') {Γ os} (hc : Opd.checkAll m Γ os = .ok ()) :
    Opd.checkAll m' Γ os = .ok () := by
  simp only [Opd.checkAll, Check.allOk_eq_ok] at hc ⊢
  exact fun x hx => Opd.check_ext h (hc x hx)

theorem Call.shapeOk_ext {m m'} (h : Ext m m') {c : Call} (hc : Call.shapeOk m c = .ok ()) :
    Call.shapeOk m' c = .ok () := by
  unfold Call.shapeOk at hc ⊢
  cases hk : c.callee with
  | defined f =>
    rw [hk] at hc; simp only at hc ⊢
    cases hf : m.funcs[f]? with
    | none => rw [hf] at hc; simp [fail] at hc
    | some fn => rw [hf] at hc; rw [h.f f fn hf]; exact hc
  | external d =>
    rw [hk] at hc; simp only at hc ⊢
    cases hd : m.decls[d]? with
    | none => rw [hd] at hc; simp [fail] at hc
    | some dc => rw [hd] at hc; rw [h.d d dc hd]; exact hc
  | indirect _ => rw [hk] at hc; exact hc
  | intrinsic _ => rw [hk] at hc; exact hc

theorem Inst.shapeOk_ext {m m'} (h : Ext m m') {i : Inst} (hc : Inst.shapeOk m i = .ok ()) :
    Inst.shapeOk m' i = .ok () := by
  cases i <;> try exact hc
  case call c =>
    simp only [Inst.shapeOk, Check.bind_eq_ok] at hc ⊢
    exact ⟨Call.shapeOk_ext h hc.1, hc.2⟩

theorem Inst.wf_ext {m m'} (h : Ext m m') {Γ i} (hc : Inst.wf m Γ i = .ok ()) :
    Inst.wf m' Γ i = .ok () := by
  simp only [Inst.wf, Check.bind_eq_ok] at hc ⊢
  exact ⟨Opd.checkAll_ext h hc.1, Inst.shapeOk_ext h hc.2⟩

theorem Inst.wfList_ext {m m'} (h : Ext m m') : ∀ {Γ k is}, Inst.wfList m Γ k is = .ok () →
    Inst.wfList m' Γ k is = .ok ()
  | _, _, [], _ => rfl
  | Γ, k, i :: is, hc => by
    simp only [Inst.wfList, Check.bind_eq_ok, Check.at_eq_ok] at hc ⊢
    exact ⟨Inst.wf_ext h hc.1, Inst.wfList_ext h hc.2⟩

theorem Edge.wf_ext {m m'} (h : Ext m m') {fn src e} (hc : Edge.wf m fn src e = .ok ()) :
    Edge.wf m' fn src e = .ok () := by
  unfold Edge.wf at hc ⊢
  cases ht : fn.blocks[e.jump.target]? with
  | none => rw [ht] at hc; simp [fail] at hc
  | some t =>
    rw [ht] at hc; simp only at hc ⊢
    simp only [Edge.targetOk, Check.bind_eq_ok] at hc ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    exact ⟨h1, h2, h3, h4, Opd.checkAll_ext h h5, h6⟩

theorem Term.wf_ext {m m'} (h : Ext m m') {fn src Γ t} (hc : Term.wf m fn src Γ t = .ok ()) :
    Term.wf m' fn src Γ t = .ok () := by
  simp only [Term.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hc ⊢
  refine ⟨Opd.checkAll_ext h hc.1, ?_, fun e he => Edge.wf_ext h (hc.2.2 e he)⟩
  have h2 := hc.2.1
  cases t <;> try exact h2
  case invoke c _ _ =>
    simp only [Term.shapeOk, Check.bind_eq_ok] at h2 ⊢
    exact ⟨Call.shapeOk_ext h h2.1, h2.2⟩

theorem Block.wf_ext {m m'} (h : Ext m m') {fn l b} (hc : Block.wf m fn l b = .ok ()) :
    Block.wf m' fn l b = .ok () := by
  simp only [Block.wf, Check.bind_eq_ok, Check.at_eq_ok] at hc ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1, h2, ?_, Inst.wfList_ext h h4, h5, Term.wf_ext h h6⟩
  unfold Block.landingOk at h3 ⊢
  cases hl : b.landing with
  | none => rfl
  | some lp =>
    rw [hl] at h3; simp only at h3 ⊢
    simp only [LandingPad.wf, Check.bind_eq_ok, Check.req_eq_ok, List.all_eq_true] at h3 ⊢
    obtain ⟨a1, a2, a3, a4⟩ := h3
    refine ⟨a1, a2, a3, fun x hx => ?_⟩
    have := a4 x hx
    cases x with
    | all => rfl
    | typeinfo g => simp only [decide_eq_true_eq] at this ⊢; exact h.gsize this

theorem Global.wf_ext {m m'} (h : Ext m m') {g} (hc : Global.wf m g = .ok ()) :
    Global.wf m' g = .ok () := by
  simp only [Global.wf, Check.bind_eq_ok, Check.req_eq_ok, Option.all_eq_true, Bool.and_eq_true] at hc ⊢
  obtain ⟨h1, h2, h3⟩ := hc
  exact ⟨h1, fun c hc' => ⟨Const.wf_ext h c (h2 c hc').1, (h2 c hc').2⟩, h3⟩

theorem Func.wf_ext {m m'} (h : Ext m m') {fn} (hc : Func.wf m fn = .ok ()) :
    Func.wf m' fn = .ok () := by
  simp only [Func.wf, Check.bind_eq_ok, Check.req_eq_ok, Check.allOk_eq_ok, Check.at_eq_ok,
    Option.all_eq_true, Bool.and_eq_true] at hc ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  exact ⟨h1, h2, fun c hc' => ⟨Const.wf_ext h c (h3 c hc').1, (h3 c hc').2⟩, h4,
    fun x hx => Block.wf_ext h (h5 x hx)⟩


/-- `m` extended by globals `G`, declarations `D` and one definition `s`. -/
def LExt (m : Module) (G : Array Global) (D : Array Decl) (s : Func) (lf : List FnId)
    (lg : List GlobalId) : Module :=
  { m with globals := m.globals ++ G, decls := m.decls ++ D, funcs := m.funcs.push s,
           localFns := lf, localGlobals := lg }

/-- The added part, as a module of its own (for the list-valued checks). -/
def Added (G : Array Global) (D : Array Decl) (s : Func) : Module :=
  { globals := G, decls := D, funcs := #[s] }

theorem LExt.ext {m G D s lf lg} : Ext m (LExt m G D s lf lg) := by
  refine ⟨fun i x h => ?_, fun i x h => ?_, fun i x h => ?_⟩
  · have hi := (Array.getElem?_eq_some_iff.mp h).1
    simp [LExt, Array.getElem?_append_left hi, h]
  · have hi := (Array.getElem?_eq_some_iff.mp h).1
    simp [LExt, Array.getElem?_append_left hi, h]
  · have hi := (Array.getElem?_eq_some_iff.mp h).1
    simp only [LExt, Array.getElem?_push, Nat.ne_of_lt hi, ↓reduceIte, h]

theorem LExt.spaces {m G D s lf lg} {P : AddrSpace → Prop} (h1 : ∀ x ∈ m.spaces, P x)
    (h2 : ∀ x ∈ (Added G D s).spaces, P x) : ∀ x ∈ (LExt m G D s lf lg).spaces, P x := by
  simp only [Module.spaces, LExt, Added, List.mem_append, List.mem_flatMap] at h1 h2 ⊢
  simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at h1 h2 ⊢
  rintro x (((⟨a, ha | ha, hx⟩ | ⟨a, ha | ha, hx⟩)) | ⟨a, ha | rfl, hx⟩)
  all_goals first
    | exact h1 x (Or.inl (Or.inl ⟨a, ha, hx⟩)) | exact h1 x (Or.inl (Or.inr ⟨a, ha, hx⟩))
    | exact h1 x (Or.inr ⟨a, ha, hx⟩) | exact h2 x (Or.inl (Or.inl ⟨a, ha, hx⟩))
    | exact h2 x (Or.inl (Or.inr ⟨a, ha, hx⟩)) | exact h2 x (Or.inr ⟨_, rfl, hx⟩)

theorem LExt.mem_spaces {m G D s lf lg} {x} :
    x ∈ (LExt m G D s lf lg).spaces ↔ x ∈ m.spaces ∨ x ∈ (Added G D s).spaces := by
  simp only [Module.spaces, LExt, Added, Array.toList_append, Array.toList_push,
    List.flatMap_append, List.mem_append]
  simp only [or_assoc, or_comm, or_left_comm]

theorem LExt.mem_casts {m G D s lf lg} {x} :
    x ∈ (LExt m G D s lf lg).casts ↔ x ∈ m.casts ∨ x ∈ (Added G D s).casts := by
  simp only [Module.casts, LExt, Added, Array.toList_append, Array.toList_push,
    List.flatMap_append, List.mem_append]
  simp only [or_assoc, or_comm, or_left_comm]

theorem LExt.accesses_eq {m G D s lf lg} :
    (LExt m G D s lf lg).accesses = m.accesses ++ (Added G D s).accesses := by
  simp [Module.accesses, Module.insts, LExt, Added, Array.toList_push, List.flatMap_append]

theorem LExt.calls_eq {m G D s lf lg} :
    (LExt m G D s lf lg).calls = m.calls ++ (Added G D s).calls := by
  simp [Module.calls, LExt, Added, Array.toList_push, List.flatMap_append]

theorem wf_decl_mem {m : Module} (hm : m.wf = .ok ()) {d} (hd : d ∈ m.decls.toList) :
    Decl.wf d = .ok () := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hd
  exact Module.wf_decl hm (by simpa using hk)

theorem wf_func_mem {m : Module} (hm : m.wf = .ok ()) {fn} (hf : fn ∈ m.funcs.toList) :
    Func.wf m fn = .ok () := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hf
  exact Module.wf_func hm (by simpa using hk)

/-- **The extension of a well-formed x86-64 module is well formed**, when the added globals,
declarations and definition are, use space 0 only, and add no GPU construct. -/
theorem LExt.wf {m : Module} {G D s lf lg} (hm : m.wf = .ok ()) (hT : m.target = .x86)
    (hG : ∀ g ∈ G.toList, Global.wf (LExt m G D s lf lg) g = .ok () ∧
      Global.spaceOk .x86 g = .ok () ∧ g.kind = .plain)
    (hD : ∀ d ∈ D.toList, Decl.wf d = .ok () ∧ d.attrs.convergent = false)
    (hs : Func.wf (LExt m G D s lf lg) s = .ok ()) (hcc : s.cc = none)
    (hconv : s.attrs.convergent = false)
    (hAsp : ∀ x ∈ (Added G D s).spaces, x = 0) (hAcasts : (Added G D s).casts = [])
    (hAacc : (Added G D s).accesses = [])
    (hAcalls : ∀ c ∈ (Added G D s).calls, c.convergentOk = true ∧ c.isGpu = false) :
    (LExt m G D s lf lg).wf = .ok () := by
  have hE : Ext m (LExt m G D s lf lg) := LExt.ext
  obtain ⟨hk, hplain, hcalls, hfconv, hdconv⟩ := Module.x86_noGpu hm hT
  have hsp := Module.spacesOk_facts (Module.wf_spacesOk hm)
  have hgf := Module.gpuOk_facts (Module.wf_gpuOk hm)
  have hsp_sp := hsp.spaces; have hsp_c := hsp.casts; have hsp_a := hsp.accesses
  have hsp_g := hsp.globals
  rw [hT] at hsp_sp hsp_c hsp_a hsp_g
  have hMT : (LExt m G D s lf lg).target = .x86 := hT
  have hMk : (LExt m G D s lf lg).kernels = [] := hk
  simp only [Module.wf, Check.bind_eq_ok, Check.allOk_eq_ok, Check.at_eq_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, k⟩ hgk
    have hg := List.fst_mem_of_mem_zipIdx hgk
    simp only [LExt, Array.toList_append, List.mem_append] at hg
    rcases hg with hg | hg
    · exact Global.wf_ext hE (Module.wf_global hm hg)
    · exact (hG g hg).1
  · rintro ⟨d, k⟩ hdk
    have hd := List.fst_mem_of_mem_zipIdx hdk
    simp only [LExt, Array.toList_append, List.mem_append] at hd
    rcases hd with hd | hd
    · exact wf_decl_mem hm hd
    · exact (hD d hd).1
  · rintro ⟨fn, k⟩ hfk
    have hf := List.fst_mem_of_mem_zipIdx hfk
    simp only [LExt, Array.toList_push, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact Func.wf_ext hE (wf_func_mem hm hf)
    · exact hs
  · simp only [Module.spacesOk, Check.bind_eq_ok, Check.allOk_eq_ok, Check.req_eq_ok,
      Check.at_eq_ok, hMT, Target.x86_supports]
    refine ⟨fun x hx => ?_, fun c hc => ?_, fun sp hsp' => ?_, fun g hg => ?_⟩
    · rcases LExt.mem_spaces.mp hx with hx | hx
      · simpa [Target.x86_supports] using hsp_sp x hx
      · simp [hAsp x hx]
    · rcases LExt.mem_casts.mp hc with hc | hc
      · have := hsp_c c hc; simp [Target.x86_supports] at this ⊢; exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
      · simp [hAcasts] at hc
    · rw [LExt.accesses_eq, hAacc, List.append_nil] at hsp'
      have := hsp_a sp hsp'; simp [Target.x86_supports] at this ⊢; exact this
    · simp only [LExt, Array.toList_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact hsp_g g hg
      · exact (hG g hg).2.1
  · have hkF : ∀ fn ∈ m.funcs.toList, fn.cc ≠ some ptxKernelCC := by
      intro fn hfn hcc'
      have h1 := hgf.kernels
      rw [hk] at h1
      obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp hfn
      have hmem : (fn, k) ∈ m.funcs.toList.zipIdx.filter (·.1.cc == some ptxKernelCC) :=
        List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk'), by simp [hcc']⟩
      have := List.mem_map_of_mem (f := (·.2)) hmem
      rw [← h1] at this; simp at this
    simp only [Module.gpuOk, Check.bind_eq_ok, Check.allOk_eq_ok, Check.req_eq_ok, hMk, hMT]
    refine ⟨?_, by simp, fun g hg => ?_, fun c hc => ?_, fun c hc => ?_, ?_, ?_⟩
    · simp only [List.map_nil, LExt, Array.toList_push]
      rw [beq_iff_eq, eq_comm, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨fn, k⟩ := x
      have hfn := List.fst_mem_of_mem_zipIdx hx
      simp only [List.mem_append, List.mem_singleton] at hfn
      rcases hfn with hfn | rfl
      · simpa using hkF fn hfn
      · simp [hcc]
    · simp only [LExt, Array.toList_append, List.mem_append] at hg
      rcases hg with hg | hg
      · simp [Global.kindOk, hplain g hg]
      · simp [Global.kindOk, (hG g hg).2.2]
    · rw [LExt.calls_eq, List.mem_append] at hc
      rcases hc with hc | hc
      · exact hgf.convergentOk c hc
      · exact (hAcalls c hc).1
    · split <;> simp [Module.kernel?, hMk]
    · simp only [LExt, Array.all_eq_true, Bool.not_eq_true']
      intro i hi
      simp only [Array.size_append] at hi
      by_cases h : i < m.decls.size
      · rw [Array.getElem_append_left h]
        exact hdconv _ (by simp)
      · rw [Array.getElem_append_right (by omega)]
        exact (hD _ (by simp)).2
    · have : (!(LExt m G D s lf lg).kernels.isEmpty ||
          (LExt m G D s lf lg).globals.any (·.kind != .plain) ||
          (LExt m G D s lf lg).calls.any Call.isGpu ||
          (LExt m G D s lf lg).funcs.any (·.attrs.convergent)) = false := by
        simp only [hMk, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.or_eq_false_iff,
          Array.any_eq_false, List.any_eq_false, bne_eq_false_iff_eq, Bool.not_eq_true,
          LExt.calls_eq, List.mem_append]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i hi
          simp only [LExt, Array.size_append] at hi
          by_cases h : i < m.globals.size
          · simp only [LExt, Array.getElem_append_left h]; exact hplain _ (by simp)
          · simp only [LExt, Array.getElem_append_right (Nat.le_of_not_lt h)]
            exact (hG _ (by simp)).2.2
        · rintro c (hc | hc)
          · have := hcalls c hc
            simp only [Call.isGpu, Bool.or_eq_false_iff, this.1, true_and]
            cases hcc : c.callee with
            | intrinsic i => cases i <;> simp_all
            | _ => rfl
          · simpa using (hAcalls c hc).2
        · intro i hi
          simp only [LExt, Array.size_push] at hi
          by_cases h : i < m.funcs.size
          · simp only [LExt, Array.getElem_push_lt h]; exact hfconv _ (by simp)
          · have : i = m.funcs.size := by omega
            subst this; simp [LExt, hconv]
      rw [hMk] at this; rw [this]; rfl

end Equiv.Whole.StartLinkWf

namespace Equiv.Whole.StartLinkWf
open Start

/-- The four F4..F6 library built-ins. -/
def libFn (f : Libc.Fn) : Prop := f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar

structure Shape (m : Module) : Prop where
  defd : ∀ g ∈ m.globals.toList, Global.declared g = false
  lib : ∀ d ∈ m.decls.toList, ∃ f, d.builtin? = some f ∧ libFn f

theorem Shape.readsEnv {m} (h : Shape m) : readsEnv m = false := by
  unfold Start.readsEnv
  rw [Bool.eq_false_iff]; intro ha
  obtain ⟨d, hd, hb⟩ := Array.any_eq_true'.1 ha
  obtain ⟨f, hf, hl⟩ := h.lib d (by simpa using hd)
  rw [hf] at hb
  rcases hl with rfl | rfl | rfl | rfl <;> simp at hb

theorem Shape.declaredAs {m} (h : Shape m) (p) : declaredAs m p = [] := by
  unfold Start.declaredAs
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  have := h.defd x.1 (List.fst_mem_of_mem_zipIdx hx)
  simp [this]

theorem Shape.addedFiles {m} (h : Shape m) : addedFiles m = [] := by
  unfold Start.addedFiles; rw [h.declaredAs]; rfl

theorem Shape.ctypeTabs {m} (h : Shape m) : Libc.ctypeTabs m = [] := by
  unfold Libc.ctypeTabs
  rw [List.filter_eq_nil_iff]
  intro t _ ha
  obtain ⟨d, hd, hb⟩ := Array.any_eq_true'.1 ha
  obtain ⟨f, hf, hl⟩ := h.lib d (by simpa using hd)
  rw [hf] at hb
  rcases hl with rfl | rfl | rfl | rfl <;> simp at hb

theorem Shape.declaresLibState {m} (h : Shape m) (op) : Libc.declaresLibState m op = false := by
  unfold Libc.declaresLibState
  rw [Bool.eq_false_iff]; intro ha
  obtain ⟨d, hd, hb⟩ := Array.any_eq_true'.1 ha
  obtain ⟨f, hf, hl⟩ := h.lib d (by simpa using hd)
  rw [hf] at hb
  rcases hl with rfl | rfl | rfl | rfl <;> simp at hb

theorem Shape.libStateObjects {m} (h : Shape m) : Libc.libStateObjects m = [] := by
  unfold Libc.libStateObjects; simp [h.declaresLibState]

theorem Shape.needsEnviron {m} (h : Shape m) : needsEnviron m = false := by
  unfold Start.needsEnviron; simp [h.readsEnv]

theorem Shape.envGlobals {m} (h : Shape m) (sc) : envGlobals m sc = [] := by
  unfold Start.envGlobals Start.environLocals; simp [h.declaredAs, h.needsEnviron]

theorem Shape.linkGlobals {m} (h : Shape m) (sc) :
    linkGlobals m sc = m.globals ++ (if needsErrno m then #[errnoGlobal] else #[]) := by
  unfold Start.linkGlobals
  simp only [h.addedFiles, h.ctypeTabs, Libc.ctypeObjects, h.needsEnviron, h.libStateObjects,
    List.map_nil, List.zipIdx_nil, List.flatMap_nil, Array.append_empty,
    Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply Array.ext'
  simp only [Array.toList_map]
  conv => rhs; rw [← List.map_id m.globals.toList]
  apply List.map_congr_left
  intro g hg
  simp [h.defd g hg]

theorem Shape.startOps {m main} (h : Shape m) :
    startOps m main = if main.ty.params == [.int 32, .ptr] || main.ty.params == [.int 32, .ptr, .ptr]
      then (if main.ty.params == [.int 32, .ptr, .ptr] then [.argc, .argv, .envp] else [.argc, .argv])
      else (if main.ty.params == [.int 32, .ptr, .ptr] then [.envp] else []) := by
  unfold Start.startOps
  simp only [h.declaredAs, h.readsEnv, List.isEmpty_nil, Bool.not_true, Bool.or_false]
  split <;> split <;> simp_all

end Equiv.Whole.StartLinkWf

namespace Equiv.Whole.StartLinkWf
open Start

def tyA : FnTy := ⟨[], .int 32, false⟩
def tyB : FnTy := ⟨[.int 32, .ptr], .int 32, false⟩

theorem startFunc_A {n f main} (h : main.ty = tyA) :
    startFunc n f main [] [] = some
      { name := "__llvm2lean.start", ty := ⟨[], .int 32, false⟩,
        blocks := #[{ idom := none, inherit := 0, params := [], insts := [mainCall f main []],
                      term := .ret (some (.loc 0)) }] } := by
  simp [startFunc, h, tyA]

theorem startFunc_B {n f main} (h : main.ty = tyB) :
    startFunc n f main [.argc, .argv] [] = some
      { name := "__llvm2lean.start", ty := ⟨[], .int 32, false⟩,
        blocks := #[{ idom := none, inherit := 0, params := [],
                      insts := [opCall .argc n [], opCall .argv (n+1) [.loc 0],
                                mainCall f main [.loc 0, .loc 1]],
                      term := .ret (some (.loc 2)) }] } := by
  simp [startFunc, h, tyB, List.zipIdx]
  rfl

end Equiv.Whole.StartLinkWf

namespace Equiv.Whole.StartLinkWf
open Start

def startA (f : FnId) (main : Func) : Func :=
  { name := "__llvm2lean.start", ty := ⟨[], .int 32, false⟩,
    blocks := #[{ idom := none, inherit := 0, params := [], insts := [mainCall f main []],
                  term := .ret (some (.loc 0)) }] }

theorem startA_inCtx (f main) : (startA f main).inCtx 0 = #[] := rfl
theorem startA_endCtx (f main) : (startA f main).endCtx 0 = #[main.ty.ret] := by
  rw [Func.endCtx_eq, startA_inCtx]; rfl

theorem startA_wf {M : Module} {f main} (hf : M.funcs[f]? = some main) (h : main.ty = tyA) :
    Func.wf M (startA f main) = .ok () := by
  have hb : ∀ x ∈ (startA f main).blocks.toList.zipIdx, x = ((startA f main).blocks[0]'(by simp [startA]), 0) := by
    intro x hx; simpa [startA, List.zipIdx] using hx
  simp only [Func.wf, Check.bind_eq_ok, Check.req_eq_ok, Check.allOk_eq_ok, Check.at_eq_ok]
  refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · simp [startA, Decl.wf, FnTy.wf, Ty.sized, ParamAttrs.okFor, ParamAttrs.typeOk]
  · simp [startA, Func.callsVaStart, mainCall]
  · rfl
  · simp [startA]
  · rw [hb x hx]
    simp only [Block.wf, Check.bind_eq_ok, Check.req_eq_ok, Check.at_eq_ok]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Block.certOk, Block.idomOk, startA_inCtx]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rfl
    · rfl
    · rw [startA_inCtx]
      simp [startA, Inst.wfList, Inst.wf, Inst.opdTys, Call.opdTys, Opd.checkAll, mainCall,
        Inst.shapeOk, Call.shapeOk, hf, h, tyA, Ty.sized, ValMd.okFor, ParamAttrs.okFor,
        ParamAttrs.typeOk]
    · simp [startA, Block.callsOk, Block.musttailOk, Block.lifetimeOk, mainCall, List.zipIdx]
    · rw [startA_endCtx]
      simp [startA, Term.wf, Term.opdTys, Term.shapeOk, Term.edges, Opd.checkAll, Opd.check, h, tyA, Ty.sized]

def startB (n : Nat) (f : FnId) (main : Func) : Func :=
  { name := "__llvm2lean.start", ty := ⟨[], .int 32, false⟩,
    blocks := #[{ idom := none, inherit := 0, params := [],
                  insts := [opCall .argc n [], opCall .argv (n+1) [.loc 0],
                            mainCall f main [.loc 0, .loc 1]],
                  term := .ret (some (.loc 2)) }] }

theorem startB_inCtx (n f main) : (startB n f main).inCtx 0 = #[] := rfl
theorem startB_endCtx (n f main) :
    (startB n f main).endCtx 0 = #[.int 32, .ptr, main.ty.ret] := by
  rw [Func.endCtx_eq, startB_inCtx]; rfl

theorem startB_wf {M : Module} {n f main} (hf : M.funcs[f]? = some main) (h : main.ty = tyB)
    (hc : M.decls[n]? = some (startDecl .argc)) (hv : M.decls[n+1]? = some (startDecl .argv)) :
    Func.wf M (startB n f main) = .ok () := by
  have hb : ∀ x ∈ (startB n f main).blocks.toList.zipIdx,
      x = ((startB n f main).blocks[0]'(by simp [startB]), 0) := by
    intro x hx; simpa [startB, List.zipIdx] using hx
  simp only [Func.wf, Check.bind_eq_ok, Check.req_eq_ok, Check.allOk_eq_ok, Check.at_eq_ok]
  refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · simp [startB, Decl.wf, FnTy.wf, Ty.sized, ParamAttrs.okFor, ParamAttrs.typeOk]
  · simp [startB, Func.callsVaStart, mainCall, opCall]
  · rfl
  · simp [startB]
  · rw [hb x hx]
    simp only [Block.wf, Check.bind_eq_ok, Check.req_eq_ok, Check.at_eq_ok]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Block.certOk, Block.idomOk, startB_inCtx]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rfl
    · rfl
    · rw [startB_inCtx]
      simp [startB, Inst.wfList, Inst.wf, Inst.opdTys, Call.opdTys, Opd.checkAll, mainCall, opCall,
        Inst.shapeOk, Call.shapeOk, hf, h, tyB, hc, hv, startDecl, Libc.StartFn.ty, Ty.sized,
        ValMd.okFor, ParamAttrs.okFor, ParamAttrs.typeOk, Inst.resultTy, Opd.check]
    · simp [startB, Block.callsOk, Block.musttailOk, Block.lifetimeOk, mainCall, opCall, List.zipIdx]
    · rw [startB_endCtx]
      simp [startB, Term.wf, Term.opdTys, Term.shapeOk, Term.edges, Opd.checkAll, Opd.check, h, tyB, Ty.sized]

end Equiv.Whole.StartLinkWf

namespace Equiv.Whole.StartLinkWf
open Start

theorem errnoGlobal_ok (M : Module) :
    Global.wf M errnoGlobal = .ok () ∧ Global.spaceOk .x86 errnoGlobal = .ok () ∧
      errnoGlobal.kind = .plain := by
  refine ⟨?_, ?_, rfl⟩
  · simp [Global.wf, errnoGlobal, Const.wf, Ty.sized, Const.ty]; decide
  · simp [Global.spaceOk, Target.readOnly, Target.staticInit, Target.x86_space?, errnoGlobal]

theorem linkWith_eq {m : Module} (hS : Shape m) (main start : Func) (sc : Bool) :
    linkWith m main start sc = LExt m (if needsErrno m then #[errnoGlobal] else #[])
      ((startOps m main).map startDecl).toArray start (m.localFns ++ [m.funcs.size])
      (m.localGlobals ++ environLocals m sc ++ libStateLocals m sc ++ errnoLocals m sc) := by
  simp only [linkWith, LExt, hS.linkGlobals]

/-- **FVM side**: the start link of a module of the F4..F6 shape succeeds. -/
theorem link_check_of_shape {m : Module} (sc : Bool) (hm : m.wf = .ok ()) (hT : m.target = .x86)
    (hS : Shape m) {f main} (hmain : m.funcs[f]? = some main) (hty : main.ty = tyA ∨ main.ty = tyB) :
    ∃ start, startFunc m.decls.size f main (startOps m main) (envGlobals m sc) = some start ∧
      (linkWith m main start sc).check = true := by
  rw [hS.envGlobals]
  have hG : ∀ g ∈ (if needsErrno m then #[errnoGlobal] else #[]).toList, ∀ M : Module,
      Global.wf M g = .ok () ∧ Global.spaceOk .x86 g = .ok () ∧ g.kind = .plain := by
    intro g hg M
    split at hg <;> simp at hg
    subst hg; exact errnoGlobal_ok M
  rcases hty with hty | hty
  · have hops : startOps m main = [] := by rw [hS.startOps]; simp [hty, tyA]
    rw [hops]
    refine ⟨startA f main, by rw [startFunc_A hty]; rfl, ?_⟩
    rw [Module.check_iff, linkWith_eq hS, hops]
    apply LExt.wf hm hT (fun g hg => hG g hg _) (by simp)
      (startA_wf (LExt.ext.f f main hmain) hty) rfl rfl
    · intro x hx
      split at hx <;> simp [Module.spaces, Added, startA, Global.spaces, errnoGlobal, Decl.spaces,
        Func.spaces, Block.spaces, Inst.spaces, Term.spaces, Call.spaces, mainCall, hty, tyA,
        FnTy.spaces, Ty.spaces, Opd.tySpaces, Inst.opdTys, Call.opdTys, Opd.spaces, Const.spaces,
        Term.opdTys, Term.jumps, ParamAttrs.spaces, Inst.resultTy] at hx <;> exact hx
    · split <;> simp [Module.casts, Added, startA, errnoGlobal, Func.casts, Block.casts, Inst.casts,
        Term.casts, mainCall, Inst.opdTys, Call.opdTys, Term.opdTys, Term.jumps, Const.casts, Opd.casts]
    · split <;> simp [Module.accesses, Module.insts, Added, startA, mainCall, Inst.accSpace?]
    · intro c hc
      split at hc <;> simp [Module.calls, Added, startA, mainCall] at hc <;> subst hc <;>
        simp [Call.convergentOk, Call.isGpu]
  · have hops : startOps m main = [.argc, .argv] := by rw [hS.startOps]; simp [hty, tyB]
    rw [hops]
    refine ⟨startB m.decls.size f main, by rw [startFunc_B hty]; rfl, ?_⟩
    rw [Module.check_iff, linkWith_eq hS, hops]
    apply LExt.wf hm hT (fun g hg => hG g hg _)
      (by simp [startDecl, Decl.wf, FnTy.wf, Libc.StartFn.ty, Ty.sized, ParamAttrs.okFor,
            ParamAttrs.typeOk])
      (startB_wf (LExt.ext.f f main hmain) hty (by simp [LExt]) (by simp [LExt])) rfl rfl
    · intro x hx
      split at hx <;> simp [Module.spaces, Added, startB, Global.spaces, errnoGlobal, Decl.spaces,
        Func.spaces, Block.spaces, Inst.spaces, Term.spaces, Call.spaces, mainCall, opCall, hty, tyB,
        FnTy.spaces, Ty.spaces, Opd.tySpaces, Inst.opdTys, Call.opdTys, Opd.spaces, Const.spaces,
        Term.opdTys, Term.jumps, ParamAttrs.spaces, Inst.resultTy, startDecl, Libc.StartFn.ty] at hx <;>
        exact hx
    · split <;> simp [Module.casts, Added, startB, errnoGlobal, Func.casts, Block.casts, Inst.casts,
        Term.casts, mainCall, opCall, Inst.opdTys, Call.opdTys, Term.opdTys, Term.jumps,
        Const.casts, Opd.casts, hty, tyB, Libc.StartFn.ty]
    · split <;> simp [Module.accesses, Module.insts, Added, startB, mainCall, opCall, Inst.accSpace?]
    · intro c hc
      split at hc <;> simp [Module.calls, Added, startB, mainCall, opCall] at hc <;>
        rcases hc with rfl | rfl | rfl <;> simp [Call.convergentOk, Call.isGpu]

end Equiv.Whole.StartLinkWf
