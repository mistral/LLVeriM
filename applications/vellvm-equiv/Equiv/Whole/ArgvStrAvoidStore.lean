import Equiv.Whole.ArgvStrAvoidTerm
import Equiv.Whole.ArgvStrAvoidStart
import Equiv.Whole.UBFreeOracleIndepAMemRun

/-!
# The L-side half of the `argv` lock: the store

`storeCase : StoreCase` (as stated in `ArgvStrAvoid`, no restatement): `fnStep` at a `store`
(`IR/Sem/Step.lean:1243`, the generic arm; `Inst.exec`'s `store`, `IR/Sem/Inst.lean:658`).

* `CorrP`'s `InstRel.store` makes the store plain (not volatile, not atomic, address space `{}`)
  and both operands `OpdRel` operands. Neither is `@main`'s `argv` register (`storeRel_of`:
  `argvUnusedD`, through `sc0_argv` and `opd_noloc`), so each is a register off the
  `argv` blocks or a `ConstRel` constant (`OpdOff`).
* The run (`sRun_store`) keeps the address table and every block's record, and writes the bytes of
  `IR.encode t w` for the stored value `w`, which is off the `argv` blocks, so every byte written is
  off them (`byteOff_encode`). `frag` therefore holds wherever the store writes: the address
  being off `A` is not needed. `notEscaped` holds because the records are unchanged.
* The new register is `unit`. The other conditions and the bound come from `ArgvStrAvoidKeep`.

`storeRel_of` is the store instance of the head-instruction lemma
`ArgvStrAvoidInst.instRel_of` for every instruction, and can be derived from it.

Port of the A route's `UBFreeOracleIndepAEnvAvoid.fnStepStoreCase` (`copyRun_store_av`) to
`StrAvAt`, with `SKeep` (bytes kept or off `A`) in place of `MemCopyOk`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (OpdRel InstRel CodeRel opdIsLoc)
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM

/-! ## The store's operands -/

/-- `codeRel_get'` with the source statement's place and the scope's level `1` carried along. -/
theorem codeRel_get_memS {m : Module} : ∀ {sc code} {is : List Inst}, CodeRel m sc code is →
    ∀ {pc : Nat} {i : Inst}, is[pc]? = some i → ∃ sc' id ins md, InstRel m sc' id ins md i ∧
      ((id, ins), md) ∈ code ∧ ∀ x, sc[1]? = some x → sc'[1]? = some x
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons hI _ _, 0, _, h => by
    simp at h; subst h; exact ⟨_, _, _, _, hI, List.mem_cons_self .., fun _ h => h⟩
  | _, _, _, .cons _ _ hs, pc + 1, _, h => by
    obtain ⟨sc', id, ins, md, hI, hm, hx⟩ := codeRel_get_memS hs (pc := pc) (by simpa using h)
    exact ⟨sc', id, ins, md, hI, List.mem_cons_of_mem _ hm,
      fun x h => hx x (Equiv.Corr.getElem1_append h)⟩

/-- **A store of a defined function's block**: plain (not volatile, not atomic, address space
`{}`), its value and address `OpdRel` operands, and neither is `@main`'s `argv` level
(`argvUnusedD` of F6, as `termRel_of`). -/
theorem storeRel_of {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {t : Ty} {v p : Opd} {al : Nat} {vol : Bool}
    {atm : Option Atomic} {sp : AccSpace}
    (hi : b.insts[pc]? = some (.store t v p al vol atm sp)) :
    vol = false ∧ atm = none ∧ sp = {} ∧ (∃ sc dt e, OpdRel m sc dt e v) ∧
      (∃ sc dt e, OpdRel m sc dt e p) ∧
      ∀ lvl, ArgvLvl m g lvl → opdIsLoc lvl v = false ∧ opdIsLoc lvl p = false := by
  obtain ⟨pp, fn0, l1, s1, ⟨hp, ⟨⟨ws, hCW⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  have hB' := hB
  obtain ⟨sc0, -, -, -, hC, -, -⟩ := hB'
  obtain ⟨sc', id, ins, md, hI, -, -⟩ := codeRel_get_memS hC hi
  cases hI with
  | op h => nomatch h
  | store _ _ hv hpr _ =>
    refine ⟨rfl, rfl, rfl, ⟨_, _, _, hv⟩, ⟨_, _, _, hpr⟩, ?_⟩
    rintro lvl ⟨fn', hfn', rfl, hn, hl⟩
    rw [hg] at hfn'
    cases hfn'
    have hlen := hR.len
    rw [hl] at hlen
    obtain ⟨a0, av, hargs⟩ : ∃ a0 av, d.df_args = [a0, av] := by
      match h : d.df_args, hlen with
      | [a0, av], _ => exact ⟨a0, av, rfl⟩
    have hmain : Equiv.Fragment.isMain d.df_prototype.dc_name = true := by
      rw [hR.name, hn]; exact Equiv.Corr.name_main_iff.2 rfl
    have hargv : Equiv.Corr.argvOf d = some av := by simp [Equiv.Corr.argvOf, hmain, hargs]
    have hav := Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp (List.mem_of_getElem? hd)
    have h0 := Equiv.Corr.argvUnusedD_of hav hargv
    rw [List.any_eq_false] at h0
    obtain ⟨sc1, h1, hC1, -, -⟩ :=
      Equiv.Corr.sc0_argv hR hW hargs (fun p _ => Equiv.Corr.scope_argv hR hW hargs p) hb hB
    have hvm := Bool.eq_false_iff.2 (h0 vb (List.mem_of_find?_eq_some hf))
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at hvm
    obtain ⟨sc2, id2, ins2, md2, hI2, hmem, hsc⟩ := codeRel_get_memS hC1 hi
    have hins := List.any_eq_false.1 hvm.1.2 _ hmem
    cases hI2 with
    | op h => nomatch h
    | store _ _ hv2 hp2 _ =>
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_true, not_or, Bool.not_eq_true] at hins
      exact ⟨Equiv.Corr.opd_noloc hv2 (hsc _ h1) hins.1,
        Equiv.Corr.opd_noloc hp2 (hsc _ h1) hins.2⟩

/-! ## The store's run -/

/-- Every block's record is kept, and every byte is the old one or off `A`. -/
def SKeep (sb : BlockId) (mm mm' : Mem) : Prop :=
  (∀ b, mm'.meta? b = mm.meta? b) ∧
    ∀ b o, mm'.byteAt b o = mm.byteAt b o ∨ ByteOff (argvBlks sb) (mm'.byteAt b o)

theorem sKeep_refl (sb : BlockId) (mm : Mem) : SKeep sb mm mm := ⟨fun _ => rfl, fun _ _ => .inl rfl⟩

theorem SKeep.trans {sb : BlockId} {m1 m2 m3 : Mem} (h1 : SKeep sb m1 m2) (h2 : SKeep sb m2 m3) :
    SKeep sb m1 m3 := ⟨fun b => (h2.1 b).trans (h1.1 b), fun b o => by
  rcases h2.2 b o with e2 | n2
  · rcases h1.2 b o with e1 | n1
    · exact .inl (e2.trans e1)
    · exact .inr (e2 ▸ n1)
  · exact .inr n2⟩

/-- **A store of a value off `A`** keeps the records and writes bytes off `A`. -/
theorem sKeep_storeVia {sb : BlockId} {mm mm' : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {w : Val}
    {a : Nat} (hw : ValOff (argvBlks sb) w) (h : mm.storeVia sp t p w a = .ok mm') :
    SKeep sb mm mm' := by
  obtain ⟨b0, o0, rfl⟩ := UBFreeOracleIndepB.storeVia_ok_write h
  refine ⟨fun _ => rfl, fun b o => ?_⟩
  rw [Mem.byteAt_writeBytes]
  split
  · exact .inr (byteOff_encode t w hw _ (List.getElem_mem _))
  · exact .inl rfl

/-- **A run that keeps the table and `SKeep`s the memory**: `.mem`'s `CopyRun` with `SKeep sb` in
place of `MemCopyOk`. -/
def SRun (sb : BlockId) (a : Addrs) (mm : Mem) {α : Type} (P : α → Prop) (x : M α) : Prop :=
  ∀ o s l r s₁, s.addrs = a → s.mem = mm → x.run o s = .ret l (r, s₁) →
    s₁.addrs = a ∧ SKeep sb mm s₁.mem ∧ ∀ v, r = .ok v → P v

namespace SRun
variable {sb : BlockId} {a : Addrs} {mm : Mem} {α β : Type}

theorem ofKeeps {P : α → Prop} {x : M α} (h : Keeps a mm P x) : SRun sb a mm P x :=
  fun o s l r s₁ ha hm hx =>
    let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
    ⟨h1, h2 ▸ sKeep_refl _ _, h3⟩

theorem bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : SRun sb a mm Q x)
    (hf : ∀ v mm₁, SKeep sb mm mm₁ → Q v → SRun sb a mm₁ P (f v)) : SRun sb a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      obtain ⟨h1, h2, h3⟩ := hf v s₁.mem hm₁ (hP v rfl) o s₁ l₂ r s₂ ha₁ rfl h₂
      exact ⟨h1, hm₁.trans h2, h3⟩

theorem keeps_bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : Keeps a mm Q x)
    (hf : ∀ v, Q v → SRun sb a mm P (f v)) : SRun sb a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁ ▸ sKeep_refl _ _, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf v (hP v rfl) o s₁ l₂ r s₂ ha₁ hm₁ h₂

theorem get_bind' {P : α → Prop} {k : St → M α}
    (hk : ∀ s : St, s.addrs = a → s.mem = mm → SRun sb a mm P (k s)) :
    SRun sb a mm P (get >>= k) := by
  intro o s l r s₁ h1 h2 hx
  rw [run_bind_ok (IR.run_get o s), T.prepend_nil] at hx
  exact hk s h1 h2 o s l r s₁ h1 h2 hx

theorem memWrite' (f : Mem → Except Outcome Mem) (h : ∀ mm', f mm = .ok mm' → SKeep sb mm mm') :
    SRun sb a mm (fun _ => True) (memWrite f : M Unit) := by
  intro o s l r s₁ ha hm hx
  rw [run_memWrite] at hx
  cases hf : f s.mem with
  | error e =>
    rw [hf] at hx; cases hx; exact ⟨ha, hm ▸ sKeep_refl _ _, fun _ h' => by cases h'⟩
  | ok mm' =>
    rw [hf] at hx; cases hx
    subst hm
    exact ⟨ha, h mm' hf, fun _ _ => trivial⟩

end SRun

section
variable [Who] {sb : BlockId}

/-- **An `OpdOff` operand's evaluation** keeps the state and returns a value off `A`. -/
theorem keeps_opdEval_off {a : Addrs} {mm : Mem} (h1 : 1 ≤ sb) (ha : StrAddrs sb a) {ρ : Env}
    {op : Opd} (h : OpdOff sb ρ op) : Keeps a mm (ValOff (argvBlks sb)) (Opd.eval ρ op : M Val) :=
  fun o s l r s₁ hsa hsm hx => by
    have e : id s₁ = id s := (fixes_opdEval_off h).run hx
    simp only [id] at e
    subst e
    refine ⟨hsa, hsm, fun v hv => ?_⟩
    subst hv
    have k := (kt_opdEval_off h1 h).run (o := o) (s := s₁)
      (by show StrAddrs sb s₁.addrs; rw [hsa]; exact ha)
    rw [hx] at k
    exact k.1

/-- **The store arm's run** with `OpdOff` operands: the table is kept, the memory `SKeep`s, the
result is `unit`. -/
theorem sRun_store (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {a : Addrs} {mm : Mem}
    (h1 : 1 ≤ sb) (ha : StrAddrs sb a) (ρ : Env) (t : Ty) (v p : Opd) (al : Nat)
    (hv : OpdOff sb ρ v) (hp : OpdOff sb ρ p) :
    SRun sb a mm (· = Val.unit) (do
        let (ur, pz) ← checkInstEffect ρ (.store t v p al false none {})
        let w ← (Inst.store t v p al false none {}).exec ρ ur cfg.fp
          ((Inst.store t v p al false none {}).i2pSlice fn l) m.target
        checkCasWrite ρ (.store t v p al false none {}) w
        poisonInits pz
        nosyncLate m (.store t v p al false none {})
        pure w : M Val) := by
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  have hO : ∀ op, OpdOff sb ρ op → Keeps a mm (ValOff (argvBlks sb)) (op.eval ρ : M Val) :=
    fun op h => keeps_opdEval_off h1 ha h
  have hA : ∀ u, Keeps a mm (fun _ => True) (Val.asPtr u : M PPtr) := fun u =>
    Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_asPtr _) (mkeeps_asPtr _)
  have hR : ∀ q n al, Keeps a mm (fun _ => True) (PPtr.resolveR q n al : M (PPtr × Nat)) :=
    fun q n al => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveR q n al false)
      (mkeeps_resolveR q n al false)
  refine SRun.get_bind' fun s _ _ => SRun.keeps_bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' (hO p hp) fun _ _ => Keeps.bind' (hA _) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ =>
          Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkWrite _ _) (mkeeps_checkWrite _ _)
  refine SRun.keeps_bind' (hO v hv) fun w hw => SRun.keeps_bind' (hO p hp) fun u _ =>
    SRun.keeps_bind' (hA _) fun q _ => SRun.keeps_bind' (hR _ _ _) fun r _ => ?_
  refine SRun.bind' (SRun.memWrite' _ fun mm' h => sKeep_storeVia hw h) fun _ mm₁ _ _ => ?_
  exact SRun.ofKeeps (Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _)
    (mkeeps_poisonInits _)) fun _ _ => Keeps.pure' rfl)

end

/-! ## The case -/

/-- **`StoreCase`** (proved). -/
theorem storeCase : StoreCase := by
  intro m f o sb hc x hx hI ⟨fr, st, hx1, t0, v0, p0, al0, vol0, atm0, sp0, hhd⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have hsz := size_step hm
  have h1sb := sb_pos_av hc
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hsz hadd hstk ⊢
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  unfold fnStep at h1
  obtain ⟨_, fn, s1', _, h1a, hr1⟩ := run_bind_ok_inv h1
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1a
  obtain ⟨_, b, s2, l2, h2a, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2a
  rw [e2, e1] at hr2
  have hi : b.insts[fr.pc]? = some (.store t0 v0 p0 al0 vol0 atm0 sp0) := by
    simpa [headInst, hfe, hb] using hhd
  obtain ⟨rfl, rfl, rfl, ⟨scv, dtv, ev, hvr⟩, ⟨scp, dtp, ep, hpr⟩, hu⟩ := storeRel_of hc hfe hb hi
  rw [hi] at hr2
  simp only at hr2
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.exec (CallFrame.fn fr) st) :=
    List.mem_cons_self ..
  have hO : ∀ {sc' dt e} {op : Opd}, OpdRel m sc' dt e op →
      (∀ lvl, ArgvLvl m fr.fn lvl → opdIsLoc lvl op = false) → OpdOff sb fr.env op :=
    fun ho hl => opdOff_of_rel ho fun lvl he w hw =>
      regsOff hI.regs hfrm (fun hA => by
        have := hl lvl hA; rw [he] at this; simp [opdIsLoc] at this) w hw
  have hvo := hO hvr fun lvl hA => (hu lvl hA).1
  have hpo := hO hpr fun lvl hA => (hu lvl hA).2
  have hr3 : ((do
      let (ur, pz) ← checkInstEffect fr.env (.store t0 v0 p0 al0 false none {})
      let w ← (Inst.store t0 v0 p0 al0 false none {}).exec fr.env ur ({} : SemCfg).fp
        ((Inst.store t0 v0 p0 al0 false none {}).i2pSlice fn fr.blk) m.target
      checkCasWrite fr.env (.store t0 v0 p0 al0 false none {}) w
      poisonInits pz
      nosyncLate m (.store t0 v0 p0 al0 false none {})
      pure w : M Val) >>= fun w =>
        (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push w })) : M StepRes)).run o s
      = .ret l2 (.ok y, s') := by
    simpa only [bind_assoc, pure_bind] using hr2
  obtain ⟨_, w, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
  rw [SemM.run_pure] at h4
  cases h4
  simp only [FVM.execK_inl, Sum.inl.injEq] at h2
  subst h2
  obtain ⟨-, hk3, hw⟩ := sRun_store {} m fn fr.blk h1sb hI.addrs fr.env t0 v0 p0 al0 hvo hpo
    o s _ _ _ rfl rfl h3
  cases hw w rfl
  have hB : sb + 1 < s.mem.blocks.size := hI.bound
  refine ⟨Nat.lt_of_lt_of_le hB hsz, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hadd, hstk⟩
  · intro fr0 hfr0 k u hu'
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0
      simp only at hu'
      rw [Array.getElem?_push] at hu'
      split at hu'
      · cases hu'; exact .inl .unit
      · exact hI.regs.env fr hfrm k u hu'
    · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k u hu'
  · intro fr0 hfr0 u hu'
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0; exact hI.regs.callArgs fr hfrm u hu'
    · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu'
  · intro e he
    simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
    exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
  · intro c0 st0 h0; cases h0
  · intro r0 st0 h0; cases h0
  · intro b0 o0 hb0
    rcases hk3.2 b0 o0 with e | e
    · rw [e]; exact hI.mem.frag b0 o0 hb0
    · exact e
  · intro b0 hb0 k hk
    rw [hk3.1] at hk
    exact hI.mem.notEscaped b0 hb0 k hk

end Equiv.Whole.ArgvStrEq
