import Equiv.Sim.NoFrag4Code

/-!
# `CodeSim4` with extra facts in its ok alternative

`CodeSim4X P` is `CodeSim4.CodeSim4` whose ok alternative also gives `P μ' l' s'` at the step's
result. The call-site lemmas use it to record what `CodeOk4` does not: for `malloc`/`free`, that no
fragment byte appears and that the address table is kept (`MallocSim4.mallocCall_sim4X`,
`FreeSim4.freeCall_sim4X`), which `RelF4Walk.noFrag4_lib`/`calleeKeep4_lib'` take. `CodeSim4X.to4`
forgets `P`, so the sites' `CodeSim4` statements are corollaries. The UB and excused alternatives are
`CodeSim4`'s, unchanged.

`SiteFrag μ s ex l` is the `P` of the heap call sites: no new fragment byte
(`NoFrag4Code.NoNewFrag`, `InstrF4Mem.CodeFrag4`'s first clause), the address table kept (`hg` of
`RelF4Walk.noFrag4_lib`), every newly mapped allocation on a block with no fragment byte before
the step (`CodeFrag4`'s second clause), `NoFrag4` carried from `(μ, s, l)` to the result, and, for
a newly mapped allocation on a heap block, the block's meta after the step: not hidden, positive
alignment and the allocation's size within the block (`HeapLogged`'s conjuncts other than the log,
vacuous at `free`), and each pointer leaf of a local of the result other than `ex`
is a leaf of an old local other than `ex` or a newly mapped allocation (`CodeFrag4`'s leaf clause,
its first and last disjuncts; `SiteFrag.codeFrag4` gives `CodeFrag4` and `hg`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (MemMap VState)
open LLVM2Lean.IR (Env Ctx Inst Func Module FnId Label Ret M St instsB Who SemCfg CallTarget Term)
open FVM (Orc blockStep)
set_option autoImplicit false

namespace Equiv.Sim.CodeSim4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-- **`CodeSim4` with `P` at the ok result** (module docstring). -/
def CodeSim4X (P : MemMap → local_env → St → Prop)
    (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst) : Prop :=
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' ∧ P μ' l' s') ∨
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : CallTarget → M Ret), DeclCallOk m o call → ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s = .ret [] (.error (.ub why), s')) ∨
  (∃ (pre1 post : code dtyp) (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) (isp1 isp2 : List Inst)
      (μ1 : MemMap) (l1 : local_env) (ρ1 : Env) (σ1 : VState) (s1 : St),
    pre = pre1 ++ vi :: post ∧ isp = isp1 ++ isp2 ∧ isp1.length = pre1.length ∧
    CodeOk4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1 ∧
    (pre1 = [] → μ1 = μ ∧ l1 = l ∧ ρ1 = ρ ∧ σ1 = σ ∧ s1 = s) ∧
    ExcusedI4 genv μ1 σ1 s1.mem l1 vi)

open Equiv.Sim.NoFrag4Code (NoNewFrag) in
/-- **What a heap call site adds to `CodeOk4`** for `NoFrag4` (module docstring). -/
def SiteFrag (μ : MemMap) (s : St) (ex : Option local_id) (l : local_env)
    (μ' : MemMap) (l' : local_env) (s' : St) : Prop :=
  NoNewFrag s.mem s'.mem ∧ s'.addrs = s.addrs ∧
  (∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e →
    ∀ o q j as, s.mem.byteAt e.1 o ≠ .frag q j as) ∧
  (Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex l → Equiv.Sim.InstrF4Mem.NoFrag4 μ' s' ex l') ∧
  (∀ aid b base k fam, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
    s'.mem.meta? b = some k → k.kind = .heap fam →
    k.hidden = false ∧ 0 < k.align ∧ μ'.size aid ≤ k.size) ∧
  (∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    μ.ι.blockOf aid = none)

omit [Who] in
/-- `NoFrag4` reads only the memory and the address table. -/
theorem noFrag4_congr {μ : MemMap} {s₁ s₂ : St} {ex : Option local_id} {l : local_env}
    (hm : s₂.mem = s₁.mem) (ha : s₂.addrs = s₁.addrs)
    (h : Equiv.Sim.InstrF4Mem.NoFrag4 μ s₁ ex l) : Equiv.Sim.InstrF4Mem.NoFrag4 μ s₂ ex l := by
  intro b o q j as hf
  rw [hm] at hf
  rw [ha]
  exact h b o q j as hf

omit [Who] in
open Equiv.Sim.NoFrag4Code (NoNewFrag) in
/-- `NoFrag4` across a step that keeps `μ`, the locals and the address table and adds no fragment
byte (`free`, the memory intrinsics). -/
theorem noFrag4_of_noNewFrag {μ : MemMap} {s s' : St} {ex : Option local_id} {l : local_env}
    (h : Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex l) (hB : NoNewFrag s.mem s'.mem)
    (ha : s'.addrs = s.addrs) : Equiv.Sim.InstrF4Mem.NoFrag4 μ s' ex l := by
  intro b o q j as hf
  rw [ha]
  exact h b o q j as (hB b o q j as hf)

omit [Who] in
open Equiv.Sim.NoFrag4Code (NoNewFrag) in
/-- **`SiteFrag` of a step that keeps `μ` and the locals**: no new fragment byte and the address
table kept suffice (the fresh-block clause is vacuous). -/
theorem SiteFrag.same {μ : MemMap} {s s' : St} {ex : Option local_id} {l : local_env}
    (hB : NoNewFrag s.mem s'.mem) (ha : s'.addrs = s.addrs) : SiteFrag μ s ex l μ l s' :=
  And.intro hB (And.intro ha (And.intro (fun _ _ h1 h2 => by rw [h1] at h2; cases h2)
    (And.intro (fun h => noFrag4_of_noNewFrag h hB ha)
      (And.intro (fun _ _ _ _ _ h1 h2 => by rw [h1] at h2; cases h2)
        (fun x v hx hex addr aid hp => .inl ⟨x, v, addr, hx, hex, hp⟩)))))

omit [Who] in
/-- **`SiteFrag` gives `RelF4Walk.noFrag4_lib`'s `hfr`/`hg`**: the
conclusion's first conjunct is `InstrF4Mem.CodeFrag4 m μ μ' s s' ex l l'` written out (it is that
definition's body, so the term has that type by
unfolding); the leaf clause takes its first and last disjuncts. The second is `hg`. -/
theorem SiteFrag.codeFrag4 (m : Module) {μ : MemMap} {s : St} {ex : Option local_id}
    {l : local_env} {μ' : MemMap} {l' : local_env} {s' : St} (h : SiteFrag μ s ex l μ' l' s') :
    ((∀ b o q j as, s'.mem.byteAt b o = .frag q j as → s.mem.byteAt b o = .frag q j as) ∧
      (∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e →
        ∀ o q j as, s.mem.byteAt e.1 o ≠ .frag q j as) ∧
      ∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
        (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
        (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
          m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
          μ'.ι.blockOf aid = some (pl.blk, base)) ∨
        (∀ b base, μ'.ι.blockOf aid = some (b, base) →
          ∃ k, s'.mem.meta? b = some k ∧ k.kind = .stack) ∨
        μ.ι.blockOf aid = none) ∧
    s'.addrs.globals = s.addrs.globals := by
  obtain ⟨hB, ha, hfr, -, -, hleaf⟩ := h
  refine ⟨⟨hB, hfr, fun x v hx hex addr aid hp => ?_⟩, by rw [ha]⟩
  rcases hleaf x v hx hex addr aid hp with h | h
  · exact .inl h
  · exact .inr (.inr (.inr h))

/-- `CodeSim4X` forgets `P`. -/
theorem CodeSim4X.to4 {P : MemMap → local_env → St → Prop}
    {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (h : CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp := by
  rcases h with ⟨μ', l', ρ', σ', s', h, -⟩ | h | h
  · exact .inl ⟨μ', l', ρ', σ', s', h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- `CodeSim4X` is monotone in `P`. -/
theorem CodeSim4X.mono {P Q : MemMap → local_env → St → Prop} (hPQ : ∀ μ' l' s', P μ' l' s' → Q μ' l' s')
    {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (h : CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp) :
    CodeSim4X Q cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp := by
  rcases h with ⟨μ', l', ρ', σ', s', h, hp⟩ | h | h
  · exact .inl ⟨μ', l', ρ', σ', s', h, hPQ _ _ _ hp⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end Block

end Equiv.Sim.CodeSim4
