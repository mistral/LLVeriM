import Equiv.Whole.ArgvSealedF6
import Equiv.Whole.F6MemTypingStep
import Equiv.Whole.F6MemTypingAidsDeep
import Equiv.Whole.ProvMono6Defs
import Equiv.Whole.ArgvSealedLoadF6
import Equiv.Whole.ArgvSealedTermF6
import Equiv.Whole.PrefixLockLibBodyRet
import Equiv.Whole.PrefixLockLibIoHead
import Equiv.Whole.OpRunsToF6

/-!
# `ArgvSealed` is preserved by every `VStep6`

`argvSealed_step'` closes `ArgvSealedF6.argvSealed_step` (the closing is in
`ArgvSealedRunF6.lean`). Statement delta
against `argvSealed_step`: one new premise, `hPM : ProvMono6 p F` (`ProvMono6Defs`, a standalone
blob): a `VStep6` from a reached position does not decrease Vellvm's provenance counter. Its
discharge is in `ProvGe2F6.lean`:
`fun _ _ _ h => ProvGe2F6.vstep6_mono hM h` with `hM : ProvGe2F6.RunProvMono F`.

**Why `ProvMono6`.** `ArgvSealed`'s `ArgvHolder` includes the bottom frame's varargs block
(`mainVa`), taken at `@main`'s entry (`VMainEntry`'s `alloca`, id `next_provenance` of `s0`'s
counter). A fresh `alloca`/`malloc`/call-varargs id is `next_provenance` of the current counter. It
differs from `mainVa`'s id only if the counter has not gone back below it: `MainVaBelow`
(`mainVaBelow_reach6`). `ProvGe2` only keeps fresh ids off `argv`'s (`ArgvAid`).

**Structure.** `ArgvSealed q x` is `LocalsSealed q x ∧ MemSealed x ∧ GlobSealed x`
(`argvSealed_iff`, by `Iff.rfl`). `mainVa` is stable along `VStep6` (`mainVa_step`), so
`ArgvHolder y = ArgvHolder x` (`argvHolder_step`).
* *Globals* (`globSealed_step`): `VStep6` keeps the global environment.
* *Memory* (`memSealed_step`): `F6MemTyping.memStep_bytes` and
  `memKeepsBytes_step`; kept bytes by the old clause, copies through `NoWildAccess` and
  `argvSealed_eval` on the copy source, fill bytes carry no id, stored bytes by `ser_aidsDeep` and
  `argvSealed_eval` on the stored operand.
* *Locals*, per head (`localsSealed_step` dispatches; the hypotheses are bundled in `StepHyps`):
  - `locals_op` (`%id = op`: `OpDeepAids` on `OpRunsToF6.op_step_run`'s `RunsTo`; proved);
  - `locals_alloca` (fresh id), `locals_store` and
    `locals_comment` (locals kept), `locals_intr` (`malloc`'s fresh id; other intrinsics return no
    pointer), `locals_io` (`puts`/`putchar` return an integer);
  - `locals_load` (`deser_aidsDeep`, the memory clause, `NoWildAccess`; proved, through
    `ArgvSealedLoadF6`'s `vstep6_load`, `load_run5` and `load_sealed'`);
  - `locals_call` (callee's arguments, `CallPin`) and `locals_term` (`jump`'s `φ`s and `ret`'s value
    into the caller, `callPost`).

`argvSealed_reach6'` is `argvSealed_reach6` with `hPM`.
-/

namespace Equiv.Whole.ArgvSealedStepF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv.Corr (lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VStep EvalTo isCall)
open Equiv.Whole.GlueF4 (libIntr? libIO? LibCallStep)
open Equiv.Whole.F6 (Reach6 VStep6 VSteps6 NoWildAccess vmem)
open Equiv.Whole.ArgvSealedF6 (ArgvSealed ArgvHolder ArgvBinding mainVa EntrySealedP OpDeepAids)
open Equiv.Whole.ProvGe2Defs (ProvGe2)
open Equiv.Whole.ProvMono6Defs (ProvMono6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The three clauses -/

/-- `ArgvSealed`'s locals clause. -/
def LocalsSealed (q : mcfg dtyp) (x : VPos) : Prop :=
  ∀ fs ∈ Equiv.Whole.UBFreeF4VecPadOnly.frames x, ∀ (y : raw_id) (v : dvalue),
    Maps.lookup y (Equiv.Sim.VInstr.locals fs.2) = some v →
    (∃ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ArgvHolder x k) → ArgvBinding q fs.1 y

/-- `ArgvSealed`'s memory clause. -/
def MemSealed (x : VPos) : Prop :=
  ∀ (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (aid : Option N),
    read_byte_raw_mem (vmem x.st.1) a = some (mb, aid) → (∀ k, aid = some k → ¬ ArgvHolder x k) →
    ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ ArgvHolder x k

/-- `ArgvSealed`'s globals clause. -/
def GlobSealed (x : VPos) : Prop :=
  ∀ (g : raw_id) (v : dvalue), Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some v →
    ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k

theorem argvSealed_iff {q : mcfg dtyp} {x : VPos} :
    ArgvSealed q x ↔ LocalsSealed q x ∧ MemSealed x ∧ GlobSealed x := Iff.rfl

/-! ## `mainVa` along a step -/

/-- **`mainVa` is stable along `VStep6`**: a call pushes a caller (the bottom one stays, or becomes
the old top frame, whose `va` was `mainVa`), a return pops one, other steps keep `va` and callers. -/
theorem mainVa_step {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep6 q F x y) :
    mainVa y = mainVa x := by
  obtain ⟨⟨hS, -, -⟩ | ⟨hL, -⟩, -⟩ := h
  · cases hS with
    | instr => rfl
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 =>
      cases cs with
      | nil => rfl
      | cons c0 cs => simp only [mainVa, List.getLast?_cons, Option.map_some, Option.getD_some]
    | jump => rfl
    | ret fr c cs s s2 s3 log v fm =>
      cases cs with
      | nil => rfl
      | cons c0 cs => simp only [mainVa, List.getLast?_cons, Option.map_some, Option.getD_some]
  · cases hL <;> rfl

theorem argvHolder_step {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep6 q F x y) (k : N) :
    ArgvHolder y k ↔ ArgvHolder x k := by
  simp only [ArgvHolder, mainVa_step h]

/-- **`mainVa`'s id is at most the provenance counter.** -/
def MainVaBelow (x : VPos) : Prop :=
  ∀ va k, mainVa x = some va → Equiv.Bridge.VPtr.aid? va = some k →
    k.toNat ≤ x.st.1.state_provenance.toNat

/-! ### A returning `store` does not change the counter

A copy of `FnF4AggI64RunHypPtr0.KeepsProv` (outside this module's imports); `ProvMonoF6`
has the `≤` form. -/

/-- A memory computation that, when it returns, keeps the provenance counter. -/
private def KeepsProv {X : Type} (c : memM X) : Prop :=
  ∀ s s' x, Equiv.Ops.runMemE c s = .raise_ret (s', x) → s'.state_provenance = s.state_provenance

private theorem KeepsProv.pure {X : Type} (x : X) : KeepsProv (Pure.pure x : memM X) := by
  intro s s' y h; cases h; rfl

private theorem KeepsProv.bind {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsProv c)
    (hk : ∀ x, KeepsProv (k x)) : KeepsProv (c >>= k) := by
  intro s s' y h
  rw [show (c >>= k) = memS_bind c k from rfl, Equiv.Ops.runMemE_bind] at h
  revert h
  cases e : Equiv.Ops.runMemE c s with
  | raise_ret p =>
    intro h
    exact (hk p.2 p.1 s' y h).trans (hc s p.1 p.2 e)
  | _ => intro h; cases h

private theorem KeepsProv.lift {X : Type} (c : Vellvm.Semantics.EOU.EOU X) :
    KeepsProv (Vellvm.Semantics.Interfaces.Memory.lift c : memM X) := by
  intro s s' y h
  rw [Equiv.Ops.runMemE_lift] at h
  revert h; cases c <;> intro h <;> cases h; rfl

private theorem KeepsProv.loop {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsProv (f a)) :
    ∀ l : List A, KeepsProv (Vellvm.Utils.ListUtil.loop_monad f l)
  | [] => KeepsProv.pure ()
  | a :: l => KeepsProv.bind (hf a) fun _ => KeepsProv.loop hf l

private theorem keepsProv_write_byte (p : Equiv.Bridge.VPtr)
    (b : Vellvm.Semantics.MemoryBytes.memory_byte) : KeepsProv (Write_byte p b) := by
  intro s s' x h
  simp only [Write_byte, read_byte_raw, set_byte_raw, get_mem, upd_mem, app_mem,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq] at h
  simp only [Equiv.Ops.runMemE, Vellvm.Semantics.Interfaces.Memory.memS_bind,
    Vellvm.Semantics.Interfaces.Memory.state_get_memory] at h
  revert h
  cases hb : read_byte_raw_mem (Equiv.Ops.memV s) (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int p) with
  | none => intro h; cases h
  | some y =>
    obtain ⟨mb, al⟩ := y
    intro h
    simp only [memS_bind] at h
    split at h
    · simp only [Equiv.Ops.runMemE] at h
      cases h; rfl
    · cases h

private theorem keepsProv_write_bytes (p : Equiv.Bridge.VPtr)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) : KeepsProv (write_bytes p bs) :=
  KeepsProv.bind (KeepsProv.lift _) fun _ =>
    KeepsProv.loop (fun x => by obtain ⟨q, b⟩ := x; exact keepsProv_write_byte q b) _

/-- **`MainVaBelow` at `@main`'s entry**: the varargs `alloca` sets the counter to its block's id,
and the `store` keeps the counter. -/
theorem mainVaBelow_entry {q : mcfg dtyp} {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)}
    {s0 : FusedS} {x0 : VPos}
    (he : Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0) : MainVaBelow x0 := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, hA, hS, rfl⟩ := he
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  injection hva with hva
  injection hva with hva
  subst hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  obtain ⟨wb, hw⟩ := Equiv.Ops.runMemE_store_write σ1 _ _ _ _ hS'
  have hp2 := keepsProv_write_bytes _ wb σ1 σ2 () hw
  intro va k hva hk
  cases hva
  cases hk
  change _ ≤ σ2.state_provenance.toNat
  rw [hp2, ← hσ1]
  exact Nat.le_refl _

/-- `MainVaBelow` along the run: it holds at `VMainEntry` (the varargs `alloca` sets the counter
to its id) and `ProvMono6` with `mainVa_step` carries it. -/
theorem mainVaBelow_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hPM : ProvMono6 p F) (hx : Reach6 p F x) : MainVaBelow x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := hx
  have h0 : Reach6 p F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  have hI := mainVaBelow_entry he
  clear ht he
  induction hs with
  | refl => exact hI
  | @step x y z hxy _ ih =>
    refine ih (Equiv.Whole.F6Mutations.Reach6.steps h0 (.step hxy (.refl _))) ?_
    intro va k hva hk
    rw [mainVa_step hxy] at hva
    exact Nat.le_trans (hI va k hva hk) (hPM x y h0 hxy)

/-- **A fresh id is not an `ArgvHolder`**: `next_provenance` of a reached counter is above `2`
(`ProvGe2`) and above `mainVa`'s id (`MainVaBelow`). -/
theorem fresh_not_argvHolder {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hPG : ProvGe2 p F) (hPM : ProvMono6 p F) (hx : Reach6 p F x) :
    ¬ ArgvHolder x (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      x.st.1.state_provenance) := by
  have hgt := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance = k at hgt ⊢
  rintro (hk | ⟨va, hva, hk⟩)
  · have h2 := hPG x hx
    rcases hk with rfl | rfl
    · simp only [show (N.ofNat 1).toNat = 1 from rfl] at hgt; omega
    · simp only [show (N.ofNat 2).toNat = 2 from rfl] at hgt; omega
  · have := mainVaBelow_reach6 hPM hx va k hva hk
    omega

/-! ## The hypotheses of a case -/

/-- **The hypotheses every case lemma gets** at the step's source `x` (those of `argvSealed_step'`
but the step itself). -/
structure StepHyps (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop where
  corr : ∃ (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module), Equiv.Corr.CorrWith ws (lower p) m
  inF6 : Equiv.Fragment.InF6 p
  noWild : NoWildAccess p
  opDeep : OpDeepAids p
  provGe2 : ProvGe2 p F
  provMono : ProvMono6 p F
  reach : Reach6 p F x
  sealed : ArgvSealed (lower p) x

/-! ## Globals and memory -/

/-- **Globals** (proved): `VStep6` keeps the global environment, and `ArgvHolder` is stable. -/
theorem globSealed_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (hH : StepHyps p F x)
    (hxy : VStep6 (lower p) F x y) : GlobSealed y := by
  intro g v hv k hk hA
  have hg : Equiv.Sim.VInstr.globals y.st = Equiv.Sim.VInstr.globals x.st := hxy.2
  rw [hg] at hv
  exact hH.sealed.2.2 g v hv k hk ((argvHolder_step hxy k).1 hA)

/-- **The premises of `sealed_atom5` for an operand of `x`'s head** (as in `argvSealed_opd`): it is
an F5 atom (`atomD5_of_opd`) and mentions no `argv` binding (`instr_not_mentions_argv`). -/
theorem opd_atom_mentions {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) {iid : instr_id} {ins : instr dtyp}
    {md : List (metadata dtyp)} {c : code dtyp} {o : dtyp × exp dtyp}
    (hcode : x.top.code = ((iid, ins), md) :: c) (ho : o ∈ Equiv.Corr.instrOpdsD ins) :
    Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (lower p)) o.2 = true ∧
      ∀ y, ArgvBinding (lower p) x.top.bmap y → Equiv.Corr.mentionsD y o.2 = false := by
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ :=
    Equiv.Whole.PrefixLockDefBmap.Reach4.head_in_def (Equiv.Whole.F6.reach4_of_reach6 hx) hcode
  have hi0 : ((iid, ins), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  refine ⟨Equiv.Whole.ArgvSealedF6.atomD5_of_opd hp hd0
    (Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0) hi0 ho, ?_⟩
  rintro y ⟨d, hd, hbm, hy⟩
  obtain ⟨b, pre, hb, hbc⟩ :=
    (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix (Equiv.Whole.F6.reach4_of_reach6 hx)).1
  rw [hbm] at hb
  have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hi : ((iid, ins), md) ∈ b.blk_code := by
    rw [hbc, hcode]; exact List.mem_append_right _ List.mem_cons_self
  exact Equiv.Whole.ArgvSealedF6.mentionsD_of_instrOpdsD ho
    (Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hd) hy hbd hi)

/-- **An operand of `x`'s head carries no `ArgvHolder` deep id** (`sealed_atom5` through any
runner context). -/
theorem opd_sealed {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hH : StepHyps p F x)
    {iid : instr_id} {ins : instr dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    {o : dtyp × exp dtyp} (hcode : x.top.code = ((iid, ins), md) :: c)
    (ho : o ∈ Equiv.Corr.instrOpdsD ins) {ctx} {s1 : FusedS} {v : dvalue}
    (hev : Equiv.Sim.VInstr.TauTo (Equiv.Sim.VInstr.VRun ctx (denote_exp' (some o.1) o.2) x.st)
      (ITree.Ret (s1, v))) :
    ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k :=
  have h := opd_atom_mentions hH.inF6 hH.reach hcode ho
  Equiv.Whole.ArgvSealedF6.sealed_atom5 ctx _ x hH.sealed o.1 o.2 h.1 h.2 s1 v hev

/-- **Memory**: every byte of `y`'s memory comes from `StepBytes`' four arms
(`memStep_bytes`):
* kept: `x`'s memory clause;
* copied (`llvm.memcpy`/`llvm.memmove`): the source operand has one id (`NoWildAccess`), not an
  `ArgvHolder` (`opd_sealed`), and the source byte's owner is that id or a wildcard
  (`access_allowed`), so `x`'s memory clause applies to the source byte;
* fill: no id;
* stored: `ser_aidsDeep` and `opd_sealed` on the stored operand. -/
theorem memSealed_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (hH : StepHyps p F x)
    (hxy : VStep6 (lower p) F x y) : MemSealed y := by
  have hs := Equiv.Whole.F6MemTyping.memStep_bytes hH.inF6 hH.reach hxy
  have hA := argvHolder_step hxy
  intro z mb o hz hpre k hk hAy
  have hAx := (hA k).1 hAy
  rcases hs z mb o hz with hkept | ⟨sp, z', o', hcs, hr, hac⟩ | hn | ⟨t, ev, v, bs, hst, hbs, hm⟩
  · exact hH.sealed.2.1 z mb o hkept (fun k' h' hA' => hpre k' h' ((hA k').2 hA')) k hk hAx
  · obtain ⟨id, dt, n, args, anns, md, c, a, hcode, hn, ha1, hev⟩ := hcs
    have ho : a.1 ∈ Equiv.Corr.instrOpdsD
        (INSTR_Call (dt, EXP_Ident (ID_Global (Name n))) args anns []) := by
      simp only [Equiv.Corr.instrOpdsD, List.mem_map]
      exact ⟨a, List.mem_of_getElem? ha1, rfl⟩
    have hsp := opd_sealed hH hcode ho hev
    have hk1 : ∃ k1, Equiv.Bridge.VPtr.aid? sp = some k1 := by
      cases hq : Equiv.Bridge.VPtr.aid? sp with
      | some k1 => exact ⟨k1, rfl⟩
      | none =>
        exfalso
        have hat := opd_atom_mentions hH.inF6 hH.reach hcode ho
        have hval := Equiv.Whole.F6MemTyping.atomVal5_of_vrun _ _ a.1.1 a.1.2 hat.1 _ _ _ hev
        refine hH.noWild F x hH.reach ⟨a.1, sp, ?_,
          fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ hval, hq⟩
        rcases args with _ | ⟨a0, _ | ⟨a1, rest⟩⟩ <;> simp at ha1
        subst ha1
        simp only [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess,
          Equiv.Whole.GlueF4.headMemIntr, hcode]
        rcases hn with h | h <;>
          simp [Equiv.Corr.memIntr?, h, Equiv.Whole.GlueF4.intrAccesses]
    obtain ⟨k1, hk1⟩ := hk1
    have hnk1 : ¬ ArgvHolder x k1 :=
      hsp k1 (by simp [Equiv.Whole.AidsDeep.dvAidsDeep, hk1])
    refine hH.sealed.2.1 z' mb o' hr (fun k' h' hA' => ?_) k hk hAx
    subst h'
    obtain ⟨zz, pr⟩ := sp
    rcases pr with _ | _ | ⟨k2, _ | ⟨k3, l⟩⟩ <;> simp [Equiv.Bridge.VPtr.aid?] at hk1
    subst hk1
    simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
    rw [Equiv.Bridge.Num.N_eqb_toNat, beq_iff_eq] at hac
    exact hnk1 (Equiv.Bridge.Num.N_toNat_inj hac ▸ hA')
  · rcases hn with ⟨w, rfl⟩ | rfl <;>
      simp [Equiv.Whole.GlueF4.mbAids, Vellvm.Semantics.MemoryBytes.poison_memory_byte,
        Equiv.Whole.GlueF4.mbitAids] at hk
  · obtain ⟨id, pa, anns, md, c, hcode, he⟩ := hst
    have ho : (t, ev) ∈ Equiv.Corr.instrOpdsD (INSTR_Store (t, ev) pa anns) := by
      simp [Equiv.Corr.instrOpdsD]
    exact opd_sealed hH hcode ho (Equiv.Whole.RunHypF3Reach.RunsTo.vrun he) k
      (Equiv.Whole.F6MemTyping.ser_aidsDeep hbs mb hm k hk) hAx

/-! ## `puts`/`putchar`: the call's arguments and the body's return value

Ingredients of `locals_io`. `StO` (`PrefixLockLibBodyRet`) for the F5 argument evaluation
(`denote_call_args` of `tatomD5` operands with `immarg`-only attributes: local and global reads,
literals, aggregates of them), and `RetO` with the deep aids for the return value of
`puts`/`putchar` (an integer). -/

section IoArgs
open Equiv.Whole.PrefixLockLibBodyRet (StO StO.of_NFS StO.bind NFS RetO RetO.bind RetO.ret RetO.true RetO.map RetO.raise RetO.raiseUB)
open Equiv.Whole.PrefixLockLibBodyTail (OutTo.tau_ret_inv OutTo.ret_ret)
open Equiv.Sim.VInstr (VRun VRun_ret VRun_bind lrE glE locals globals)
open Vellvm.Semantics.Handlers.Local Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

private theorem stO_lread (ctx : CallE ~> CFGtop) (x : raw_id) : StO ctx (Vis (lrE x) Ret) := by
  intro s s1 v w h
  cases hl : Maps.lookup x (locals s) with
  | some u =>
    rw [Equiv.Sim.VInstr.VRun_read ctx x Ret s u hl, VRun_ret] at h
    cases OutTo.ret_ret (OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))); rfl
  | none =>
    obtain ⟨m, ⟨f, stk⟩, g⟩ := s
    simp only [locals] at hl
    simp only [VRun, lrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls,
      Vellvm.Semantics.Handlers.Stack.handle_local_stack,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
      ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.PrefixLockLibCallIo.not_outTo_empty _ _ h).elim

private theorem stO_gread (ctx : CallE ~> CFGtop) (x : raw_id) : StO ctx (Vis (glE (GlobalRead x)) Ret) := by
  intro s s1 v w h
  cases hl : Maps.lookup x (globals s) with
  | some u =>
    rw [Equiv.Sim.VInstr.VRun_gread ctx x Ret s u hl, VRun_ret] at h
    cases OutTo.ret_ret (OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))); rfl
  | none =>
    obtain ⟨m, ls, g⟩ := s
    simp only [globals] at hl
    simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.PrefixLockLibCallIo.not_outTo_empty _ _ h).elim

private theorem stO_ret (ctx : CallE ~> CFGtop) {X : Type} (x : X) : StO ctx (Ret x : CFGtop X) :=
  StO.of_NFS ctx (.ret x)

private theorem stO_eou (ctx : CallE ~> CFGtop) {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    StO ctx (EOU_to_itree r : CFGtop X) :=
  StO.of_NFS ctx (Equiv.Whole.PrefixLockLibBodyRet.NFS.eou r)

open Equiv.Sim.InstrF2 Equiv.Sim.VInstr in
mutual
private theorem stO_atom5 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) : StO ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact stO_gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact stO_lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact stO_eou ctx _
  | EXP_Float f => rw [Equiv.Sim.OpdF5.denote_exp'_float]; exact stO_eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact stO_ret ctx _
                  · rw [denote_exp'_true]; exact stO_ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact stO_ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact stO_eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact stO_ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact stO_ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
private theorem stO_atom5L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) :
    StO ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact stO_ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact StO.bind (stO_atom5 ctx gl t e h.1.2) fun _ =>
      StO.bind (stO_atom5L ctx gl es h.2) fun _ => stO_ret ctx _
end

private theorem stO_callArgs5 (ctx : CallE ~> CFGtop) (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    StO ctx (denote_call_args args msg)
  | [], _ => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact stO_ret ctx _
  | ((t, e), at') :: args, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    have ih := stO_callArgs5 ctx gl msg args hA
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l] at ih ⊢
    exact StO.bind (stO_atom5 ctx gl t e
      (by simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hte; exact hte.2)) fun _ =>
      StO.bind ih fun _ => stO_ret ctx _

/-- The postcondition of a library body: a returned value carries no deep aid. -/
private def NoDeepR (y : exc ⊕ dvalue) : Prop :=
  ∀ v, y = .inr v → Equiv.Whole.AidsDeep.dvAidsDeep v = []

private theorem retO_deep_puts (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    RetO ctx NoDeepR (Vellvm.Semantics.Libraries.puts_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.puts_denotation
  dsimp only
  split
  · refine RetO.map (Q := fun v => Equiv.Whole.AidsDeep.dvAidsDeep v = []) _ ?_
      fun _ hx v hv => by cases hv; exact hx
    split
    · simp only [ITree.bind_eq, ITree.pure_eq]
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      exact RetO.ret ctx rfl
    · exact RetO.raiseUB ctx _
  · exact RetO.raise ctx _

private theorem retO_deep_putchar (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp)
    (args : List (dtyp × dvalue)) :
    RetO ctx NoDeepR (Vellvm.Semantics.Libraries.putchar_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.putchar_denotation
  dsimp only
  split
  · refine RetO.map (Q := fun v => Equiv.Whole.AidsDeep.dvAidsDeep v = []) _ ?_
      fun _ hx v hv => by cases hv; exact hx
    split
    · split
      · simp only [ITree.bind_eq, ITree.pure_eq]
        exact RetO.bind (RetO.true ctx _) fun _ _ => RetO.ret ctx rfl
      · exact RetO.raiseUB ctx _
    · exact RetO.raiseUB ctx _
  · exact RetO.raise ctx _

end IoArgs

/-! ## Locals: the case lemmas -/

section Cases
variable {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}

/-- **A step that changes only the top frame's locals** keeps `LocalsSealed` when each new binding
is an old one or carries no `ArgvHolder` id (the `LocalsSealed` twin of
`UBFreeF4VecPadOnly.LibStep.vecPadOnly_topL`). -/
theorem localsSealed_top {q : mcfg dtyp} {x y : VPos} (hA : ∀ k, ArgvHolder y k ↔ ArgvHolder x k)
    (hb : y.top.bmap = x.top.bmap) (hc : y.callers = x.callers)
    (hloc : ∀ z v, Maps.lookup z (Equiv.Sim.VInstr.locals y.st) = some v →
      (∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k) ∨
        Maps.lookup z (Equiv.Sim.VInstr.locals x.st) = some v)
    (h : LocalsSealed q x) : LocalsSealed q y := by
  intro fs hfs z v hz hex
  obtain ⟨k, hk, hAk⟩ := hex
  have hAk' := (hA k).1 hAk
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, hc, hb, List.mem_cons] at hfs
  rcases hfs with rfl | hfs
  · rcases hloc z v hz with hn | hold
    · exact absurd hAk' (hn k hk)
    · exact h (x.top.bmap, x.st) (by simp [Equiv.Whole.UBFreeF4VecPadOnly.frames]) z v hold
        ⟨k, hk, hAk'⟩
  · exact h fs (by simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.mem_cons]; exact .inr hfs)
      z v hz ⟨k, hk, hAk'⟩

/-- **A step that keeps the top frame's map, the callers and the top locals** keeps
`LocalsSealed`. -/
theorem localsSealed_keep {q : mcfg dtyp} {x y : VPos} (hA : ∀ k, ArgvHolder y k ↔ ArgvHolder x k)
    (hb : y.top.bmap = x.top.bmap) (hc : y.callers = x.callers)
    (hl : Equiv.Sim.VInstr.locals y.st = Equiv.Sim.VInstr.locals x.st)
    (h : LocalsSealed q x) : LocalsSealed q y :=
  localsSealed_top hA hb hc (fun _ _ hz => .inr (hl ▸ hz)) h

/-- **A non-call, non-library head** steps by `VStep.instr`: `y`'s top frame is `x`'s with the code
advanced, the callers are kept, and the state is a run of the head. -/
theorem instr_step_of (hxy : VStep6 (lower p) F x y) {i : Equiv.Whole.RunHypF3.VInstrT}
    {c : code dtyp} (hcode : x.top.code = i :: c) (hnc : isCall i = false)
    (hli : libIntr? i = none) (hio : libIO? (lower p) i = false) :
    y.top.bmap = x.top.bmap ∧ y.callers = x.callers ∧
      Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () y.st := by
  obtain ⟨⟨hS, -, -⟩ | ⟨hL, hHd⟩, -⟩ := hxy
  · cases hS with
    | instr fr i' c' cs s s' log log' hc _ hrun =>
      rw [hc] at hcode; cases hcode; exact ⟨rfl, rfl, hrun⟩
    | call fr i' c' cs s s1 log dt cc fv args kV dfg b0 hc hcall =>
      rw [hc] at hcode; cases hcode; rw [hnc] at hcall; cases hcall
    | jump fr cs s s' s'' log tgt b hc => rw [hc] at hcode; cases hcode
    | ret fr cl cs s s2 s3 log v fm hc => rw [hc] at hcode; cases hcode
  · rw [hHd i c hcode hli] at hio; cases hio

/-- The locals after `callWrite id v`: the new binding is `v`, the others are old (as
`UBFreeF4VecPadOnly.LibStep.callWrite_lookup`). -/
theorem callWrite_lookup6 (id : instr_id) (v : dvalue) (st : FusedS) (z : raw_id) (w : dvalue)
    (h : Maps.lookup z (Equiv.Sim.VInstr.locals (Equiv.Sim.Call.callWrite id v st)) = some w) :
    w = v ∨ Maps.lookup z (Equiv.Sim.VInstr.locals st) = some w := by
  cases id with
  | IVoid _ => exact .inr h
  | IId z' =>
    simp only [Equiv.Sim.Call.callWrite, Equiv.Sim.VInstr.locals_withLocals,
      Equiv.Sim.RMLaw.lookup_add] at h
    split at h
    · cases h; exact .inl rfl
    · exact .inr h

open Vellvm.Semantics.IntrinsicsDefinitions in
/-- **An intrinsic other than `malloc` returns `NONE`** (`handle_intrinsicM`: `memcpy`, `memmove`,
`memset` and `free` all end in `pure (.inr NONE)`). -/
theorem intr_ret_none (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (va : Option _)
    (σ σ' : Equiv.Bridge.VState) (v : dvalue) (hml : lookup_intrinsic f ≠ some .Intr_malloc)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (IntrinsicE.Intrinsic t f args va)) σ =
      .raise_ret (σ', .inr v)) :
    v = Vellvm.Semantics.Implementations.Memory.NONE := by
  simp only [handle_intrinsicM] at h
  rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
  cases h1 : Equiv.Ops.runMemE (lift (Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base
      (List.map Prod.snd args)) : memM _) σ with
  | raise_ret p =>
    rw [h1] at h
    obtain ⟨σ1, bs⟩ := p
    change Equiv.Ops.runMemE _ σ1 = _ at h
    split at h
    · exact (Equiv.Whole.RelF4.LibInv.runMemE_then_inr h).2
    · exact (Equiv.Whole.RelF4.LibInv.runMemE_then_inr h).2
    · exact (Equiv.Whole.RelF4.LibInv.runMemE_then_inr h).2
    · exact absurd ‹_› hml
    · exact (Equiv.Whole.RelF4.LibInv.runMemE_then_inr h).2
    · cases h
  | _ => rw [h1] at h; cases h

/-- **`%id = op`**: the step's run of `op` is a
`RunsTo` that keeps the state (`OpRunsToF6.op_step_run`, through `runsTo_of_vrun_op5`), so
`OpDeepAids` puts each deep id of the result in an operand's value, and `argvSealed_eval` keeps
`ArgvHolder` ids out of that. -/
theorem locals_op (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y) {id : raw_id}
    {op : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ((.IId id, INSTR_Op op), md) :: c) : LocalsSealed (lower p) y := by
  obtain ⟨hrun, htop, hcal⟩ := OpRunsToF6.vstep6_op hxy hcode
  obtain ⟨v, hR, hy⟩ := OpRunsToF6.op_step_run hH.inF6 hH.reach hcode hrun
  -- the result carries no `ArgvHolder` id (`OpDeepAids`, then `argvSealed_eval` on an operand)
  have hv : ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k := by
    intro k hk
    obtain ⟨o, ho, w, hev', hkw⟩ := hH.opDeep F x id op md c x.st v hH.inF6 hH.reach hcode hR k hk
    have ho' : o ∈ Equiv.Corr.instrOpdsD (INSTR_Op op) := ho
    have hat := opd_atom_mentions hH.inF6 hH.reach hcode ho'
    exact ArgvSealedF6.argvSealed_eval hH.sealed hat.1 hat.2 hev' k hkw
  -- the frames of `y`
  intro fs hfs y' w hw hk
  have hk' : ∃ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep w, ArgvHolder x k := by
    obtain ⟨k, hk1, hk2⟩ := hk; exact ⟨k, hk1, (argvHolder_step hxy k).1 hk2⟩
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.mem_cons, hcal] at hfs
  rcases hfs with rfl | hfs
  · simp only [htop]
    rw [hy, Equiv.Sim.VInstr.locals_withLocals] at hw
    by_cases hj : id = y'
    · subst hj
      rw [Equiv.Sim.RMLaw.lookup_add_eq] at hw
      cases hw
      obtain ⟨k, hk1, hk2⟩ := hk'
      exact absurd hk2 (hv k hk1)
    · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hj] at hw
      exact hH.sealed.1 _ List.mem_cons_self y' w hw hk'
  · exact hH.sealed.1 fs (List.mem_cons_of_mem _ hfs) y' w hw hk'

/-- **`%id = load t, pa`**: `NoWildAccess`
gives `pa` one id, not an `ArgvHolder` (`argvSealed_eval`); the loaded bytes are that block's, so
`MemSealed x` (a `load` keeps memory) and `deser_aidsDeep` keep `ArgvHolder` ids out of the
result. -/
theorem locals_load (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y) {id : raw_id}
    {t : dtyp} {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hcode : x.top.code = ((.IId id, INSTR_Load t pa anns), md) :: c) :
    LocalsSealed (lower p) y := by
  obtain ⟨hrun, htop, hcal⟩ := ArgvSealedF6.vstep6_load hxy hcode
  obtain ⟨pt, e⟩ := pa
  have hx4 := F6.reach4_of_reach6 hH.reach
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ := PrefixLockDefBmap.Reach4.head_in_def hx4 hcode
  have hi0 : ((IId id, INSTR_Load t (pt, e) anns), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  have hvb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0
  have hmd := Equiv.Whole.UBFreeF4VecPadOnly.MemStep.loadMdNone_of_posOnly md
    (ArgvSealedF6.instrMd_of_inF6 hH.inF6 hd0 hvb hi0)
  have ho : (pt, e) ∈ Equiv.Corr.instrOpdsD (INSTR_Load t (pt, e) anns) := by
    simp [Equiv.Corr.instrOpdsD]
  have hat := ArgvSealedF6.atomD5_of_opd hH.inF6 hd0 hvb hi0 ho
  obtain ⟨a, σ', v, hav, hR, hy⟩ :=
    ArgvSealedF6.load_run5 F _ id t pt e anns md x.top.va x.st y.st hmd hat hrun
  have hev : EvalTo F (some pt) e x.st a := fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ e k _ a hav
  -- the address carries no `ArgvHolder` id (`argvSealed_eval`: `e` does not mention `argv`)
  have hna := ArgvSealedF6.argvSealed_eval hH.sealed hat (by
    rintro y' ⟨d, hd, hbm, hy'⟩
    obtain ⟨b, pre, hb, hbc⟩ := (PrefixLockCodeSuffix.Reach4.codeSuffix hx4).1
    rw [hbm] at hb
    have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
    have hi : ((IId id, INSTR_Load t (pt, e) anns), md) ∈ b.blk_code := by
      rw [hbc, hcode]; exact List.mem_append_right _ List.mem_cons_self
    exact ArgvSealedF6.mentionsD_of_instrOpdsD ho (Equiv.Corr.instr_not_mentions_argv
      (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hH.inF6 hd) hy' hbd hi)) hev
  -- and has one allocation id (`NoWildAccess`)
  have ha : ∀ p', a = DVALUE_Base (DVALUE_Pointer p') →
      ∃ aid, Equiv.Bridge.VPtr.aid? p' = some aid ∧ ¬ ArgvHolder x aid := by
    rintro p' rfl
    cases hid : Equiv.Bridge.VPtr.aid? p' with
    | none =>
      exact absurd ⟨(pt, e), p', by simp [F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hcode],
        hev, hid⟩ (hH.noWild F x hH.reach)
    | some aid => exact ⟨aid, rfl, hna aid (by simp [Equiv.Whole.AidsDeep.dvAidsDeep, hid])⟩
  obtain ⟨-, hv⟩ := ArgvSealedF6.load_sealed' hH.sealed t a ha hR
  -- the frames of `y`
  intro fs hfs y' w hw hk
  have hk' : ∃ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep w, ArgvHolder x k := by
    obtain ⟨k, hk1, hk2⟩ := hk; exact ⟨k, hk1, (argvHolder_step hxy k).1 hk2⟩
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.mem_cons, hcal] at hfs
  rcases hfs with rfl | hfs
  · simp only [htop]
    rw [hy, Equiv.Sim.VInstr.locals_withLocals] at hw
    by_cases hj : id = y'
    · subst hj
      rw [Equiv.Sim.RMLaw.lookup_add_eq] at hw
      cases hw
      obtain ⟨k, hk1, hk2⟩ := hk'
      exact absurd hk2 (hv k hk1)
    · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hj] at hw
      exact hH.sealed.1 _ List.mem_cons_self y' w hw hk'
  · exact hH.sealed.1 fs (List.mem_cons_of_mem _ hfs) y' w hw hk'

/-- **`%id = alloca t`**: the result's id is fresh (`fresh_not_argvHolder`). -/
theorem locals_alloca (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y) {id : raw_id}
    {t : dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ((.IId id, INSTR_Alloca t anns), md) :: c) : LocalsSealed (lower p) y := by
  obtain ⟨hb, hcs, hrun⟩ := instr_step_of hxy hcode rfl rfl rfl
  refine localsSealed_top (argvHolder_step hxy) hb hcs ?_ hH.sealed.1
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
  obtain ⟨env, G, C, envX, ha, iid, ins, hi1, hX⟩ :=
    Equiv.Whole.F6MemTyping.lower_head_instrX hH.inF6 hd hbk hi
  simp only [Prod.mk.injEq] at hi1
  obtain ⟨hid, hins⟩ := hi1
  simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
  cases ins <;> simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap,
    reduceCtorEq] at hins
  rename_i t0 anns0
  injection hins with h1 h2
  subst h1 h2
  rcases hX with (h | h) | ⟨-, h⟩
  · simp [Equiv.Fragment.instrOk] at h
  · simp at h
  cases iid with
  | IVoid _ => simp [Equiv.FragX.instrF3] at h
  | IId _ =>
  simp only [Equiv.FragX.instrF3, Bool.and_eq_true, List.all_eq_true] at h
  have hne := Equiv.Corr.numElems_none (anns := List.map _ anns0) (by
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨a, ha', rfl⟩
    exact Equiv.Corr.LowerF3.allocaAnn_ft env a (h.2 a ha'))
  have hv := Equiv.Whole.F6MemTyping.memTyOk_not_void env 6 t0 h.1
  obtain ⟨σ', v, hR, hs⟩ := Equiv.Whole.RelF4.alloca_run_inv F id _ _ md x.top.va x.st y.st hne hv hrun
  rw [Equiv.Ops.AllocaAux.alloca_run _ 1 _ x.st.1 hv] at hR
  cases hR
  intro z w hz
  rw [hs, Equiv.Sim.VInstr.locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hz
  split at hz
  · cases hz
    left
    intro k hk
    simp only [Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?, Option.toList_some,
      List.mem_singleton] at hk
    subst hk
    exact fresh_not_argvHolder hH.provGe2 hH.provMono hH.reach
  · exact .inr hz

/-- **`store`**: no local changes. -/
theorem locals_store (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y) {iid : instr_id}
    {v pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hcode : x.top.code = ((iid, INSTR_Store v pa anns), md) :: c) :
    LocalsSealed (lower p) y := by
  obtain ⟨hb, hcs, hrun⟩ := instr_step_of hxy hcode rfl rfl rfl
  refine localsSealed_keep (argvHolder_step hxy) hb hcs ?_ hH.sealed.1
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
  obtain ⟨env, G, C, envX, ha, id, ins, hi1, hX⟩ :=
    Equiv.Whole.F6MemTyping.lower_head_instrX hH.inF6 hd hbk hi
  simp only [Prod.mk.injEq] at hi1
  obtain ⟨hid, hins⟩ := hi1
  simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
  cases ins <;> simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap,
    reduceCtorEq] at hins
  rename_i v0 pa0 anns0
  rcases v0 with ⟨t0, e0⟩
  rcases pa0 with ⟨pt0, pe0⟩
  injection hins with h1 h2 h3
  subst hid h1 h2 h3
  cases iid with
  | IId _ => rcases hX with (h | h) | ⟨-, h⟩ <;> simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
  | IVoid n =>
    rcases hX with (h | h) | ⟨-, h⟩
    · simp [Equiv.Fragment.instrOk] at h
    · simp at h
    simp only [Equiv.FragX.instrF3, Bool.and_eq_true] at h
    have hpt := Equiv.Corr.LowerF3.ptrD_ft env pt0 h.1.1.2
    have hv := Equiv.Corr.LowerF5.atomD5_ft env envX.gl e0
      (Equiv.Whole.F6MemTyping.atomX6_5 _ _ h.1.1.1.2)
    have hpe := Equiv.Corr.LowerF5.atomD5_ft env envX.gl pe0
      (Equiv.Whole.F6MemTyping.atomX6_5 _ _ h.1.2)
    generalize Vellvm.Syntax.TypToDtyp.typ_to_dtyp env pt0 = pt' at hpt hrun
    have hpt' : pt' = .DTYPE_Base .DTYPE_Pointer := by
      cases pt' <;> simp [Equiv.Corr.ptrD] at hpt
      rename_i b; cases b <;> simp at hpt ⊢
    subst hpt'
    obtain ⟨w, a, σ', -, -, hs⟩ :=
      Equiv.Whole.F6MemTyping.store_run5 F envX.gl n _ _ _ _ md x.top.va x.st y.st hv hpe hrun
    rw [hs]; rfl

/-- **A comment**: the state is kept. -/
theorem locals_comment (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y) {iid : instr_id}
    {str : string} {md : List (metadata dtyp)}
    {c : code dtyp} (hcode : x.top.code = ((iid, INSTR_Comment str), md) :: c) :
    LocalsSealed (lower p) y := by
  obtain ⟨hb, hcs, hrun⟩ := instr_step_of hxy hcode rfl rfl rfl
  refine localsSealed_keep (argvHolder_step hxy) hb hcs ?_ hH.sealed.1
  rw [Equiv.Whole.RelF4.comment_run F iid str md x.top.va x.st y.st hrun]

/-- **An intrinsic call** (`malloc`, `free`, `llvm.mem*`): `malloc`'s result is fresh,
the others' results carry no id. -/
theorem locals_intr (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {n : string}
    (hcode : x.top.code = i :: c) (hn : libIntr? i = some n) : LocalsSealed (lower p) y := by
  have hA := argvHolder_step hxy
  have hS := hH.sealed.1
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
  obtain ⟨⟨-, hNL, -⟩ | ⟨hL, -⟩, -⟩ := hxy
  · rw [(hNL i c hcode).1] at hn; cases hn
  cases hL with
  | io fr i' c' cs s s1 s' log dt cc fv args kV ld bs hc hrun hn' =>
    simp only at hcode; rw [hc] at hcode; cases hcode; rw [hn] at hn'; cases hn'
  | intr fr i' c' cs s s' log log' n' hc hli hrun hlog =>
    simp only at hcode; rw [hc] at hcode; cases hcode
    rw [hn] at hli; cases hli
    obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
      Equiv.Whole.F6MemTyping.libIntr_run_inv6 hH.inF6 F _ fr.va s _ n hn ⟨d, b, hd, hbk, hi⟩ hrun
    refine localsSealed_top hA rfl rfl ?_ hS
    intro z w hz
    rcases callWrite_lookup6 _ _ _ z w hz with rfl | hold
    · left
      by_cases hml : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
      · obtain ⟨addr, rfl⟩ := Equiv.Whole.RelF4.malloc_intr_aid _ _ _ _ _ _ _ hml hσ
        intro k hk
        simp only [Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?, Option.toList_some,
          List.mem_singleton] at hk
        subst hk
        exact fresh_not_argvHolder hH.provGe2 hH.provMono hH.reach
      · rw [intr_ret_none _ _ _ _ _ _ _ hml hσ]
        intro k hk
        simp [Equiv.Whole.AidsDeep.dvAidsDeep, Vellvm.Semantics.Implementations.Memory.NONE] at hk
    · exact .inr hold

/-- **`puts`/`putchar`**: the result is an integer. -/
theorem locals_io (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hcode : x.top.code = i :: c) (hn : libIntr? i = none) (hio : libIO? (lower p) i = true) :
    LocalsSealed (lower p) y := by
  have hA := argvHolder_step hxy
  have hS := hH.sealed.1
  have hL := Equiv.Whole.PrefixLockRetResume.reach4_libTable (Equiv.Whole.F6.reach4_of_reach6 hH.reach)
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
  obtain ⟨⟨-, hNL, -⟩ | ⟨hL', -⟩, -⟩ := hxy
  · rw [(hNL i c hcode).2] at hio; cases hio
  cases hL' with
  | intr fr i' c' cs s s' log log' n' hc hli hrun hlog =>
    simp only at hcode; rw [hc] at hcode; cases hcode; rw [hn] at hli; cases hli
  | io fr i' c' cs s s1 s' log dt cc fv args kV ld bs hc hrun hni hlk hld =>
    simp only at hcode hL ⊢; rw [hc] at hcode; cases hcode
    obtain ⟨h1, k', h2, h3⟩ := hrun (Equiv.Sim.VInstr.VRunner (mcfg_ctx F) Unit) rfl
      (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
    simp only [Equiv.Sim.VInstr.VRunner, Equiv.Sim.VInstr.VRun_ret, bind_ret_r] at h1 h2 h3
    have hO := Equiv.Whole.GlueF4.OutTo.pre (h1.trans h2) (.out (Equiv.Whole.GlueF4.OutTo.of_TauTo h3))
    obtain ⟨pt, n, dt0, cargs, anns, obs, md, rfl, hpn, hdecl⟩ :=
      Equiv.Whole.PrefixLockLocalsStep.libIO?_inv hio
    have hie : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (EXP_Ident (ID_Global (Name n)) : exp dtyp) = none := hni
    simp only [denote_instr, hie, Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq,
      ITree.bind_eq, ITree.pure_eq] at hO
    have hGs := Equiv.Whole.PrefixLockLocalsStep.libTable_lib hL hpn hdecl
    obtain ⟨hc5, hmdp⟩ := Equiv.Whole.F6MemTyping.callOkD5_of_inF6' hH.inF6 hd hbk hi ⟨_, _, _, _, rfl⟩
    have hP := Equiv.Whole.InF5Facts.callOkD5_parts hc5
    have hobs : obs = [] := List.isEmpty_iff.1 hP.obsEmpty
    subst hobs
    have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
      have h := hP.annsOk
      rw [List.all_eq_true] at h ⊢
      intro a ha; have h1 := h a ha
      cases a <;> first | rfl | (simp at h1) | skip
      all_goals (rename_i t; cases t <;> first | rfl | exact h1)
    have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
    have hra : (ann_ret_attributes anns).isEmpty = true := by
      rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
    have hmd := Equiv.Whole.RelF4.LibInv.metadata_range_posOnly md hmdp
    rw [Equiv.Sim.Call.operand_bundles_nil, Equiv.Sim.VInstr.VRun_bind] at hO
    obtain ⟨⟨s2, vs⟩, w1, w2, h1, h2⟩ := Equiv.Whole.PrefixLockLibBodyTail.OutTo.bind_ret_inv hO
    have hs2 : s2.2 = s.2 := stO_callArgs5 _ _ _ cargs hP.argsOk s s2 vs w1 h1
    simp only [bind_ret_l] at h2
    simp only [hfa, Equiv.Sim.Call.check_call_return_args] at h2
    simp only [bind_vis, bind_ret_l] at h2
    obtain ⟨fv0, ld0, hfind, hld0, hlib⟩ := hGs
    have hg : Maps.lookup (Name n) (Equiv.Sim.VInstr.globals s2) = some fv0 := by
      simp only [Equiv.Sim.VInstr.globals, hs2]; exact hfind
    rw [Equiv.Sim.VInstr.VRun_gread _ _ _ s2 fv0 hg] at h2
    have h3 := Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv
      (Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv
        (Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv h2))
    have hpin : Equiv.Whole.GlueF4.OutTo (Equiv.Sim.VInstr.VRun (mcfg_ctx F)
        (Vis (.inl1 (Call dt0 (anns_cconv anns) fv0 vs)) (Equiv.Sim.Call.callPost pt dt0 anns md)) s2)
        w2 (Ret (s', ())) := by
      refine Eq.mp (congrArg (fun (k : exc ⊕ dvalue → CFGtop Unit) => Equiv.Whole.GlueF4.OutTo
        (Equiv.Sim.VInstr.VRun (mcfg_ctx F) (Vis (.inl1 (Call dt0 (anns_cconv anns) fv0 vs)) k) s2) w2 (Ret (s', ()))) ?_) h3
      funext y
      unfold Equiv.Sim.Call.callPost
      simp only [hfa, ITree.pure_eq, bind_ret_l]
      cases pt <;> (congr 1; funext r; rcases r with e | r <;> rfl)
    obtain ⟨w', s'', v, hB, hs'⟩ := Equiv.Whole.PrefixLockLibIoHead.libIo_head_of_pin hfa hra hmd hld0 hpin
    have htop : s''.2.1.1 = s.2.1.1 := by
      rw [Equiv.Whole.PrefixLockLibBodyRet.libBody_top _ hlib _ _ _ hB, hs2]
    have hloc : Equiv.Sim.VInstr.locals s'' = Equiv.Sim.VInstr.locals s := congrArg (·.stack_vars) htop
    have hv : Equiv.Whole.AidsDeep.dvAidsDeep v = [] := by
      rcases hlib with rfl | rfl
      · exact retO_deep_puts _ _ _ _ s2 s'' _ w' hB v rfl
      · exact retO_deep_putchar _ _ _ _ s2 s'' _ w' hB v rfl
    subst hs'
    refine localsSealed_top hA rfl rfl ?_ hS
    intro z w hz
    rcases callWrite_lookup6 _ _ _ z w hz with rfl | hold
    · left; rw [hv]; intro k hk; cases hk
    · exact .inr (hloc ▸ hold)

/-- **A call of a defined function**: the
library alternative of `VStep6` is excluded by `LibHeadOK` (`libIO? = false`), and `CallPin` gives
`y`. The callee's frame binds the arguments (`lookup_argFrame`), the call's operands evaluated in
`x.st`: F5 atoms (`atomD5_of_opd`) that do not mention `argv` (`argvUnusedD`), so `argvSealed_eval`
keeps every `ArgvHolder` id out of them and the callee's frame needs no `ArgvBinding` exemption. The
caller frames are `x`'s frames, and `ArgvHolder` is stable (`argvHolder_step`). -/
theorem locals_call (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hcode : x.top.code = i :: c) (hcall : isCall i = true) (hn : libIntr? i = none)
    (hio : libIO? (lower p) i = false) : LocalsSealed (lower p) y := by
  have hAH := argvHolder_step hxy
  obtain ⟨⟨-, -, hpin⟩ | ⟨-, hok⟩, -⟩ := hxy
  case inr => exact absurd (hok i c hcode hn) (by rw [hio]; exact Bool.false_ne_true)
  obtain ⟨id, dt, argsE, anns, obs, md, dvs, dfg, b0, rfl, -, -, hargs, rfl⟩ := hpin _ c hcode hcall
  -- the call instruction, in a block of a definition of `lower p`
  have hx4 := F6.reach4_of_reach6 hH.reach
  obtain ⟨d0, hd0, bc, pre0, hbc, hbcc⟩ := PrefixLockDefBmap.Reach4.head_in_def hx4 hcode
  have hbcd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hbc
  have hic : ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs),
      md) ∈ bc.blk_code := by
    rw [hbcc]; exact List.mem_append_right _ List.mem_cons_self
  -- every argument value carries no `ArgvHolder` id of `x`
  have hval : ∀ pe ∈ argsE, ∀ dv, EvalTo F (some pe.1.1) pe.1.2 x.st dv →
      ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep dv, ¬ ArgvHolder x k := by
    intro pe hpe dv hev
    have ho : pe.1 ∈ Equiv.Corr.instrOpdsD
        (INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs) :=
      List.mem_map_of_mem hpe
    refine Equiv.Whole.ArgvSealedF6.argvSealed_eval hH.sealed
      (Equiv.Whole.ArgvSealedF6.atomD5_of_opd hH.inF6 hd0 hbcd hic ho) ?_ hev
    rintro yv ⟨d, hd, hbm, hy⟩
    obtain ⟨b, pre, hb, hbb⟩ := (PrefixLockCodeSuffix.Reach4.codeSuffix hx4).1
    rw [hbm] at hb
    have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
    have hi : ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs),
        md) ∈ b.blk_code := by
      rw [hbb, hcode]; exact List.mem_append_right _ List.mem_cons_self
    exact Equiv.Whole.ArgvSealedF6.mentionsD_of_instrOpdsD ho
      (Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hH.inF6 hd) hy hbd hi)
  have key : ∀ {l : List ((dtyp × exp dtyp) × List param_attr)} {ds : List dvalue},
      Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 x.st dv) l ds →
      (∀ pe ∈ l, ∀ dv, EvalTo F (some pe.1.1) pe.1.2 x.st dv →
        ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep dv, ¬ ArgvHolder x k) →
      ∀ a ∈ List.zip (l.map (fun p => p.1.1)) ds,
        ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep a.2, ¬ ArgvHolder x k := by
    intro l ds h
    induction h with
    | nil => simp
    | @cons pe dv as ds hr _ ih =>
      intro hv a ha
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hv pe List.mem_cons_self dv hr
      · exact ih (fun pe' hpe' => hv pe' (List.mem_cons_of_mem _ hpe')) a ha
  have hcallv : ∀ a ∈ Equiv.Sim.Call.callArgs argsE dvs,
      ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep a.2, ¬ ArgvHolder x k :=
    key hargs hval
  -- the three kinds of frames of `y`
  intro fs hfs yv v hlook ⟨k, hk, hA⟩
  have hAx := (hAH k).1 hA
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.map_cons, List.mem_cons] at hfs
  rcases hfs with rfl | rfl | hfs
  · obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ yv v hlook
    exact absurd hAx (hcallv a ha k hk)
  · exact hH.sealed.1 (x.top.bmap, x.st) List.mem_cons_self yv v hlook ⟨k, hk, hAx⟩
  · exact hH.sealed.1 fs (List.mem_cons_of_mem _ hfs) yv v hlook ⟨k, hk, hAx⟩

/-- **A terminator: `jump` (the target's `φ`s) or `ret` (the value into the caller's frame through
`callPost`)**. The proof is
`ArgvSealedTermF6.locals_term_core`. -/
theorem locals_term (hH : StepHyps p F x) (hxy : VStep6 (lower p) F x y)
    (hcode : x.top.code = []) : LocalsSealed (lower p) y :=
  Equiv.Whole.ArgvSealedTermF6.locals_term_core hH.inF6 hH.reach hH.sealed hxy
    (argvHolder_step hxy) hcode

end Cases

/-- **Locals: dispatch on the head**. A head is a comment, an `op`, an
`alloca`, a `load`, a `store` or a call (`lower_head_instrX`). -/
theorem localsSealed_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (hH : StepHyps p F x)
    (hxy : VStep6 (lower p) F x y) : LocalsSealed (lower p) y := by
  have hx4 := Equiv.Whole.F6.reach4_of_reach6 hH.reach
  cases hc : x.top.code with
  | nil => exact locals_term hH hxy hc
  | cons i c =>
    cases hn : libIntr? i with
    | some n => exact locals_intr hH hxy hc hn
    | none =>
      cases hio : Equiv.Whole.GlueF4.libIO? (lower p) i with
      | true => exact locals_io hH hxy hc hn hio
      | false =>
        cases hcall : isCall i with
        | true => exact locals_call hH hxy hc hcall hn hio
        | false =>
          obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx4 hc
          obtain ⟨env, G, C, envX, ha, id, ins, hi1, hX⟩ :=
            Equiv.Whole.F6MemTyping.lower_head_instrX hH.inF6 hd hb hi
          obtain ⟨⟨iid, ins'⟩, md⟩ := i
          simp only [Prod.mk.injEq] at hi1
          obtain ⟨rfl, rfl⟩ := hi1
          simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
          simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap] at hc hcall
          cases ins with
          | INSTR_Comment _ => exact locals_comment hH hxy hc
          | INSTR_Op _ =>
            cases iid with
            | IId _ => exact locals_op hH hxy hc
            | IVoid _ =>
              rcases hX with (h | h) | ⟨-, h⟩ <;>
                simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
          | INSTR_Load _ _ _ =>
            cases iid with
            | IId _ => exact locals_load hH hxy hc
            | IVoid _ =>
              rcases hX with (h | h) | ⟨-, h⟩ <;>
                simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
          | INSTR_Alloca _ _ =>
            cases iid with
            | IId _ => exact locals_alloca hH hxy hc
            | IVoid _ =>
              rcases hX with (h | h) | ⟨-, h⟩ <;>
                simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
          | INSTR_Store _ _ _ => exact locals_store hH hxy hc
          | INSTR_Call _ _ _ _ => simp [isCall] at hcall
          | _ =>
            rcases hX with (h | h) | ⟨-, h⟩ <;> cases iid <;>
              simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h

/-! ## The step and the run -/

/-- **Step**: one `VStep6` from a reached position of an F6 program without wild accesses keeps
`ArgvSealed` (`argvSealed_step` with `hPM`; discharge of `hPM`:
`fun _ _ _ h => ProvGe2F6.vstep6_mono hM h`). -/
theorem argvSealed_step' {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {x y : VPos} (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hW : NoWildAccess p) (hOD : OpDeepAids p) (hPG : ProvGe2 p F) (hPM : ProvMono6 p F)
    (hx : Reach6 p F x) (hxy : VStep6 (lower p) F x y) (h : ArgvSealed (lower p) x) :
    ArgvSealed (lower p) y := by
  have hH : StepHyps p F x := ⟨⟨ws, m, hc⟩, hp, hW, hOD, hPG, hPM, hx, h⟩
  exact ⟨localsSealed_step hH hxy, memSealed_step hH hxy, globSealed_step hH hxy⟩

/-- **`ArgvSealed` along `p`'s run** (`argvSealed_reach6` with `hPM`). -/
theorem argvSealed_reach6' {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {x : VPos} (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) (hOD : OpDeepAids p) (hPG : ProvGe2 p F)
    (hPM : ProvMono6 p F) (hx : Reach6 p F x) : ArgvSealed (lower p) x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := hx
  have h0 : Reach6 p F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  have hI := Equiv.Whole.ArgvSealedF6.argvSealed_entry hc hp hS0 he h1 h2 h3 h4
  clear ht he
  induction hs with
  | refl => exact hI
  | step hxy _ ih =>
    exact ih (Equiv.Whole.F6Mutations.Reach6.steps h0 (.step hxy (.refl _)))
      (argvSealed_step' hc hp hW hOD hPG hPM h0 hxy hI)

end Equiv.Whole.ArgvSealedStepF6
