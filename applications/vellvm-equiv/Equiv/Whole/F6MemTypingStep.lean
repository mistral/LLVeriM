import Equiv.Whole.F6MemTypingSer
import Equiv.Whole.F6MemKeep
import Equiv.Whole.BaFX
import Equiv.Whole.PrefixLockNoInvoke
import Equiv.Whole.CallPremState
import Equiv.Whole.UBFreeF4VecPadOnlyMem
import Equiv.Whole.LibIntrInvF5
import Equiv.Whole.F6MemTypingRetIo

/-!
# The generic memory step (ii): which bytes an F6 step writes

One case split over every head form of F6's machine (`VStep6`: instruction, call, jump, return,
library intrinsic, library I/O), stated once over a byte predicate, so that each memory invariant
on Vellvm's bytes is an instance and needs no traversal of its own.

* **`StepBytes F x M M'`**: every byte `(mb, o)` of `M'` (at address `z`, owner `o`) is
  1. *kept*: the same byte with the same owner at `z` in `M`; or
  2. *copied*: `mb` is a byte of `M`, at some address `z'` with some owner `o'` that the source
     pointer `sp` of `x`'s `llvm.memcpy`/`llvm.memmove` head may access (`CopySrc F x sp`,
     `access_allowed sp.2 o'`). The owner may change: `memcpy` copies the byte, not its owner; or
  3. *fill*: `LibInv.FillB mb` (`BYTE_I` or poison: `alloca`, `malloc`, `memset`, frames); or
  4. *stored*: `mb` is a byte of `dvalue_to_memory_bytes t v` where `x`'s head is `store t ev, …`
     and `ev` evaluates to `v` (`StoreSrc F x t ev v`).
* **`memStep_bytes`**: a `VStep6` from a reached position of an F6 program (`InF6`; F4 and F5
  embed by `InF4.inF5`/`InF5.inF6`) has `StepBytes F x` from `x`'s memory to `y`'s. It is a case
  split over the head forms, one lemma each (`stepBytes_instr`, `_call`, `_jump`, `_ret`, `_intr`,
  `_io`). The F6-only heads (`inttoptr`, `ptrtoint`, pointer `icmp`: Vellvm's conversion events)
  are confined to one lemma, `opKeepsMem` (an `op` keeps the memory).
* **`MemKeepsBytes F x Q`** (the generic instance lemma `memKeepsBytes_step`): a per-byte predicate
  `Q mb o` true of every fill byte at any owner, carried over a copy whose source may access the old
  owner, and true of every byte of a stored value's serialisation, holds of every byte after a step
  if it holds of every byte before.

Instances:
* `PtrBytesAvoid` (`F6MemTyping.lean`, through `StepBytes.noNewPtr`, given `StoreClean`: part (i)'s
  stored values have no pointer leaf, so the stored arm adds no pointer byte, `ser_noPtr`): every
  pointer byte after the step is a pointer byte before, and its pointee is unchanged.
* `ArgvSealed` (no byte outside `argv`'s blocks carries
  provenance 1/2), with `Q` "the byte is not a pointer fragment of provenance 1/2, or `o` is an
  `argv` block", and `CopySrc` excluded from `argv` by `argvUnused`.

`PtrBytesAvoid` and `StepBytes` use the vocabulary of `PtrBytesOk`
(`Equiv/Ops/PtrFragCanonRange.lean`): `read_byte_raw_mem` and `BYTE_Pointer`.
`PtrBytesOk` quantifies over the aids that the `MemMap` maps; these quantify over every byte,
because they are Vellvm-only and no `MemMap` is in scope.
-/

namespace Equiv.Whole.F6MemTyping

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Equiv.Corr (lower)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo RunsTo)
open Equiv.Whole.GlueF4 (libIntr? LibCallStep NoIntrHead)
open Equiv.Sim.VInstr (TauTo VRun)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The byte origins of one step -/

/-- **The source pointer of the head's copy**: `x`'s head is a call of `llvm.memcpy.*` or
`llvm.memmove.*`, and its second argument (the source) evaluates to `sp` (through Vellvm's runner,
the form `WalkLibF4.libIntr_run_inv` gives; `RunsTo.vrun` turns an `EvalTo` into it). -/
def CopySrc (F : FTab) (x : VPos) (sp : ptr) : Prop :=
  ∃ (id : instr_id) (dt : dtyp) (n : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp)
    (a : (dtyp × exp dtyp) × List param_attr),
    x.top.code = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) :: c ∧
    (Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove) ∧
    args[1]? = some a ∧
    TauTo (VRun (mcfg_ctx F) (denote_exp' (some a.1.1) a.1.2) x.st)
      (Ret (x.st, DVALUE_Base (DVALUE_Pointer sp)))

/-- **The stored value of `x`'s head**: the head is `store t ev, …` and its value operand `ev`
evaluates to `v` in `x`'s state. -/
def StoreSrc (F : FTab) (x : VPos) (t : dtyp) (ev : exp dtyp) (v : dvalue) : Prop :=
  ∃ (id : instr_id) (pa : dtyp × exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (c : code dtyp),
    x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c ∧ EvalTo F (some t) ev x.st v

/-- **Where each byte of `M'` comes from** in a step from `x`:
1. *kept*: the same byte with the same owner at `z` in `M`;
2. *copied*: a byte of `M` that the head's copy source (`CopySrc F x sp`) may access, at any new
   owner;
3. *fresh*: a fill byte (`LibInv.FillB`: `BYTE_I` or poison: `alloca`, `malloc`, `memset`);
4. *stored*: a byte of the serialisation of the head's stored value (`StoreSrc`). -/
def StepBytes (F : FTab) (x : VPos) (M M' : memory) : Prop :=
  ∀ (z : Z) (mb : memory_byte) (o : Option N), read_byte_raw_mem M' z = some (mb, o) →
    read_byte_raw_mem M z = some (mb, o) ∨
    (∃ (sp : ptr) (z' : Z) (o' : Option N), CopySrc F x sp ∧ read_byte_raw_mem M z' = some (mb, o') ∧
      Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o' = true) ∨
    Equiv.Whole.RelF4.LibInv.FillB mb ∨
    (∃ (t : dtyp) (ev : exp dtyp) (v : dvalue) (bs : List memory_byte), StoreSrc F x t ev v ∧
      Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t v none = .raise_ret bs ∧ mb ∈ bs)

/-- **The stored value at `x`'s head is clean** (no pointer leaf, no `DVALUE_B` leaf), if the head
is a `store`. Part (i)'s `F6Typing.store_noPtr_stmt` at a reached position. -/
def StoreClean (F : FTab) (x : VPos) : Prop :=
  ∀ (t : dtyp) (ev : exp dtyp) (v : dvalue), StoreSrc F x t ev v → Clean v

/-! ## The generic instance lemma -/

/-- **A per-byte predicate kept by every step from `x`**: true of a fill byte at any owner, carried
by a copy (a byte `mb` with owner `o'` that the copy's source may access keeps `Q` at any new owner
`o`), and true of every byte of a stored value's serialisation. -/
def MemKeepsBytes (F : FTab) (x : VPos) (Q : memory_byte → Option N → Prop) : Prop :=
  (∀ mb o, Equiv.Whole.RelF4.LibInv.FillB mb → Q mb o) ∧
  (∀ sp mb o o', CopySrc F x sp → Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o' = true →
    Q mb o' → Q mb o) ∧
  (∀ (t : dtyp) (ev : exp dtyp) (v : dvalue) (bs : List memory_byte) mb o, StoreSrc F x t ev v →
    Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t v none = .raise_ret bs → mb ∈ bs → Q mb o)

/-- Every byte of `M` satisfies `Q`. -/
def AllBytes (Q : memory_byte → Option N → Prop) (M : memory) : Prop :=
  ∀ (z : Z) (mb : memory_byte) (o : Option N), read_byte_raw_mem M z = some (mb, o) → Q mb o

theorem memKeepsBytes_step {F : FTab} {x : VPos} {Q : memory_byte → Option N → Prop} {M M' : memory}
    (hQ : MemKeepsBytes F x Q) (hs : StepBytes F x M M') (h : AllBytes Q M) : AllBytes Q M' := by
  intro z mb o hz
  rcases hs z mb o hz with hk | ⟨sp, z', o', hc, hr, ha⟩ | hn | ⟨t, ev, v, bs, hst, hbs, hm⟩
  · exact h z mb o hk
  · exact hQ.2.1 sp mb o o' hc ha (h z' mb o' hr)
  · exact hQ.1 mb o hn
  · exact hQ.2.2 t ev v bs mb o hst hbs hm

/-- **A step writes no new pointer fragment** (`PtrBytesAvoid`'s use), given that a stored value
is clean. -/
theorem StepBytes.noNewPtr {F : FTab} {x : VPos} {M M' : memory} (hs : StepBytes F x M M')
    (hS : StoreClean F x) : NoNewPtr M M' := by
  intro z pp idx o hz
  rcases hs z _ o hz with hk | ⟨sp, z', o', -, hr, -⟩ | hn | ⟨t, ev, v, bs, hst, hbs, hm⟩
  · exact ⟨z, o, hk⟩
  · exact ⟨z', o', hr⟩
  · exact (notPtrB_fill hn pp idx rfl).elim
  · exact (ser_noPtr (hS t ev v hst) hbs _ hm pp idx rfl).elim

theorem StepBytes.refl (F : FTab) (x : VPos) (M : memory) : StepBytes F x M M :=
  fun _ _ _ h => .inl h

theorem StepBytes.of_eq {F : FTab} {x : VPos} {M M' : memory} (h : M' = M) : StepBytes F x M M' :=
  h ▸ StepBytes.refl F x M

/-! ## No `invoke` in F`k` -/

section NoInvoke
open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Fragment Equiv.FragX Equiv.Corr Equiv.Corr.Lower

/-- An F`k` terminator (`termX`) is not an `invoke`. -/
theorem termX_not_invoke {k : Nat} {gl : List global_id} {rt : Option typ} {t : terminator typ}
    (h : termX k gl rt t = true) : ∀ a b c d e f, t ≠ TERM_Invoke a b c d e f := by
  rintro a b c d e f rfl; simp [termX, termOk] at h

/-- **No block of a definition of `lower p` ends in an `invoke`**, for `p` in F`k`. -/
theorem lower_term_not_invoke {k : Nat} {fr : Bool} {p : Prog} (h : fxfr? k fr p = true)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ (lower p).m_definitions) {b : block dtyp}
    (hb : b ∈ d.df_instrs.blks) : ∀ a b' c d e f, b.blk_term.1.2 ≠ TERM_Invoke a b' c d e f := by
  unfold fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hdefs⟩, -⟩, -⟩ := h
  rw [lower_defs] at hd
  simp only [List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  rw [Equiv.Whole.BaFX.lowerDef_blks] at hb
  simp only [List.map_map, List.mem_map, Function.comp] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  have hX := hdefs d0 hd0
  unfold defX at hX
  simp only at hX
  generalize (if isMain d0.df_prototype.dc_name = true then _ else _) = rt? at hX
  rcases rt? with _ | rt
  · simp at hX
  simp only [Bool.and_eq_true, List.all_eq_true] at hX
  have hbX := hX.1.1.2 b0 hb0
  rcases b0 with ⟨id, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  simp only [blockX, Bool.and_eq_true] at hbX
  have ht := termX_not_invoke hbX.2.1
  intro a b' c d e f
  cases t
  case TERM_Invoke => exact absurd rfl (ht _ _ _ _ _ _)
  all_goals simp [resolve_block, resolve_terminator, annotate_indirectbr, tfmap]

/-- **The top frame of a reached F6 position does not end in an `invoke`.** -/
theorem term_not_invoke_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) :
    ∀ a b c d e f, x.top.term.1.2 ≠ TERM_Invoke a b c d e f := by
  have h4 := reach4_of_reach6 hx
  obtain ⟨b, hb, ht⟩ := (Equiv.Whole.PrefixLockNoInvoke.Reach4.termInv h4).1
  obtain ⟨d, hd, hbm⟩ := (Equiv.Whole.PrefixLockDefBmap.Reach4.defBmap h4).1
  rw [hbm] at hb
  rw [ht]
  exact lower_term_not_invoke hp hd (Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb)

/-- **An instruction of a block of `lower p`** is the lowering of an F`k` instruction (`instrX`). -/
theorem lower_head_instrX {k : Nat} {fr : Bool} {p : Prog} (h : fxfr? k fr p = true)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ (lower p).m_definitions) {b : block dtyp}
    (hb : b ∈ d.df_instrs.blks) {i : (instr_id × instr dtyp) × List (metadata dtyp)}
    (hi : i ∈ b.blk_code) :
    ∃ (env : List (ident × typ)) (G : GR) (C : CA) (envX : Env) (ha : Bool) (id : instr_id) (ins : instr typ),
      i.1 = (id, tfmap (T := instr) (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env) (resolve_instr G C ins)) ∧
      instrX k fr envX ha (id, ins) = true := by
  unfold fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hdefs⟩, -⟩, -⟩ := h
  rw [lower_defs] at hd
  simp only [List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  rw [Equiv.Whole.BaFX.lowerDef_blks] at hb
  simp only [List.map_map, List.mem_map, Function.comp] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  have hX := hdefs d0 hd0
  unfold defX at hX
  simp only at hX
  generalize (if isMain d0.df_prototype.dc_name = true then _ else _) = rt? at hX
  rcases rt? with _ | rt
  · simp at hX
  simp only [Bool.and_eq_true, List.all_eq_true] at hX
  have hbX := hX.1.1.2 b0 hb0
  rw [Equiv.Whole.BaFX.annotate_eq _ _ (by
    have := Equiv.Whole.BaFX.blockX_not_ibr hbX
    intro v brs fn
    exact Equiv.Whole.BaFX.resolve_term_ibr _ _ _ (by simpa [resolve_block] using this) v brs fn)] at hi
  rcases b0 with ⟨bid, phis, code, tm, cm⟩
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hbX
  simp only [resolve_block, tfmap, List.map_map, List.mem_map] at hi
  obtain ⟨⟨⟨id, ins⟩, md⟩, hm, rfl⟩ := hi
  refine ⟨(resolve_module_refs p).flatMap type_defs_of, attribute_groups p, callee_attrs p, _, _, id, ins, ?_, (hbX.1.2 _ hm).1⟩
  simp only [endo_iid]
  rfl

end NoInvoke

/-! ## The cases of one step

One lemma per head form of `VStep6`. The F6-only heads (`inttoptr`, `ptrtoint`, `icmp` on
pointers: Vellvm's conversion events) are confined to `opKeepsMem`. -/

/-- **An `op` keeps the memory** (`INSTR_Op`, every operation of F6, including the conversion
events of `inttoptr`/`ptrtoint`/pointer `icmp`). -/
theorem opKeepsMem {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {s' : FusedS}
    {id : instr_id} {op : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x)
    (hc : x.top.code = ((id, INSTR_Op op), md) :: c)
    (hrun : RunsTo F (denote_instr ((id, INSTR_Op op), md) x.top.va) x.st () s') :
    vmem s'.1 = vmem x.st.1 := by
  rw [F6MemKeep.vrun_keepMem _ (F6MemKeep.NKF.instr _ _ rfl) _ _ _ (RunHypF3Reach.RunsTo.vrun hrun)]

/-! ## Helpers of the `instr` case -/

section InstrHelpers
open Equiv.Whole.RelF4 Equiv.Sim.VInstr Equiv.Sim.InstrF2
open Equiv.Sim.OpdF5 (atomVal5 atomVal5L)
open Equiv.Whole.LibIntrInvF5 (KeepS.atom5 KeepS.atom5L)
open Equiv.Whole.RunHypF3 (TauTo.ret_of TauTo.not_vis_ret TauTo.ret_ret TauTo.tau_inv VRun_mem_bind)

theorem atomX6_5 (gl : List global_id) (e : Vellvm.Syntax.LLVMAst.exp typ)
    (h : Equiv.FragX.atomX 6 gl e = true) : Equiv.FragX.atomX 5 gl e = true := by
  have hty : ∀ t, Equiv.FragX.tyOk 6 t = true → Equiv.FragX.tyOk 5 t = true := by
    intro t ht
    refine Equiv.FragX.tyOk.induct (motive_1 := fun t => Equiv.FragX.tyOk 6 t = true → Equiv.FragX.tyOk 5 t = true)
      (motive_2 := fun ts => Equiv.FragX.tyOkL 6 ts = true → Equiv.FragX.tyOkL 5 ts = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
    all_goals intros
    all_goals (try simp_all [Equiv.FragX.tyOk, Equiv.FragX.tyOkL])
  refine Equiv.FragX.atomX.induct (motive_1 := fun e => Equiv.FragX.atomX 6 gl e = true → Equiv.FragX.atomX 5 gl e = true)
    (motive_2 := fun fs => Equiv.FragX.atomXL 6 gl fs = true → Equiv.FragX.atomXL 5 gl fs = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e h
  all_goals intros
  all_goals (try simp_all [Equiv.FragX.atomX, Equiv.FragX.atomXL])

theorem memTyOk_not_void (env : List (ident × typ)) (k : Nat) (t : typ) (h : Equiv.FragX.memTyOk k t = true) :
    dtyp_eqb (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env t) (DTYPE_Base DTYPE_Void) = false := by
  cases t with
  | TYPE_I sz => rw [Equiv.Corr.typ_to_dtyp_I]; rfl
  | TYPE_Pointer _ => rw [Equiv.Corr.typ_to_dtyp_Pointer]; rfl
  | TYPE_Array n u => rw [Equiv.Corr.typ_to_dtyp_Array]; rfl
  | TYPE_Struct ts => rw [Equiv.Corr.typ_to_dtyp_Struct]; rfl
  | TYPE_Vector n u =>
    cases u <;> simp [Equiv.FragX.memTyOk] at h
    rw [Equiv.Corr.typ_to_dtyp_VecI]; rfl
  | TYPE_FP fp => rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; cases fp <;> rfl
  | _ => simp [Equiv.FragX.memTyOk] at h

theorem allocStack_bytes (s : Equiv.Bridge.VState) (aid : N) (addr : Z) (bytes : List memory_byte) (z : Z)
    (mb : memory_byte) (o : Option N)
    (h : read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes))) z = some (mb, o)) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) z = some (mb, o) ∨ mb ∈ bytes := by
  by_cases hin : ∃ j : Nat, j < bytes.length ∧ z = Z.ofInt (addr.toInt + j)
  · obtain ⟨j, hj, rfl⟩ := hin
    rw [Equiv.Bridge.read_allocStack_in _ _ _ _ j hj] at h
    cases h
    exact .inr (List.getElem_mem hj)
  · rw [Equiv.Bridge.read_allocStack_out _ _ _ _ z (fun j hj he => hin ⟨j, hj, he⟩)] at h
    exact .inl h

theorem fill_of_mem_poison {t : dtyp} {mb : memory_byte}
    (h : mb ∈ Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes t))) :
    Equiv.Whole.RelF4.LibInv.FillB mb := by
  rw [Equiv.Ops.AllocaAux.concat_acc_eq', Equiv.Ops.repeatN_eq] at h
  simp only [List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := h
  rw [generate_poison_bytes, Equiv.Ops.generate_num_poison_bytes_eq] at hl
  obtain ⟨-, rfl⟩ := List.mem_replicate.1 hl
  exact .inr rfl

mutual
/-- **An F5 atom's run gives its `atomVal5`** (the run keeps the state: `KeepS.atom5`). -/
theorem atomVal5_of_vrun (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) (s s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some dt) e) s) (Ret (s1, v))) :
    atomVal5 (locals s) (globals s) (some dt) e = some v := by
  have hs : s1 = s := KeepS.atom5 ctx gl dt e h s s1 v hev
  subst hs
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      rw [atomVal5.eq_6]; exact vrun_gread_ret hev
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      simpa [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal] using vrun_lread_ret hev
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal, hr]
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [atomVal5.eq_5, hr]
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
      simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
    · rw [denote_exp'_true] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
      simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3]
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, hr]
  | EXP_Undef => rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
                 simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
  | EXP_Poison => rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
                  simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    have hs' := KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1; subst hs'
    rw [atomVal5.eq_1, atomVal5L_of_vrun ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    have hs' := KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1; subst hs'
    rw [atomVal5.eq_2, atomVal5L_of_vrun ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    have hs' := KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1; subst hs'
    rw [atomVal5.eq_3, atomVal5L_of_vrun ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    have hs' := KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1; subst hs'
    rw [atomVal5.eq_4, atomVal5L_of_vrun ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
theorem atomVal5L_of_vrun (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) (s s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) s)
      (Ret (s1, vs))) :
    atomVal5L (locals s) (globals s) es = some vs := by
  match es, h with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rfl
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := KeepS.atom5 ctx _ t e h.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    rw [atomVal5L, atomVal5_of_vrun ctx gl t e h.1.2 _ _ _ h1, atomVal5L_of_vrun ctx gl es h.2 _ _ _ h3]
end

/-- An F5 atom's run from `s` returns in `s` with its `atomVal5`. -/
theorem atom5_step {F : FTab} (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (he : Equiv.Corr.atomD5 gl e = true) {X : Type} (k : dvalue → CFGtop X) (s s' : FusedS) (x : X)
    (h : TauTo ((VRunner (mcfg_ctx F) X).run (ITree.bind (denote_exp' (some dt) e) k) s) (Ret (s', x))) :
    ∃ a, atomVal5 (locals s) (globals s) (some dt) e = some a ∧
      TauTo ((VRunner (mcfg_ctx F) X).run (k a) s) (Ret (s', x)) := by
  obtain ⟨s1, a, h1, h2⟩ := vrun_bind_ret h
  have hs := KeepS.atom5 (mcfg_ctx F) gl dt e he s s1 a h1
  subst hs
  exact ⟨a, atomVal5_of_vrun (mcfg_ctx F) gl dt e he _ _ a h1, h2⟩

theorem store_run5 (F : FTab) (gl : List global_id) (n : int_ast) (t : dtyp) (v p : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (hv : Equiv.Corr.atomD5 gl v = true) (hp : Equiv.Corr.atomD5 gl p = true)
    (hrun : RunsTo F (denote_instr ((IVoid n, INSTR_Store (t, v) (.DTYPE_Base .DTYPE_Pointer, p) anns), md) va) s () s') :
    ∃ w a σ', atomVal5 (locals s) (globals s) (some t) v = some w ∧
      Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = .raise_ret (σ', ()) ∧ s' = (σ', s.2) := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_store n t v p anns md va, bind_bind] at h0
  obtain ⟨w, hw, h1⟩ := atom5_step gl t v hv _ s s' () (by simpa only [VRunner, VRun_ret] using h0)
  rw [bind_bind] at h1
  obtain ⟨a, -, h2⟩ := atom5_step gl _ p hp _ s s' () h1
  refine ⟨w, a, ?_⟩
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.storeAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    by_cases hnp : a = DVALUE_Base DVALUE_Poison
    · subst hnp
      simp only [Equiv.Sim.InstrF3.storeV] at h2
      have e : ∀ {Y Z : Type} (k : Y → CFGtop Z),
          ITree.bind (raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) : CFGtop Y) k =
            raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) := fun k => bind_void _ k
      rw [e, e, VRun_raiseUB] at h2
      simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
      exact (TauTo.not_vis_ret h2).elim
    rw [bind_bind, Equiv.Sim.InstrF3.storeV_ne md t a w hnp, Equiv.Sim.InstrF3.store_eq, bind_vis,
      VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', u⟩ := r
      cases u
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, VRun_ret] at h2
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2)))
      cases this
      exact ⟨σ', hw, rfl, rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

end InstrHelpers

/-- **A non-call instruction** (`VStep.instr`): `comment`, `op` (`opKeepsMem`), `alloca` (fresh
poison bytes), `load` (memory kept), `store` (the stored arm). -/
theorem stepBytes_instr {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {s' : FusedS}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hc : x.top.code = i :: c)
    (hnc : Equiv.Whole.RunHypF3.isCall i = false)
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () s') :
    StepBytes F x (vmem x.st.1) (vmem s'.1) := by
  have keep : Equiv.Whole.F6MemKeep.keptInstr i = true → StepBytes F x (vmem x.st.1) (vmem s'.1) := by
    intro hk
    refine StepBytes.of_eq ?_
    rw [Equiv.Whole.F6MemKeep.vrun_keepMem _ (Equiv.Whole.F6MemKeep.NKF.instr _ _ hk) _ _ _
      (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hrun)]
  obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hx) hc
  obtain ⟨env, G, C, envX, ha, id, ins, hi1, hX⟩ := lower_head_instrX hp hd hb hi
  obtain ⟨⟨iid, ins'⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi1
  obtain ⟨rfl, rfl⟩ := hi1
  simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
  cases ins with
  | INSTR_Comment _ => exact keep rfl
  | INSTR_Op _ => exact keep rfl
  | INSTR_Load _ _ _ => exact keep rfl
  | INSTR_Call _ _ _ _ =>
    simp [Vellvm.Syntax.ModuleRefs.resolve_instr, Equiv.Whole.RunHypF3.isCall, Vellvm.Syntax.Traversal.tfmap] at hnc
  | INSTR_Alloca t anns =>
    cases iid with
    | IVoid _ => rcases hX with (h | h) | ⟨-, h⟩ <;> simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
    | IId y =>
      rcases hX with (h | h) | ⟨-, h⟩
      · simp [Equiv.Fragment.instrOk] at h
      · simp at h
      simp only [Equiv.FragX.instrF3, Bool.and_eq_true, List.all_eq_true] at h
      simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap] at hrun
      have hne := Equiv.Corr.numElems_none (anns := List.map _ anns) (by
        simp only [List.all_eq_true, List.mem_map]
        rintro _ ⟨a, ha', rfl⟩
        exact Equiv.Corr.LowerF3.allocaAnn_ft env a (h.2 a ha'))
      have hv := memTyOk_not_void env 6 t h.1
      obtain ⟨σ', v, hR, rfl⟩ := Equiv.Whole.RelF4.alloca_run_inv F y _ _ md x.top.va x.st s' hne hv hrun
      rw [Equiv.Ops.AllocaAux.alloca_run _ 1 _ x.st.1 hv] at hR
      cases hR
      intro z mb o hr
      rcases allocStack_bytes _ _ _ _ _ _ _ hr with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inl (fill_of_mem_poison h')))
  | INSTR_Store v pa anns =>
    rcases v with ⟨t, v⟩
    rcases pa with ⟨pt, pe⟩
    cases iid with
    | IId _ => rcases hX with (h | h) | ⟨-, h⟩ <;> simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
    | IVoid n =>
      rcases hX with (h | h) | ⟨-, h⟩
      · simp [Equiv.Fragment.instrOk] at h
      · simp at h
      simp only [Equiv.FragX.instrF3, Bool.and_eq_true] at h
      have hpt := Equiv.Corr.LowerF3.ptrD_ft env pt h.1.1.2
      have hv := Equiv.Corr.LowerF5.atomD5_ft env envX.gl v (atomX6_5 _ _ h.1.1.1.2)
      have hpe := Equiv.Corr.LowerF5.atomD5_ft env envX.gl pe (atomX6_5 _ _ h.1.2)
      simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap] at hrun hc
      generalize Vellvm.Syntax.TypToDtyp.typ_to_dtyp env pt = pt' at hpt hrun hc
      have hpt' : pt' = .DTYPE_Base .DTYPE_Pointer := by
        cases pt' <;> simp [Equiv.Corr.ptrD] at hpt
        rename_i b; cases b <;> simp at hpt ⊢
      subst hpt'
      obtain ⟨w, a, σ', hw, hR, rfl⟩ := store_run5 F envX.gl n _ _ _ _ md x.top.va x.st s' hv hpe hrun
      obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept x.st.1 _ a w hR
      intro z mb o hr
      rcases hk z (mb, o) hr with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr ⟨_, _, w, bs, ⟨_, _, _, md, c, hc,
          fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ hw⟩, hbs, h'⟩))
  | _ => rcases hX with (h | h) | ⟨-, h⟩ <;> cases iid <;> simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h

/-- **A call of a defined function** keeps the memory (`callSt` pushes a frame and allocates the
0-byte varargs block). -/
theorem stepBytes_call {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : Equiv.Whole.RunHypF3.VInstrT}
    {c : code dtyp} (hc : x.top.code = i :: c) (hcall : Equiv.Whole.RunHypF3.isCall i = true)
    (hP : Equiv.Whole.RunHypF3.CallPin q F x y) :
    StepBytes F x (vmem x.st.1) (vmem y.st.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hP i c hc hcall
  exact StepBytes.of_eq rfl

/-- **A jump** (terminator, then the target's `φ`s) keeps the memory. -/
theorem stepBytes_jump {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {s' s'' : FusedS}
    {tgt : block_id} {b : block dtyp}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hc : x.top.code = [])
    (hT : RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) s')
    (hb : RM.find tgt x.top.bmap = some b)
    (hph : RunsTo F (denote_phis x.top.cur b.blk_phis) s' () s'') :
    StepBytes F x (vmem x.st.1) (vmem s''.1) := by
  have h1 := F6MemKeep.vrun_keepMem _ (F6MemKeep.NKF.denote_terminator _ (term_not_invoke_reach6 hp hx))
    _ _ _ (RunHypF3Reach.RunsTo.vrun hT)
  have h2 := F6MemKeep.vrun_keepMem _ (F6MemKeep.NKF.denote_phis _ _) _ _ _ (RunHypF3Reach.RunsTo.vrun hph)
  exact StepBytes.of_eq (by rw [h2, h1])

/-- **A return** frees the callee's frame (bytes only removed), then runs the rest of the caller's
`call` (a local write). -/
theorem stepBytes_ret {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {cl : Equiv.Whole.RunHypF3.VCaller}
    {cs : List Equiv.Whole.RunHypF3.VCaller} {s2 s3 : FusedS} {v : dvalue} {fm : Frame}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hcl : x.callers = cl :: cs)
    (hc : x.top.code = [])
    (hT : RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2)
    (hfm : s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc cl.st.1.state_memory_stack.Memory_stack_frame_stack fm)
    (hk : RunsTo F (cl.kV (.inr v)) (Equiv.Sim.VInstr.retSt cl.st s2 fm) () s3) :
    StepBytes F x (vmem x.st.1) (vmem s3.1) := by
  have h1 := F6MemKeep.vrun_keepMem _ (F6MemKeep.NKF.denote_terminator _ (term_not_invoke_reach6 hp hx))
    _ _ _ (RunHypF3Reach.RunsTo.vrun hT)
  obtain ⟨id, dt, anns, md, hK⟩ := Reach6.callersPost hx cl (by rw [hcl]; exact List.mem_cons_self)
  rw [hK] at hk
  have h2 := F6MemKeep.vrun_keepMem _ (NKF.callPost id dt anns md _) _ _ _ (RunHypF3Reach.RunsTo.vrun hk)
  intro z mb o hz
  left
  have hm : vmem s3.1 = free_frame_memory fm (vmem s2.1) := by
    rw [h2]; rfl
  rw [hm, Equiv.Bridge.read_free_frame_memory, h1] at hz
  split at hz
  · exact absurd hz (by simp)
  · exact hz

/-! ## Helpers of the `intr` case: a library intrinsic's run at F6

`LibIntrInvF5.libIntr_run_inv5'` with `InF6 p` for `f5frD?`. The call's `callOkD5` comes from the
source block's `callX 6`, which is `callX 5` (`callX_six6`); `Equiv.Corr.LowerF5.callX5_ft`
lowers it. This is CallStepF6's `callOkD5_of_inF6`, restated
here. -/

section IntrHelpers
open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Fragment Equiv.FragX
open Equiv.Corr.LowerF2 (SigsIn bare_of_defX)

theorem tyOk6_5 (t : typ) (h : tyOk 6 t = true) : tyOk 5 t = true := by
  refine tyOk.induct (motive_1 := fun t => tyOk 6 t = true → tyOk 5 t = true)
    (motive_2 := fun ts => tyOkL 6 ts = true → tyOkL 5 ts = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  all_goals intros
  all_goals (try simp_all [tyOk, tyOkL])

theorem tatom6_5 {gl : List global_id} {x : typ × Vellvm.Syntax.LLVMAst.exp typ} (h : tatom 6 gl x = true) :
    tatom 5 gl x = true := by
  rcases x with ⟨t, e⟩
  simp only [tatom, Bool.and_eq_true] at h ⊢
  exact ⟨tyOk6_5 t h.1, atomX6_5 gl e h.2⟩

/-- F6's calls are F5's (CallStepF6's `callX_six`). -/
theorem callX_six6 {env : Env} {ha : Bool} {id : instr_id} {i : instr typ}
    (h : callX 6 env ha id i = true) : callX 5 env ha id i = true := by
  unfold callX at h ⊢
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun a ha' => ?_⟩, h5⟩, ?_⟩, h7⟩, h8⟩
    · have := h4 a ha'
      exact ⟨tatom6_5 this.1, this.2⟩
    · revert h6; split <;> (intro h6; first | exact h6 | exact tyOk6_5 _ h6)
  · cases h

/-- The FragX environment of `p`, as `fxfr?` builds it. -/
def envOf6 (p : Prog) : Env :=
  { sigs := defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)),
    gl := (globals p).map (·.g_ident), libs := (decls p).map (·.dc_name) }

/-- The pieces of `fxfr? 6` that `callX5_ft` needs (CallStepF6's `callEnv6`). -/
theorem callEnv6' {p : Prog} (hp : InF6 p) :
    Equiv.Corr.LowerF4.CalleesImm (callee_attrs p) ∧
    SigsIn (envOf6 p).sigs (defNames p ++ (decls p).map (·.dc_name)) ∧
    Equiv.Corr.LowerF4.MemSigs (envOf6 p) ∧ Equiv.Corr.LowerF4.HeapSigs (envOf6 p) := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, hd⟩, hni⟩, -⟩ := h
  have hdc : ∀ d ∈ decls p, declOk p d = true := by
    intro d hd'
    have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
    simpa [tleX, tleOk] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Equiv.Corr.LowerF4.callees_imm
    intro t ht
    refine ⟨?_, ?_⟩
    · rintro d rfl
      have := htle _ ht
      exact Equiv.Corr.LowerF4.imm_of_declOk (by simpa [tleX, tleOk] using this)
    · rintro d rfl
      have hd' : d ∈ defs p := by
        unfold defs; rw [List.mem_filterMap]; exact ⟨_, ht, rfl⟩
      obtain ⟨h1, h2⟩ := bare_of_defX (hd d hd')
      refine ⟨h1, ?_⟩
      simp only [List.all_eq_true] at h2 ⊢
      intro as has
      simp [List.isEmpty_iff.1 (h2 as has)]
  · intro f hf
    simp only [envOf6] at hf
    rw [List.find?_append] at hf
    simp only [List.contains_append, Bool.or_eq_true]
    cases h1 : (defSigs p).find? (fun d => d.1 == f) with
    | some x =>
      left
      have := Equiv.Corr.Lower.calls_rel p f (by rw [h1]; rfl)
      rwa [Equiv.Corr.Lower.defNamesD_lower] at this
    | none =>
      right
      rw [h1] at hf
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
      simp only [Option.none_or] at hx
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [List.mem_map] at hm
      obtain ⟨d, hd, rfl⟩ := hm
      simp only [beq_iff_eq] at he
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨d, hd, he⟩
  · intro f _ hmf x hx
    simp only [envOf6] at hx
    rw [List.find?_append] at hx
    cases h1 : (defSigs p).find? (fun d => d.1 == f) with
    | some y =>
      exfalso
      have hm := List.mem_of_find?_eq_some h1
      have he := List.find?_some h1
      simp only [beq_iff_eq] at he
      simp only [defSigs, List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      have hn : d0.df_prototype.dc_name ∈ defNames p := by
        rw [Equiv.Corr.Lower.defNames_eq]; exact List.mem_map_of_mem hd0
      have := hni _ hn
      simp only at he; rw [he, Equiv.Corr.LowerF4.memIntrinsic_intr hmf] at this; cases this
    | none =>
      rw [h1, Option.none_or] at hx
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [beq_iff_eq] at he
      simp only [List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      simp only at he ⊢
      exact Equiv.Corr.LowerF4.memProto_of_declOk (hdc d0 hd0) (by rw [he]; exact hmf)
  · intro f _ x hx
    simp only [envOf6] at hx
    rw [List.find?_append] at hx
    cases h1 : (defSigs p).find? (fun d => d.1 == f) with
    | some y =>
      have hm := List.mem_of_find?_eq_some h1
      have he := List.find?_some h1
      simp only [beq_iff_eq] at he
      simp only [defSigs, List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      have hn : d0.df_prototype.dc_name ∈ defNames p := by
        rw [Equiv.Corr.Lower.defNames_eq]; exact List.mem_map_of_mem hd0
      have := hni _ hn
      simp only at he; rw [he] at this
      constructor <;> rintro rfl
      · rw [Equiv.Corr.LowerF4.malloc_intr] at this; cases this
      · rw [Equiv.Corr.LowerF4.free_intr] at this; cases this
    | none =>
      rw [h1, Option.none_or] at hx
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [beq_iff_eq] at he
      simp only [List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      simp only at he ⊢
      exact ⟨fun hf => Equiv.Corr.LowerF4.mallocProto_of_declOk (hdc d0 hd0) (he.trans hf),
        fun hf => Equiv.Corr.LowerF4.freeProto_of_declOk (hdc d0 hd0) (he.trans hf)⟩

/-- **A `call` of a block of a definition of `lower p` passes `callOkD5`, with positional
metadata, for `p` in F6** (CallStepF6's `callOkD5_of_inF6`, plus the metadata clause). -/
theorem callOkD5_of_inF6' {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp}
    {md : Equiv.Corr.VMd} (hi : ((id, i), md) ∈ vb.blk_code)
    (hc : ∃ fn args anns obs, i = .INSTR_Call fn args anns obs) :
    Equiv.Corr.callOkD5 (Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p))
      (Equiv.Corr.declNamesD (Equiv.Corr.lower p))
      (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) (Equiv.Corr.hasAllocaD d) id i = true ∧
      Equiv.Corr.mdPosOnly md = true := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hdefs⟩, -⟩, -⟩ := h
  obtain ⟨hCI, hs, hms, hhs⟩ := callEnv6' hp
  rw [Equiv.Corr.Lower.lower_defs, List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  have hX := hdefs d0 hd0
  unfold defX at hX
  simp only at hX
  generalize (if isMain d0.df_prototype.dc_name = true then _ else _) = rt? at hX
  rcases rt? with _ | rt
  · simp at hX
  simp only [Bool.and_eq_true, List.all_eq_true] at hX
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨hid, hi0⟩, hmd⟩ := he
  have hbx := hX.1.1.2 b hb
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hbx
  have hx := (hbx.1.2 _ hm).1
  have hmdP : Equiv.Corr.mdPosOnly md = true := by
    rw [← hmd]; exact Equiv.Corr.Lower.md_ok _ _ _ (hbx.1.2 _ hm).2
  refine ⟨?_, hmdP⟩
  rw [Equiv.Corr.Lower.endo_iid] at hid
  subst hid
  obtain ⟨fn, args, anns, obs, rfl⟩ := hc
  cases i0 with
  | INSTR_Call fn0 args0 anns0 obs0 =>
    simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at hx
    have hcx : callX 6 (envOf6 p) (hasAllocaDef d0) id0 (INSTR_Call fn0 args0 anns0 obs0) = true := by
      rcases hx with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · cases id0 <;> exact h
      · cases id0 <;> simp [instrF3] at h
    have := Equiv.Corr.LowerF5.callX5_ft (List.flatMap type_defs_of (resolve_module_refs p))
      (attribute_groups p) (callee_attrs p) hCI (envOf6 p) _ hs hms hhs (hasAllocaDef d0) id0
      (INSTR_Call fn0 args0 anns0 obs0) (callX_six6 hcx)
    rw [Equiv.Corr.LowerF3.hasAlloca_lower, Equiv.Corr.Lower.defNamesD_lower,
      Equiv.Corr.LowerF4.declNamesD_lower, Equiv.Corr.LowerF4.globNamesD_lower, ← hi0]
    exact this
  | _ => simp [resolve_instr, tfmap] at hi0

/-- **An intrinsic called in `lower p` is declared, and is a memory intrinsic, `malloc` or
`free`** (`MemFam`), for `p` in F6. -/
theorem memFam_of_inF6 {p : Prog} (hp : InF6 p) {n : string}
    {fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family}
    (hfam : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some fam)
    (hmem : Name n ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p)) :
    Equiv.Sim.VInstr.MemFam fam := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, hni⟩, -⟩ := h
  have hnone : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ none := by rw [hfam]; simp
  have hdecl : Name n ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) := by
    rcases List.mem_append.1 hmem with hs | hs
    · rw [Equiv.Corr.Lower.defNamesD_lower] at hs
      have := hni _ hs
      simp [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic, hfam] at this
    · exact hs
  obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hdecl
  have hok : Equiv.Corr.declOkD vd = true := by
    rw [Equiv.Corr.LowerF4.lower_decls', List.mem_map] at hvd
    obtain ⟨d, hd', rfl⟩ := hvd
    have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
    exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p)
      (Equiv.Corr.LowerF4.groups_noNofree p) d (by simpa [tleX, tleOk] using this)
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; rw [← hnm]; exact hok.1.1.1.1.1
  by_cases hm : n = string.ofString "malloc"
  · subst hm; rw [Equiv.Sim.MallocSim4.lookup_malloc] at hfam; cases hfam
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  by_cases hf : n = string.ofString "free"
  · subst hf; rw [Equiv.Sim.FreeSim4.lookup_free] at hfam; cases hfam
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hs := Equiv.Sim.MemIntrCallWalk.memIntr_of_lib hl hnone ⟨hm, hf⟩
  simp only [Equiv.Corr.memIntr?, hfam] at hs
  cases fam <;> simp at hs <;> simp [Equiv.Sim.VInstr.MemFam]

open Equiv.Whole.RelF4.LibInv Equiv.Sim.VInstr in
/-- **A library-intrinsic call's run at F6** (`LibIntrInvF5.libIntr_run_inv5'` with `InF6 p` for
`f5frD?`). -/
theorem libIntr_run_inv6 {p : Prog} (hp : InF6 p) (F : FTab)
    (i : Equiv.Whole.RunHypF3.VInstrT) (va : Option ptr) (s s' : FusedS) (n : string)
    (hli : libIntr? i = some n)
    (hi : ∃ d vb, d ∈ (Equiv.Corr.lower p).m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hrun : RunsTo F (denote_instr i va) s () s') :
    ∃ (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
      (σ' : state) (v : dvalue),
      i = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) ∧
      dvs.length = args.length ∧
      (∀ p w, (p, w) ∈ args.zip dvs →
        TauTo (VRun (mcfg_ctx F) (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, w))) ∧
      Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt n
        (Equiv.Sim.Call.callArgs args dvs) va)) s.1 =
        .raise_ret (σ', Sum.inr v) ∧
      s' = Equiv.Sim.Call.callWrite id v (σ', s.2) := by
  obtain ⟨d, vb, hd, hvb, him⟩ := hi
  obtain ⟨⟨id, ins⟩, md⟩ := i
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hli
  obtain ⟨dt, args, anns, obs, hins, hnone⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hli
  subst hins
  obtain ⟨fam, hfam⟩ := Option.ne_none_iff_exists'.1 hnone
  obtain ⟨hc, hmdp⟩ := callOkD5_of_inF6' hp hd hvb him ⟨_, _, _, _, rfl⟩
  have hP := Equiv.Whole.InF5Facts.callOkD5_parts hc
  have hobs : obs = [] := List.isEmpty_iff.1 hP.obsEmpty
  subst hobs
  have hargs := hP.argsOk
  have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
    have h := hP.annsOk
    rw [List.all_eq_true] at h ⊢
    intro a ha; have h1 := h a ha
    cases a <;> first | rfl | (simp at h1) | skip
    all_goals (rename_i t; cases t <;> first | rfl | exact h1)
  have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
  have hra : (ann_ret_attributes anns).isEmpty = true := by
    rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
  have hmd := metadata_range_posOnly md hmdp
  have hmemF : MemFam fam := memFam_of_inF6 hp hfam (List.contains_iff_mem.1 hP.name)
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  obtain ⟨msg, heq⟩ := denote_intrCall_eq id dt n args anns md va fam hfam hfa (fun _ => Ret ())
  rw [heq, VRun_bind] at h0
  obtain ⟨⟨s1, vs⟩, ha, hk⟩ := tauTo_bind_ret_inv4 h0
  obtain ⟨rfl, dvs, rfl, hlen, hz⟩ :=
    Equiv.Whole.LibIntrInvF5.callArgs_run5 (mcfg_ctx F) _ msg args hargs s s1 vs ha
  obtain ⟨σ', x, hr, hk2⟩ := VRun_intr_inv (mcfg_ctx F) dt n _ va fam hfam hmemF _ _ _ hk
  obtain ⟨v, rfl⟩ := intr_inr _ _ _ _ _ _ _ hr
  have hp := Equiv.Sim.Call.VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd
    (fun _ => Ret ()) (σ', s1.2) v
  simp only [VRunner, VRun_ret] at hp
  have hs := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.ret_of hp hk2)
  refine ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hz, hr, ?_⟩
  exact (Prod.mk.inj hs).1.symm

end IntrHelpers

/-- **A library intrinsic** (`malloc`, `free`, `llvm.mem*`): `memcpy`/`memmove` copy from their
source (`CopySrc`), the others write fill bytes or remove bytes. -/
theorem stepBytes_intr {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {s' : FusedS}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {n : string}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hc : x.top.code = i :: c)
    (hn : libIntr? i = some n) (hrun : RunsTo F (denote_instr i x.top.va) x.st () s') :
    StepBytes F x (vmem x.st.1) (vmem s'.1) := by
  obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hx) hc
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hz, hσ, rfl⟩ :=
    libIntr_run_inv6 hp F i x.top.va x.st s' n hn ⟨d, b, hd, hb, hi⟩ hrun
  rw [Equiv.Whole.RelF4.callWrite_fst]
  intro z mb o hr
  by_cases hcp : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove
  · rcases Equiv.Sim.MemTransferKept.intrTransfer_kept dt n _ x.top.va hcp x.st.1 hσ z (mb, o) hr with
      h | ⟨sp, hsp, z', o', hz', hac⟩
    · exact .inl h
    · right; left
      rw [Equiv.Sim.Call.callArgs, List.map_snd_zip (by simp [hlen])] at hsp
      have h1 : 1 < args.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hsp).1
      have ha1 : args[1]? = some args[1] := List.getElem?_eq_getElem h1
      have hv1 := hz args[1] _ (List.mem_iff_getElem?.2 ⟨1, by
        rw [List.getElem?_zip_eq_some]; exact ⟨ha1, hsp⟩⟩)
      exact ⟨sp, z', o', ⟨id, dt, n, args, anns, md, c, args[1], hc, hcp, ha1, hv1⟩, hz', hac⟩
  have hcp' : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memcpy :=
    fun h => hcp (.inl h)
  have hmv' : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memmove :=
    fun h => hcp (.inr h)
  by_cases hml : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
  · obtain ⟨-, addr, bytes, hpb, rfl, -⟩ :=
      Equiv.Whole.RelF4.malloc_intr_shape dt n _ x.top.va x.st.1 _ v hml hσ
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ z = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [vmem, Equiv.Bridge.read_allocHeap_in _ _ _ _ j hj] at hr
      cases hr
      exact .inr (.inr (.inl (.inr (hpb _ (List.getElem_mem hj)))))
    · rw [vmem, Equiv.Bridge.read_allocHeap_out _ _ _ _ z (fun j hj he => hin ⟨j, hj, he⟩)] at hr
      exact .inl hr
  · rcases (Equiv.Whole.RelF4.LibInv.intr_from dt n _ x.top.va x.st.1 σ' v hcp' hmv' hml hσ).1 z mb o hr
      with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))

/-- **A library output call** (`puts`, `putchar`) only reads the memory. `hH` (`VStep6`'s guard on
its library alternative, which `memStep_bytes` has) makes the head a direct call of a declared
`@puts`/`@putchar`, bound by `LibTable` to the library's denotation: its arguments, operand bundles,
result checks and result write, and the library body (loads and `IO_stdout`), keep the memory. -/
theorem stepBytes_io {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hxy : LibCallStep F x y)
    (hn : NoIntrHead x) (hH : Equiv.Whole.GlueF4.LibHeadOK (lower p) x) :
    StepBytes F x (vmem x.st.1) (vmem y.st.1) := by
  refine StepBytes.of_eq (congrArg vmem ?_)
  have hL := Equiv.Whole.PrefixLockRetResume.reach4_libTable (reach4_of_reach6 hx)
  cases hxy with
  | intr fr i c cs s s' log log' n hc hi _ _ =>
    have := hn i c hc; rw [hi] at this; cases this
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hni hlk hld =>
    show s'.1 = s.1
    obtain ⟨h1, k', h2, h3⟩ := hrun (Equiv.Sim.VInstr.VRunner (mcfg_ctx F) Unit) rfl
      (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
    simp only [Equiv.Sim.VInstr.VRunner, Equiv.Sim.VInstr.VRun_ret, bind_ret_r] at h1 h2 h3
    have hO := Equiv.Whole.GlueF4.OutTo.pre (h1.trans h2) (.out (Equiv.Whole.GlueF4.OutTo.of_TauTo h3))
    have hio := hH i c hc hni
    obtain ⟨pt, n, dt0, cargs, anns, obs, md, rfl, hpn, hdecl⟩ :=
      Equiv.Whole.PrefixLockLocalsStep.libIO?_inv hio
    have hie : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (EXP_Ident (ID_Global (Name n)) : exp dtyp) = none := hni
    simp only [denote_instr, hie, Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq,
      ITree.bind_eq, ITree.pure_eq] at hO
    have hGs := Equiv.Whole.PrefixLockLocalsStep.libTable_lib hL hpn hdecl
    refine MemIn.bind_nf (ctx := mcfg_ctx F)
      (G := fun g => ∃ fv ld, RM.find (Name n) g = some fv ∧ lookup_defn fv F = some ld ∧
        (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation))
      (Equiv.Whole.PrefixLockLocalsStep.NF.denote_call_args _ _) (NKF.denote_call_args _ _)
      (fun vs => ?_) s s' () _ hGs hO
    refine MemIn.bind_nf (Equiv.Whole.PrefixLockLocalsStep.NF.denote_operand_bundles _ _ _)
      (NKF.denote_operand_bundles _ _ _) fun _ => ?_
    refine MemIn.lib_call _ _ _ _ (fun r => ?_) (fun g hg => hg)
    refine MemO.of_NKF _ (F6MemKeep.NKF.bind (NKF.check_call_return _ _ _ _ _ _ _) fun res => ?_)
    cases res with
    | inl e =>
      refine F6MemKeep.NKF.bind (F6MemKeep.NKF.raiseLLVM _) fun _ => ?_
      cases pt with
      | IVoid _ => exact .ret _
      | IId id => exact F6MemKeep.NKF.ev _ rfl _ fun y => .ret y
    | inr v =>
      simp only [bind_ret_l]
      cases pt with
      | IVoid _ => exact .ret _
      | IId id => exact F6MemKeep.NKF.ev _ rfl _ fun y => .ret y

/-! ## The step -/

/-- **Every F6 step writes only kept, copied, fill or stored bytes** (the case split over every
head form of `VStep6`). -/
theorem memStep_bytes {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hxy : VStep6 (lower p) F x y) :
    StepBytes F x (vmem x.st.1) (vmem y.st.1) := by
  obtain ⟨⟨hS, -, hP⟩ | hL, -⟩ := hxy
  · cases hS with
    | instr fr i c cs s s' log log' hc hnc hR _ => exact stepBytes_instr hp hx hc hnc hR
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hcall =>
      exact stepBytes_call hc hcall hP
    | jump fr cs s s' s'' log tgt b hc hT hb hph => exact stepBytes_jump hp hx hc hT hb hph
    | ret fr cl cs s s2 s3 log v fm hc hT hfm hk => exact stepBytes_ret hp hx rfl hc hT hfm hk
  · obtain ⟨hL, hH⟩ := hL
    have hL' := hL
    cases hL with
    | intr fr i c cs s s' log log' n hc hn hR _ => exact stepBytes_intr hp hx hc hn hR
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hn _ _ =>
      refine stepBytes_io hp hx hL' (fun i' c' h => ?_) hH
      rw [hc] at h
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact hn

end Equiv.Whole.F6MemTyping
