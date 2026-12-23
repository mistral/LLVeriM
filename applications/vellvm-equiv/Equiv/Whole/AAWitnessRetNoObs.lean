import Equiv.Whole.AAWitnessRetRunHyp
import Equiv.Whole.PrefixLockLegEntry

/-!
# Address-observation independence on `witness_ret.ll`

`AAWitnessRetRunHyp.NoAddrObsWitnessRetStmt := ∀ S, NoAddrObs witness_retP S`: no reached position
of `witness_ret.ll` reads the numeric address of an allocation, whatever the set `S`.

```
%p = malloc(8); %q = malloc(8); store i32 40, %p; store i32 2, %q;
%a = load %p; %b = load %q; %s = add %a, %b; free(%q); free(%p); ret i32 %s
```

The proof goes arm by arm, at each head of the block (`AASink.BadAddrObs`'s four arms). It does
not use `AASink.noAddrObs_of_avoid`: at `∀ S` its pointer-byte premise would also cover `argv`'s
allocations, which do hold pointer bytes.
* **Suffix.** Every reached position runs `witness_retB0.blk_code.drop k` (`reach_wr_suffix`, the
  template route `RunHypTplF6.reach6_tpl` with the trivial table; the `ret` never jumps).
* **Head** (`ptrtoint`, pointer `icmp`): `headAddrObs` is `[]` at every head; the block has neither.
* **Puts**: the only call heads are `@malloc` and `@free`. Both are intrinsic declarations, unbound
  in the global environment at every reached position (`wr_unbound`, via
  `PrefixLockLegEntry.intrUnbound_of_vpre` and `RunHypTplF6AA.unbound_of_reach6`), so the callee does
  not evaluate (`RunHypTplF6AA.not_evalTo_global`).
* **Load** (`k = 4, 5`, `load i32`): the pointer is `%p`'s or `%q`'s value; `LoadFacts` says none of
  the 4 loaded bytes is a pointer byte.
* **Free** (`k = 7, 8`): the freed pointer is `%q`'s or `%p`'s value `(b, some [aid])`; `FreeFacts`
  says `aid` is logged at base `b`, so the arm's "not at a logged base" fails.

`noAddrObs_witness_ret_of` takes `LoadFacts`/`FreeFacts` at those four indices as its hypothesis
(`WRFacts`). They are run facts of the two `malloc` blocks, given by the run-invariant table
(`AAWitnessRetTplReach.wrFacts_of`); the unconditional form is
`AAWitnessRetTplReach.noAddrObs_witness_ret := noAddrObs_witness_ret_of wrFacts_of`.
No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AAWitnessRetNoObs
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.RunHypTplF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev al4 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))
abbrev aId : raw_id := Name (string% "a")
abbrev bId : raw_id := Name (string% "b")
abbrev sId : raw_id := Name (string% "s")
abbrev c40 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 (Decimal.D0 Decimal.Nil))))
abbrev c2 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2))
abbrev freeE : exp dtyp := EXP_Ident (ID_Global (Name (string% "free")))

/-- `store i32 v, ptr %y, align 4`. -/
abbrev storeI (n : int_ast) (v : exp dtyp) (y : raw_id) (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid n, INSTR_Store (i32, v) (ptrT, EXP_Ident (ID_Local y)) [al4]), m)
/-- `%d = load i32, ptr %y, align 4`. -/
abbrev loadI (d y : raw_id) (m : List (metadata dtyp)) : VInstrT :=
  ((IId d, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local y)) [al4]), m)
/-- `%s = add i32 %a, %b`. -/
abbrev addI (m : List (metadata dtyp)) : VInstrT :=
  ((IId sId, INSTR_Op (OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local aId)) (EXP_Ident (ID_Local bId)))), m)
/-- `call void @free(ptr %y)`. -/
abbrev freeI (n : int_ast) (y : raw_id) (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, freeE) [((ptrT, EXP_Ident (ID_Local y)), [])] [] []), m)

set_option maxRecDepth 100000 in
theorem wr_code : ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 : List (metadata dtyp), witness_retB0.blk_code =
    [mallocI8 pId m1, mallocI8 qId m2, storeI 0 c40 pId m3, storeI 1 c2 qId m4, loadI aId pId m5,
      loadI bId qId m6, addI m7, freeI 2 qId m8, freeI 3 pId m9] := by
  exact ⟨_, _, _, _, _, _, _, _, _, by with_unfolding_all rfl⟩


/-! ## The code suffix: a trivial template table -/

set_option maxRecDepth 100000 in
theorem wr_nouser : ∀ i ∈ witness_retB0.blk_code, isCall i = false ∨ (GlueF4.libIntr? i).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wr_term : ∃ iid t op md, witness_retB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨_, _, _, _, by with_unfolding_all rfl⟩

/-- `witness_ret.ll`'s layout: its one block. -/
def wrL : RunHypTplF6.Layout witness_retP where
  df := witness_retDf
  b0 := witness_retB0
  bs := [witness_retB0]
  defs := by rw [lower_witness_ret]; exact witness_ret_facts.1
  find0 := witness_ret_facts.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; exact wr_nouser i hi

/-- The trivial table. -/
def wrT (_ : block dtyp) (_ : Nat) (_ : VPos) : Prop := True

theorem wr_jump : RunHypTplF6.TplJump wrL wrT := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [witness_retB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := wr_term
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-- **Every reached position of `witness_ret.ll` runs a suffix of its block.** -/
theorem reach_wr_suffix : ∀ F x, Reach6 witness_retP F x → ∃ k, x.top.code = witness_retB0.blk_code.drop k := by
  intro F x hR
  obtain ⟨-, -, b, hb, k, -, hc, -⟩ :=
    RunHypTplF6.reach6_tpl wrL wrT (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) wr_jump F x hR
  have hb : b ∈ [witness_retB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  exact ⟨k, hc⟩

/-! ## The intrinsics stay unbound -/

set_option maxRecDepth 100000 in
theorem wr_decls : ∀ d ∈ (lower witness_retP).m_declarations,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
  rw [lower_witness_ret]; decide +kernel

set_option maxRecDepth 100000 in
theorem wr_decl_names : (lower witness_retP).m_declarations.map dc_name =
    [Name (string% "malloc"), Name (string% "free")] := by
  rw [lower_witness_ret]; decide +kernel

set_option maxRecDepth 100000 in
theorem inF4_witness_ret : Equiv.Fragment.InF4 witness_retP := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`@malloc` and `@free` are unbound globals at every reached position** (Vellvm handles them
as intrinsics), so no call head evaluates its callee and the `puts` arm never fires. -/
theorem wr_unbound {F : FTab} {x : VPos} (hR : Reach6 witness_retP F x) (n : raw_id)
    (hn : n ∈ [Name (string% "malloc"), Name (string% "free")]) : Maps.lookup n (globals x.st) = none := by
  obtain ⟨hdf, -, -, -⟩ := witness_ret_facts
  rw [← wr_decl_names, List.mem_map] at hn
  obtain ⟨d, hd, rfl⟩ := hn
  refine RunHypTplF6AA.unbound_of_reach6 (fun s0 hV => ?_) hR hd (wr_decls d hd)
  exact PrefixLockLegEntry.intrUnbound_of_vpre witness_retP witness_retM inF4_witness_ret corrP_witness_ret
    witness_retDf (by rw [lower_witness_ret]; decide +kernel) modF4_witness_ret.nodup
    (by rw [lower_witness_ret, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl) hV

/-! ## The four arms, by head -/

theorem ss32 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
theorem isFree_freeE : GlueF4.isFreeExp freeE = true := by decide +kernel
theorem isFree_mallocE : GlueF4.isFreeExp mallocE = false := by decide +kernel

section Arms
variable {S : N → Prop} {F : FTab} {x : VPos}

/-- A head that reads no address, accesses no memory, frees nothing and is not a call (the shared
arm; `AALinksF0FreeRelocRun` uses it at its `alloca`, `sub` and `getelementptr`). -/
theorem noObs_quiet (hO : headAddrObs x = []) (hA : headAccess x = none) (hF : GlueF4.headFree x = none)
    (hcall : ∀ iid dt f args anns obs md cc,
      x.top.code ≠ ((iid, INSTR_Call (dt, f) args anns obs), md) :: cc) : ¬ BadAddrObs S F x := by
  rintro (⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
  · rw [hO] at ho; cases ho
  · rw [hA] at h; cases h
  · exact hcall _ _ _ _ _ _ _ _ h
  · rw [hF] at h; cases h

theorem noObs_nil (hc : x.top.code = []) : ¬ BadAddrObs S F x :=
  noObs_quiet (by unfold headAddrObs; rw [hc]) (by unfold headAccess; rw [hc])
    (by unfold GlueF4.headFree; rw [hc]) (fun _ _ _ _ _ _ _ _ h => by rw [hc] at h; cases h)

theorem noObs_store {n : int_ast} {v : exp dtyp} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = storeI n v y m :: c) : ¬ BadAddrObs S F x := by
  have hO : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
  have hF : GlueF4.headFree x = none := by unfold GlueF4.headFree; rw [hc]
  rintro (⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, ⟨_, _, _, _, h⟩, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
  · rw [hO] at ho; cases ho
  · rw [hc] at h; cases h
  · rw [hc] at h; cases h
  · rw [hF] at h; cases h

theorem noObs_add {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = addI m :: c) : ¬ BadAddrObs S F x :=
  noObs_quiet (by unfold headAddrObs; rw [hc]) (by unfold headAccess; rw [hc])
    (by unfold GlueF4.headFree; rw [hc]) (fun _ _ _ _ _ _ _ _ h => by rw [hc] at h; cases h)

theorem noObs_malloc {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = mallocI8 y m :: c) (hU : Maps.lookup (Name (string% "malloc")) (globals x.st) = none) :
    ¬ BadAddrObs S F x := by
  have hO : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
  have hA : headAccess x = none := by unfold headAccess; rw [hc]
  have hF : GlueF4.headFree x = none := by
    unfold GlueF4.headFree; rw [hc]; simp only [isFree_mallocE]; rfl
  rintro (⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, hf, _⟩ | ⟨_, _, _, _, h, _⟩)
  · rw [hO] at ho; cases ho
  · rw [hA] at h; cases h
  · rw [hc] at h; cases h
    exact RunHypTplF6AA.not_evalTo_global hU hf
  · rw [hF] at h; cases h

/-- What the load arm needs at `load i32, ptr %y`: `%y` is a pointer `(b, some [aid])` and none of
the 4 bytes at `b` is a pointer byte. -/
def LoadFacts (y : raw_id) (x : VPos) : Prop :=
  ∃ (b : Z) (aid : N), Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) ∧
    ∀ j : Nat, j < 4 → ∀ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (o : Option N),
      read_byte_raw_mem (vmem x.st.1) (Z.ofInt (b.toInt + j)) ≠ some (BYTE_Pointer pp idx, o)

/-- What the free arm needs at `free(ptr %y)`: `%y` is a pointer `(b, some [aid])` and `aid` is
logged at base `b`. -/
def FreeFacts (y : raw_id) (x : VPos) : Prop :=
  ∃ (b : Z) (aid : N) (le : LogE), Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) ∧
    x.log aid = some le ∧ le.base = b

theorem noObs_load {d y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = loadI d y m :: c) (hL : LoadFacts y x) : ¬ BadAddrObs S F x := by
  obtain ⟨b, aid0, hy, hnb⟩ := hL
  have hO : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
  have hF : GlueF4.headFree x = none := by unfold GlueF4.headFree; rw [hc]
  have hA : headAccess x = some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local y)) := by
    unfold headAccess; rw [hc]
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local y)) x.st (DVALUE_Base (DVALUE_Pointer (b, some [aid0]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hy
  rintro (⟨o, _, _, _, ho, _⟩ | ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, c', aid, h, -, -, hv, ⟨b', rfl, hb'⟩,
      hj, hr, rfl, -, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
  · rw [hO] at ho; cases ho
  · rw [hA] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hv
    injection this with this
    injection this with this
    subst this
    rw [ss32] at hj
    subst hb'
    exact hnb j hj pp idx aid' hr
  · rw [hc] at h; cases h
  · rw [hF] at h; cases h

theorem noObs_free {n : int_ast} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = freeI n y m :: c) (hU : Maps.lookup (Name (string% "free")) (globals x.st) = none)
    (hFr : FreeFacts y x) : ¬ BadAddrObs S F x := by
  obtain ⟨b, aid0, le0, hy, hlog, hbase⟩ := hFr
  have hO : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
  have hA : headAccess x = none := by unfold headAccess; rw [hc]
  have hF : GlueF4.headFree x = some (ptrT, EXP_Ident (ID_Local y)) := by
    unfold GlueF4.headFree; rw [hc]; simp only [isFree_freeE, ite_true]
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local y)) x.st (DVALUE_Base (DVALUE_Pointer (b, some [aid0]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hy
  rintro (⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, hf, _⟩ | ⟨t, e, a, aid, h, hv, hne, hp, -⟩)
  · rw [hO] at ho; cases ho
  · rw [hA] at h; cases h
  · rw [hc] at h; cases h
    exact RunHypTplF6AA.not_evalTo_global hU hf
  · rw [hF] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hv
    injection this with this
    injection this with this
    subst this
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hne _ hlog hbase.symm

end Arms

/-! ## The statement -/

/-- **The per-index facts** the four arms need on `witness_ret.ll`'s block (index `k` of
`witness_retB0.blk_code`): at the loads (`k = 4, 5`) `LoadFacts` of `%p`/`%q`, at the frees
(`k = 7, 8`) `FreeFacts` of `%q`/`%p`. The run-invariant table gives them
(`AAWitnessRetTplReach.wrFacts_of`). -/
def WRFacts (k : Nat) (x : VPos) : Prop :=
  (k = 4 → LoadFacts pId x) ∧ (k = 5 → LoadFacts qId x) ∧ (k = 7 → FreeFacts qId x) ∧
    (k = 8 → FreeFacts pId x)

set_option maxRecDepth 100000 in
/-- **(2) from the per-index facts**: no reached position of `witness_ret.ll` reads an address, at
any `S`. -/
theorem noAddrObs_witness_ret_of
    (hW : ∀ F x, Reach6 witness_retP F x → ∀ k, x.top.code = witness_retB0.blk_code.drop k → WRFacts k x) :
    AAWitnessRetRunHyp.NoAddrObsWitnessRetStmt := by
  intro S F x hR
  obtain ⟨k, hk⟩ := reach_wr_suffix F x hR
  have hWk := hW F x hR k hk
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode] at hk
  have hUm := wr_unbound hR (Name (string% "malloc")) (by decide +kernel)
  have hUf := wr_unbound hR (Name (string% "free")) (by decide +kernel)
  match k, hk, hWk with
  | 0, hk, _ => exact noObs_malloc hk hUm
  | 1, hk, _ => exact noObs_malloc hk hUm
  | 2, hk, _ => exact noObs_store hk
  | 3, hk, _ => exact noObs_store hk
  | 4, hk, hWk => exact noObs_load hk (hWk.1 rfl)
  | 5, hk, hWk => exact noObs_load hk (hWk.2.1 rfl)
  | 6, hk, _ => exact noObs_add hk
  | 7, hk, hWk => exact noObs_free hk hUf (hWk.2.2.1 rfl)
  | 8, hk, hWk => exact noObs_free hk hUf (hWk.2.2.2 rfl)
  | k + 9, hk, _ => exact noObs_nil (by rw [hk]; simp)

end Equiv.Whole.AAWitnessRetNoObs
