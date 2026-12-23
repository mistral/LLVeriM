import Equiv.Whole.StartLinkByteReadReach
import Equiv.Whole.StartLinkSizeGeU

/-!
# StartLink: `offZ` of the read sites (`ReadOffZ RdLoad`, `ReadOffZ RdCStr`)

`ReadOffZ Rd`
(`StartLinkByteReadReach`) says no cell a read site reads is an exception cell of `Z`.

* **`StRen.zArgv`**: every cell of `Z` is a cell of
  `argvZ c.argvArr`, and `c.argv = true` (`main : i32 (i32, ptr)`, shape B). So in shape A, `Z = []`
  and `offZ` is vacuous; in shape B every exception cell lies in block `c.argvArr`.
* **`argvStart_pinned`** (a lemma, not a premise): in shape B the run has argv
  blocks `A` (`ArgvBlocks`) with `c.argvArr ∈ A`. `A` is `argvStart`'s `A` with `c.argvArr`
  appended; each returning set-up is walked once more (`kt_setup_pinned`): after `initModule m` the
  memory has `1 + initBlocks m = c.initU` blocks (`ExtraReach.kt_initModule_blocks`,
  `StartLinkSizeGeU.initU_eq`) and the address table lies below that count (`kt_initModule_FJ`);
  `argvSetupL` adds exactly two blocks (`kt_argvSetupL_size`), so `c.argvArr = c.initU + 1` is
  allocated, the table avoids it, and `main`'s arguments are `argc` (an integer) and `argv` (`ArgvC`).
* **`readOffZ_of_avoid`**: any read site whose block avoids every run's argv blocks (`rdLoad_avoid`,
  `rdCStr_avoid`, `rdIntr_avoid`) has `ReadOffZ`.
* **`offZ_rdLoad`**, **`offZ_rdCStr`**, and with them `byteReadReach_stmt RdLoad` / `RdCStr`
  (`byteReadReach_rdLoad'`, `byteReadReach_rdCStr'`).

Status: 0 sorry; std-3 axioms (`#print axioms` at the end of the file).
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB
open Equiv.Whole.UBFreeOracleIndepAStepMem (ArgvBlocks)
open Equiv.Whole.UBFreeOracleIndepAMemJ (MemJ4)
open Equiv.Whole.StartLinkRel (Cut argvZ)
open Equiv.Whole.StartLinkByteReadReach (ReadOffZ)
open Equiv.Whole.StartLinkRen (RdCStr)

namespace Equiv.Whole.StartLinkReadOffZ
set_option autoImplicit false

/-! ## The set-up in shape B: block count, table, arguments -/

section
variable [Who]

/-- `argvSetupL` adds exactly two blocks and keeps the address table. -/
theorem kt_argvSetupL_size (file : String) (k n : Nat) :
    KT (fun s => s.mem.blocks.size = k ∧ FAddrsLt s.addrs n) (Equiv.Sim.L.argvSetupL file : M Val)
      (fun _ s => s.mem.blocks.size = k + 2 ∧ FAddrsLt s.addrs n) := by
  unfold Equiv.Sim.L.argvSetupL
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ s => s.mem.blocks.size = k + 1 ∧ FAddrsLt s.addrs n)
    fun s hs str mm e => ?_).bind fun str => ?_
  · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    obtain ⟨-, j, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
    refine ⟨?_, h2⟩
    show mm.blocks.size = _
    rw [j, show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl, h1]
  refine (KT.memWrite (Q := fun _ s => s.mem.blocks.size = k + 1 ∧ FAddrsLt s.addrs n)
    fun s hs mm e => ?_).bind fun _ => ?_
  · cases e
    refine ⟨?_, hs.2⟩
    show (s.mem.writeBytes _ _ _).blocks.size = _
    rw [LLVM2Lean.IR.Mem.blocks_writeBytes]; exact hs.1
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun _ s => s.mem.blocks.size = k + 2 ∧ FAddrsLt s.addrs n)
    fun s hs arr mm e => ?_).bind fun arr => ?_
  · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    obtain ⟨-, j, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
    refine ⟨?_, h2⟩
    show mm.blocks.size = _
    rw [j, show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl, h1]
  refine (KT.memWrite (Q := fun _ s => s.mem.blocks.size = k + 2 ∧ FAddrsLt s.addrs n)
    fun s hs mm e => ?_).bind fun _ => KT.pure _ fun _ h => h
  cases e
  refine ⟨?_, hs.2⟩
  show (s.mem.writeBytes _ _ _).blocks.size = _
  rw [LLVM2Lean.IR.Mem.blocks_writeBytes]; exact hs.1

end

/-- **The set-up of `main : i32 (i32, ptr)`**: it ends with `1 + initBlocks m + 2` blocks, an address
table below `1 + initBlocks m`, and arguments that are integers except `argv` (index 1). -/
theorem kt_setup_pinned {m : Module} {f : FnId} {file : String} {fn : Func} {args : M (List Val)}
    (hm : Equiv.Corr.InF4L m)
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    (ha : mainArgsL file fn = .ok args) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    KT (fun s => s = St.init) (mainSetupG m f args)
      (fun t s => s.mem.blocks.size = 1 + StartLinkRel.ExtraReach.initBlocks m + 2 ∧
        FAddrsLt s.addrs (1 + StartLinkRel.ExtraReach.initBlocks m) ∧
        ∀ i v, t.args[i]? = some v → i = 1 ∨ ∃ w x, v = .int w x) := by
  letI : Who := Who.main
  unfold mainArgsL at ha
  split at ha
  · cases ha
    unfold mainSetupG
    have hI : KT (fun s => s = St.init) (IR.initModule m : M Unit)
        (fun _ s => s.mem.blocks.size = 1 + StartLinkRel.ExtraReach.initBlocks m ∧
          (FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size)) :=
      KT.and ((StartLinkRel.ExtraReach.kt_initModule_blocks m heval 1).conseq
          (fun s hs => by subst hs; rfl) fun _ _ h => h)
        ((kt_initModule_FJ (globals_of_inF4L hm)).conseq
          (fun s hs => by subst hs; exact FJ.empty) fun _ _ h => h)
    refine (hI.conseq (fun s h => h) (Q' := fun _ s =>
        s.mem.blocks.size = 1 + StartLinkRel.ExtraReach.initBlocks m ∧
          FAddrsLt s.addrs (1 + StartLinkRel.ExtraReach.initBlocks m))
      fun _ s h => ⟨h.1, by rw [← h.1]; exact h.2.2⟩).bind fun _ => ?_
    refine KT.bind (R := fun vs s =>
        s.mem.blocks.size = 1 + StartLinkRel.ExtraReach.initBlocks m + 2 ∧
          FAddrsLt s.addrs (1 + StartLinkRel.ExtraReach.initBlocks m) ∧
          ∀ i v, vs[i]? = some v → i = 1 ∨ ∃ w x, v = .int w x) ?_
      fun vs => KT.pure _ fun s h => h
    refine (kt_argvSetupL_size file _ _).bind fun v =>
      KT.pure _ fun s h => ⟨h.1, h.2, fun i w hi => ?_⟩
    match i, hi with
    | 0, hi => cases hi; exact .inr ⟨_, _, rfl⟩
    | 1, _ => exact .inl rfl
    | _ + 2, hi => simp at hi
  · rename_i hne
    exact absurd (by rw [hty]; rfl) hne

/-! ## The pinned argv blocks -/

/-- **`argvStart`, pinned** : in shape B (`c.argv = true`), the run has argv
blocks `A` containing the unlinked `argv` array `c.argvArr`. -/
theorem argvStart_pinned {m : Module} {f : FnId} {args : M (List Val)} {o' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') (lm : Module)
    (hB : (Cut.ofLink m lm).argv = true) :
    ∃ A, ArgvBlocks m f args A ∧ (Cut.ofLink m lm).argvArr ∈ A := by
  obtain ⟨p, file, hs, hst, -⟩ := id hC
  obtain ⟨A₀, hA₀⟩ := UBFreeOracleIndepAStepMem.argvStart p m file hs f args hst
  obtain ⟨fn, hfn, hname, ha⟩ := startL_inv hst
  have hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
    have h1 := Cut.argv_of_startL lm hst hfn
    rw [hB] at h1
    exact beq_iff_eq.1 h1.symm
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v :=
    Equiv.Ops.MemInvInitF4.heval_of (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hs.1 hs.2.2.1)
  have hu : (Cut.ofLink m lm).initU = 1 + StartLinkRel.ExtraReach.initBlocks m :=
    StartLinkSizeGeU.initU_eq m lm
  have harr : (Cut.ofLink m lm).argvArr = 1 + StartLinkRel.ExtraReach.initBlocks m + 1 := by
    unfold Cut.argvArr; rw [hu]
  refine ⟨A₀ ++ [(Cut.ofLink m lm).argvArr], fun o l t s h => ?_,
    List.mem_append_right _ (List.mem_singleton_self _)⟩
  obtain ⟨hJ, hAd, -, hlt⟩ := hA₀ o l t s h
  have hk := (kt_setup_pinned (f := f) hm heval ha hty).run (o := o) (s := St.init) rfl
  rw [h] at hk
  obtain ⟨hsz, hF, hint⟩ := hk
  have hc := (setup_code m f ha).run (o := o) (s := St.init) rfl
  rw [h] at hc
  have hne : ∀ b, b < 1 + StartLinkRel.ExtraReach.initBlocks m → b ∉ A₀ →
      b ∉ A₀ ++ [(Cut.ofLink m lm).argvArr] := by
    intro b hb h1 h2
    rcases List.mem_append.1 h2 with h2 | h2
    · exact h1 h2
    · rw [List.mem_singleton, harr] at h2; omega
  refine ⟨⟨hJ.placed, fun b hb o => hJ.noFrag b (fun h => hb (List.mem_append_left _ h)) o⟩,
    ⟨hne 0 (by omega) hAd.null, fun q hq => hne _ (hF.1 q hq) (hAd.globals q hq),
      fun q hq => hne _ (hF.2.1 q hq) (hAd.funcs q hq),
      fun q hq => hne _ (hF.2.2.1 q hq) (hAd.decls q hq),
      fun e he => hne _ (hF.2.2.2 _ (List.mem_map_of_mem he)) (hAd.blocks e he)⟩,
    fun i v hv => ?_, fun b hb => ?_⟩
  · rcases hint i v hv with rfl | ⟨w, x, rfl⟩
    · exact .inr ⟨f, fn, hc.1, hfn, rfl, hname, by rw [hty]; rfl⟩
    · exact .inl (.int w x)
  · rcases List.mem_append.1 hb with hb | hb
    · exact hlt b hb
    · rw [List.mem_singleton, harr] at hb; subst hb; rw [hsz]; exact Nat.add_lt_add_left (by decide) _

/-! ## `offZ` -/

/-- **`ReadOffZ` from avoiding the argv blocks**: a read site whose block avoids every run's argv
blocks reads no exception cell (`StRen.zArgv`: every cell of `Z` is in block `c.argvArr`, and
`c.argv = true`, so `argvStart_pinned` puts that block in `A`). -/
theorem readOffZ_of_avoid {Rd : Module → Orc → MCfg → Ptr → Nat → Prop}
    (hav : ∀ (m : Module) (f : FnId) (args : M (List Val)) (o' o'' : Orc) (A : List BlockId)
      (x : MCfg) (q : Ptr) (n : Nat), UBFreeOracleIndepAReach.InSetting m f args o' →
      ArgvBlocks m f args A → ReachL m f args o' x → Rd m o'' x q n → q.blk ∉ A) :
    ReadOffZ Rd := by
  intro p m lm file f args o h hA δ Z sf xU xL hP hR q n hd i _ hz
  obtain ⟨hB, hx⟩ := hR.st.zArgv _ hz
  have hC := StartLinkByteReadReach.inSetting_of_hyp h hA
  obtain ⟨A, hAB, haA⟩ := argvStart_pinned hC lm hB
  have hq : q.blk = (Cut.ofLink m lm).argvArr := by
    simp only [argvZ, List.mem_map, List.mem_range, Prod.mk.injEq] at hx
    obtain ⟨j, -, hj, -⟩ := hx
    exact hj.symm
  exact hav m f args _ _ A xU q n hC hAB hP.1.1 hd (hq ▸ haA)

/-- **`offZ` at a `load`**. -/
theorem offZ_rdLoad : ReadOffZ StartLinkStepMem.RdLoad :=
  readOffZ_of_avoid fun _ _ _ _ _ _ _ _ _ hC hB hr hd =>
    StartLinkByteReadReach.rdLoad_avoid hC hB hr hd

/-- **`offZ` at a `puts` read**. -/
theorem offZ_rdCStr : ReadOffZ RdCStr :=
  readOffZ_of_avoid fun _ _ _ _ _ _ _ _ _ hC hB hr hd =>
    StartLinkByteReadReach.rdCStr_avoid hC hB hr hd

/-- **`byteReadReach_stmt RdLoad`** (no premise left). -/
theorem byteReadReach_rdLoad' : StartLinkStepMem.byteReadReach_stmt StartLinkStepMem.RdLoad :=
  StartLinkByteReadReach.byteReadReach_rdLoad offZ_rdLoad

/-- **`byteReadReach_stmt RdCStr`** (no premise left). -/
theorem byteReadReach_rdCStr' : StartLinkStepMem.byteReadReach_stmt RdCStr :=
  StartLinkByteReadReach.byteReadReach_rdCStr offZ_rdCStr

end Equiv.Whole.StartLinkReadOffZ

#print axioms Equiv.Whole.StartLinkReadOffZ.argvStart_pinned
#print axioms Equiv.Whole.StartLinkReadOffZ.offZ_rdLoad
#print axioms Equiv.Whole.StartLinkReadOffZ.offZ_rdCStr
#print axioms Equiv.Whole.StartLinkReadOffZ.byteReadReach_rdLoad'
#print axioms Equiv.Whole.StartLinkReadOffZ.byteReadReach_rdCStr'
