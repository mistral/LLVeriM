import Equiv.Whole.ArgvStrAvoidOps
import Equiv.Whole.ArgvStrAvoidKeep

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)

/-! ## Bytes off `A` -/

theorem byteOff_of_notFrag {A : List BlockId} {x : Byte}
    (h : Equiv.Whole.UBFreeOracleIndepB.NotFrag x) : ByteOff A x := by
  cases x <;> simp_all [ByteOff, Equiv.Whole.UBFreeOracleIndepB.NotFrag]

theorem byteOff_poisons {A : List BlockId} (n : Nat) : ∀ x ∈ Byte.poisons n, ByteOff A x :=
  fun x hx => byteOff_of_notFrag (Equiv.Whole.UBFreeOracleIndepB.notFrag_poisons n x hx)

theorem byteOff_ofRaw {A : List BlockId} (k v pm : Nat) : ∀ x ∈ Bytes.ofRaw k v pm, ByteOff A x :=
  fun x hx => byteOff_of_notFrag (Equiv.Whole.UBFreeOracleIndepB.notFrag_ofRaw k v pm x hx)

theorem byteOff_pval {A : List BlockId} {w : Nat} (x : PVal w) : ∀ b ∈ x.encode, ByteOff A b :=
  fun b hb => byteOff_of_notFrag (Equiv.Whole.UBFreeOracleIndepB.notFrag_pval_encode x b hb)

theorem byteOff_append {A : List BlockId} {l1 l2 : List Byte} (h1 : ∀ b ∈ l1, ByteOff A b)
    (h2 : ∀ b ∈ l2, ByteOff A b) : ∀ b ∈ l1 ++ l2, ByteOff A b := by
  intro b hb; rcases List.mem_append.mp hb with hb | hb
  · exact h1 b hb
  · exact h2 b hb

theorem byteOff_ofBits {A : List BlockId} (v : BitVec 8) : ByteOff A (Byte.ofBits v) := by
  simp [ByteOff]

theorem ValOff.vec_inv {A : List BlockId} {vs : List Val} (h : ValOff A (.vec vs)) :
    ∀ v ∈ vs, ValOff A v := by cases h; assumption
theorem ValOff.agg_inv {A : List BlockId} {vs : List Val} (h : ValOff A (.agg vs)) :
    ∀ v ∈ vs, ValOff A v := by cases h; assumption

mutual
/-- **The bytes of a value off `A` are off `A`**: `encode` writes a `.val` pointer's fragments, data
bytes, the value's own bytes (`.byte`) and poison. -/
theorem byteOff_encode {A : List BlockId} : ∀ (t : Ty) (v : Val), ValOff A v →
    ∀ b ∈ encode t v, ByteOff A b
  | .int w, v, hv => by
    cases v <;> simp only [encode] <;> (try split) <;>
      first | exact byteOff_pval _ | exact byteOff_poisons _
  | .fp f, v, hv => by
    cases v <;> simp only [encode] <;> (try split) <;>
      first | exact byteOff_pval _ | exact byteOff_poisons _
  | .ptr as, v, hv => by
    cases hv with
    | ptr p hp =>
      simp only [encode]
      cases p with
      | val r =>
        intro b hb
        simp only [PPtr.encode, Ptr.frags, List.mem_map] at hb
        obtain ⟨i, -, rfl⟩ := hb
        exact hp
      | noprov a r s st => exact byteOff_ofRaw _ _ _
      | poison => exact byteOff_poisons _
    | _ => simp only [encode]; exact byteOff_poisons _
  | .byte w, v, hv => by
    cases hv with
    | byte bs hbs =>
      simp only [encode]; split
      · exact hbs
      · exact byteOff_poisons _
    | _ => simp only [encode]; exact byteOff_poisons _
  | .void, v, hv => by cases v <;> simp only [encode] <;> exact byteOff_poisons _
  | .vec n t, v, hv => by
    cases hv with
    | vec vs hvs =>
      simp only [encode]
      split
      · split
        · intro b hb
          simp only [List.mem_flatten, List.mem_map] at hb
          obtain ⟨l, ⟨x, hx, rfl⟩, hb⟩ := hb
          exact byteOff_encode t x (hvs x hx) b hb
        · split
          · exact byteOff_ofRaw _ _ _
          · exact byteOff_poisons _
      · exact byteOff_poisons _
    | _ => simp only [encode]; exact byteOff_poisons _
  | .arr n t, v, hv => by
    cases hv with
    | agg vs hvs =>
      simp only [encode]
      split
      · intro b hb
        simp only [List.mem_flatten, List.mem_map] at hb
        obtain ⟨l, ⟨x, hx, rfl⟩, hb⟩ := hb
        exact byteOff_append (byteOff_encode t x (hvs x hx)) (byteOff_poisons _) b hb
      · exact byteOff_poisons _
    | _ => simp only [encode]; exact byteOff_poisons _
  | .struct pk fs, v, hv => by
    cases hv with
    | agg vs hvs =>
      simp only [encode]
      split
      · exact byteOff_append (byteOff_encodeFields pk fs vs hvs 0) (byteOff_poisons _)
      · exact byteOff_poisons _
    | _ => simp only [encode]; exact byteOff_poisons _
theorem byteOff_encodeFields {A : List BlockId} (pk : Bool) : ∀ (ts : List Ty) (vs : List Val),
    (∀ v ∈ vs, ValOff A v) → ∀ off, ∀ b ∈ encodeFields pk ts vs off, ByteOff A b
  | [], _, _, _ => by simp [encodeFields]
  | t :: ts, vs, hvs, off => by
    simp only [encodeFields]
    have hh : ValOff A (vs.headD .unit) := by
      cases vs with
      | nil => exact .unit
      | cons v vs => exact hvs v (List.mem_cons_self ..)
    have ht : ∀ v ∈ vs.tail, ValOff A v := fun v hv => hvs v (List.mem_of_mem_tail hv)
    exact byteOff_append (byteOff_append (byteOff_append (byteOff_poisons _)
      (byteOff_encode t _ hh)) (byteOff_poisons _)) (byteOff_encodeFields pk ts vs.tail ht _)
end

theorem byteOff_encodeInit {A : List BlockId} (t : Ty) {v : Val} (hv : ValOff A v) (size : Nat) :
    ∀ b ∈ encodeInit t v size, ByteOff A b := by
  unfold encodeInit
  split
  · exact byteOff_poisons _
  · refine byteOff_append ?_ ?_
    · intro b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hb
      split
      · exact byteOff_ofBits _
      · exact byteOff_encode t v hv _ (List.getElem_mem _)
    · intro b hb
      rw [(List.mem_replicate.1 hb).2]; exact byteOff_ofBits _

/-! ## `initModule`'s memory holds no fragment into the `argv` blocks -/

theorem byteOff_writeBytes {A : List BlockId} {mm : Mem} {b : BlockId} {o : Nat} {bs : List Byte}
    (hm : ∀ b o, ByteOff A (mm.byteAt b o)) (hb : ∀ x ∈ bs, ByteOff A x) :
    ∀ b' o', ByteOff A ((mm.writeBytes b o bs).byteAt b' o') := by
  intro b' o'
  rw [Mem.byteAt_writeBytes]
  split
  · exact hb _ (List.getElem_mem _)
  · exact hm b' o'

theorem byteOff_initGlobal {A : List BlockId} {mm mm' : Mem} {b : BlockId} {t : Ty} {v : Val}
    (hm : ∀ b o, ByteOff A (mm.byteAt b o)) (hv : ValOff A v) (hw : mm.initGlobal b t v = .ok mm') :
    ∀ b o, ByteOff A (mm'.byteAt b o) := by
  unfold Mem.initGlobal at hw
  split at hw
  · cases hw
  split at hw
  · split at hw
    · cases hw; exact byteOff_writeBytes hm (byteOff_encodeInit t hv _)
    · cases hw
  · cases hw

section
open Equiv.Ops.MemInvInitF6L Equiv.Ops.MemInvInitF4 in
/-- **The initialisers write no fragment into the `argv` blocks**: each global's initialiser is a
`ConstRel` constant, evaluated at an address table off `argv`'s blocks, so its value is off them
(`kt_constEval_off`), and `initGlobal` writes that value's `encodeInit`. -/
theorem byteOff_iChain6 {sb : BlockId} (h1 : 1 ≤ sb) {m : Module} {A : Addrs} (hA : StrAddrs sb A) :
    ∀ {mm mm' : Mem} {gps : List (Global × Ptr)},
      (letI : Who := Who.main; IChain6 A mm gps mm') →
      (∀ gp ∈ gps, ∀ c, gp.1.init = some c → ∃ dt e, Equiv.Corr.ConstRel m dt e c) →
      (∀ b o, ByteOff (argvBlks sb) (mm.byteAt b o)) → ∀ b o, ByteOff (argvBlks sb) (mm'.byteAt b o) := by
  letI : Who := Who.main
  intro mm mm' gps hI
  induction hI with
  | nil => exact fun _ h => h
  | none _ ks hw _ ih =>
    -- `init = none`: the environment's bytes, an aggregate of `i8` leaves (`Val.ofEnv`, LLVM2Lean
    -- `IR/Sem/Run.lean`), so no fragment
    -- for every size `n`: the size is `g.ty.allocSize`, which the pattern does not name
    have hoff : ∀ n, ValOff (argvBlks sb) (Val.ofEnv n ks) := by
      intro n
      refine ValOff.agg _ fun v hv => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact .int _ _
    exact fun hg hm => ih (fun gp hgp => hg gp (List.mem_cons_of_mem _ hgp))
      (byteOff_initGlobal hm (hoff _) hw)
  | @some mm₀ m1 _ g p rest c v hgc hv hw _ ih =>
    intro hg hm
    obtain ⟨dt, e, hcr⟩ := hg (g, p) List.mem_cons_self c hgc
    obtain ⟨o, s, s', l, hsA, hsm, hrun⟩ := hv
    have hk := (kt_constEval_off h1 hcr).run (o := o) (s := s) (show StrAddrs sb s.addrs from hsA ▸ hA)
    rw [hrun] at hk
    exact ih (fun gp hgp => hg gp (List.mem_cons_of_mem _ hgp)) (byteOff_initGlobal hm hk.1 hw)
end

open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitMain in
/-- **`initModule`'s memory holds no fragment into the `argv` blocks** of a module related to a
Vellvm one, when the address table it builds is off them. The globals' and functions' allocations
write no fragment (`GChain.side`/`FChain.side`), and the initialisers write values off them
(`byteOff_iChain6`). -/
theorem byteOff_initModule {p : Equiv.Fragment.Prog} {m : Module} (hcp : Equiv.Corr.CorrP p m)
    {sb : BlockId} (h1 : 1 ≤ sb) {o : Orc} {l : List Event} {s1 : St}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1))
    (hA : StrAddrs sb s1.addrs) : ∀ b o, ByteOff (argvBlks sb) (s1.mem.byteAt b o) := by
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ :=
    Equiv.Ops.MemInvInitF6L.initModule_run_inv6 ((by obtain ⟨⟨ws, hw⟩, -⟩ := hcp; exact Equiv.Ops.MemInvInitF6L.initFixes_of_globals hw.globals)) hrun
  obtain ⟨-, -, hnf⟩ := hF.side (hG.side ⟨noCopy_empty, noStack_empty, noFrag_empty⟩)
  refine byteOff_iChain6 (m := m) h1 hA hI ?_ fun b o => ?_
  · intro gp hgp c hgc
    obtain ⟨ws, hw⟩ := hcp.1
    obtain ⟨q, -, hq⟩ := Equiv.Whole.BlockSane4Entry.forall2_mem_right hw.globals (List.of_mem_zip hgp).1
    obtain ⟨e, c', -, hc', hr⟩ := hq.2.2.2.2.2.1
    rw [hgc] at hc'
    cases hc'
    exact ⟨_, _, hr⟩
  · cases h : mC.byteAt b o with
    | frag q j as => exact absurd h (hnf b o q j as)
    | _ => trivial

/-! ## The set-up's run -/

/-- `mainSetupG_split` with the returned call: `@main` with `argc = 1` and `argvSetupL`'s value. -/
theorem mainSetupG_split' {m : Module} {f : FnId} {o : Orc} {l : List Event} {c : CallTarget}
    {s : St} (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    ∃ l1 s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
        .ret l1 (.ok (), s1) ∧
      ∃ l2 v, (letI : Who := Who.main; (Equiv.Sim.L.argvSetupL "todo" : M Val)).run o s1 =
        .ret l2 (.ok v, s) ∧ c = { code := .fn f, args := [.int 32 (.val 1), v] } := by
  letI : Who := Who.main
  unfold mainSetupG at hrun
  rw [SemM.run_bind] at hrun
  rcases h1 : (IR.initModule m : M Unit).run o St.init with ⟨l1, ⟨r1, s1⟩⟩ | d
  · rw [h1] at hrun
    cases r1 with
    | error e => simp at hrun
    | ok u =>
      simp only [T.ret_bind] at hrun
      refine ⟨l1, s1, rfl, ?_⟩
      simp only [argcArgsL, bind_assoc, pure_bind] at hrun
      rw [SemM.run_bind] at hrun
      rcases h2 : (Equiv.Sim.L.argvSetupL "todo" : M Val).run o s1 with ⟨l2, ⟨r2, s2⟩⟩ | d2
      · rw [h2] at hrun
        cases r2 with
        | error e => simp at hrun
        | ok v =>
          simp at hrun
          obtain ⟨-, rfl, rfl⟩ := hrun
          exact ⟨l2, v, rfl, rfl⟩
      · rw [h2] at hrun; simp at hrun
  · rw [h1] at hrun; simp at hrun

theorem byteAt_allocGlobal {mm mm' : Mem} {size al c : Nat} {ro u : Bool} {sp : AddrSpace}
    {r : Region} {q : Ptr} (h : mm.allocGlobal size al ro c u sp r = .ok (q, mm')) (b : BlockId)
    (o : Nat) : mm'.byteAt b o = mm.byteAt b o := by
  unfold Mem.allocGlobal at h
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
  rfl

theorem mem_argvBlks {sb b : BlockId} : b ∈ argvBlks sb ↔ b = sb ∨ b = sb + 1 := by
  simp [argvBlks]

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
open Equiv.Ops.MemInvInitF4
open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)

open Equiv.Whole.UBFreeOracleIndepB (FAddrsLt)

/-- `start_facts` (`ArgvStrAvoidKeep`) at any oracle, from `CorrP` and `initModule`'s run. -/
theorem start_facts' {p : Equiv.Fragment.Prog} {m : Module} (hcp : Equiv.Corr.CorrP p m) {f : FnId}
    {o : Orc} {l1 : List Event} {s1 : St}
    (hinit : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l1 (.ok (), s1))
    {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    s.mem.blocks.size = s1.mem.blocks.size + 2 ∧ FAddrsLt s.addrs s1.mem.blocks.size ∧
      s.mem.frames = [] := by
  letI : Who := Who.main
  obtain ⟨l1', s1', hi', l2, v, ha, -⟩ := mainSetupG_split' hrun
  rw [hinit] at hi'
  cases hi'
  have hk := (Keep.kt_initModule_FF (Equiv.Whole.EntryF6LSet.initFixesId_of_corr hcp)).run
    (o := o) (s := St.init) rfl
  rw [hinit] at hk
  obtain ⟨hf, hA⟩ := hk
  have := (argvSetupL_inv s1.mem s1.addrs).run (o := o) (s := s1) ⟨rfl, rfl⟩
  rw [ha] at this
  obtain ⟨hAs, pl', c', c2', str', m1', mB', -, e1', e2', e3'⟩ := this
  obtain ⟨-, hsz1, -, -⟩ := allocGlobal_eq e1'
  obtain ⟨-, hsz2, -, -⟩ := allocGlobal_eq e2'
  refine ⟨?_, hAs ▸ hA, ?_⟩
  · rw [e3', LLVM2Lean.IR.Mem.blocks_writeBytes, hsz2, LLVM2Lean.IR.Mem.blocks_writeBytes, hsz1]
  · rw [e3', LLVM2Lean.IR.Mem.frames_writeBytes, (Keep.allocGlobal_frames e2').1,
      LLVM2Lean.IR.Mem.frames_writeBytes, (Keep.allocGlobal_frames e1').1, hf]

/-- `sb_pos_av` (`ArgvStrAvoidOps`) at any oracle. -/
theorem sb_pos' {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hcp : Equiv.Corr.CorrP p m) {o : Orc} {l1 : List Event} {s1 : St}
    (hinit : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l1 (.ok (), s1)) :
    1 ≤ s1.mem.blocks.size := by
  have hM6 := Equiv.Whole.EntryF6Ptr.modF6_of_F6 Equiv.Whole.EntryF6PtrLow.globalOkD6 hp hcp
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ :=
    Equiv.Ops.MemInvInitF6L.initModule_run_inv6 (Equiv.Ops.MemInvInitF6L.initFixes_of_globals hM6.globals) hinit
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  rw [this] at hsz
  exact Nat.le_trans (by rw [hsz]; exact Nat.le_add_right 1 _) h1

/-- **The set-up's call satisfies `StrAvAt`** at the string block `sb = s1.mem.blocks.size`, from
`StrCtx`'s fields other than `RunHypF6`, at any oracle `o` (so that the instance can run it at a
concrete oracle). The bound, F6 and F7 are `start_facts'` (as `bound_start`/`strAddrs_start`/
`strStack_start`). F1: the only frame is the start environment frame (no arguments, exit `main`),
and the call's arguments are `argc` (an integer) and `argv`, a pointer to the array `sb + 1`
(`ArgvArg`, off the string block `sb`). F2: the array block is the one exception; the string block
holds the file name's data bytes; every other byte is `initModule`'s (`byteOff_initModule`); the
two new blocks are not escaped (`allocGlobal_eq`). -/
theorem startAvAt {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    (hp : Equiv.Fragment.InF6 p) (hcp : Equiv.Corr.CorrP p m) (hmi : mainIdx m = some f)
    (hfn : m.funcs[f]? = some fn) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    {o : Orc} {l1 : List Event} {s1 : St}
    (hinit : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l1 (.ok (), s1))
    {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    StrAvAt m s1.mem.blocks.size (.call c rootStack, s) := by
  have h1 := sb_pos' hp hcp hinit
  obtain ⟨hsz, hFA, hfr⟩ := start_facts' hcp hinit hrun
  have hbd : s1.mem.blocks.size + 1 < s.mem.blocks.size := by rw [hsz]; exact Nat.lt_succ_self _
  have hAd : StrAddrs s1.mem.blocks.size s.addrs := by
    obtain ⟨hg, hf, hd, hb⟩ := hFA
    have key : ∀ q : Ptr, q.blk < s1.mem.blocks.size → q.blk ∉ argvBlks s1.mem.blocks.size :=
      fun q h hq => by
        rcases mem_argvBlks.1 hq with hq | hq <;> rw [hq] at h
        · exact Nat.lt_irrefl _ h
        · exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt h)
    exact ⟨fun q hq => key q (hg q (by simpa using hq)), fun q hq => key q (hf q (by simpa using hq)),
      fun q hq => key q (hd q (by simpa using hq)), fun e he => key e.2 (hb e.2 (List.mem_map_of_mem he))⟩
  have hSt : StrStack s1.mem.blocks.size s.mem := by
    intro fr hfr'; rw [hfr] at hfr'; cases hfr'
  letI : Who := Who.main
  obtain ⟨l1', s1', hi', l2, v, ha, rfl⟩ := mainSetupG_split' hrun
  rw [hinit] at hi'
  cases hi'
  have hinv := (argvSetupL_inv s1.mem s1.addrs).run (o := o) (s := s1) ⟨rfl, rfl⟩
  rw [ha] at hinv
  obtain ⟨hAs, pl, c1, c2, str, m1, mB, rfl, e1, e2, e3⟩ := hinv
  obtain ⟨hstr, hsz1, hold1, k1, hk1⟩ := allocGlobal_eq e1
  obtain ⟨hpl, hsz2, hold2, k2, hk2⟩ := allocGlobal_eq e2
  rw [Mem.blocks_writeBytes, hsz1] at hpl hsz2 hold2 hk2
  subst hstr hpl
  have hA1 : StrAddrs s1.mem.blocks.size s1.addrs := hAs ▸ hAd
  have hoff := byteOff_initModule hcp h1 hinit hA1
  refine ⟨hbd, ?_, ?_, hAd, hSt⟩
  · -- F1
    refine ⟨fun fr hfr => ?_, fun fr hfr => ?_, fun e he => ?_, fun c' st hx i w hw => ?_,
      fun r st hx => ?_⟩
    · simp [cfgFrames, rootStack] at hfr
    · simp [cfgFrames, rootStack] at hfr
    · simp only [cfgFrames, rootStack, List.mem_singleton, CallFrame.env.injEq] at he
      subst he
      simp [EnvFrame.start]
    · simp only [MState.call.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      match i, hw with
      | 0, hw =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
        subst hw; exact Or.inl (.int _ _)
      | 1, hw =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hw
        subst hw
        refine Or.inr ⟨⟨f, rfl, fn, hfn, rfl, ?_, by simp [hty]⟩,
          .ptr _ (by simp [PPtrOff])⟩
        have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == "main") hmi
        revert this
        rw [hfn]
        simp
      | i + 2, hw => simp at hw
    · cases hx
  · -- F2
    refine ⟨fun b o hb => ?_, fun b hb k hk => ?_⟩
    · show ByteOff _ (s.mem.byteAt b o)
      rw [e3, Mem.byteAt_writeBytes]
      split
      · rename_i h; exact absurd h.1.symm hb
      rw [byteAt_allocGlobal e2, Mem.byteAt_writeBytes]
      split
      · simp only [Equiv.Ops.MemInvLateExamples.strBytes, List.getElem_map]
        exact byteOff_ofBits _
      · rw [byteAt_allocGlobal e1]; exact hoff b o
    · change s.mem.meta? b = some k at hk
      rw [e3, Mem.meta?_writeBytes] at hk
      rcases mem_argvBlks.1 hb with rfl | rfl
      · rw [hold2 _ (Nat.lt_succ_self _), Mem.meta?_writeBytes, hk1] at hk
        cases hk; rfl
      · rw [hk2] at hk
        cases hk; rfl


/-- **StartCase**: `startAvAt` at `AvCtx`'s `StrCtx` (whose `sb` is
`s1.mem.blocks.size`). -/
theorem startCase : StartCase := by
  intro m f o sb hc l c s hrun
  obtain ⟨p, fn, l1, s1, hS, rfl, rfl, -⟩ := hc
  exact startAvAt hS.1 hS.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2 hrun

end Equiv.Whole.ArgvStrEq
