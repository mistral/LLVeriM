import Equiv.Whole.UBFreeOracleIndepARoute
import Equiv.Whole.UBFreeOracleIndepBMemJ
import Equiv.Ops.MemInvInitF4
import Equiv.Ops.MemInvInitF4Mod

/-!
# `InvOwn4` at the start configuration

The base case of
`invOwn4_stmt` (`UBFreeOracleIndepARoute.lean`): the configuration `ReachL.start` makes,
`(.call c rootStack, s)` after a returning `mainSetupG m f args` from `St.init`, satisfies
`InvOwn4`.

Why it holds: after `initModule` there is no frame and no pointer fragment (`FJ`, (B)'s share F,
`UBFreeOracleIndepBMemJ`), every non-null block is alive, and block 0 is still `Mem.empty`'s
`BlockMeta.null`, which is alive (`null0_of_chains`). `mainArgsL`'s arguments are then
* for `i32 (i32, ptr)`: `argc = 1` and `argv`, a pointer to `argvSetupL`'s alive `arr` block,
  whose only fragments point to the alive string block (`kt_argvSetupL_live`);
* otherwise integers and `null` (block 0, alive).
The start stack `rootStack` has no function frame, so every depth is `0` and, with no memory
frame, ownership is vacuous (`invOwn4_call_root`).

* `invOwn4_start_stmt` (statement) and `invOwn4_start` (proof);
* `invOwn4_setup`: the same under `InF4L m`, pure initialisers and `mainArgsL file fn = .ok args`.
-/

namespace Equiv.Whole.UBFreeOracleIndepARoute

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept Equiv.Whole
open Equiv.Ops.MemInvInitF4 (GChain FChain IChain)

set_option autoImplicit false

/-- **The base case of `invOwn4_stmt` (statement)**: the start configuration of `runL`'s machine
(`ReachL.start`) satisfies `InvOwn4`, in the setting of `equiv_F4`, at every oracle. -/
def invOwn4_start_stmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → ∀ f args, startL m file = some (f, args) →
    ∀ o l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
      InvOwn4 (.call c rootStack, s)

/-- Block 0 exists and is alive. -/
def Null0 (mm : Mem) : Prop := ∃ k, mm.meta? 0 = some k ∧ k.live = .alive

/-- Every pointer fragment of memory points into an alive block, and there is no frame. -/
def FragAlive (mm : Mem) : Prop :=
  (∀ b o q i as, mm.byteAt b o = .frag q i as → ∃ k, mm.meta? q.blk = some k ∧ k.live = .alive) ∧
    mm.frames = []

/-- **`InvOwn4` at a call above `rootStack`** from live arguments and `FragAlive`. -/
theorem invOwn4_call_root {c : CallTarget} {s : St} (hm : FragAlive s.mem)
    (hv : ∀ v ∈ c.args, VLive s.mem v) : InvOwn4 (.call c rootStack, s) := by
  refine ⟨fun b o q i as h => ?_, ?_⟩
  · obtain ⟨k, hk, hl⟩ := hm.1 b o q i as h
    exact ⟨⟨k, hk, by rw [hl]; decide⟩, fun fr hfr => by rw [hm.2] at hfr; cases hfr⟩
  · show s.mem.frames.length = fnCount rootStack ∧
      (∀ v ∈ c.args, VOwned s.mem (fnCount rootStack) v) ∧ StOwned s.mem rootStack
    refine ⟨by simp [hm.2, rootStack, fnCount],
      fun v hv' => ⟨hv v hv', fun q _ i fr hi _ => by simp [hm.2] at hi⟩, ?_⟩
    exact ⟨⟨fun v hv => by simp [EnvFrame.start] at hv, fun v hv => by simp [EnvFrame.start] at hv⟩,
      trivial⟩

/-- `initModule`'s chains from `Mem.empty` keep block 0, `BlockMeta.null`, alive. -/
theorem null0_of_chains [Who] {gs : List Global} {ps : List Ptr} {gps : List (Global × Ptr)}
    {mG mC mI : Mem} (hG : GChain Mem.empty gs ps mG) (hF : FChain mG mC) (hI : IChain mC gps mI) :
    Null0 mI := by
  have h0 : (0 : Nat) < Mem.empty.blocks.size := by decide
  obtain ⟨-, hsz, hGo, -⟩ := hG.blocks
  obtain ⟨-, hFo⟩ := hF.meta?_old
  refine ⟨BlockMeta.null, ?_, rfl⟩
  rw [hI.meta? 0, hFo 0 (by omega), hGo 0 h0]
  rfl

/-- The bytes `argvSetupL` writes into `arr`: their only fragments are of `str`. -/
theorem argvBytes_frag {str q : Ptr} {i : Fin 8} {as : AddrSpace} {x : Byte}
    (hx : x ∈ encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))
    (h : x = .frag q i as) : q = str := by
  subst h
  simp only [encode, PPtr.encode, Ptr.frags, List.mem_append, List.mem_map, List.mem_replicate] at hx
  rcases hx with ⟨j, -, hj⟩ | ⟨-, hj⟩
  · cases hj; rfl
  · cases hj

section
variable [Who]

/-- **`argvSetupL` from an `FJ` memory**: `argv` is live, and the only fragments (`arr`'s) point to
the alive string block. -/
theorem kt_argvSetupL_live (file : String) :
    KT (fun s => UBFreeOracleIndepB.FJ s.mem) (Equiv.Sim.L.argvSetupL file : M Val)
      (fun v s => VLive s.mem v ∧ FragAlive s.mem) := by
  unfold Equiv.Sim.L.argvSetupL
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun str s => UBFreeOracleIndepB.FJ s.mem ∧ 0 < str.blk ∧
      s.mem.blocks.size = str.blk + 1 ∧
      ∃ k, s.mem.meta? str.blk = some k ∧ k.size = file.toUTF8.toList.length + 1)
    fun s hs str mm e => ?_).bind fun str => ?_
  · obtain ⟨s₀, h1, rfl⟩ := hs
    obtain ⟨j1, j2, j3, j4⟩ := h1.allocGlobal e
    exact ⟨j1, j2 ▸ h1.1.nonnull, j2 ▸ j3, j4⟩
  refine (KT.memWrite (Q := fun _ s => UBFreeOracleIndepB.FJ s.mem ∧ 0 < str.blk ∧
      s.mem.blocks.size = str.blk + 1 ∧ ∃ k, s.mem.meta? str.blk = some k)
    fun s hs mm e => ?_).bind fun _ => ?_
  · obtain ⟨h1, h3, h4, k, hk, hsz⟩ := hs
    cases e
    refine ⟨h1.writeBytes_bits hk (by simp [hsz]) fun x hx => ?_, h3, h4, k, hk⟩
    simp only [List.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact ⟨_, _, rfl⟩
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun arr s => UBFreeOracleIndepB.FJ s.mem ∧ 0 < str.blk ∧ 0 < arr.blk ∧
      (∃ k, s.mem.meta? str.blk = some k) ∧ ∃ k, s.mem.meta? arr.blk = some k ∧ k.size = 16)
    fun s hs arr mm e => ?_).bind fun arr => ?_
  · obtain ⟨s₀, ⟨h1, h3, h4, k, hk⟩, rfl⟩ := hs
    obtain ⟨j1, j2, -, j4⟩ := h1.allocGlobal e
    obtain ⟨-, -, hold, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
    exact ⟨j1, h3, j2 ▸ h1.1.nonnull, ⟨k, (hold _ (by
      rw [show (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem from rfl]; omega)).trans hk⟩, j4⟩
  refine (KT.memWrite (Q := fun _ s => VLive s.mem (.ptr (.val arr)) ∧ FragAlive s.mem)
    fun s hs mm e => ?_).bind fun _ => KT.pure _ fun _ h => h
  obtain ⟨h1, h3, h5, ⟨ks, hks⟩, ka, hka, -⟩ := hs
  cases e
  have alive : ∀ {b : Nat} {k : BlockMeta}, s.mem.meta? b = some k → 0 < b → k.live = .alive :=
    fun hk hb => h1.2.2.1 _ _ hk (Nat.pos_iff_ne_zero.1 hb)
  refine ⟨.ptr arr ⟨ka, hka, by rw [alive hka h5]; decide⟩, fun b o q i as hq => ?_, h1.2.2.2.1⟩
  change (s.mem.writeBytes arr.blk 0 _).byteAt b o = _ at hq
  rw [Mem.byteAt_writeBytes] at hq
  split at hq
  · have := argvBytes_frag (List.getElem_mem _) hq
    subst this
    exact ⟨ks, hks, alive hks h3⟩
  · exact absurd hq (h1.2.1 b o q i as)

/-- **`mainArgsL`'s arguments are live**, and memory keeps `FragAlive`. -/
theorem kt_mainArgsL_live {file : String} {fn : Func} {args : M (List Val)}
    (h : Equiv.Whole.mainArgsL file fn = .ok args) :
    KT (fun s => UBFreeOracleIndepB.FJ s.mem ∧ Null0 s.mem) args
      (fun vs s => (∀ v ∈ vs, VLive s.mem v) ∧ FragAlive s.mem) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · cases h
    refine ((kt_argvSetupL_live file).conseq (fun s h => h.1) fun _ _ h => h).bind fun v =>
      KT.pure _ fun s ⟨h1, h2⟩ => ⟨fun w hw => ?_, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .int _ _
    · exact h1
  · revert h
    generalize hr : (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs =>
      intro h; cases h
      refine KT.pure _ fun s hs => ⟨fun w hw => ?_,
        fun b o q i as hq => absurd hq (hs.1.2.1 b o q i as), hs.1.2.2.2.1⟩
      refine UBFreeOracleIndepB.mapM_except_forall (P := fun v => ∀ mm, Null0 mm → VLive mm v)
        (fun t b h => ?_) _ _ hr w hw s.mem hs.2
      split at h
      · cases h; intro _ _; exact .int _ _
      · cases h; intro _ _; exact .int _ _
      · cases h; intro mm ⟨k, hk, hl⟩; exact .ptr _ ⟨k, hk, by rw [hl]; decide⟩
      · cases h

end

/-- **`InvOwn4` after `main`'s set-up**, under `InF4L m`, pure initialisers and `mainArgsL`'s
arguments. -/
theorem invOwn4_setup {m : Module} {fn : Func} {file : String} {args : M (List Val)} {f : FnId}
    (hm : Equiv.Corr.InF4L m)
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    (ha : Equiv.Whole.mainArgsL file fn = .ok args) {o : Orc} {l : List Event} {c : CallTarget}
    {s : St} (hrun : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    InvOwn4 (.call c rootStack, s) := by
  have hk : KT (fun s => s = St.init) (Equiv.Whole.mainSetupG m f args)
      (fun c s => (∀ v ∈ c.args, VLive s.mem v) ∧ FragAlive s.mem) := by
    unfold Equiv.Whole.mainSetupG
    refine (KT.and (KT.conseq (@UBFreeOracleIndepB.kt_initModule_FJ Who.main m
        (UBFreeOracleIndepB.globals_of_inF4L hm))
        (fun s hs => by subst hs; exact UBFreeOracleIndepB.FJ.empty) fun _ _ h => h)
      ((@Equiv.Ops.MemInvInitF4.initModule_inv Who.main m heval St.init).conseq (fun _ h => h)
        fun _ _ h => by
          obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := h
          exact @null0_of_chains Who.main _ _ _ _ _ _ hG hF hI)).bind fun _ => ?_
    exact ((@kt_mainArgsL_live Who.main _ _ _ ha).conseq (fun s h => ⟨h.1.1, h.2⟩)
      fun _ _ h => h).bind fun vs => KT.pure _ fun s h => h
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  exact invOwn4_call_root this.2 this.1

/-- What `startL` gives: `main`'s function and `mainArgsL`'s arguments. -/
theorem startL_fn {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hs : Equiv.Whole.startL m file = some (f, args)) :
    ∃ fn, m.funcs[f]? = some fn ∧ Equiv.Whole.mainArgsL file fn = .ok args := by
  unfold Equiv.Whole.startL at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨f₀, hf₀, fn, hfn, h⟩ := hs
  revert h
  split
  · rename_i a ha
    intro h
    cases h
    exact ⟨fn, hfn, ha⟩
  · intro h; cases h

/-- **The base case of `invOwn4_stmt`** (`invOwn4_start_stmt`). -/
theorem invOwn4_start : invOwn4_start_stmt := by
  intro p m file hS f args hst o l c s hrun
  obtain ⟨hp, hi, hc, -, -⟩ := hS
  have hd := Equiv.Corr.lower_F4 p hp
  have hL := Equiv.Corr.inF4L_of_corrP hd hp hi hc
  have heval := Equiv.Ops.MemInvInitF4.heval_of (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc)
  obtain ⟨fn, -, ha⟩ := startL_fn hst
  exact invOwn4_setup hL heval ha hrun

end Equiv.Whole.UBFreeOracleIndepARoute
