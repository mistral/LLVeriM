import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Whole.UBFreeOracleIndepBSetup
import Equiv.Ops.MemInvInitF4N
import Equiv.Ops.MemInvInitF4L

/-!
# Oracle independence (B): the walk's invariant after `main`'s set-up

After a returning
set-up of `main` (`mainSetupG`, with `mainArgsL`'s arguments) from `St.init`, there are argv blocks
`A` such that the memory satisfies `MemJ A`, the address table avoids `A` (`AddrsA`), and every
argument of the call target avoids `A`, except `argv` itself (argument `1` of `i32 (i32, ptr)`).
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept Equiv.Ops.MemInvInitF4
set_option autoImplicit false

/-- **Share F**: the walk's invariant holds after `main`'s set-up. -/
def SetupMemJStmt : Prop :=
  ∀ (m : Module) (f : FnId) (fn : Func) (file : String) (args : M (List Val)) (o : Orc)
    (l : List Event) (t : CallTarget) (s : St),
    Equiv.Corr.InF4L m → m.funcs[f]? = some fn → Equiv.Whole.mainArgsL file fn = .ok args →
    (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok t, s) →
    ∃ A : List BlockId, MemJ A s.mem ∧ AddrsA A s.addrs ∧
      ∀ i v, t.args[i]? = some v →
        VAvoid A v ∨ (i = 1 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)

/-! ## Constants keep every state assertion -/

section
variable [Who]

omit [Who] in
theorem kt_addrOf_keep (P : St → Prop) (what : String) (p : Option Ptr) :
    KT P (addrOf what p : M Val) (fun _ => P) := by
  cases p with
  | some p => exact KT.pure _ fun _ h => h
  | none => exact KT.throw _

mutual
theorem kt_eval_keep (P : St → Prop) : (c : Const) → cblind c = true →
    KT P (c.eval : M Val) (fun _ => P)
  | .int .., _ | .poison _, _ | .undef _, _ | .null _, _ | .zero _, _ => KT.pure _ fun _ h => h
  | .global .., _ | .func _, _ | .extern _, _ | .blockaddr .., _ => by
    simp only [Const.eval, getAddrs, bind_assoc]
    refine KT.get.bind fun a => ?_
    rw [pure_bind]
    exact (kt_addrOf_keep P _ _).conseq (fun _ h => h.2) fun _ _ h => h
  | .vec _ cs, h | .arr _ cs, h | .struct _ cs, h => by
    simp only [cblind] at h
    simp only [Const.eval]
    exact (kt_evalList_keep P cs h).bind fun _ => KT.pure _ fun _ h => h
theorem kt_evalList_keep (P : St → Prop) : (cs : List Const) → cblindL cs = true →
    KT P (Const.evalList cs : M (List Val)) (fun _ => P)
  | [], _ => KT.pure _ fun _ h => h
  | c :: cs, h => by
    simp only [cblindL, Bool.and_eq_true] at h
    simp only [Const.evalList]
    exact (kt_eval_keep P c h.1).bind fun _ =>
      (kt_evalList_keep P cs h.2).bind fun _ => KT.pure _ fun _ h => h
end

end

/-! ## F4's initialisers: byte-sized types and memory-blind constants -/

mutual
theorem bitsTy_of_memTyL : (t : Ty) → Equiv.Corr.memTyL t = true → BitsTy t
  | .int _, _ => trivial
  | .vec _ t, h => by cases t <;> simp_all [Equiv.Corr.memTyL, BitsTy]
  | .arr _ t, h => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at h
    simp only [BitsTy]; exact bitsTy_of_memTyL t h.2
  | .struct false ts, h => by
    simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at h
    simp only [BitsTy]; exact bitsTyL_of_memTyLL ts h.2
  | .struct true _, h | .void, h | .byte _, h | .fp _, h | .ptr _, h => by
    simp [Equiv.Corr.memTyL] at h
theorem bitsTyL_of_memTyLL : (ts : List Ty) → Equiv.Corr.memTyLL ts = true → BitsTyL ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [Equiv.Corr.memTyLL, Bool.and_eq_true] at h
    exact ⟨bitsTy_of_memTyL t h.1, bitsTyL_of_memTyLL ts h.2⟩
end

mutual
theorem cblind_of_constL4 : (c : Const) → Equiv.Corr.constL4 c = true → cblind c = true
  | .int .., _ | .null _, _ | .global .., _ | .undef _, _ | .poison _, _ | .zero _, _ => by
    simp [cblind]
  | .vec _ cs, h | .arr _ cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    simp only [cblind]; exact cblindL_of_constL4L cs h.2
  | .struct false cs, h => by
    simp only [Equiv.Corr.constL4] at h
    simp only [cblind]; exact cblindL_of_constL4L cs h
  | .struct true _, h | .func _, h | .extern _, h | .blockaddr .., h | .bin .., h | .cast .., h
  | .gep .., h => by simp [Equiv.Corr.constL4] at h
theorem cblindL_of_constL4L : (cs : List Const) → Equiv.Corr.constL4L cs = true → cblindL cs = true
  | [], _ => rfl
  | c :: cs, h => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    simp only [cblindL, Bool.and_eq_true]
    exact ⟨cblind_of_constL4 c h.1, cblindL_of_constL4L cs h.2⟩
end

/-- Every global of an F4 module has a byte-sized type and a memory-blind initialiser. -/
theorem globals_of_inF4L {m : Module} (hm : Equiv.Corr.InF4L m) :
    ∀ g ∈ m.globals.toList, BitsTy g.ty ∧ ∀ c, g.init = some c → cblind c = true := by
  intro g hg
  have h1 := hm.1
  unfold Equiv.Corr.bodyL4? at h1
  simp only [Bool.and_eq_true] at h1
  have hgl : Equiv.Corr.globalL4 g = true :=
    (Array.all_eq_true_iff_forall_mem.1 h1.1.1.1.1.1) g (Array.mem_toList_iff.1 hg)
  unfold Equiv.Corr.globalL4 at hgl
  simp only [Bool.and_eq_true] at hgl
  refine ⟨bitsTy_of_memTyL _ hgl.1.1.1, fun c hc => ?_⟩
  have h2 := hgl.1.1.2
  rw [hc] at h2
  exact cblind_of_constL4 c h2

/-! ## The memory facts the set-up keeps -/

/-- The memory part of share F's invariant during the set-up: well-formed, no pointer fragment,
every non-null block alive, no frame, no heap block. -/
def FJ (m : Mem) : Prop := m.Wf ∧ NoFrag m ∧ AllAlive m ∧ m.frames = [] ∧ Equiv.Ops.NoHeap m

/-- Every pointer of `ps` is to a block below `n`. -/
def FLt (n : Nat) (ps : List Ptr) : Prop := ∀ p ∈ ps, p.blk < n

/-- Every entry of the address table is a block below `n`. -/
def FAddrsLt (a : Addrs) (n : Nat) : Prop :=
  FLt n a.globals.toList ∧ FLt n a.funcs.toList ∧ FLt n a.decls.toList ∧ FLt n (a.blocks.map (·.2))

theorem FLt.succ {n : Nat} {ps : List Ptr} (h : FLt n ps) : FLt (n + 1) ps :=
  fun p hp => Nat.lt_succ_of_lt (h p hp)

theorem FLt.push {n : Nat} {ps : Array Ptr} {p : Ptr} (h : FLt n ps.toList) (hp : p.blk = n) :
    FLt (n + 1) (ps.push p).toList := by
  intro q hq
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | hq
  · exact Nat.lt_succ_of_lt (h q hq)
  · subst hq; rw [hp]; exact Nat.lt_succ_self n

theorem FJ.empty : FJ Mem.empty := by
  refine ⟨Mem.Wf.empty, noFrag_empty, fun b k h hb => ?_, rfl, Equiv.Ops.NoHeap.empty⟩
  simp only [Mem.empty, Mem.meta?, List.getElem?_toArray] at h
  match b, h with
  | 0, _ => exact absurd rfl hb

theorem FJ.alloc {m m' : Mem} (h : FJ m) {size al c : Nat} {kind : Kind} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (hkind : ∀ fam, kind ≠ .heap fam)
    (e : m.alloc size al kind .alive c u l sp r cp = .ok (p, m')) :
    FJ m' ∧ p.blk = m.blocks.size ∧ m'.blocks.size = m.blocks.size + 1 ∧
      ∃ k, m'.meta? p.blk = some k ∧ k.size = size := by
  have hw := h.1.alloc e
  have hn := NoFrag.alloc h.2.1 e
  have hh := h.2.2.2.2.alloc hkind e
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
  refine ⟨⟨hw, hn, fun b k hk hb => ?_, h.2.2.2.1, hh⟩, rfl, by simp, by simp [Mem.meta?]⟩
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; rfl
  · exact h.2.2.1 b k hk hb

theorem FJ.allocGlobal {m m' : Mem} (h : FJ m) {size al c : Nat} {ro u : Bool} {sp : AddrSpace}
    {r : Region} {p : Ptr} (e : m.allocGlobal size al ro c u sp r = .ok (p, m')) :
    FJ m' ∧ p.blk = m.blocks.size ∧ m'.blocks.size = m.blocks.size + 1 ∧
      ∃ k, m'.meta? p.blk = some k ∧ k.size = size := by
  unfold Mem.allocGlobal at e; exact h.alloc (by intro fam; split <;> simp) e

theorem FJ.allocFunc {m m' : Mem} (h : FJ m) {c : Nat} {u l : Bool} {p : Ptr}
    (e : m.allocFunc c u l = .ok (p, m')) :
    FJ m' ∧ p.blk = m.blocks.size ∧ m'.blocks.size = m.blocks.size + 1 := by
  unfold Mem.allocFunc at e
  obtain ⟨h1, h2, h3, -⟩ := h.alloc (by simp) e
  exact ⟨h1, h2, h3⟩

theorem initGlobal_frames {m m' : Mem} {b : BlockId} {t : Ty} {v : Val}
    (h : m.initGlobal b t v = .ok m') : m'.frames = m.frames := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem FJ.initGlobal {m m' : Mem} (h : FJ m) {b : BlockId} {t : Ty} {v : Val} (ht : BitsTy t)
    (e : m.initGlobal b t v = .ok m') : FJ m' := by
  have hbs := initGlobal_blocks e
  refine ⟨h.1.initGlobal e, NoFrag.initGlobal h.2.1 ht e, fun b k hk hb => ?_, ?_,
    h.2.2.2.2.initGlobal e⟩
  · simp only [Mem.meta?, hbs] at hk; exact h.2.2.1 b k hk hb
  · rw [initGlobal_frames e]; exact h.2.2.2.1

theorem FJ.writeBytes_bits {m : Mem} (h : FJ m) {b : BlockId} {o : Nat} {bs : List Byte}
    {k : BlockMeta} (hk : m.meta? b = some k) (hb : o + bs.length ≤ k.size)
    (hbs : ∀ x ∈ bs, ∃ a c, x = .bits a c) : FJ (m.writeBytes b o bs) := by
  refine ⟨h.1.writeBytes hk hb, fun b' o' q j as hq => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  rw [Mem.byteAt_writeBytes] at hq
  split at hq
  · obtain ⟨x, y, hxy⟩ := hbs _ (List.getElem_mem _)
    rw [hxy] at hq; cases hq
  · exact h.2.1 b' o' q j as hq

/-! ## `initModule` -/

section
variable [Who]

/-- `allocCode` keeps `FJ` and a fact about the block count that a new block keeps, and its
pointers are below the final block count. -/
theorem kt_allocCode_FJ (R : Nat → Prop) (hR : ∀ n, R n → R (n + 1)) (n : Nat) (u : Nat → Bool) :
    KT (fun s => FJ s.mem ∧ R s.mem.blocks.size) (IR.allocCode n u : M _)
      (fun ps s => FJ s.mem ∧ R s.mem.blocks.size ∧ FLt s.mem.blocks.size ps.toList) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine ((KT.forIn_list (fun ps s => FJ s.mem ∧ R s.mem.blocks.size ∧
      FLt s.mem.blocks.size ps.toList) fun x _ b => ?_).conseq
    (fun s h => ⟨h.1, h.2, fun p hp => by simp at hp⟩) fun _ _ h => h).bind
    fun ps => KT.pure ps fun _ h => h
  refine KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun p s => FJ s.mem ∧ R s.mem.blocks.size ∧
      FLt s.mem.blocks.size (b.push p).toList) fun s hs a mm e => ?_).bind
    fun p => KT.pure _ fun _ h => h
  obtain ⟨s₀, ⟨h1, h2, h3⟩, rfl⟩ := hs
  obtain ⟨j1, j2, j3⟩ := h1.allocFunc e
  refine ⟨j1, ?_, ?_⟩
  · show R mm.blocks.size
    rw [j3]; exact hR _ h2
  · show FLt mm.blocks.size _
    rw [j3]; exact h3.push j2

/-- **`initModule` keeps `FJ`**, and every entry of the address table it records is a block below
the final block count. -/
theorem kt_initModule_FJ {m : Module}
    (hg : ∀ g ∈ m.globals.toList, BitsTy g.ty ∧ ∀ c, g.init = some c → cblind c = true) :
    KT (fun s => FJ s.mem) (IR.initModule m : M Unit)
      (fun _ s => FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  -- the globals' blocks
  refine KT.bind (R := fun gs s => FJ s.mem ∧ FLt s.mem.blocks.size gs.toList) ?_ fun gs => ?_
  · refine (KT.forIn_list (fun gs s => FJ s.mem ∧ FLt s.mem.blocks.size gs.toList)
      fun g _ gs => ?_).conseq (fun s h => ⟨h, fun p hp => by simp at hp⟩) fun _ _ h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => FJ s.mem ∧ FLt s.mem.blocks.size (gs.push p).toList)
      fun s hs p mm e => ?_).bind fun p => KT.pure _ fun s h => h
    obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    obtain ⟨j1, j2, j3, -⟩ := h1.allocGlobal e
    refine ⟨j1, ?_⟩
    show FLt mm.blocks.size _
    rw [j3]; exact h2.push j2
  -- the code blocks
  refine (KT.conseq (kt_allocCode_FJ (fun n => FLt n gs.toList) (fun _ h => h.succ) _ _)
    (fun s h => h) fun _ _ h => h).bind fun funcs => ?_
  refine (KT.conseq (kt_allocCode_FJ (fun n => FLt n gs.toList ∧ FLt n funcs.toList)
    (fun _ h => ⟨h.1.succ, h.2.succ⟩) _ _) (fun s h => ⟨h.1, h.2.1, h.2.2⟩)
    fun _ _ h => h).bind fun decls => ?_
  let I : List ((FnId × Label) × Ptr) → St → Prop := fun bl s => FJ s.mem ∧
    (FLt s.mem.blocks.size gs.toList ∧ FLt s.mem.blocks.size funcs.toList ∧
      FLt s.mem.blocks.size decls.toList) ∧ FLt s.mem.blocks.size (bl.map (·.2))
  refine KT.bind (R := I) ?_ fun bl => ?_
  · refine (KT.forIn_list I fun x _ b => ?_).conseq
      (fun s h => ⟨h.1, ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun p hp => by simp at hp⟩) fun _ _ h => h
    refine (KT.forIn_list I fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => I (((x.2, l), p) :: b') s) fun s hs a mm e => ?_).bind
      fun p => KT.pure _ fun s h => h
    obtain ⟨s₀, ⟨h1, ⟨h2, h3, h4⟩, h5⟩, rfl⟩ := hs
    obtain ⟨j1, j2, j3⟩ := h1.allocFunc e
    refine ⟨j1, ?_, ?_⟩
    · show FLt mm.blocks.size _ ∧ FLt mm.blocks.size _ ∧ FLt mm.blocks.size _
      rw [j3]; exact ⟨h2.succ, h3.succ, h4.succ⟩
    · show FLt mm.blocks.size _
      rw [j3]
      intro q hq
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with hq | hq
      · subst hq; exact Nat.lt_succ_of_le (Nat.le_of_eq j2)
      · exact Nat.lt_succ_of_lt (h5 q hq)
  -- the address table
  refine (KT.modify (Q := fun _ s => FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size)
    fun s ⟨h1, ⟨h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩).bind fun _ => ?_
  -- the initialisers
  refine (KT.forIn_list (fun _ s => FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size)
    fun x hx _ => ?_).bind fun _ => KT.pure () fun s h => h
  obtain ⟨g, p⟩ := x
  have hgm : g ∈ m.globals.toList := (List.of_mem_zip hx).1
  dsimp only
  split
  · rename_i c hc
    refine (kt_eval_keep _ c ((hg g hgm).2 c hc)).bind fun v => ?_
    refine (KT.memWrite (Q := fun _ s => FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size)
      fun s hs mm e => ?_).bind fun _ => KT.pure _ fun s h => h
    refine ⟨hs.1.initGlobal (hg g hgm).1 e, ?_⟩
    show FAddrsLt s.addrs mm.blocks.size
    rw [initGlobal_blocks e]; exact hs.2
  · -- `init = none`: the environment's bytes at `[allocSize x i8]` (LLVM2Lean
    -- `IR/Sem/Run.lean`)
    refine (KT.chooseEnvs' (fun _ h => h) g.ty.allocSize).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ s => FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size)
      fun s hs mm e => ?_).bind fun _ => KT.pure _ fun s h => h
    refine ⟨hs.1.initGlobal (by simp [BitsTy]) e, ?_⟩
    show FAddrsLt s.addrs mm.blocks.size
    rw [initGlobal_blocks e]; exact hs.2


/-! ## `argvSetupL` -/

omit [Who] in
theorem memJ_of_FJ {m : Mem} (h : FJ m) : MemJ [] m := by
  refine ⟨⟨h.1.placed, h.2.2.1⟩, fun b _ o => ?_, fun fr hfr => (by rw [h.2.2.2.1] at hfr; cases hfr),
    h.2.2.2.2⟩
  cases hb : m.byteAt b o with
  | frag q j as => exact h.2.1 b o q j as hb
  | _ => trivial

/-- `argvSetupL` from an `FJ` memory whose address table lies below the block count: `MemJ` and
`AddrsA` outside the string and `argv` blocks. -/
theorem kt_argvSetupL (file : String) :
    KT (fun s => FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size) (Equiv.Sim.L.argvSetupL file : M Val)
      (fun _ s => ∃ A, MemJ A s.mem ∧ AddrsA A s.addrs) := by
  unfold Equiv.Sim.L.argvSetupL
  refine KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun str s => FJ s.mem ∧ FAddrsLt s.addrs str.blk ∧ 0 < str.blk ∧
      s.mem.blocks.size = str.blk + 1 ∧
      ∃ k, s.mem.meta? str.blk = some k ∧ k.size = file.toUTF8.toList.length + 1)
    fun s hs str mm e => ?_).bind fun str => ?_
  · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    obtain ⟨j1, j2, j3, j4⟩ := h1.allocGlobal e
    exact ⟨j1, j2 ▸ h2, j2 ▸ h1.1.nonnull, j2 ▸ j3, j4⟩
  refine (KT.memWrite (Q := fun _ s => FJ s.mem ∧ FAddrsLt s.addrs str.blk ∧ 0 < str.blk ∧
      s.mem.blocks.size = str.blk + 1) fun s hs mm e => ?_).bind fun _ => ?_
  · obtain ⟨h1, h2, h3, h4, k, hk, hsz⟩ := hs
    cases e
    refine ⟨h1.writeBytes_bits hk (by simp [hsz]) fun x hx => ?_, h2, h3, h4⟩
    simp only [List.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact ⟨_, _, rfl⟩
  refine KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun arr s => FJ s.mem ∧ FAddrsLt s.addrs str.blk ∧ 0 < str.blk ∧
      arr.blk = str.blk + 1 ∧ ∃ k, s.mem.meta? arr.blk = some k ∧ k.size = 16)
    fun s hs arr mm e => ?_).bind fun arr => ?_
  · obtain ⟨s₀, ⟨h1, h2, h3, h4⟩, rfl⟩ := hs
    obtain ⟨j1, j2, -, j4⟩ := h1.allocGlobal e
    exact ⟨j1, h2, h3, j2.trans h4, j4⟩
  refine (KT.memWrite (Q := fun _ s => ∃ A, MemJ A s.mem ∧ AddrsA A s.addrs)
    fun s hs mm e => ?_).bind fun _ => KT.pure _ fun _ h => h
  obtain ⟨h1, ⟨g1, g2, g3, g4⟩, h3, h4, k, hk, hsz⟩ := hs
  cases e
  have hw := h1.1.writeBytes hk (bs := encode .ptr (.ptr (.val str)) ++
    List.replicate 8 (Byte.ofBits 0)) (o := 0) (by simp [length_encode, hsz])
  have avoid : ∀ {b : Nat}, b < str.blk → ¬b = str.blk ∧ ¬b = arr.blk := fun hb =>
    ⟨Nat.ne_of_lt hb, by rw [h4]; exact Nat.ne_of_lt (Nat.lt_succ_of_lt hb)⟩
  refine ⟨[str.blk, arr.blk], ⟨⟨hw.placed, h1.2.2.1⟩, fun b hb o => ?_, fun fr hfr => ?_,
    h1.2.2.2.2⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    show NotFrag ((s.mem.writeBytes arr.blk 0 _).byteAt b o)
    rw [Mem.byteAt_writeBytes, dite_eq_right (fun h => hb.2 h.1.symm)]
    cases hb' : s.mem.byteAt b o with
    | frag q j as => exact h1.2.1 b o q j as hb'
    | _ => trivial
  · have hfr' : fr ∈ s.mem.frames := hfr
    rw [h1.2.2.2.1] at hfr'; cases hfr'
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact avoid h3
  all_goals
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  · exact avoid (g1 p hp)
  · exact avoid (g2 p hp)
  · exact avoid (g3 p hp)
  · exact avoid (g4 _ (List.mem_map_of_mem hp))

/-! ## Share F -/

omit [Who] in
/-- Every value of a successful `mapM` in `Except` satisfies what each step's values satisfy. -/
theorem mapM_except_forall {α β ε : Type} {g : α → Except ε β} {P : β → Prop}
    (hg : ∀ a b, g a = .ok b → P b) : ∀ (as : List α) (bs : List β), as.mapM g = .ok bs →
      ∀ b ∈ bs, P b
  | [], bs, h => by
    simp only [List.mapM_nil] at h; cases h; simp
  | a :: as, bs, h => by
    simp only [List.mapM_cons] at h
    cases ha : g a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hs : as.mapM g with
      | error e => simp [hs, bind, Except.bind] at h
      | ok bs' =>
        simp [hs, bind, Except.bind, pure, Except.pure] at h
        subst h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hg a x ha
        · exact mapM_except_forall hg as bs' hs x hx

omit [Who] in
theorem addrsA_nil (a : Addrs) : AddrsA [] a :=
  ⟨by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩

theorem kt_mainArgsL {file : String} {fn : Func} {args : M (List Val)}
    (h : Equiv.Whole.mainArgsL file fn = .ok args) :
    KT (fun s => FJ s.mem ∧ FAddrsLt s.addrs s.mem.blocks.size) args
      (fun vs s => ∃ A, MemJ A s.mem ∧ AddrsA A s.addrs ∧ ∀ i v, vs[i]? = some v →
        VAvoid A v ∨ (i = 1 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · rename_i hty
    cases h
    refine (kt_argvSetupL file).bind fun v => KT.pure _ fun s ⟨A, h1, h2⟩ =>
      ⟨A, h1, h2, fun i w hi => ?_⟩
    match i, hi with
    | 0, hi => cases hi; exact .inl (.int _ _)
    | 1, _ => exact .inr ⟨rfl, beq_iff_eq.1 hty⟩
    | _ + 2, hi => simp at hi
  · revert h
    generalize hr : (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs =>
      intro h; cases h
      refine KT.pure _ fun s hs => ⟨[], memJ_of_FJ hs.1, addrsA_nil _, fun i w hi => .inl ?_⟩
      refine mapM_except_forall (fun t b h => ?_) _ _ hr w (List.mem_of_getElem? hi)
      split at h
      · cases h; exact .int _ _
      · cases h; exact .int _ _
      · cases h; exact .ptr _ (PAvoid.val (by simp))
      · cases h

end

/-- **Share F** (`SetupMemJStmt`): after `main`'s set-up, `MemJ A`, `AddrsA A` and the arguments
avoid `A` (but `argv`), with `A` the string and `argv` blocks of `argvSetupL` (or `[]`). -/
theorem setup_memJ : SetupMemJStmt := by
  intro m f fn file args o l t s hm _ ha hrun
  have hk : KT (fun s => s = St.init) (Equiv.Whole.mainSetupG m f args)
      (fun t s => ∃ A, MemJ A s.mem ∧ AddrsA A s.addrs ∧ ∀ i v, t.args[i]? = some v →
        VAvoid A v ∨ (i = 1 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)) := by
    unfold Equiv.Whole.mainSetupG
    refine (KT.conseq (@kt_initModule_FJ Who.main m (globals_of_inF4L hm))
      (fun s hs => by subst hs; exact FJ.empty) fun _ _ h => h).bind fun _ => ?_
    exact (@kt_mainArgsL Who.main _ _ _ ha).bind fun vs => KT.pure _ fun s h => h
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  exact this

/-- Any step is a `KT` triple with the trivial post-condition (used by BM4's set-up and by
ArgvStrErrnoReach's `initModule` walk). -/
theorem kt_true {α : Type} {P : St → Prop} (x : M α) :
    LLVM2Lean.IR.CallKept.KT P x (fun _ _ => True) :=
  LLVM2Lean.IR.CallKept.KT.of_run fun o s _ => by split <;> trivial

end Equiv.Whole.UBFreeOracleIndepB
