import LLVM2Lean.IR.Own.Sys.Close
import LLVM2Lean.IR.Own.Sys.Free
import LLVM2Lean.IR.Own.Sys.Write

/-!
# `getppid`, `clock_gettime`, `getrandom` and `_exit`

The POSIX entries that need no descriptor (`IR/Sem/Sys/Posix.lean`), each one section, as local
triples through the pair of the memory and the OS state (`stOsL`), with the rules and resources
they share with `read` and `fstat` (`IR/Own/Sys/Read.lean`):

* **The call rule of a result the state tells** (`ltripleO_call_posix_val`): as
  `ltripleO_call_posix_ret`, with a postcondition that relates the value returned to the state it
  returns in and to the resources it owns. `ltripleO_call_posix_fail` is the rule of a call whose
  system call fails at once: `-1`, `errno` set.
* **A section restated as its steps** (`LTriple.of_run_eq`): two programs whose runs agree have
  the same triples, so a section of the kernel's table becomes the environment's answers, the
  copy-out, and the result.
* **The copy-out** (`Sys.copyOut`, `copy_to_user`): owned cells whatever they hold (`ownOut`)
  become the bytes copied (`ltripleO_copyOut_own`); a copy into the front of a larger area leaves
  it `ownFilled` (`ltripleO_copyOut_prefix`).
* **`getppid`** (`ltripleO_call_getppid`): the parent's id the environment answers, which the OS
  state keeps in its global part; nothing owned.
* **`clock_gettime`** of a clock whose readings the state does not keep, the wall clocks and the
  thread's own time (`ltripleO_call_clock_gettime`): `0`, the reading copied out as a
  `__kernel_timespec`; an invalid clock id fails with `EINVAL`
  (`ltripleO_call_clock_gettime_einval`). A clock that never goes back records its reading in its
  own cell, created at its first reading: not covered here.
* **`getrandom`** with valid flags (`ltripleO_call_getrandom`): the number of random bytes the
  environment gives, at most the length asked, copied out; or `-1` with `errno` set. Invalid
  flags fail with `EINVAL` (`ltripleO_call_getrandom_einval`).
* **`_exit`** (`ltripleO_call_exit`): the call does not return; the process ends with the status
  the signal state records, owned whole (`signalsPt`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

/-! ## The call rule of a result the state tells -/

section Call
variable {w : Who}

/-- **A step under the built-in's limits, its result related to its state**, through the pair
(`ltripleO_withLimits_of` with a relation `K` and a frame `F'` that depend on the value): for a
relation the activation's pop carries over (`hK`), whose values stay inside the limits (`hst`). -/
theorem ltripleO_withLimits_val {α : Type} (K : α → St → St → Prop) (e : EnvFrame)
    (x : M α)
    (stays : α → Bool) (s₀ : St)
    (hK : ∀ v s, K v (pushEnv e s₀) s → K v s₀ (s.setActs s.acts.tail))
    {F : OProp} {F' : α → OProp}
    {QE : SEAssn (BlockId ⊕ OS.Key) ((BlockId × Nat) ⊕ OS.Key)
      (Option Byte ⊕ OS.Contents PosixExt) (Live ⊕ OS.Life) Outcome St Event}
    {D : DivPost Event}
    (hx : LTriple stOsL x (fun _ s _ r => s = pushEnv e s₀ ∧ F r)
      (fun v _ s _ r => K v (pushEnv e s₀) s ∧ F' v r) QE D)
    (hst : ∀ v s, K v (pushEnv e s₀) s → stays v = false) :
    LTriple stOsL (withLimits e x stays) (fun _ s _ r => s = s₀ ∧ F r)
      (fun v _ s _ r => K v s₀ s ∧ F' v r) QE D := by
  unfold withLimits
  refine LTriple.bind (ltripleO_of_run (fun s => s = s₀)
    (fun mark s => mark = s₀.mem.blocks.size ∧ s = s₀) (fun o s hs => ⟨s.mem.blocks.size, s,
      by rfl, rfl, rfl, by subst hs; exact ⟨rfl, rfl⟩⟩) F QE D) fun mark => ?_
  refine LTriple.bind (ltripleO_of_run (fun s => mark = s₀.mem.blocks.size ∧ s = s₀)
    (fun _ s => s = pushEnv e s₀) (fun o s ⟨hm, hs⟩ =>
      ⟨(), s.setActs (e.attrs.envAct mark :: s.acts), rfl, rfl, rfl, by subst hs hm; rfl⟩)
    F QE D)
    fun _ => ?_
  refine LTriple.bind hx fun v => ?_
  refine LTriple.bind (ltripleO_of_run (fun s => K v (pushEnv e s₀) s)
    (fun _ s => K v s₀ s) (fun o s hM => ?_) (F' v) QE D) fun _ => ?_
  · refine ⟨(), s.setActs s.acts.tail, ?_, rfl, rfl, hK v s hM⟩
    simp only [exitLimits, hst v s hM, Bool.false_eq_true, ↓reduceIte, access_actExit_mem,
      pure_bind]
    rfl
  · exact LTriple.pure (L := stOsL) (Q := fun v _ s _ r => K v s₀ s ∧ F' v r) v

/-- **The call of a POSIX entry that returns in its first section, its result related to its
state**, as a local triple through the pair (`ltripleO_call_posix_ret` with a relation `K` and a
frame `F'` that depend on the value returned): from a total local triple of the entry's semantics
under its activation, from the caller's state with the activation pushed (`pushEnv`), that returns
a value `x` in a state `K x`-related to the one it started in, owning `F' x`, for a relation the
activation's pop keeps (`hK`), the call returns a value `x` in a state `K x`-related to the
caller's `s₀`, owning `F' x`; no error, no divergence. -/
theorem ltripleO_call_posix_val {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {op : Libc.PosixFn} {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hc : PosixCall m d dc op args tys site s₀) (F : OProp) (F' : Val → OProp)
    (K : Val → St → St → Prop)
    (hK : ∀ x s, K x (pushEnv (envOf d dc args tys site) s₀) s →
      K x s₀ (s.setActs s.acts.tail))
    (hx : LTriple stOsL (Libc.exec cfg m (.posix op) (envOf d dc args tys site) dc args :
        M Libc.Res)
      (fun _ s _ r => s = pushEnv (envOf d dc args tys site) s₀ ∧ F r)
      (fun v _ s _ r => ∃ x, v = .ret x ∧ K x (pushEnv (envOf d dc args tys site) s₀) s ∧
        F' x r)
      (fun _ _ _ _ => False) DivPost.total) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, args, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ F r)
      (fun v _ s _ r => ∃ x, v = .ret x ∧ K x s₀ s ∧ F' x r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleO_call_posix hc.decl hc.builtin hc.replaces
    (A := fun as _ s _ r => as = args ∧ s = s₀ ∧ F r)
    (B := fun _ v _ s _ r => K v s₀ s ∧ F' v r)
    (N := fun _ _ _ _ _ => False) ?_ ?_ (fun as => ?_) (fun as v => ?_)
    (fun _ => LTriple.of_false fun _ _ _ _ h => h)
  · refine (ltripleO_of_run (fun s => s = s₀) (fun as s => as = args ∧ s = s₀)
      (fun o s hs => ?_) F _ _).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩) (fun _ _ _ _ h => h)
    subst hs
    exact ⟨_, s, run_prelude (e := envOf d dc args tys site) (hc.checked o s rfl rfl) hc.poison
      hc.prelude hc.kinds, rfl, rfl, rfl, rfl⟩
  · rintro as o s h res ⟨-, rfl, -⟩
    exact hc.pending
  · refine LTriple.pure_pre fun has => ?_
    subst as
    refine (ltripleO_withLimits_val (fun (v : Libc.Res) t s => ∃ x, v = .ret x ∧ K x t s)
      (envOf d dc args tys site) _ Libc.Res.endsRun s₀
      (fun v s ⟨x, hv, hk⟩ => ⟨x, hv, hK x s hk⟩)
      (F' := fun (v : Libc.Res) r => ∃ x, v = .ret x ∧ F' x r)
      (hx.conseq (fun _ _ _ _ h => h)
        (fun _ _ _ _ _ ⟨x, hv, hk, hf⟩ => ⟨⟨x, hv, hk⟩, x, hv, hf⟩)
        (fun _ _ _ _ h => h))
      ?_).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨x, hv, hk⟩, x', hv', hf⟩ => Or.inl ⟨x, hv, hk, by
        rw [hv] at hv'; cases hv'; exact hf⟩)
      (fun _ _ _ _ h => h)
    rintro v s ⟨x, rfl, -⟩
    rfl
  · refine (ltripleO_of_run (fun s => K v s₀ s) (fun v' s => v' = v ∧ K v s₀ s)
      (fun o s hs => ⟨v, s, run_builtinResult hc.result, rfl, rfl, rfl, hs⟩)
      (F' v) _ _).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨hv, hk⟩, hf⟩ => ⟨_, rfl, hv ▸ hk, hv ▸ hf⟩)
      (fun _ _ _ _ h => h)

end Call

/-! ## Runs that agree, and the copy-out of a system call -/

section Lens

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {L : Lens St μ}

/-- **Two programs whose runs agree** on every state of `φ`, at every oracle, have the same local
triples from `φ`: a triple of `y` is one of `x`. A section of the kernel's table is so restated as
the steps it takes (`run_runSection_clock`). -/
theorem LTriple.of_run_eq {α : Type} {x y : M α} {φ : St → Prop}
    {F : MProp Blk Loc Cell Info} {Q : α → SAssn Blk Loc Cell Info St Event}
    {QE : SEAssn Blk Loc Cell Info Outcome St Event} {D : DivPost Event}
    (h : ∀ o s, φ s → x.run o s = y.run o s)
    (hy : LTriple L y (fun _ s _ r => φ s ∧ F r) Q QE D) :
    LTriple L x (fun _ s _ r => φ s ∧ F r) Q QE D := by
  intro R
  refine ⟨fun o s hi hpre => ?_⟩
  have hφ : φ s := own_elim hpre.2 fun _ hr => sep_elim_right hr fun _ hb => hb.1
  have hwp := (hy R).le_wp o s hi hpre
  rw [wp_eq] at hwp ⊢
  rw [h o s hφ]
  exact hwp

/-- **A triple from each state of `φ`** is a triple from `φ`: the postcondition holds for some
state of `φ` the program started in. -/
theorem LTriple.of_state {α : Type} {x : M α} {φ : St → Prop} {F : MProp Blk Loc Cell Info}
    {Q : St → α → SAssn Blk Loc Cell Info St Event}
    {QE : SEAssn Blk Loc Cell Info Outcome St Event} {D : DivPost Event}
    (h : ∀ t, φ t → LTriple L x (fun _ s _ r => s = t ∧ F r) (Q t) QE D) :
    LTriple L x (fun _ s _ r => φ s ∧ F r) (fun v o s hi r => ∃ t, φ t ∧ Q t v o s hi r)
      QE D := by
  intro R
  refine ⟨fun o s hi hpre => ?_⟩
  have hφ : φ s := own_elim hpre.2 fun _ hr => sep_elim_right hr fun _ hb => hb.1
  exact (((h s hφ).conseq (fun _ _ _ _ h => h) (fun _ _ _ _ _ hq => ⟨s, hφ, hq⟩)
    (fun _ _ _ _ h => h)) R).le_wp o s hi
    ⟨hpre.1, own_mono (sep_mono fun _ hb => ⟨rfl, hb.2⟩) hpre.2⟩

end Lens

/-- **A guard on fewer bytes**: the access guard of `n` bytes holds of any `k ≤ n` of them. -/
theorem AccessOK.of_le {g : Glob} {q : Ptr} {n k a : Nat} {acc : Mem.Access}
    (h : AccessOK g q n a acc) (hk : k ≤ n) : AccessOK g q k a acc := by
  obtain ⟨h0, kg, hkg, hh, hro, hsz, hal, hoff⟩ := h
  exact ⟨h0, kg, hkg, hh, hro, by omega, hal, hoff⟩

/-- **A system call's bytes as the memory's `i8` integers.** -/
def bvBytes (bs : List UInt8) : List (BitVec 8) := bs.map UInt8.toBitVec

/-- The bytes of `bvBytes bs`, as the C library stores them, are `bs`. -/
theorem cBytes_bvBytes (bs : List UInt8) : cBytes (bvBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [cBytes, bvBytes, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨by simp, ih⟩

@[simp] theorem length_bvBytes (bs : List UInt8) : (bvBytes bs).length = bs.length := by
  simp [bvBytes]

section Copy
variable {w : Who}

/-- The copy-out of a system call (`Sys.copyOut`) keeps the OS state. -/
theorem keepsOs_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes StG.os (Sys.copyOut cfg p bs : M Unit) := by
  unfold Sys.copyOut; keepsOs

/-- **A system call's copy-out into owned cells** (`Sys.copyOut`, `copy_to_user`), through the
memory: the `|ys|` cells at `q` owned in full whatever they hold (`ownOut`), the area writable
(`AccessOK`) and its write let through by the live activations (`StG.passesPtr`), the
interpreter's cap allowing `|ys|` bytes; after, the cells hold `ys` (`ownBytes`); only the memory
changes, its global part kept; any framed `F` kept; no error. No byte is not covered: the copy
then touches nothing. -/
theorem ltripleL_copyOut_own (cfg : SemCfg) (q : Ptr) (ys : List (BitVec 8))
    (f : BlockId × Nat → Option Byte) (hn : ys ≠ [])
    (hbulk : cfg.bulkLimit.any (· < ys.length) = false) (t : St)
    (hW : AccessOK (globOf t.mem) q ys.length 1 .write) (hp : t.passesPtr q true = true)
    (F : LProp) :
    LTriple stL (Sys.copyOut cfg (.ptr (.val q)) (cBytes ys) : M Unit)
      (fun _ s _ r => s = t ∧ (ownOut q ys.length f ∗ F) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (ownBytes q Perm.full ys ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_fact_of_own (fun s => ∃ k, s.mem.meta? q.blk = some k ∧ k.live = .alive)
    (fun s c b _ hj hb _ => ?_) ?_
  · obtain ⟨b₁, b₂, hjb, hd, -⟩ := hb
    obtain ⟨c₁, hc₁⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
    exact blockPt_alive hc₁ hd
  refine ltripleL_pure_of (φ := ∃ k, t.mem.meta? q.blk = some k ∧ k.live = .alive)
    (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ) fun ⟨k, hk, hkl⟩ => ?_
  refine LTriple.pre (P := fun _ s _ r => s = t ∧ (ownOut q ys.length f ∗ F) r) ?_
    fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩
  have hck : t.mem.check q ys.length 1 .write = .ok k := by
    obtain ⟨k', hk', -, hck⟩ := check_of_guard (m := t.mem) (lv := .alive) hW
      (by simp [infoOf, hk, hkl]) (by decide) (fun _ => rfl)
    rw [hk] at hk'; cases hk'; exact hck
  have hL : (cBytes ys).length = ys.length := by simp [cBytes]
  have he : (cBytes ys).isEmpty = false := by
    cases ys with
    | nil => exact absurd rfl hn
    | cons _ _ => rfl
  unfold Sys.copyOut
  simp only [he, Bool.false_eq_true, ↓reduceIte, hL]
  refine ltripleL_keepSt (q, [], none) (fun o => run_cArea hck (by rw [hkl]; decide) hp) ?_
  try dsimp only
  refine ltripleL_keepSt () (fun o => run_bulkGuard hbulk) ?_
  try dsimp only
  exact (ltripleL_storeBytes_own q ys f (fun s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun s hs => by show AccessOK (globOf s.mem) q ys.length 1 .write; rw [hs.2]; exact hW)
    (fun s m hs hg => ⟨by
      unfold MemOnly at hs ⊢; show t.setMem m = s.setMem m; rw [← hs.1]; rfl, hg.trans hs.2⟩)
    F _ _).pre fun _ s _ r ⟨hs, hr⟩ => by subst hs; exact ⟨⟨MemOnly.refl _, rfl⟩, hr⟩

/-- **A system call's copy-out into owned cells, through the pair** (`ltripleL_copyOut_own`
lifted by `LTriple.withOs`), beside any owned assertion `G` of either side. -/
theorem ltripleO_copyOut_own (cfg : SemCfg) (q : Ptr) (ys : List (BitVec 8))
    (f : BlockId × Nat → Option Byte) (hn : ys ≠ [])
    (hbulk : cfg.bulkLimit.any (· < ys.length) = false) (t : St)
    (hW : AccessOK (globOf t.mem) q ys.length 1 .write) (hp : t.passesPtr q true = true)
    (G : OProp) :
    LTriple stOsL (Sys.copyOut cfg (.ptr (.val q)) (cBytes ys) : M Unit)
      (fun _ s _ r => s = t ∧ (G ∗ (ownOut q ys.length f).inl) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (G ∗ (ownBytes q Perm.full ys).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.frame G (LTriple.withOs (keepsOs_copyOut cfg _ _)
    (ltripleL_copyOut_own cfg q ys f hn hbulk t hW hp emp))).conseq ?_ ?_ ?_
  · rintro _ s _ r ⟨hs, a, _, hj, hG, c, hc, rfl⟩
    exact ⟨a, _, hj, hG, c, ⟨hs, by rw [MProp.sep_emp]; exact hc⟩, rfl⟩
  · rintro _ _ s _ r ⟨a, _, hj, hG, c, ⟨hK, hc⟩, rfl⟩
    rw [MProp.sep_emp] at hc
    exact ⟨hK, a, _, hj, hG, c, hc, rfl⟩
  · rintro _ _ _ r ⟨_, _, _, _, _, hf, _⟩
    exact hf

/-- **The cells a copy of `k` bytes into the `L` cells from `q` leaves**, owned in full with the
values `f` they held. -/
abbrev outRest (q : Ptr) (L k : Nat) (f : BlockId × Nat → Option Byte) : LProp :=
  ownPt (fun l => cellsIn q.blk q.off.toNat L l ∧ ¬ cellsIn q.blk q.off.toNat k l)
    (fun _ => Perm.full) f

/-- **`L` cells from `q` owned in full whose first `|ys|` hold `ys`**, the others the values `f`
they held (`outRest`): an area a system call copied `ys` into. With no byte, the area as it was
(`ownOut`). -/
def ownFilled (q : Ptr) (L : Nat) (ys : List (BitVec 8)) (f : BlockId × Nat → Option Byte) :
    LProp :=
  if ys = [] then ownOut q L f else (ownBytes q Perm.full ys ∗ outRest q L ys.length f)

/-- **A system call's copy-out into the front of an owned area**, through the pair: the `L`
cells from `q` owned in full (`ownOut`), the area writable, its write let through, the
interpreter's cap allowing `L` bytes; `|ys| ≤ L` bytes copied out leave the area `ownFilled`;
only the memory changes, its global part kept; no error. -/
theorem ltripleO_copyOut_prefix (cfg : SemCfg) (q : Ptr) (L : Nat) (ys : List (BitVec 8))
    (f : BlockId × Nat → Option Byte) (hle : ys.length ≤ L)
    (hbulk : cfg.bulkLimit.any (· < L) = false) (t : St)
    (hW : AccessOK (globOf t.mem) q L 1 .write) (hp : t.passesPtr q true = true) (G : OProp) :
    LTriple stOsL (Sys.copyOut cfg (.ptr (.val q)) (cBytes ys) : M Unit)
      (fun _ s _ r => s = t ∧ (G ∗ (ownOut q L f).inl) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (G ∗ (ownFilled q L ys f).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  by_cases hn : ys = []
  · subst hn
    rw [show ownFilled q L [] f = ownOut q L f by simp [ownFilled]]
    exact ltripleO_of_run (fun s => s = t)
      (fun _ s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
      (fun o s hs => ⟨(), s, rfl, rfl, rfl, by subst hs; exact ⟨MemOnly.refl _, rfl⟩⟩) _ _ _
  · have hsplit : ownOut q L f = (ownOut q ys.length f ∗ outRest q L ys.length f) :=
      ownOut_split_sub rfl (Nat.le_refl _) (by omega) f
    have hac : ∀ X Y Z : OProp, (X ∗ (Y ∗ Z)) = ((X ∗ Z) ∗ Y) := fun _ _ _ => by ac_rfl
    rw [show ownFilled q L ys f = (ownBytes q Perm.full ys ∗ outRest q L ys.length f) by
      simp [ownFilled, hn], hsplit, MProp.inl_sep, MProp.inl_sep, hac, hac]
    refine ltripleO_copyOut_own cfg q ys f hn ?_ t (AccessOK.of_le hW hle) hp _
    cases h : cfg.bulkLimit <;> simp_all <;> omega

end Copy

/-! ## `getppid` -/

section Getppid
variable {w : Who}

/-- **The state `s` is `t` with the parent's id `n`**, and the oracle counters `s` has: what
`getppid` changes. -/
def PpidSet (n : Nat) (t s : St) : Prop :=
  (t.setOs { t.os with ppid := n }).setTicks s.ticks = s

omit w in
/-- The activation's pop keeps `PpidSet`. -/
theorem PpidSet.pop [Who] (e : EnvFrame) {n : Nat} {s₀ s : St}
    (h : PpidSet n (pushEnv e s₀) s) :
    PpidSet n s₀ (s.setActs s.acts.tail) := by
  unfold PpidSet at h ⊢; rw [← h]; rfl

omit w in
/-- What `PpidSet` keeps: the memory, the activations, the addresses, the OS state but its
parent's id. -/
theorem PpidSet.kept {n : Nat} {t s : St} (h : PpidSet n t s) :
    s.mem = t.mem ∧ s.acts = t.acts ∧ s.addrs = t.addrs ∧ s.os = { t.os with ppid := n } := by
  rw [← h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The section of `getppid`**: the environment's answer `n`, the oracle's next environment
answer, becomes the state's parent's id and the result; no event. -/
theorem run_runSection_getppid (cfg : SemCfg) (o : Orc) (s : St)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg .getppid : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value (o.get .env (HasTicks.tick s .env)))),
        (HasTicks.bump s .env).setOs { s.os with ppid := o.get .env (HasTicks.tick s .env) }) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Process.getppid, OS.OSOps.lockAll,
    OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll, Sys.draw, Sys.need,
    Sys.answerOf, Sys.answer, Sys.src, hsrc, chooseEnvs, SemM.run_bind, OS.give, OS.Spec.writes,
    OS.State.bumpAll, run_choose]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  rfl

/-- **The system call of `getppid`**: on the main thread, in a started OS state, the section of
`getppid` (`run_runSection_getppid`). -/
theorem run_exec_getppid (cfg : SemCfg) (args : List Val) (o : Orc) (s : St)
    (hm : Sys.mainOnly w = true) (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber .getppid) [] : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value (o.get .env (HasTicks.tick s .env)))),
        (HasTicks.bump s .env).setOs { s.os with ppid := o.get .env (HasTicks.tick s .env) }) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hcall : OS.Linux.Table.call (Sys.posixPointer args) (Sys.posixNumber .getppid) [] =
      some .getppid := rfl
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [Sys.ensureStarted, hreq, osReqPlain, hcall]
  simp [SemM.run_bind, hst]
  simpa [hst] using run_runSection_getppid cfg o s hsrc

/-- **`getppid`, called**: for a call that `PosixCall` admits, from the caller's state `s₀`, the
call returns some parent's id `n` at `pid_t` (`i32`, `posixVal`), the environment's answer, and
the state is `s₀` with its parent's id `n` (and the oracle counters advanced). It owns nothing:
the parent's id is in the OS state's global part, which no resource holds; any owned memory or
kernel object passes the call (the frame rule); no error, no divergence. -/
theorem ltripleO_call_getppid {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} (hc : PosixCall m d dc .getppid [] tys site s₀)
    (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, [], tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ emp r)
      (fun v _ s _ r => (∃ n : Nat, v = .ret (Sys.posixVal .getppid n) ∧ PpidSet n s₀ s) ∧
        emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleO_call_posix_val hc emp (fun _ => emp)
    (fun x t s => ∃ n : Nat, x = Sys.posixVal .getppid n ∧ PpidSet n t s)
    (fun _ s ⟨n, hx, hs⟩ => ⟨n, hx, hs.pop _⟩) ?_).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨_, hv, ⟨n, hx, hs⟩, hr⟩ => ⟨⟨n, hx ▸ hv, hs⟩, hr⟩)
    (fun _ _ _ _ h => h)
  refine (ltripleO_of_runOwn (fun s => s = pushEnv (envOf d dc [] tys site) s₀)
    (fun v s => ∃ n : Nat, v = Libc.Res.ret (Sys.posixVal .getppid n) ∧
      PpidSet n (pushEnv (envOf d dc [] tys site) s₀) s) emp (fun o s _ hs _ => ?_) _ _).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨n, hv, hs⟩, hr⟩ => ⟨_, hv, ⟨n, rfl, hs⟩, hr⟩)
    (fun _ _ _ _ h => h)
  subst hs
  have h₁ : (Sys.checkBuffer .getppid dc [] : M Unit) = pure () := rfl
  have h₂ : (Sys.posixWords .getppid [] : M (List Nat)) = pure [] := rfl
  refine ⟨_, [], (HasTicks.bump (pushEnv (envOf d dc [] tys site) s₀) .env).setOs
      { (pushEnv (envOf d dc [] tys site) s₀).os with
        ppid := o.get .env (HasTicks.tick (pushEnv (envOf d dc [] tys site) s₀) .env) },
    ?_, rfl, fun _ => rfl, rfl,
    ⟨o.get .env (HasTicks.tick (pushEnv (envOf d dc [] tys site) s₀) .env), rfl, rfl⟩⟩
  rw [show (Libc.exec cfg m (.posix .getppid) (envOf d dc [] tys site) dc [] : M Libc.Res) =
    ((Sys.checkBuffer .getppid dc [] >>= fun _ => Sys.posixWords .getppid [] >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer []) (Sys.posixNumber .getppid) ws) >>= fun r =>
      Sys.posixFinish .getppid (envOf d dc [] tys site) dc r) from rfl, h₁, h₂, pure_bind,
    pure_bind, run_bind_ok
      (run_exec_getppid cfg [] o (pushEnv (envOf d dc [] tys site) s₀) hc.main hc.started hsrc),
    T.prepend_nil]
  rfl

end Getppid

/-! ## `clock_gettime` -/

section Clock
variable {w : Who}

omit w in
/-- **Runs that agree on a first program** agree on it followed by anything. -/
theorem run_bind_congr {α β : Type} {x y : M α} (k : α → M β) {o : Orc} {s : St}
    (h : x.run o s = y.run o s) : (x >>= k).run o s = (y >>= k).run o s := by
  rw [SemM.run_bind, SemM.run_bind, h]

omit w in
/-- **A change of the memory after a draw of the oracle** changes only the memory and the
counters (`MemTicksOnly`). -/
theorem MemTicksOnly.of_bump {t s : St} {k : ChoiceKind} (h : MemOnly (HasTicks.bump t k) s) :
    MemTicksOnly t s := by
  unfold MemOnly at h; unfold MemTicksOnly; rw [← h]; rfl

/-- **The section of `clock_gettime` on a clock whose readings the state does not keep**: an
answered clock that may go back (`CLOCK_REALTIME`, `CLOCK_THREAD_CPUTIME_ID`,
`CLOCK_REALTIME_COARSE`, `CLOCK_TAI`). Its run is the environment's answer `n`, the reading, copied
out to `buf` as a `__kernel_timespec`, then `0`; the OS state unchanged, no event. -/
theorem run_runSection_clock (cfg : SemCfg) {c : Nat} (buf : Val)
    (ha : OS.Linux.Time.answered c = true) (hmo : OS.Linux.Time.monotone c = false) (o : Orc)
    (s : St) (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg (.clock_gettime c buf) : M Sys.Ret).run o s =
      (chooseEnv >>= fun n => Sys.copyOut cfg buf (OS.Linux.Time.timespecBytes n) >>= fun _ =>
        pure (Sys.Ret.done (.value 0)) : M Sys.Ret).run o s := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : ∀ t : St, t.setOs t.os = t := fun t => by cases t; rfl
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Time.clock_gettime, ha,
    OS.Linux.Time.earliest, hmo, OS.Linux.Time.record, OS.OSOps.lockAll, OS.OSOps.peekAll,
    OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll, Sys.draw, Sys.need, Sys.answerOf,
    Sys.answer, Sys.src, hsrc, chooseEnvs, SemM.run_bind, OS.Spec.writes, OS.State.bumpAll,
    run_choose, hos]

omit w in
/-- **`clock_gettime`'s row** of the kernel's table, for a clock id below `2 ^ 31`. -/
theorem call_clock (ptr : Nat → Val) {c : Nat} (hc : c < 2 ^ 31) :
    OS.Linux.Table.call ptr (Sys.posixNumber .clock_gettime) [c, 1] =
      some (.clock_gettime c (ptr 1)) := by
  have h : OS.Linux.Table.call ptr (Sys.posixNumber .clock_gettime) [c, 1] =
      some (.clock_gettime (OS.Linux.signed32 c) (ptr 1)) := rfl
  rw [h, OS.Linux.signed32, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
  simp only [hc, ↓reduceIte]
  congr 2
  omega

/-- **The system call of `clock_gettime`** of such a clock `c`, on the main thread, in a started
OS state: its section (`run_runSection_clock`), into the pointer of the call's second argument. -/
theorem run_exec_clock (cfg : SemCfg) (args : List Val) {c : Nat}
    (ha : OS.Linux.Time.answered c = true) (hmo : OS.Linux.Time.monotone c = false) (o : Orc)
    (s : St) (hm : Sys.mainOnly w = true) (hst : s.os.started = true)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber .clock_gettime) [c, 1] :
        M Sys.Ret).run o s =
      (chooseEnv >>= fun n => Sys.copyOut cfg (Sys.posixPointer args 1)
        (OS.Linux.Time.timespecBytes n) >>= fun _ =>
        pure (Sys.Ret.done (.value 0)) : M Sys.Ret).run o s := by
  have hc : c < 2 ^ 31 := by
    simp only [OS.Linux.Time.answered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at ha
    omega
  have hcall := call_clock (Sys.posixPointer args) hc
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [hcall]
  rw [run_bind_ok (run_ensureStarted cfg o s hst), T.prepend_nil]
  exact run_runSection_clock cfg _ ha hmo o s hsrc

/-- The arguments of a `clock_gettime` of clock `c` into the record at `q`: `i32`, `ptr`. -/
abbrev clockArgs (c : Nat) (q : Ptr) : List Val :=
  [.int 32 (.val (BitVec.ofNat 32 c)), .ptr (.val q)]

omit w in
/-- **`clock_gettime`'s argument words**: the clock's id, the record's position `1`. -/
theorem posixWords_clock {c : Nat} (hc : c < 2 ^ 32) (q : Ptr) :
    (Sys.posixWords .clock_gettime (clockArgs c q) : M (List Nat)) = pure [c, 1] := by
  simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty, List.range_succ,
    Nat.mod_eq_of_lt hc]

/-- A reading as a `__kernel_timespec` is 16 bytes. -/
theorem length_timespecBytes (n : Nat) : (bvBytes (OS.Linux.Time.timespecBytes n)).length = 16 := by
  simp [OS.Linux.Time.timespecBytes, OS.Linux.X86_64.Layout.encode, OS.Linux.X86_64.timespec,
    OS.Linux.X86_64.Layout.bytesLittleEndian]

/-- **`clock_gettime` of a clock whose readings the state does not keep, called**: for a call that
`PosixCall` admits, of an answered clock `c` that may go back (`answered`, not `monotone`: the
wall clocks and the calling thread's time), whose record at `q` passes R2 at the activation's
state (`hR2`), is writable (`hW`) and let through by the live activations (`hpass`), the
interpreter's cap allowing its 16 bytes (`hbulk`): from the caller's state `s₀` owning the
record's 16 cells whatever they hold (`ownOut`), the call returns `0` and the record holds some
reading `n` as a `__kernel_timespec`; only the memory and the oracle counters change, the
memory's global part kept; the OS state unchanged; any owned `G` passes; no error, no
divergence. -/
theorem ltripleO_call_clock_gettime {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {c : Nat} {q : Ptr}
    (hc : PosixCall m d dc .clock_gettime (clockArgs c q) tys site s₀)
    (ha : OS.Linux.Time.answered c = true) (hmo : OS.Linux.Time.monotone c = false)
    (hR2 : ∀ o, (Sys.checkBuffer .clock_gettime dc (clockArgs c q) : M Unit).run o
      (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc (clockArgs c q) tys site) s₀))
    (hW : AccessOK (globOf s₀.mem) q 16 1 .write)
    (hpass : (pushEnv (envOf d dc (clockArgs c q) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < 16) = false) (hsrc : cfg.osSource = .oracle)
    (f : BlockId × Nat → Option Byte)
    (G : OProp) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, clockArgs c q, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (G ∗ (ownOut q 16 f).inl) r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0)) ∧ MemTicksOnly s₀ s ∧
        globOf s.mem = globOf s₀.mem) ∧
        ∃ n, (G ∗ (ownBytes q Perm.full (bvBytes (OS.Linux.Time.timespecBytes n))).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hc32 : c < 2 ^ 32 := by
    simp only [OS.Linux.Time.answered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at ha
    omega
  refine (ltripleO_call_posix_val hc (G ∗ (ownOut q 16 f).inl)
    (fun _ r => ∃ n,
      (G ∗ (ownBytes q Perm.full (bvBytes (OS.Linux.Time.timespecBytes n))).inl) r)
    (fun x t s => x = .int 32 (.val 0) ∧ MemTicksOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun _ s ⟨hx, hM, hg⟩ => ⟨hx, hM.pop _, hg⟩) ?_).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨_, hv, ⟨hx, hM, hg⟩, hr⟩ => ⟨⟨hx ▸ hv, hM, hg⟩, hr⟩)
    (fun _ _ _ _ h => h)
  refine LTriple.of_run_eq (φ := fun s => s = pushEnv (envOf d dc (clockArgs c q) tys site) s₀)
    (y := chooseEnv >>= fun n => Sys.copyOut cfg (.ptr (.val q))
      (OS.Linux.Time.timespecBytes n) >>= fun _ =>
        pure (Libc.Res.ret (Sys.posixVal .clock_gettime 0))) (fun o s hs => ?_) ?_
  · subst hs
    rw [show (Libc.exec cfg m (.posix .clock_gettime) (envOf d dc (clockArgs c q) tys site) dc
        (clockArgs c q) : M Libc.Res) =
      ((Sys.checkBuffer .clock_gettime dc (clockArgs c q) >>= fun _ =>
        Sys.posixWords .clock_gettime (clockArgs c q) >>= fun ws =>
        Sys.exec cfg (Sys.posixPointer (clockArgs c q)) (Sys.posixNumber .clock_gettime) ws) >>=
        fun r => Sys.posixFinish .clock_gettime (envOf d dc (clockArgs c q) tys site) dc r)
      from rfl]
    simp only [bind_assoc]
    rw [run_bind_ok (hR2 o), T.prepend_nil, posixWords_clock hc32 q, pure_bind,
      run_bind_congr _ (run_exec_clock cfg (clockArgs c q) ha hmo o
        (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) hc.main hc.started hsrc)]
    simp only [bind_assoc, pure_bind]
    rfl
  · refine LTriple.bind (ltripleO_of_run (x := (chooseEnv : M Nat))
      (fun s => s = pushEnv (envOf d dc (clockArgs c q) tys site) s₀)
      (fun _ s => s = HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) .env)
      (fun o s hs => ⟨o.get .env (HasTicks.tick s .env), HasTicks.bump s .env, rfl, rfl, rfl,
        by rw [hs]⟩) _ _ _) fun n => ?_
    have hL := length_timespecBytes n
    rw [← cBytes_bvBytes (OS.Linux.Time.timespecBytes n)]
    refine LTriple.bind ((ltripleO_copyOut_own cfg q _ f
      (fun h => by rw [h] at hL; exact absurd hL (by decide)) (by rw [hL]; exact hbulk)
      (HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) .env)
      (by rw [hL]; exact hW) hpass G).pre
        fun _ s _ r ⟨hs, hr⟩ => ⟨hs, by rw [hL]; exact hr⟩) fun _ => LTriple.ret ?_
    rintro _ s _ r ⟨⟨hM, hg⟩, hr⟩
    exact ⟨_, rfl, ⟨rfl, MemTicksOnly.of_bump hM, hg⟩, n, hr⟩

end Clock

/-! ## Clocks that never go back -/

section ClockMono
variable {w : Who}

/-- **A clock's cell with last reading `n`**: no word belongs to a clock, so its versions and
counters are `0` (`Word.key_ne_clock`). -/
def clockCell (n : Nat) : OS.Contents PosixExt := ⟨.clock n, fun _ => 0, fun _ => 0⟩

/-- **A clock its first reading `n` creates**: its cell and its record, open, both owned in
full. -/
def clockNew (c n : Nat) : OProp :=
  osPt (.clock c) Perm.full (clockCell n) ∗ osRec (.clock c) Perm.full .open

omit w in
/-- **A clock's cell is its last reading.** -/
theorem contents_clock {o : OS.State PosixExt} {c n : Nat} (h : o.clocks.lookup c = some n) :
    o.contents? (.clock c) = some (clockCell n) := by
  simp only [OS.State.contents?, OS.State.objectAt, h, Option.map_some, Option.some.injEq,
    clockCell]
  congr 1 <;> funext x <;> simp [OS.Word.key_ne_clock x c]

omit w in
/-- **An owned clock cell `clockCell r` is the clock's last reading `r`.** -/
theorem lookup_of_contents_clock {o : OS.State PosixExt} {c r : Nat}
    (h : o.contents? (.clock c) = some (clockCell r)) : o.clocks.lookup c = some r := by
  cases hl : o.clocks.lookup c with
  | none => simp [OS.State.contents?, OS.State.objectAt, hl] at h
  | some n =>
    rw [contents_clock hl] at h
    simp [clockCell] at h
    simp [h]

omit w in
/-- **A reading `t` recorded for a clock that never goes back** (`Time.record`): clock `c`'s cell
holds `t`; every other cell, the next fresh id and the start kept. -/
theorem record_facts {o : OS.State PosixExt} {c t : Nat}
    (hmo : OS.Linux.Time.monotone c = true) :
    (OS.Linux.Time.record o c t).contents? (.clock c) = some (clockCell t) ∧
    (∀ k, k ≠ .clock c → (OS.Linux.Time.record o c t).contents? k = o.contents? k) ∧
    (OS.Linux.Time.record o c t).next = o.next ∧
    (OS.Linux.Time.record o c t).started = o.started := by
  have hr : OS.Linux.Time.record o c t = { o with clocks := OS.setEntry o.clocks c t } := by
    simp [OS.Linux.Time.record, hmo]
  rw [hr]
  refine ⟨contents_clock (by simp [OS.lookup_setEntry]), fun k hk => ?_, rfl, rfl⟩
  cases k with
  | clock c' =>
    have hne : c' ≠ c := fun h => hk (by rw [h])
    simp [OS.State.contents?, OS.State.objectAt, OS.lookup_setEntry, hne, OS.State.version,
      OS.State.counterAt]
  | _ => rfl

omit w in
/-- **A recorded reading keeps every life but that of a clock it creates**, and the
invariant. -/
theorem record_keeps {o : OS.State PosixExt} {c t : Nat}
    (hmo : OS.Linux.Time.monotone c = true) :
    (∀ k, (k ≠ .clock c ∨ (o.contents? k).isSome) →
      (OS.Linux.Time.record o c t).lifeAt k = o.lifeAt k) ∧
    (o.Wf → (OS.Linux.Time.record o c t).Wf) := by
  obtain ⟨hc, hk, hn, -⟩ := record_facts (o := o) (t := t) hmo
  refine ⟨fun k h => ?_, fun hw j i hi hs => ?_⟩
  · by_cases hkc : k = .clock c
    · subst hkc
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h.resolve_left fun h' => h' rfl)
      simp only [OS.State.lifeAt, hc, hx, OS.Life.of]
    · rw [OS.State.lifeAt, OS.State.lifeAt, hk k hkc, hn]
  · have hjc : j ≠ .clock c := by rintro rfl; cases hi
    rw [hn]
    rw [hk j hjc] at hs
    exact hw j i hi hs

omit w in
/-- **A later reading of a clock keeps all but its cell.** -/
theorem osKeeps_record {o : OS.State PosixExt} {c t r : Nat}
    (hmo : OS.Linux.Time.monotone c = true) (h : o.clocks.lookup c = some r) :
    OsKeeps (· = .clock c) (fun _ => False) o (OS.Linux.Time.record o c t) := by
  obtain ⟨-, hk, -, -⟩ := record_facts (o := o) (t := t) hmo
  obtain ⟨hl, hwf⟩ := record_keeps (o := o) (t := t) hmo
  have hex : (o.contents? (.clock c)).isSome := by simp [contents_clock h]
  have hl' : ∀ k, (OS.Linux.Time.record o c t).lifeAt k = o.lifeAt k := fun k => by
    by_cases hkc : k = .clock c
    · exact hl k (Or.inr (by rw [hkc]; exact hex))
    · exact hl k (Or.inl hkc)
  refine ⟨hk, fun k _ => hl' k, fun k hk' => ?_, fun k h' => by rw [hl' k]; exact h', hwf⟩
  by_cases hkc : k = .clock c
  · subst hkc; rw [contents_clock h] at hk'; cases hk'
  · rw [hk k hkc]; exact hk'

omit w in
/-- **What a first reading creates is the clock**: from a state without clock `c`'s cell to the
state that records its reading `n`, the owned part that owned nothing becomes the clock's cell
and record (`clockNew`). -/
theorem clockNew_after {mm : Mem} {o : OS.State PosixExt} {c n : Nat}
    (hmo : OS.Linux.Time.monotone c = true) (hnew : o.clocks.lookup c = none) :
    clockNew c n ((Res.emp : ORes).after (mm, o) (mm, OS.Linux.Time.record o c n)) := by
  obtain ⟨hc, hk, -, -⟩ := record_facts (o := o) (t := n) hmo
  have hc0 : o.contents? (.clock c) = none := by
    simp [OS.State.contents?, OS.State.objectAt, hnew]
  have hl0 : o.lifeAt (.clock c) = none := by
    simp [OS.State.lifeAt, hc0, OS.Life.of, OS.Key.id?]
  have hl1 : (OS.Linux.Time.record o c n).lifeAt (.clock c) = some .open := by
    simp [OS.State.lifeAt, hc, OS.Life.of]
  let r' := (Res.emp : ORes).after (mm, o) (mm, OS.Linux.Time.record o c n)
  refine ⟨⟨r'.cells, Frag.emp⟩, ⟨Frag.emp, r'.recs⟩,
    ⟨(Frag.Join.emp_left_iff.2 rfl).comm, Frag.Join.emp_left_iff.2 rfl⟩,
    ⟨?_, fun l hl => ?_, fun _ => rfl⟩, ⟨?_, fun j hj => ?_, fun _ => rfl⟩⟩
  · show r'.cells (.inr (.clock c)) = _
    rw [Res.after_cell_none_none rfl
      (by change (o.contents? (.clock c)).map Sum.inr = none; rw [hc0]; rfl)]
    change Option.map (Perm.full, ·)
      (Option.map Sum.inr ((OS.Linux.Time.record o c n).contents? (.clock c))) = _
    rw [hc]; rfl
  · show r'.cells l = none
    refine Res.after_cell_none rfl ?_
    rcases l with l | j
    · exact id
    · have hj : j ≠ .clock c := fun h => hl (by rw [h])
      change (Option.map Sum.inr ((OS.Linux.Time.record o c n).contents? j)).isSome →
        (Option.map Sum.inr (o.contents? j)).isSome
      rw [hk j hj]; exact id
  · show r'.recs (.inr (.clock c)) = _
    rw [Res.after_rec_none_none rfl
      (by change (o.lifeAt (.clock c)).map Sum.inr = none; rw [hl0]; rfl)]
    change Option.map (Perm.full, ·)
      (Option.map Sum.inr ((OS.Linux.Time.record o c n).lifeAt (.clock c))) = _
    rw [hl1]; rfl
  · show r'.recs j = none
    refine Res.after_rec_none rfl ?_
    rcases j with j | j
    · exact id
    · have hj' : j ≠ .clock c := fun h => hj (by rw [h])
      change (Option.map Sum.inr ((OS.Linux.Time.record o c n).lifeAt j)).isSome →
        (Option.map Sum.inr (o.lifeAt j)).isSome
      rw [(record_keeps hmo).1 j (Or.inl hj')]; exact id

/-- **The section of `clock_gettime` on an answered clock**: the environment's answer `n` after
the earliest reading the clock may give (`earliest`: the last reading of a clock that never goes
back, `0` before its first and for the others) is the new reading, which the state records when
the clock never goes back (`Time.record`: `CLOCK_MONOTONIC`, `CLOCK_PROCESS_CPUTIME_ID`,
`CLOCK_MONOTONIC_RAW`, `CLOCK_MONOTONIC_COARSE`, `CLOCK_BOOTTIME`) and the call copies out to
`buf`, then `0`; no event. -/
theorem run_runSection_clock_mono (cfg : SemCfg) {c : Nat} (buf : Val)
    (ha : OS.Linux.Time.answered c = true) (o : Orc) (s : St) (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg (.clock_gettime c buf) : M Sys.Ret).run o s =
      (chooseEnv >>= fun n =>
        modify (fun t : St => t.setOs (OS.Linux.Time.record t.os c
          (OS.Linux.Time.earliest s.os c + n))) >>= fun _ =>
        Sys.copyOut cfg buf (OS.Linux.Time.timespecBytes (OS.Linux.Time.earliest s.os c + n)) >>=
          fun _ => pure (Sys.Ret.done (.value 0)) : M Sys.Ret).run o s := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Time.clock_gettime, ha,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    Sys.draw, Sys.need, Sys.answerOf, Sys.answer, Sys.src, hsrc, chooseEnvs, SemM.run_bind,
    OS.Spec.writes, OS.State.bumpAll, run_choose]

/-- **The system call of `clock_gettime`** of an answered clock `c`, on the main thread, in a
started OS state: its section (`run_runSection_clock_mono`), into the pointer of the call's second
argument. -/
theorem run_exec_clock_mono (cfg : SemCfg) (args : List Val) {c : Nat}
    (ha : OS.Linux.Time.answered c = true) (o : Orc) (s : St) (hm : Sys.mainOnly w = true)
    (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle) :
    (Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber .clock_gettime) [c, 1] :
        M Sys.Ret).run o s =
      (chooseEnv >>= fun n =>
        modify (fun t : St => t.setOs (OS.Linux.Time.record t.os c
          (OS.Linux.Time.earliest s.os c + n))) >>= fun _ =>
        Sys.copyOut cfg (Sys.posixPointer args 1)
          (OS.Linux.Time.timespecBytes (OS.Linux.Time.earliest s.os c + n)) >>= fun _ =>
          pure (Sys.Ret.done (.value 0)) : M Sys.Ret).run o s := by
  have hc : c < 2 ^ 31 := by
    simp only [OS.Linux.Time.answered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at ha
    omega
  have hcall := call_clock (Sys.posixPointer args) hc
  rw [Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [hcall]
  rw [run_bind_ok (run_ensureStarted cfg o s hst), T.prepend_nil]
  exact run_runSection_clock_mono cfg _ ha o s hsrc

/-- **`clock_gettime` of a clock that never goes back, called, over the clock's resources**: as
`ltripleO_call_clock_gettime`, for an answered clock whose readings the state keeps (`monotone`),
given how recording a reading `n` turns the owned part `A` into `A' n` with the fact `φ` (`hos`):
the call returns `0`, `φ` holds, and for some reading `n` no earlier than the last one
(`earliest`) the record at `q` holds `n` as a `__kernel_timespec` and `A' n` holds; the
activations, addresses, the memory's global part and the start kept (`PosixKept`); any owned `G`
passes; no error, no divergence. -/
theorem ltripleO_call_clock_gettime_rec {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {c : Nat} {q : Ptr}
    (hc : PosixCall m d dc .clock_gettime (clockArgs c q) tys site s₀)
    (ha : OS.Linux.Time.answered c = true) (hmo : OS.Linux.Time.monotone c = true)
    (hR2 : ∀ o, (Sys.checkBuffer .clock_gettime dc (clockArgs c q) : M Unit).run o
      (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc (clockArgs c q) tys site) s₀))
    (hW : AccessOK (globOf s₀.mem) q 16 1 .write)
    (hpass : (pushEnv (envOf d dc (clockArgs c q) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < 16) = false) (hsrc : cfg.osSource = .oracle)
    (f : BlockId × Nat → Option Byte)
    (G A : OProp) (A' : Nat → OProp) (φ : Prop)
    (hos : ∀ (t : St) (n : Nat), t.os = s₀.os → ∀ F : OProp,
      LTriple stOsL (modify (fun u : St => u.setOs (OS.Linux.Time.record u.os c n)) : M PUnit)
        (fun _ s _ rr => s = t ∧ (A ∗ F) rr)
        (fun _ _ s _ rr => (s = t.setOs (OS.Linux.Time.record t.os c n) ∧ φ) ∧ (A' n ∗ F) rr)
        (fun _ _ _ _ => False) DivPost.total) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, clockArgs c q, tys, site⟩)
      (fun _ s _ rr => s = s₀ ∧ ((G ∗ A) ∗ (ownOut q 16 f).inl) rr)
      (fun v _ s _ rr => (v = .ret (.int 32 (.val 0)) ∧ PosixKept s₀ s) ∧ φ ∧
        ∃ n, OS.Linux.Time.earliest s₀.os c ≤ n ∧ ((G ∗ A' n) ∗
          (ownBytes q Perm.full (bvBytes (OS.Linux.Time.timespecBytes n))).inl) rr)
      (fun _ _ _ _ => False) DivPost.total := by
  have hc32 : c < 2 ^ 32 := by
    simp only [OS.Linux.Time.answered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at ha
    omega
  have hAC : ∀ X Y Z : OProp, ((X ∗ Y) ∗ Z) = (Y ∗ (X ∗ Z)) := fun X Y Z => by ac_rfl
  refine (ltripleO_call_posix_val hc ((G ∗ A) ∗ (ownOut q 16 f).inl)
    (fun _ rr => φ ∧ ∃ n, OS.Linux.Time.earliest s₀.os c ≤ n ∧ ((G ∗ A' n) ∗
      (ownBytes q Perm.full (bvBytes (OS.Linux.Time.timespecBytes n))).inl) rr)
    (fun x t s => x = .int 32 (.val 0) ∧ PosixKept t s)
    (fun _ s ⟨hx, ha', hd, hg, hs⟩ => ⟨hx, by show s.acts.tail = s₀.acts; rw [ha']; rfl, hd, hg,
      hs⟩) ?_).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨_, hv, ⟨hx, hK⟩, hr⟩ => ⟨⟨hx ▸ hv, hK⟩, hr⟩)
    (fun _ _ _ _ h => h)
  refine LTriple.of_run_eq (φ := fun s => s = pushEnv (envOf d dc (clockArgs c q) tys site) s₀)
    (y := chooseEnv >>= fun n => modify (fun t : St => t.setOs (OS.Linux.Time.record t.os c
        (OS.Linux.Time.earliest s₀.os c + n))) >>= fun _ => Sys.copyOut cfg (.ptr (.val q))
      (OS.Linux.Time.timespecBytes (OS.Linux.Time.earliest s₀.os c + n)) >>= fun _ =>
        pure (Libc.Res.ret (Sys.posixVal .clock_gettime 0))) (fun o s hs => ?_) ?_
  · subst hs
    rw [show (Libc.exec cfg m (.posix .clock_gettime) (envOf d dc (clockArgs c q) tys site) dc
        (clockArgs c q) : M Libc.Res) =
      ((Sys.checkBuffer .clock_gettime dc (clockArgs c q) >>= fun _ =>
        Sys.posixWords .clock_gettime (clockArgs c q) >>= fun ws =>
        Sys.exec cfg (Sys.posixPointer (clockArgs c q)) (Sys.posixNumber .clock_gettime) ws) >>=
        fun r => Sys.posixFinish .clock_gettime (envOf d dc (clockArgs c q) tys site) dc r)
      from rfl]
    simp only [bind_assoc]
    rw [run_bind_ok (hR2 o), T.prepend_nil, posixWords_clock hc32 q, pure_bind,
      run_bind_congr _ (run_exec_clock_mono cfg (clockArgs c q) ha o
        (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) hc.main hc.started hsrc)]
    simp only [bind_assoc, pure_bind]
    rfl
  · refine LTriple.bind (ltripleO_of_run (x := (chooseEnv : M Nat))
      (fun s => s = pushEnv (envOf d dc (clockArgs c q) tys site) s₀)
      (fun _ s => s = HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) .env)
      (fun o s hs => ⟨o.get .env (HasTicks.tick s .env), HasTicks.bump s .env, rfl, rfl, rfl,
        by rw [hs]⟩) _ _ _) fun n => ?_
    refine LTriple.bind ((hos (HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀)
      .env) (OS.Linux.Time.earliest s₀.os c + n) rfl (G ∗ (ownOut q 16 f).inl)).pre
        fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [← hAC]; exact hr⟩) fun _ => ?_
    refine (LTriple.pure_pre (φ := φ) (P := fun _ s _ rr =>
      s = (HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) .env).setOs
        (OS.Linux.Time.record (HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀)
          .env).os c (OS.Linux.Time.earliest s₀.os c + n)) ∧
      (A' (OS.Linux.Time.earliest s₀.os c + n) ∗ (G ∗ (ownOut q 16 f).inl)) rr)
      fun hφ => ?_).pre fun _ _ _ _ ⟨⟨hs, hφ⟩, hr⟩ => ⟨hφ, hs, hr⟩
    have hL := length_timespecBytes (OS.Linux.Time.earliest s₀.os c + n)
    rw [← cBytes_bvBytes (OS.Linux.Time.timespecBytes (OS.Linux.Time.earliest s₀.os c + n))]
    refine LTriple.bind ((ltripleO_copyOut_own cfg q _ f
      (fun h => by rw [h] at hL; exact absurd hL (by decide)) (by rw [hL]; exact hbulk)
      ((HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) .env).setOs
        (OS.Linux.Time.record (HasTicks.bump (pushEnv (envOf d dc (clockArgs c q) tys site) s₀)
          .env).os c (OS.Linux.Time.earliest s₀.os c + n)))
      (by rw [hL]; exact hW) hpass (G ∗ A' (OS.Linux.Time.earliest s₀.os c + n))).pre
        fun _ s _ rr ⟨hs, hr⟩ => ⟨hs, by rw [hL, hAC]; exact hr⟩) fun _ => LTriple.ret ?_
    rintro _ s _ rr ⟨⟨hM, hg⟩, hr⟩
    obtain ⟨hMa, hMd, hMo⟩ := hM.kept
    exact ⟨_, rfl, ⟨rfl, hMa, hMd, hg, by
      rw [hMo]; exact (record_facts hmo).2.2.2.trans hc.started⟩, hφ, _, Nat.le_add_right _ _, hr⟩

/-- **`clock_gettime` of a clock that never goes back, its first reading, called**: as
`ltripleO_call_clock_gettime`, for an answered clock `c` that never goes back (`monotone`) and has
no reading yet in the caller's state (`hnew`): the call returns `0`, and for some reading `n` the
record at `q` holds `n` as a `__kernel_timespec`, and the reading creates the clock's cell, with
last reading `n`, and its record, both owned after (`clockNew`); the activations, addresses, the
memory's global part and the start kept (`PosixKept`); any owned `G` passes; no error, no
divergence. -/
theorem ltripleO_call_clock_gettime_first {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {c : Nat} {q : Ptr}
    (hc : PosixCall m d dc .clock_gettime (clockArgs c q) tys site s₀)
    (ha : OS.Linux.Time.answered c = true) (hmo : OS.Linux.Time.monotone c = true)
    (hnew : s₀.os.clocks.lookup c = none)
    (hR2 : ∀ o, (Sys.checkBuffer .clock_gettime dc (clockArgs c q) : M Unit).run o
      (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc (clockArgs c q) tys site) s₀))
    (hW : AccessOK (globOf s₀.mem) q 16 1 .write)
    (hpass : (pushEnv (envOf d dc (clockArgs c q) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < 16) = false) (hsrc : cfg.osSource = .oracle)
    (f : BlockId × Nat → Option Byte)
    (G : OProp) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, clockArgs c q, tys, site⟩)
      (fun _ s _ rr => s = s₀ ∧ (G ∗ (ownOut q 16 f).inl) rr)
      (fun v _ s _ rr => (v = .ret (.int 32 (.val 0)) ∧ PosixKept s₀ s) ∧
        ∃ n, ((G ∗ clockNew c n) ∗
          (ownBytes q Perm.full (bvBytes (OS.Linux.Time.timespecBytes n))).inl) rr)
      (fun _ _ _ _ => False) DivPost.total :=
  ((ltripleO_call_clock_gettime_rec hc ha hmo hR2 hW hpass hbulk hsrc f G MProp.emp (clockNew c)
    True
    (fun t n ht F => ltripleO_of_run_osNew (fun s => s = t)
      (fun _ s => s = t.setOs (OS.Linux.Time.record t.os c n) ∧ True) MProp.emp (clockNew c n)
      (fun _ => False) (fun _ => False) (fun o s r hs _ _ hA => by
        subst hs
        obtain rfl : r = Res.emp := hA
        have hnew' : s.os.clocks.lookup c = none := by rw [ht]; exact hnew
        refine ⟨(), _, run_modify _ o _, rfl, ⟨rfl, trivial⟩, fun k _ hks => ?_,
          fun k _ hks => ?_, (record_keeps hmo).2, fun _ h => h.elim, fun _ h => h.elim,
          clockNew_after hmo hnew'⟩
        · refine (record_facts hmo).2.1 k ?_
          rintro rfl
          simp [OS.State.contents?, OS.State.objectAt, hnew'] at hks
        · refine (record_keeps hmo).1 k (Or.inl ?_)
          rintro rfl
          simp [OS.State.lifeAt, OS.State.contents?, OS.State.objectAt, hnew', OS.Life.of,
            OS.Key.id?] at hks) F _ _)).pre
    fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_emp]; exact hr⟩).post
    fun _ _ _ _ _ ⟨hK, _, n, _, hr⟩ => ⟨hK, n, hr⟩

/-- **`clock_gettime` of a clock that never goes back, after a reading, called**: as
`ltripleO_call_clock_gettime`, for an answered clock `c` that never goes back (`monotone`), its
cell owned in full with last reading `r` (`clockCell`): the call returns `0`, and for some reading
`n` no earlier than `r` the record at `q` holds `n` as a `__kernel_timespec` and the clock's cell
holds `n` as its last reading, so readings never go back; the activations, addresses, the
memory's global part and the start kept (`PosixKept`); any owned `G` passes; no error, no
divergence. -/
theorem ltripleO_call_clock_gettime_next {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {c : Nat} {q : Ptr}
    (hc : PosixCall m d dc .clock_gettime (clockArgs c q) tys site s₀)
    (ha : OS.Linux.Time.answered c = true) (hmo : OS.Linux.Time.monotone c = true)
    (hR2 : ∀ o, (Sys.checkBuffer .clock_gettime dc (clockArgs c q) : M Unit).run o
      (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc (clockArgs c q) tys site) s₀))
    (hW : AccessOK (globOf s₀.mem) q 16 1 .write)
    (hpass : (pushEnv (envOf d dc (clockArgs c q) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < 16) = false) (hsrc : cfg.osSource = .oracle)
    (f : BlockId × Nat → Option Byte)
    (r : Nat) (G : OProp) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, clockArgs c q, tys, site⟩)
      (fun _ s _ rr => s = s₀ ∧
        ((G ∗ osPt (.clock c) Perm.full (clockCell r)) ∗ (ownOut q 16 f).inl) rr)
      (fun v _ s _ rr => (v = .ret (.int 32 (.val 0)) ∧ PosixKept s₀ s) ∧
        ∃ n, r ≤ n ∧ ((G ∗ osPt (.clock c) Perm.full (clockCell n)) ∗
          (ownBytes q Perm.full (bvBytes (OS.Linux.Time.timespecBytes n))).inl) rr)
      (fun _ _ _ _ => False) DivPost.total :=
  (ltripleO_call_clock_gettime_rec hc ha hmo hR2 hW hpass hbulk hsrc f G
    (osPt (.clock c) Perm.full (clockCell r)) (fun n => osPt (.clock c) Perm.full (clockCell n))
    (OS.Linux.Time.earliest s₀.os c = r)
    (fun t n ht F => ltripleO_of_run_os (fun s => s = t)
      (fun _ s => s = t.setOs (OS.Linux.Time.record t.os c n) ∧
        OS.Linux.Time.earliest s₀.os c = r)
      (osPt (.clock c) Perm.full (clockCell r)) (osPt (.clock c) Perm.full (clockCell n))
      (· = .clock c) (fun _ => False) (fun o s rr hs _ hv hA => by
        subst hs
        have hlk : s.os.clocks.lookup c = some r := lookup_of_contents_clock (osPt_view hv hA)
        refine ⟨(), _, run_modify _ o _, rfl, ⟨rfl, ?_⟩, osKeeps_record hmo hlk, fun k hk => ?_,
          fun _ h => h.elim, osPt_after (osKeeps_record hmo hlk) hA (record_facts hmo).1⟩
        · rw [← ht]
          simp [OS.Linux.Time.earliest, hmo, hlk]
        · subst hk
          exact ⟨_, hA.1⟩) F _ _)).post
    fun _ _ _ _ _ ⟨hK, he, n, hn, hr⟩ => ⟨hK, n, he ▸ hn, hr⟩

end ClockMono

/-! ## `_exit` -/

/-- **The signal state owned whole**, with fields `g`: the signal state's cell, its words'
versions and counters any. `_exit` records the exit status there. -/
def signalsPt (g : OS.ProcessSignals) : OProp := fun r =>
  ∃ c : OS.Contents PosixExt, c.object = .signals g ∧ osPt .signals Perm.full c r

/-- The signal state's cell: its fields, the versions and counters of its words. -/
theorem contents_signals (o : OS.State PosixExt) : o.contents? .signals = some
    { object := .signals o.signals,
      versions := fun w => if w.key = .signals then o.version w else 0
      counters := fun w => if w.key = .signals then o.counterAt w else 0 } := rfl

/-- **A step that changes only the signal state's cell**: the other objects, their versions and
counters, and the next fresh id kept (`osKeeps_table` for the signal state). -/
theorem osKeeps_signals {o o' : OS.State PosixExt}
    (hobj : ∀ j, j ≠ .signals → o'.objectAt j = o.objectAt j)
    (hver : ∀ w : OS.Word, w.key ≠ .signals → o'.version w = o.version w)
    (hcnt : ∀ w, o'.counterAt w = o.counterAt w) (hn : o'.next = o.next) :
    OsKeeps (· = .signals) (fun _ => False) o o' := by
  have hc : ∀ j, j ≠ .signals → o'.contents? j = o.contents? j := by
    intro j hj
    simp only [OS.State.contents?, hobj j hj, hcnt]
    congr 1; funext x; congr 1; funext w
    by_cases hw : w.key = j
    · simp only [hw, ite_true, hver w (hw ▸ hj)]
    · simp only [hw, ite_false]
  have hl : ∀ j, o'.lifeAt j = o.lifeAt j := by
    intro j
    by_cases hj : j = .signals
    · subst hj; rfl
    · rw [OS.State.lifeAt, OS.State.lifeAt, hc j hj, hn]
  refine ⟨hc, fun j _ => hl j, fun j h => ?_, fun j h => by rw [hl j]; exact h, fun hw => ?_⟩
  · by_cases hj : j = .signals
    · subst hj; simp [contents_signals] at h
    · rw [hc j hj]; exact h
  · intro j i hi hs
    have hj : j ≠ .signals := by rintro rfl; cases hi
    rw [hn]; rw [hc j hj] at hs; exact hw j i hi hs

/-- **The signal state after `exit_group` with status word `n`**: the status already recorded,
or the low byte of `n` recorded. -/
def exitSignals (g : OS.ProcessSignals) (n : Nat) : OS.ProcessSignals :=
  match g.exit with
  | some _ => g
  | none => { g with exit := some (n % 256) }

/-- **The status the process ends with** after `exit_group` with status word `n`: the one
already recorded, or the low byte of `n`. -/
def exitStatus (g : OS.ProcessSignals) (n : Nat) : Nat := g.exit.getD (n % 256)

/-- **The OS state after `exit_group`'s section** with status word `n`: the signal state
`exitSignals`, the signal lock's version bumped by its release. -/
def exited (o : OS.State PosixExt) (n : Nat) : OS.State PosixExt :=
  ({ o with signals := exitSignals o.signals n } : OS.State PosixExt).bumpAll [.signalLock]

/-- `exit_group`'s section keeps all but the signal state's cell. -/
theorem osKeeps_exited (o : OS.State PosixExt) (n : Nat) :
    OsKeeps (· = .signals) (fun _ => False) o (exited o n) := by
  refine osKeeps_signals (fun j hj => by cases j <;> first | rfl | exact absurd rfl hj)
    (fun w hw => ?_) (fun _ => rfl) rfl
  rw [exited, OS.State.version_bumpAll]
  have : w ≠ .signalLock := by rintro rfl; exact hw rfl
  simp only [List.count_cons, List.count_nil, beq_iff_eq, Ne.symm this, ite_false, Nat.add_zero]
  rfl

section Exit
variable {w : Who}

/-- **The section of `exit_group`** with status word `n`: the process ends with `exitStatus`,
the OS state `exited`, no event. -/
theorem run_runSection_exit (cfg : SemCfg) (n : Nat) (o : Orc) (s : St)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg (.exit_group n) : M Sys.Ret).run o s =
      .ret [] (.ok (.exitGroup (exitStatus s.os.signals n)), s.setOs (exited s.os n)) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  cases h : s.os.signals.exit <;>
    simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
      OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Exit.exit_group, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll, Sys.answer,
      Sys.src, hsrc, SemM.run_bind, OS.give, OS.Spec.writes, h, exitStatus, exited, exitSignals] <;>
    rw [map_eq_pure_bind, SemM.run_bind, run_modify] <;> rfl

/-- The arguments of an `_exit` with status `st`: one `i32`. -/
abbrev exitArgs (st : BitVec 32) : List Val := [.int 32 (.val st)]

/-- **The run of `_exit`'s semantics**, on the main thread in a started OS state: R2 has no
buffer to check, the system call is `exit_group` of the status's bits, which ends the process
(`run_runSection_exit`). -/
theorem run_exec_exit (cfg : SemCfg) (dc : Decl) (st : BitVec 32) (o : Orc) (s : St)
    (hm : Sys.mainOnly w = true) (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle) :
    (Sys.checkBuffer .exit dc (exitArgs st) >>= fun _ =>
      Sys.posixWords .exit (exitArgs st) >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer (exitArgs st)) (Sys.posixNumber .exit) ws : M Sys.Ret).run
        o s =
      .ret [] (.ok (.exitGroup (exitStatus s.os.signals st.toNat)),
        s.setOs (exited s.os st.toNat)) := by
  have h₁ : (Sys.checkBuffer .exit dc (exitArgs st) : M Unit) = pure () := rfl
  have h₂ : (Sys.posixWords .exit (exitArgs st) : M (List Nat)) = pure [st.toNat] := by
    simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty]
  have hcall : OS.Linux.Table.call (Sys.posixPointer (exitArgs st)) (Sys.posixNumber .exit)
      [st.toNat] = some (.exit_group st.toNat) := rfl
  rw [h₁, h₂, pure_bind, pure_bind, Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [hcall]
  rw [run_bind_ok (run_ensureStarted cfg o s hst), T.prepend_nil]
  exact run_runSection_exit cfg _ o s hsrc

/-- **`_exit` (and `_Exit`), called**: for a call that `PosixCall` admits, with status `st`, from
the caller's state `s₀` owning the signal state whole (`signalsPt g`), the call does not return:
the process ends (`Outcome.exit`) with the status already recorded, or else the low byte of
`st` (`exitStatus`), which the signal state then records (`exitSignals`); no exit handler runs
(C17 7.22.4.5p2). Any owned `G` passes; no divergence. -/
theorem ltripleO_call_exit {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {st : BitVec 32}
    (hc : PosixCall m d dc .exit (exitArgs st) tys site s₀) (g : OS.ProcessSignals)
    (G : OProp) (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, exitArgs st, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (signalsPt g ∗ G) r)
      (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = .exit (BitVec.ofNat 32 (exitStatus g st.toNat)) ∧
        (signalsPt (exitSignals g st.toNat) ∗ G) r)
      DivPost.total := by
  refine ltripleO_call_posix hc.decl hc.builtin hc.replaces
    (A := fun as _ s _ r => as = exitArgs st ∧ s = s₀ ∧ (signalsPt g ∗ G) r)
    (B := fun _ _ _ _ _ _ => False) (N := fun _ _ _ _ _ => False) ?_ ?_ (fun as => ?_)
    (fun _ _ => LTriple.of_false fun _ _ _ _ h => h)
    (fun _ => LTriple.of_false fun _ _ _ _ h => h)
  · refine (ltripleO_of_run (fun s => s = s₀) (fun as s => as = exitArgs st ∧ s = s₀)
      (fun o s hs => ?_) (signalsPt g ∗ G) _ _).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩) (fun _ _ _ _ h => h)
    subst hs
    exact ⟨_, s, run_prelude (e := envOf d dc (exitArgs st) tys site) (hc.checked o s rfl rfl)
      hc.poison hc.prelude hc.kinds, rfl, rfl, rfl, rfl⟩
  · rintro as o s h res ⟨-, rfl, -⟩
    exact hc.pending
  refine LTriple.pure_pre fun has => ?_
  subst as
  refine (ltripleO_withLimits_of (fun _ _ => True) (envOf d dc (exitArgs st) tys site) _
    Libc.Res.endsRun s₀ (fun _ _ => trivial) (F := signalsPt g ∗ G) (B := fun _ => False)
    (F' := fun _ => signalsPt g ∗ G) ?_ (fun _ h => h.elim)).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h.1.1.elim) (fun _ _ _ _ h => h)
  rw [show (Libc.exec cfg m (.posix .exit) (envOf d dc (exitArgs st) tys site) dc (exitArgs st) :
      M Libc.Res) =
    ((Sys.checkBuffer .exit dc (exitArgs st) >>= fun _ => Sys.posixWords .exit (exitArgs st) >>=
      fun ws => Sys.exec cfg (Sys.posixPointer (exitArgs st)) (Sys.posixNumber .exit) ws) >>=
      fun r => Sys.posixFinish .exit (envOf d dc (exitArgs st) tys site) dc r) from rfl]
  refine LTriple.bind (ltripleO_of_run_os
    (fun s => s = pushEnv (envOf d dc (exitArgs st) tys site) s₀)
    (fun r _ => r = .exitGroup (exitStatus g st.toNat)) (signalsPt g)
    (signalsPt (exitSignals g st.toNat)) (· = .signals) (fun _ => False)
    (fun o s r hs _ hv hA => ?_) G _ _) fun r => ?_
  · subst hs
    obtain ⟨c, hcobj, hpt⟩ := hA
    have hc' := osPt_view hv hpt
    rw [contents_signals] at hc'
    cases hc'
    have hg : (pushEnv (envOf d dc (exitArgs st) tys site) s₀).os.signals = g := by
      simpa using hcobj
    refine ⟨_, _, run_exec_exit cfg dc st o _ hc.main hc.started hsrc, rfl, by rw [hg],
      osKeeps_exited _ _,
      fun k hk => ?_, fun k hk => hk.elim, ⟨_, ?_, osPt_after (osKeeps_exited _ _) hpt
        (contents_signals _)⟩⟩
    · subst hk; exact ⟨_, hpt.1⟩
    · show OS.Object.signals (exitSignals _ _) = _
      rw [hg]
  · refine LTriple.pure_pre (P := fun _ s _ q => (signalsPt (exitSignals g st.toNat) ∗ G) q)
      (fun hr => ?_) |>.pre fun _ _ _ _ h => ⟨h.1, h.2⟩
    subst hr
    exact LTriple.throw _ fun _ _ _ _ h => ⟨rfl, h⟩

end Exit

/-! ## `getrandom` -/

/-- **Only the oracle counters changed** from `t` to `s`. -/
def TicksOnly (t s : St) : Prop := t.setTicks s.ticks = s

/-- What `TicksOnly` keeps: the memory. -/
theorem TicksOnly.mem {t s : St} (h : TicksOnly t s) : s.mem = t.mem := by
  rw [← h]; rfl

/-- A change of the memory after a change of the counters is `MemTicksOnly`. -/
theorem MemTicksOnly.of_ticks {t s₁ s : St} (h₁ : TicksOnly t s₁) (h : MemOnly s₁ s) :
    MemTicksOnly t s := by
  unfold TicksOnly at h₁; unfold MemOnly at h; unfold MemTicksOnly; rw [← h, ← h₁]; rfl

/-- **The steps of a valid `getrandom` of `n` bytes into `buf`**: the environment's first answer
`c`; for an odd `c`, the failure `errnoOf (c / 2)`; otherwise the bytes of the next
`taken (count n) c` answers, at most `count n` of them, copied out to `buf`, and their number. -/
def randomSteps [Who] (cfg : SemCfg) (buf : Val) (n : Nat) : M Sys.Ret :=
  chooseEnv >>= fun c =>
    if c % 2 = 1 then pure (.done (.error (Sys.errnoOf (c / 2))))
    else chooseEnvs (Sys.taken (OS.Linux.Random.count n) c) >>= fun ns =>
      Sys.copyOut cfg buf ((Sys.bytesOf (Sys.taken (OS.Linux.Random.count n) c) ns).take
        (OS.Linux.Random.count n)) >>= fun _ =>
      pure (.done (.value ((Sys.bytesOf (Sys.taken (OS.Linux.Random.count n) c) ns).take
        (OS.Linux.Random.count n)).length))

section Random
variable {w : Who}

/-- **The section of a `getrandom` with valid flags** runs `randomSteps`: the OS state
unchanged, no event. -/
theorem run_runSection_getrandom (cfg : SemCfg) (buf : Val) (n : Nat) {fl : Nat}
    (hv : OS.Linux.Random.valid fl = true) (o : Orc) (s : St) (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg (.getrandom buf n fl) : M Sys.Ret).run o s =
      (randomSteps cfg buf n).run o s := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : ∀ t : St, t.setOs t.os = t := fun t => by cases t; rfl
  simp only [randomSteps, Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain,
    OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Random.getrandom, hv,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    Sys.draw, Sys.answer, Sys.src, hsrc, SemM.run_bind, run_choose]
  by_cases hc : o.env (HasTicks.tick s .env) % 2 = 1
  · simp [hc, Sys.need, Sys.answerOf, chooseEnvs, OS.Spec.writes, OS.State.bumpAll, OS.give,
      SemM.run_bind, hos]
  · obtain ⟨ns, t', hns⟩ := OnlyTicks.chooseEnvs
      (Sys.taken (OS.Linux.Random.count n) (o.env (HasTicks.tick s .env))) o
      (HasTicks.bump s .env)
    by_cases hb : OS.Linux.Random.count n = 0 ∨
        Sys.bytesOf (Sys.taken (OS.Linux.Random.count n) (o.env (HasTicks.tick s .env))) ns = []
    · simp [hc, hb, hns, Sys.need, Sys.answerOf, Sys.copyOut, OS.Spec.writes, OS.State.bumpAll,
        SemM.run_bind, hos]
    · simp [hc, hb, hns, Sys.need, Sys.answerOf, OS.Spec.writes, OS.State.bumpAll,
        SemM.run_bind, hos]
      simp only [map_eq_pure_bind, SemM.run_bind, bind_assoc]
      congr 1
      funext p
      rcases p with ⟨_ | _, _⟩ <;> rfl

/-- The arguments of a `getrandom` of `len` bytes into `q` under flags `fl`: `ptr`, `i64`,
`i32`. -/
abbrev randomArgs (q : Ptr) (len : BitVec 64) (fl : BitVec 32) : List Val :=
  [.ptr (.val q), .int 64 (.val len), .int 32 (.val fl)]

/-- **The run of a valid `getrandom`'s semantics up to its result**, on the main thread in a
started OS state, R2 passing: `randomSteps`, into the buffer argument. -/
theorem run_exec_getrandom (cfg : SemCfg) (dc : Decl) (q : Ptr) (len : BitVec 64)
    (fl : BitVec 32) (hv : OS.Linux.Random.valid fl.toNat = true) (o : Orc) (s : St)
    (hm : Sys.mainOnly w = true) (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle)
    (hR2 : (Sys.checkBuffer .getrandom dc (randomArgs q len fl) : M Unit).run o s =
      .ret [] (.ok (), s)) :
    (Sys.checkBuffer .getrandom dc (randomArgs q len fl) >>= fun _ =>
      Sys.posixWords .getrandom (randomArgs q len fl) >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer (randomArgs q len fl)) (Sys.posixNumber .getrandom) ws :
        M Sys.Ret).run o s =
      (randomSteps cfg (.ptr (.val q)) len.toNat).run o s := by
  have h₂ : (Sys.posixWords .getrandom (randomArgs q len fl) : M (List Nat)) =
      pure [0, len.toNat, fl.toNat] := by
    simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty, List.range_succ]
  have hcall : OS.Linux.Table.call (Sys.posixPointer (randomArgs q len fl))
      (Sys.posixNumber .getrandom) [0, len.toNat, fl.toNat] =
      some (.getrandom (.ptr (.val q)) len.toNat fl.toNat) := by
    have h : OS.Linux.Table.call (Sys.posixPointer (randomArgs q len fl))
        (Sys.posixNumber .getrandom) [0, len.toNat, fl.toNat] =
        some (.getrandom (.ptr (.val q)) len.toNat (fl.toNat % 2 ^ 32)) := rfl
    rw [h, Nat.mod_eq_of_lt fl.isLt]
  rw [run_bind_ok hR2, T.prepend_nil, h₂, pure_bind, Sys.exec_oracle hsrc,
    Sys.onMain_of_mainOnly hm]
  simp only [hcall]
  rw [run_bind_ok (run_ensureStarted cfg o s hst), T.prepend_nil]
  exact run_runSection_getrandom cfg _ _ hv o s hsrc

/-- **`getrandom` with valid flags, called**: for a call that `PosixCall` admits, of `len` bytes
into `q` under flags `fl` that `getrandom` accepts (`valid`), whose buffer passes R2 at the
activation's state (`hR2`), is writable (`hW`) and let through by the live activations (`hpass`),
the interpreter's cap allowing `len` bytes (`hbulk`), with `errno` owned as for
`ltripleO_call_write_free` (`hE`, `hw`, `hN`): from the caller's state `s₀` owning the `len`
cells from `q` whatever they hold (`ownOut`), the call returns the number of some random bytes
`ys`, at most `len`, which the area's first cells then hold (`ownFilled`), `errno` unchanged; or it
fails (the generator not ready, a signal), returning `-1` with `errno` set and the area unchanged.
Only the memory and the oracle counters change, the memory's global part kept; any owned `G`
passes; no error, no divergence. -/
theorem ltripleO_call_getrandom {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {q : Ptr} {len : BitVec 64} {fl : BitVec 32}
    (hc : PosixCall m d dc .getrandom (randomArgs q len fl) tys site s₀)
    (hv : OS.Linux.Random.valid fl.toNat = true)
    (hR2 : ∀ o, (Sys.checkBuffer .getrandom dc (randomArgs q len fl) : M Unit).run o
      (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀))
    (hW : AccessOK (globOf s₀.mem) q len.toNat 1 .write)
    (hpass : (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀).passesPtr q true = true)
    (hbulk : cfg.bulkLimit.any (· < len.toNat) = false) (hsrc : cfg.osSource = .oracle)
    {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (randomArgs q len fl) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀) b = true)
    (x : BitVec 32) (f : BlockId × Nat → Option Byte) (G : OProp) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, randomArgs q len fl, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ ((G ∗ (ownErrno b x).inl) ∗ (ownOut q len.toNat f).inl) r)
      (fun v _ s _ r => (MemTicksOnly s₀ s ∧ globOf s.mem = globOf s₀.mem) ∧
        ((∃ ys : List (BitVec 8), ys.length ≤ len.toNat ∧
            v = .ret (Sys.posixVal .getrandom ys.length) ∧
            ((G ∗ (ownErrno b x).inl) ∗ (ownFilled q len.toNat ys f).inl) r) ∨
          (v = .ret (Sys.posixVal .getrandom (-1)) ∧ ∃ c : Nat,
            ((G ∗ (ownErrno b (BitVec.ofNat 32 c)).inl) ∗ (ownOut q len.toNat f).inl) r)))
      (fun _ _ _ _ => False) DivPost.total := by
  have hac : ∀ X Y Z : OProp, ((X ∗ Y) ∗ Z) = ((X ∗ Z) ∗ Y) := fun _ _ _ => by ac_rfl
  refine (ltripleO_call_posix_val hc ((G ∗ (ownErrno b x).inl) ∗ (ownOut q len.toNat f).inl)
    (fun y r => (∃ ys : List (BitVec 8), ys.length ≤ len.toNat ∧
        y = Sys.posixVal .getrandom ys.length ∧
        ((G ∗ (ownErrno b x).inl) ∗ (ownFilled q len.toNat ys f).inl) r) ∨
      (y = Sys.posixVal .getrandom (-1) ∧ ∃ c : Nat,
        ((G ∗ (ownErrno b (BitVec.ofNat 32 c)).inl) ∗ (ownOut q len.toNat f).inl) r))
    (fun _ t s => MemTicksOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun _ s ⟨hM, hg⟩ => ⟨hM.pop _, hg⟩) ?_).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨y, hv', hK, hr⟩ => ⟨hK, by
      rcases hr with ⟨ys, hle, hy, hr⟩ | ⟨hy, hr⟩
      · exact Or.inl ⟨ys, hle, hy ▸ hv', hr⟩
      · exact Or.inr ⟨hy ▸ hv', hr⟩⟩) (fun _ _ _ _ h => h)
  -- The run of the entry: `randomSteps`, then its result.
  refine LTriple.of_run_eq
    (φ := fun s => s = pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀)
    (y := randomSteps cfg (.ptr (.val q)) len.toNat >>= fun r =>
      Sys.posixFinish .getrandom (envOf d dc (randomArgs q len fl) tys site) dc r)
    (fun o s hs => ?_) ?_
  · subst hs
    exact run_bind_congr _ (run_exec_getrandom cfg dc q len fl hv o _ hc.main hc.started hsrc
      (hR2 o))
  simp only [randomSteps, bind_assoc]
  refine LTriple.bind (ltripleO_of_run (x := (chooseEnv : M Nat))
    (fun s => s = pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀)
    (fun _ s => TicksOnly (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀) s)
    (fun o s hs => ⟨o.get .env (HasTicks.tick s .env), HasTicks.bump s .env, rfl, rfl, rfl,
      by rw [hs]; rfl⟩) _ _ _) fun c => ?_
  by_cases hc2 : c % 2 = 1
  · -- The environment fails: `errno` set, `-1`.
    simp only [hc2, ↓reduceIte, pure_bind]
    show LTriple stOsL (Libc.errnoSet (envOf d dc (randomArgs q len fl) tys site) dc
      (some (Sys.errnoOf (c / 2)).code).isSome (some (Sys.errnoOf (c / 2)).code) >>=
      fun _ => pure (Libc.Res.ret (Sys.posixVal .getrandom (-1)))) _ _ _ _
    refine (LTriple.of_state (Q := fun t v _ s _ r =>
        (v = Libc.Res.ret (Sys.posixVal .getrandom (-1)) ∧ MemOnly t s ∧
          globOf s.mem = globOf t.mem) ∧
        ((G ∗ (ownOut q len.toNat f).inl) ∗
          (ownErrno b (errnoAfter (some (Sys.errnoOf (c / 2)).code) x)).inl) r)
      fun t ht => ?_).conseq (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
    · refine LTriple.bind ((ltripleO_errnoSet_own (envOf d dc (randomArgs q len fl) tys site) dc
        (some (Sys.errnoOf (c / 2)).code) t (hE.congr (by rw [← ht]; rfl) (by rw [← ht]; rfl))
        (fun _ => by rw [← ht]; exact hw) (fun _ => by rw [← ht]; exact hN) x
        (G ∗ (ownOut q len.toNat f).inl)).pre
          fun _ s _ r ⟨hs, hr⟩ => ⟨hs, by rw [← hac]; exact hr⟩)
        fun _ => LTriple.ret fun _ _ _ _ ⟨hK, hr⟩ => ⟨⟨rfl, hK⟩, hr⟩
    · rintro v _ s _ r ⟨t, ht, ⟨hv', hM, hg⟩, hr⟩
      exact ⟨_, hv', ⟨MemTicksOnly.of_ticks ht hM, by rw [hg, ht.mem]⟩,
        Or.inr ⟨rfl, _, by rw [hac]; exact hr⟩⟩
  · -- The environment's bytes, copied out.
    simp only [hc2, ↓reduceIte, bind_assoc, pure_bind]
    refine LTriple.bind (ltripleO_of_run
      (x := (chooseEnvs (Sys.taken (OS.Linux.Random.count len.toNat) c) : M (List Nat)))
      (fun s => TicksOnly (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀) s)
      (fun _ s => TicksOnly (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀) s)
      (fun o s hs => ?_) _ _ _) fun ns => ?_
    · obtain ⟨a, t', h⟩ := OnlyTicks.chooseEnvs
        (Sys.taken (OS.Linux.Random.count len.toNat) c) o s
      exact ⟨a, s.setTicks t', h, rfl, rfl, by unfold TicksOnly at hs ⊢; rw [← hs]; rfl⟩
    have hle : ((Sys.bytesOf (Sys.taken (OS.Linux.Random.count len.toNat) c) ns).take
        (OS.Linux.Random.count len.toNat)).length ≤ len.toNat := by
      simp only [List.length_take, OS.Linux.Random.count]; omega
    generalize (Sys.bytesOf (Sys.taken (OS.Linux.Random.count len.toNat) c) ns).take
      (OS.Linux.Random.count len.toNat) = bs at hle ⊢
    rw [← cBytes_bvBytes bs]
    refine (LTriple.of_state (Q := fun t v _ s _ r =>
        (v = Libc.Res.ret (Sys.posixVal .getrandom (cBytes (bvBytes bs)).length) ∧ MemOnly t s ∧
          globOf s.mem = globOf t.mem) ∧
        ((G ∗ (ownErrno b x).inl) ∗ (ownFilled q len.toNat (bvBytes bs) f).inl) r)
      fun t ht => ?_).conseq (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
    · refine LTriple.bind (ltripleO_copyOut_prefix cfg q len.toNat (bvBytes bs) f
        (by rw [length_bvBytes]; exact hle) hbulk t (by rw [ht.mem]; exact hW)
        (by rw [← ht]; exact hpass) (G ∗ (ownErrno b x).inl)) fun _ => ?_
      show LTriple stOsL (pure (Libc.Res.ret (Sys.posixVal .getrandom
        (cBytes (bvBytes bs)).length))) _ _ _ _
      exact LTriple.ret fun _ _ _ _ ⟨hK, hr⟩ => ⟨⟨rfl, hK⟩, hr⟩
    · rintro v _ s _ r ⟨t, ht, ⟨hv', hM, hg⟩, hr⟩
      refine ⟨_, hv', ⟨MemTicksOnly.of_ticks ht hM, by rw [hg, ht.mem]⟩,
        Or.inl ⟨bvBytes bs, by rw [length_bvBytes]; exact hle, ?_, hr⟩⟩
      rw [cBytes_bvBytes, length_bvBytes]

end Random

/-! ## A call that fails at once -/

section Fail
variable {w : Who}

/-- **A POSIX call whose system call fails at once**, called: for a call that `PosixCall` admits
whose R2 check, argument words and first section fail with error `er` from the activation's
state, the state unchanged, no event (`hx`), with `errno` owned as for
`ltripleO_call_write_free` (`hE`, `hw`, `hN`): the call returns `-1` at the entry's C type and
`errno` holds `er`; the caller's activations, addresses, global part and started OS state kept
(`PosixKept`); any owned `G` passes; no error, no divergence. -/
theorem ltripleO_call_posix_fail {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {op : Libc.PosixFn} {args : List Val} {tys : List Ty} {site : FnAttrs} {s₀ : St}
    (hc : PosixCall m d dc op args tys site s₀) (er : OS.Errno)
    (hx : ∀ o, (Sys.checkBuffer op dc args >>= fun _ => Sys.posixWords op args >>= fun ws =>
        Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber op) ws : M Sys.Ret).run o
        (pushEnv (envOf d dc args tys site) s₀) =
      .ret [] (.ok (.done (.error er)), pushEnv (envOf d dc args tys site) s₀))
    {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc args tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc args tys site) s₀).acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc args tys site) s₀) b = true)
    (x : BitVec 32) (G : OProp) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, args, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (G ∗ (ownErrno b x).inl) r)
      (fun v _ s _ r => (v = .ret (Sys.posixVal op (-1)) ∧ PosixKept s₀ s) ∧
        (G ∗ (ownErrno b (errnoAfter (some er.code) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleO_call_posix_ret hc (G ∗ (ownErrno b x).inl)
    (G ∗ (ownErrno b (errnoAfter (some er.code) x)).inl)
    (fun v => v = Sys.posixVal op (-1))
    (fun t s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun _ h => ⟨MemOnly.pop _ h.1, h.2⟩) ?_).conseq (fun _ _ _ _ h => h)
    (fun _ _ s _ _ ⟨⟨⟨_, hv, hy⟩, hM, hg⟩, hr⟩ => ⟨⟨hy ▸ hv,
      by rw [← hM]; rfl, by rw [← hM]; rfl, hg, by rw [← hM]; exact hc.started⟩, hr⟩)
    (fun _ _ _ _ h => h)
  rw [show (Libc.exec cfg m (.posix op) (envOf d dc args tys site) dc args : M Libc.Res) =
    ((Sys.checkBuffer op dc args >>= fun _ => Sys.posixWords op args >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer args) (Sys.posixNumber op) ws) >>= fun r =>
      Sys.posixFinish op (envOf d dc args tys site) dc r) from rfl]
  refine LTriple.bind (ltripleO_of_run (fun s => s = pushEnv (envOf d dc args tys site) s₀)
    (fun r s => r = .done (.error er) ∧ s = pushEnv (envOf d dc args tys site) s₀)
    (fun o s hs => ?_) _ _ _) fun r => ?_
  · subst hs
    exact ⟨_, _, hx o, rfl, rfl, rfl, rfl⟩
  · refine (LTriple.pure_pre (P := fun _ s _ q => s = pushEnv (envOf d dc args tys site) s₀ ∧
      (G ∗ (ownErrno b x).inl) q) fun hr => ?_).pre fun _ _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩
    subst hr
    show LTriple stOsL (Libc.errnoSet (envOf d dc args tys site) dc (some er.code).isSome
      (some er.code) >>= fun _ => pure (Libc.Res.ret (Sys.posixVal op (-1)))) _ _ _ _
    refine LTriple.bind (ltripleO_errnoSet_own (envOf d dc args tys site) dc (some er.code)
      (pushEnv (envOf d dc args tys site) s₀) (hE.congr rfl rfl) (fun _ => hw) (fun _ => hN) x
      G) fun _ => LTriple.ret ?_
    rintro _ _ _ _ ⟨hK, hr⟩
    exact ⟨⟨⟨_, rfl, rfl⟩, hK⟩, hr⟩

/-- **`clock_gettime` of an invalid clock fails with `EINVAL`** (ids 10, 12 to 15, 24 and
above, `invalid`), on the main thread in a started OS state, R2 passing: no answer drawn, the
state unchanged, no event. -/
theorem run_exec_clock_invalid (cfg : SemCfg) (dc : Decl) {c : Nat} (q : Ptr)
    (hi : OS.Linux.Time.invalid c = true) (hc : c < 2 ^ 31) (o : Orc) (s : St)
    (hm : Sys.mainOnly w = true) (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle)
    (hR2 : (Sys.checkBuffer .clock_gettime dc (clockArgs c q) : M Unit).run o s =
      .ret [] (.ok (), s)) :
    (Sys.checkBuffer .clock_gettime dc (clockArgs c q) >>= fun _ =>
      Sys.posixWords .clock_gettime (clockArgs c q) >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer (clockArgs c q)) (Sys.posixNumber .clock_gettime) ws :
        M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EINVAL⟩)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : s.setOs s.os = s := by cases s; rfl
  have ha : OS.Linux.Time.answered c = false := by
    simp only [OS.Linux.Time.invalid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hi
    simp only [OS.Linux.Time.answered, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    omega
  rw [run_bind_ok hR2, T.prepend_nil, posixWords_clock (by omega) q, pure_bind,
    Sys.exec_oracle hsrc, Sys.onMain_of_mainOnly hm]
  simp only [call_clock _ hc]
  rw [run_bind_ok (run_ensureStarted cfg o s hst), T.prepend_nil]
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Time.clock_gettime, ha, hi,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    Sys.answer, Sys.src, hsrc, SemM.run_bind, OS.give, OS.Spec.writes, OS.State.bumpAll,
    OS.Linux.Next.fail]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  simp [hos]

/-- **`getrandom` with invalid flags fails with `EINVAL`**, on the main thread in a started OS
state, R2 passing: no answer drawn, the state unchanged, no event. -/
theorem run_exec_getrandom_invalid (cfg : SemCfg) (dc : Decl) (q : Ptr) (len : BitVec 64)
    (fl : BitVec 32) (hv : OS.Linux.Random.valid fl.toNat = false) (o : Orc) (s : St)
    (hm : Sys.mainOnly w = true) (hst : s.os.started = true) (hsrc : cfg.osSource = .oracle)
    (hR2 : (Sys.checkBuffer .getrandom dc (randomArgs q len fl) : M Unit).run o s =
      .ret [] (.ok (), s)) :
    (Sys.checkBuffer .getrandom dc (randomArgs q len fl) >>= fun _ =>
      Sys.posixWords .getrandom (randomArgs q len fl) >>= fun ws =>
      Sys.exec cfg (Sys.posixPointer (randomArgs q len fl)) (Sys.posixNumber .getrandom) ws :
        M Sys.Ret).run o s =
      .ret [] (.ok (.done (.error ⟨OS.Linux.X86_64.ErrorNumber.EINVAL⟩)), s) := by
  have hreq : ∀ {β : Type} (r : OSReq β), (LHeap.osReq w r : M β) = osReqPlain r :=
    fun _ => rfl
  have hos : s.setOs s.os = s := by cases s; rfl
  have h₂ : (Sys.posixWords .getrandom (randomArgs q len fl) : M (List Nat)) =
      pure [0, len.toNat, fl.toNat] := by
    simp [Sys.posixWords, Sys.posixNat, Libc.natArg, Libc.PosixFn.ty, List.range_succ]
  have hcall : OS.Linux.Table.call (Sys.posixPointer (randomArgs q len fl))
      (Sys.posixNumber .getrandom) [0, len.toNat, fl.toNat] =
      some (.getrandom (.ptr (.val q)) len.toNat fl.toNat) := by
    have h : OS.Linux.Table.call (Sys.posixPointer (randomArgs q len fl))
        (Sys.posixNumber .getrandom) [0, len.toNat, fl.toNat] =
        some (.getrandom (.ptr (.val q)) len.toNat (fl.toNat % 2 ^ 32)) := rfl
    rw [h, Nat.mod_eq_of_lt fl.isLt]
  rw [run_bind_ok hR2, T.prepend_nil, h₂, pure_bind, Sys.exec_oracle hsrc,
    Sys.onMain_of_mainOnly hm]
  simp only [hcall]
  rw [run_bind_ok (run_ensureStarted cfg o s hst), T.prepend_nil]
  simp [Sys.runSection, OS.OSOps.run, Sys.osOps, hreq, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Linux.Random.getrandom, hv,
    OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.putAll, OS.OSOps.unlockAll, OS.OSOps.emitAll,
    Sys.answer, Sys.src, hsrc, SemM.run_bind, OS.give, OS.Spec.writes, OS.State.bumpAll,
    OS.Linux.Next.fail]
  rw [map_eq_pure_bind, SemM.run_bind, run_modify]
  simp [hos]

/-- **`clock_gettime` of an invalid clock, called**: for a call that `PosixCall` admits, of a
clock id that fails in every configuration (`invalid`), its record passing R2 at the activation's
state (`hR2`), with `errno` owned as for `ltripleO_call_write_free`: `-1`, `errno` holds `EINVAL`
(22); the caller's state kept (`PosixKept`). -/
theorem ltripleO_call_clock_gettime_einval {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {c : Nat} {q : Ptr}
    (hc : PosixCall m d dc .clock_gettime (clockArgs c q) tys site s₀)
    (hi : OS.Linux.Time.invalid c = true) (h31 : c < 2 ^ 31)
    (hR2 : ∀ o, (Sys.checkBuffer .clock_gettime dc (clockArgs c q) : M Unit).run o
      (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc (clockArgs c q) tys site) s₀))
    {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (clockArgs c q) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (clockArgs c q) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (clockArgs c q) tys site) s₀) b = true)
    (x : BitVec 32) (G : OProp) (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, clockArgs c q, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (G ∗ (ownErrno b x).inl) r)
      (fun v _ s _ r => (v = .ret (Sys.posixVal .clock_gettime (-1)) ∧ PosixKept s₀ s) ∧
        (G ∗ (ownErrno b (errnoAfter (some OS.Linux.X86_64.ErrorNumber.EINVAL) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleO_call_posix_fail hc ⟨OS.Linux.X86_64.ErrorNumber.EINVAL⟩
    (fun o => run_exec_clock_invalid cfg dc q hi h31 o _ hc.main hc.started hsrc (hR2 o))
    hE hw hN x G

/-- **`getrandom` with invalid flags, called**: for a call that `PosixCall` admits, under flags
`getrandom` rejects (`valid` false: a flag outside the three, or `GRND_RANDOM` with
`GRND_INSECURE`), its buffer passing R2 at the activation's state (`hR2`), with `errno` owned as
for `ltripleO_call_write_free`: `-1`, `errno` holds `EINVAL` (22); the caller's state kept. -/
theorem ltripleO_call_getrandom_einval {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {tys : List Ty} {site : FnAttrs} {s₀ : St} {q : Ptr} {len : BitVec 64} {fl : BitVec 32}
    (hc : PosixCall m d dc .getrandom (randomArgs q len fl) tys site s₀)
    (hv : OS.Linux.Random.valid fl.toNat = false)
    (hR2 : ∀ o, (Sys.checkBuffer .getrandom dc (randomArgs q len fl) : M Unit).run o
      (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀) =
        .ret [] (.ok (), pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀))
    {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc (randomArgs q len fl) tys site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀).acts.any
        (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc (randomArgs q len fl) tys site) s₀) b = true)
    (x : BitVec 32) (G : OProp) (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, randomArgs q len fl, tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (G ∗ (ownErrno b x).inl) r)
      (fun v _ s _ r => (v = .ret (Sys.posixVal .getrandom (-1)) ∧ PosixKept s₀ s) ∧
        (G ∗ (ownErrno b (errnoAfter (some OS.Linux.X86_64.ErrorNumber.EINVAL) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleO_call_posix_fail hc ⟨OS.Linux.X86_64.ErrorNumber.EINVAL⟩
    (fun o => run_exec_getrandom_invalid cfg dc q len fl hv o _ hc.main hc.started hsrc (hR2 o))
    hE hw hN x G

end Fail

end LLVM2Lean.IR.Own
