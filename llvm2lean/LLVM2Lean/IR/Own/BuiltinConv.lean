import LLVM2Lean.IR.Own.BuiltinErrno
import LLVM2Lean.IR.Own.Initializes

/-!
# The integer conversions, called, over owned memory

The C library's `strtol` family and `atoi` (`Libc.Fn.conv`, `IR/Sem/Libc/Conv.lean`): their
contracts over owned bytes, each built from a local triple of its semantics under the built-in's
activation (`ltripleL_call_builtin_of`).

**What each contract asks.** The string, owned at any permission with its NUL
(`ownBytes q π (xs ++ [0])`), its read let through by every live activation and its pointer passing
the declaration's checks (`CStrOK`, `DeclPtrOK`). For `strtol` and `strtoul`, also the `errno`
object owned in full (`errno ↦ v`, `ownErrno`), the state naming it (`ErrnoAt`), and no live
activation excluding a write of `errno` (`ErrnoWritable`), and a base of C17 7.22.1.4p3 (0 or
`2..36`; another one is UB, L05). `endptr` is null (`ltripleL_call_strtol`) or the address of a
cell outside the string, owned in full (`ltripleL_call_strtol_end`), into which the call stores
the pointer to the subject's end (`strtolEnd`, C17 7.22.1.4p7; `ltripleL_convEnd_ptr`).

**What each contract gives.** `strtol` returns the value of the subject (`strtolRet`, from
`Libc.scanInt` and `Libc.strtolVal`) and leaves in `errno` what L07, L08 and L22 say
(`StrtolErrno`): `ERANGE` on a range error, `v` on success, `v` or `EINVAL` on an empty subject,
an environment choice. `atoi` returns the subject's value where it fits an `int`
(`atoiRet`, `AtoiFits`); out of range the call is UB (L09, C17 7.22.1p1), which the contract
excludes by its hypothesis. Both keep the string; both change the state only in its memory and
the oracle counters (`MemTicksOnly`), the global part of the memory kept.

**The `captures` bar** on the string is discharged from ownership, as for the readers
(`ltripleL_barCheck_own`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## What the calls compute -/

/-- **The value `strtol` returns** (`strtoul` for `u`; `c23` for glibc's `__isoc23_` names) for
the string's bytes `bs` in base `base`: `0` without a subject, otherwise the subject's value as
`Libc.strtolVal` clamps or wraps it (L08, L22). -/
def strtolRet (u c23 : Bool) (base : Nat) (bs : List UInt8) : BitVec 64 :=
  match Libc.scanInt c23 base bs with
  | none => 0
  | some (neg, mag, _) => BitVec.ofInt 64 (Libc.strtolVal u neg mag).1

/-- **What `strtol` leaves in `errno`**, `v` before the call, `v'` after: without a subject, `v`
or `EINVAL`, an environment choice (L07); on a range error `ERANGE` (L08, L22); otherwise `v`
(C17 7.5p3, the named assumption `errno-on-failure-only`). -/
def StrtolErrno (u c23 : Bool) (base : Nat) (bs : List UInt8) (v v' : BitVec 32) : Prop :=
  match Libc.scanInt c23 base bs with
  | none => v' = v ∨ v' = BitVec.ofNat 32 Libc.einval
  | some (neg, mag, _) =>
    v' = if (Libc.strtolVal u neg mag).2 then BitVec.ofNat 32 Libc.erange else v

/-- **`strtol` set `ERANGE` exactly on a range error**, when `errno` did not hold `ERANGE` or
`EINVAL` before: the test a caller makes after setting `errno` to 0. -/
theorem StrtolErrno.erange_iff {u c23 : Bool} {base : Nat} {bs : List UInt8} {v v' : BitVec 32}
    (h : StrtolErrno u c23 base bs v v') (hv : v ≠ BitVec.ofNat 32 Libc.erange) :
    v' = BitVec.ofNat 32 Libc.erange ↔
      ∃ neg mag k, Libc.scanInt c23 base bs = some (neg, mag, k) ∧
        (Libc.strtolVal u neg mag).2 = true := by
  unfold StrtolErrno at h
  split at h
  · rename_i hs
    refine ⟨fun he => ?_, fun ⟨_, _, _, h', _⟩ => by rw [hs] at h'; cases h'⟩
    rcases h with rfl | rfl
    · exact (hv he).elim
    · exact absurd he (by decide)
  · rename_i neg mag k hs
    subst h
    cases hr : (Libc.strtolVal u neg mag).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun he => (hv he).elim, fun ⟨_, _, _, h', h''⟩ => by
        rw [hs] at h'; cases h'; rw [hr] at h''; cases h''⟩
    · simp only [↓reduceIte, true_iff]
      exact ⟨neg, mag, k, hs, hr⟩

/-- **The value of `atoi`'s subject**, `0` without one (C17 7.22.1.2p2: `strtol(s, NULL, 10)`
converted to `int`, where it fits). -/
def atoiInt (bs : List UInt8) : Int :=
  match Libc.scanInt false 10 bs with
  | none => 0
  | some (neg, mag, _) => if neg then -(mag : Int) else mag

/-- **`atoi`'s value fits an `int`**: otherwise the call is UB (L09, C17 7.22.1p1). -/
def AtoiFits (bs : List UInt8) : Prop := -(2 ^ 31 : Int) ≤ atoiInt bs ∧ atoiInt bs < 2 ^ 31

section
variable [Who]

/-- **No live activation excludes a write of `errno`, and no live `noalias` parameter sees it** in
state `s` (`Libc.errnoSet`'s check on the caller's side, then `Libc.errnoStore`'s): each one's
`memory(...)` gives `errnomem` the right `write` or `readwrite`; and no pointer has a root yet, or
no live activation has a `noalias` parameter (`Libc.errnoUnaliased`). -/
def ErrnoWritable (s : St) : Prop :=
  s.acts.any (·.errnomem.excludes .write) = false ∧
    (!s.tagged || s.acts.all (·.params.all (!·.noalias))) = true

/-- **What `strtol(q, NULL, base)` asks of the state**: the string's read (`CStrOK`), the
declaration's checks of both pointers (`DeclPtrOK`, the second on the null pointer), the current
thread's `errno` object at block `b` (`ErrnoAt`) and no live activation excluding its write
(`ErrnoWritable`). -/
def StrtolArgsOK (dc : Decl) (q : Ptr) (n : Nat) (b : BlockId) (s : St) : Prop :=
  CStrOK q n s ∧ DeclPtrOK (paramAt dc.paramAttrs 0) s.mem q ∧
    DeclPtrOK (paramAt dc.paramAttrs 1) s.mem Ptr.null ∧ ErrnoAt s b ∧ ErrnoWritable s

/-- **What `atoi(q)` asks of the state**: the string's read and the declaration's check of the
pointer. -/
def AtoiArgsOK (dc : Decl) (q : Ptr) (n : Nat) (s : St) : Prop :=
  CStrOK q n s ∧ DeclPtrOK (paramAt dc.paramAttrs 0) s.mem q

end

/-- **The call's own `memory(...)` lets the built-in write `errno`**: the declaration's met with
the call site's (`a`), and the activation the built-in runs under (`FnAttrs.envAct`). Decided on
the literal module (by `rfl`). -/
def errnoPasses (a : FnAttrs) : Bool :=
  !a.mem.errnomem.excludes .write && !(a.envAct 0).errnomem.excludes .write

section
variable {w : Who}

/-- A state that differs from `t` in its memory and counters, then from that one in its memory,
differs from `t` in its memory and counters. -/
theorem MemTicksOnly.memOnly {t s s' : St} (h : MemTicksOnly t s) (h' : MemOnly s s') :
    MemTicksOnly t s' := by
  unfold MemTicksOnly at h ⊢; unfold MemOnly at h'
  rw [← h', ← h]; rfl

/-- `ErrnoAt` under the built-in's activation: it reads no activation. -/
theorem ErrnoAt.pushEnv {s : St} {b : BlockId} (h : ErrnoAt s b) (e : EnvFrame) :
    ErrnoAt (pushEnv e s) b := h.congr rfl rfl

/-- The error check of `Libc.errnoSet` passes under the built-in's activation. -/
theorem errnoSet_passes {e : EnvFrame} {s : St} (he : errnoPasses e.attrs = true)
    (hw : ErrnoWritable s) :
    (e.attrs.mem.errnomem.excludes .write ||
      (pushEnv e s).acts.any (·.errnomem.excludes .write)) = false := by
  simp only [errnoPasses, Bool.and_eq_true, Bool.not_eq_true'] at he
  have h0 : (e.attrs.envAct s.mem.blocks.size).errnomem = (e.attrs.envAct 0).errnomem := rfl
  simp only [pushEnv, StG.setActs, List.any_cons, h0, he.1, he.2, Bool.false_or]
  exact hw.1

/-- **No live `noalias` parameter sees the store into `errno`** in a state with the activations and
the roots of the built-in's (`pushEnv`), where no live activation of the caller has one. -/
theorem errnoUnaliased_pushEnv {e : EnvFrame} {s t : St} (hw : ErrnoWritable s)
    (ha : t.acts = (pushEnv e s).acts) (ht : t.tagged = s.tagged) (b : BlockId) :
    Libc.errnoUnaliased t b = true := by
  have h := hw.2
  have hp : (e.attrs.envAct s.mem.blocks.size).params = [] := rfl
  simp only [Libc.errnoUnaliased, ha, ht, pushEnv, StG.setActs, List.all_cons, hp, List.all_nil,
    Bool.true_and] at h ⊢
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl h
  · exact .inr fun a ha pr hpr => by simp [h a ha pr hpr]

/-- **The end of `strtol(q, NULL, base)`** (`Libc.convEnd` with `endptr` null): no store through
`endptr`, then `errno` set to `code`, if any. -/
theorem convEnd_null (e : EnvFrame) (dc : Decl) (q : Ptr) (len k : Nat) (code : Option Nat) :
    (Libc.convEnd e dc q len k (.ptr (.val Ptr.null)) code : M Unit) =
      Libc.errnoSet e dc code.isSome code := by
  simp [Libc.convEnd, Val.asPtr_ptr, Libc.isNullArg]

/-- A state that differs from `s₁` in its memory, then from that one in its memory, differs from
`s₁` in its memory. -/
theorem MemOnly.trans {s₁ s₂ s₃ : St} (h₁ : MemOnly s₁ s₂) (h₂ : MemOnly s₂ s₃) :
    MemOnly s₁ s₃ := by
  unfold MemOnly at h₁ h₂ ⊢
  rw [← h₂, ← h₁]; rfl

/-- **The end of `strtol(q, &end, base)`** (`Libc.convEnd` with `endptr` `d`, not null), over its
owners: from the state `t`, where `d`'s 8 bytes pass the memory's check and the effect check of a
write (`hck`, `hp`) and the guard of an aligned pointer store (`AccessOK`), the call's own
`memory(...)` lets it write its arguments' memory (`harg`), and `d`'s cell lies outside the string
and its NUL (`hdis`, else UB by `restrict`), the end pointer `q + k` is stored into `d`'s cell,
owned in full whatever it held (`ownOut`), which then holds it (`ownArr`); then `errno ↦ v` becomes
`errno ↦ errnoAfter code v`, as for a null `endptr` (`ltripleL_errnoSet_own`). Only the memory
changes, its global part kept; any framed `F` passes; no error. -/
theorem ltripleL_convEnd_ptr (e : EnvFrame) (dc : Decl) (q d : Ptr) (len k : Nat)
    (code : Option Nat) (t : St) {b : BlockId} (hE : ErrnoAt t b) (hd : d ≠ Ptr.null)
    (hA : AccessOK (globOf t.mem) d 8 8 .write)
    (hck : ∃ kk, t.mem.check d 8 1 .write = .ok kk ∧ kk.live ≠ .dead)
    (hp : t.passesPtr d true = true) (harg : e.attrs.mem.argmem.excludes .write = false)
    (hdis : ¬(d.blk = q.blk ∧ d.off.toNat < q.off.toNat + len + 1 ∧
      q.off.toNat < d.off.toNat + 8))
    (hw : code.isSome = true → (e.attrs.mem.errnomem.excludes .write ||
      t.acts.any (·.errnomem.excludes .write)) = false)
    (hN : code.isSome = true → Libc.errnoUnaliased t b = true)
    (f : BlockId × Nat → Option Byte) (v : BitVec 32) (F : LProp) :
    LTriple stL (Libc.convEnd e dc q len k (.ptr (.val d)) code : M Unit)
      (fun _ s _ r => s = t ∧ ((ownOut d 8 f ∗ ownErrno b v) ∗ F) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        ((ownArr d Perm.full (encode .ptr (Libc.ptrAt q (some k))) ∗
          ownErrno b (errnoAfter code v)) ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  obtain ⟨kk, hckk, hkl⟩ := hck
  have hp' : t.passesPtr d (Mem.Access.write == .write) = true := hp
  unfold Libc.convEnd
  simp only [Val.asPtr_ptr, pure_bind, Libc.isNullArg, hd, decide_false, Bool.not_false,
    ↓reduceIte]
  refine ltripleL_bind_run (v := (d, [], none)) (fun o => run_cArea hckk hkl hp') ?_
  simp only [harg, Bool.false_eq_true, ↓reduceIte, hdis, access_mem, memAccess_store,
    Mem.storeVia_generic]
  -- The store of the end pointer into the owned cell.
  refine LTriple.bind (Q := fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
      ((ownArr d Perm.full (encode .ptr (Libc.ptrAt q (some k))) ∗ ownErrno b v) ∗ F) r)
    ((ltripleL_store_ownOut (q := d) (f := f) (t := .ptr) (a := 8)
      (v := Libc.ptrAt q (some k)) rfl (by simp [Libc.ptrAt, Ty.admits])
      (fun s => MemOnly t s ∧ globOf s.mem = globOf t.mem)
      (fun s h => by rw [show glob (stL.get s) = globOf s.mem from rfl, h.2]; exact hA)
      (fun s m h hg => ⟨h.1.trans (by unfold MemOnly; rfl), (hg : globOf m = globOf s.mem).trans h.2⟩)
      (ownErrno b v ∗ F) (fun _ _ _ _ => False) DivPost.total).conseq
      (fun _ s _ r ⟨hs, hr⟩ => ⟨by subst hs; exact ⟨MemOnly.refl _, rfl⟩,
        by rw [← MProp.sep_assoc]; exact hr⟩)
      (fun _ _ _ _ r ⟨h, hr⟩ => ⟨h, by rw [MProp.sep_assoc]; exact hr⟩)
      (fun _ _ _ _ h => h)) fun _ => ?_
  -- Then `errno`, from the state after the store.
  refine (LTriple.exists (A := St) (P := fun t' _ s _ r =>
    (MemOnly t t' ∧ globOf t'.mem = globOf t.mem) ∧ s = t' ∧
      ((ownArr d Perm.full (encode .ptr (Libc.ptrAt q (some k))) ∗ ownErrno b v) ∗ F) r)
    fun t' => ?_).pre fun _ s _ _ ⟨h, hr⟩ => ⟨s, h, rfl, hr⟩
  refine LTriple.pure_pre fun ⟨hM, hg⟩ => ?_
  have hA' : t'.addrs = t.addrs := (congrArg (·.addrs) hM.symm : _)
  have hacts : t'.acts = t.acts := (congrArg (·.acts) hM.symm : _)
  have htg : t'.tagged = t.tagged := (congrArg (·.tagged) hM.symm : _)
  have hE' : ErrnoAt t' b := hE.congr (by rw [hA']) (by rw [hg])
  have hN' : code.isSome = true → Libc.errnoUnaliased t' b = true := fun hc => by
    have h := hN hc
    simp only [Libc.errnoUnaliased, hacts, htg] at h ⊢
    exact h
  refine (ltripleL_errnoSet_own e dc code t' hE' (fun hc => by rw [hacts]; exact hw hc) hN' v
    (ownArr d Perm.full (encode .ptr (Libc.ptrAt q (some k))) ∗ F)).conseq
    (fun _ s _ r ⟨hs, hr⟩ => ⟨hs, by
      rw [MProp.sep_comm (ownArr d Perm.full (encode .ptr (Libc.ptrAt q (some k)))) (ownErrno b v),
        MProp.sep_assoc] at hr
      exact hr⟩)
    (fun _ _ s _ r ⟨⟨hM', hg'⟩, hr⟩ => ⟨⟨hM.trans hM', hg'.trans hg⟩, by
      rw [MProp.sep_comm (ownArr d Perm.full (encode .ptr (Libc.ptrAt q (some k))))
        (ownErrno b (errnoAfter code v)), MProp.sep_assoc]
      exact hr⟩)
    (fun _ _ _ _ h => h)

end

/-! ## `strtol` and `strtoul`, called -/

section
variable {w : Who}

/-- The `strtol` family's base check passes on a base of C17 7.22.1.4p3. -/
theorem strtol_base_ok {base : BitVec 32} (hb : base.toInt = 0 ∨ (2 ≤ base.toInt ∧ base.toInt ≤ 36)) :
    ¬((BitVec.ofNat 32 base.toNat).toInt < 0 ∨ (BitVec.ofNat 32 base.toNat).toInt = 1 ∨
      36 < (BitVec.ofNat 32 base.toNat).toInt) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  omega

/-- **`strtol(q, NULL, base)` and `strtoul`, called**, over owned memory, total: for a declaration
of the module that is the built-in `strtol` or `strtoul` (`u`) under its C17 or C23 name (`nm`,
not the `__strto*_internal` names) (`hd`, `hf`), whose static checks pass at the call site
(`callOK`; the arguments' declared attributes `ptrDeclOK`, `ptrDeclOK`, `intParamOK`; the call's
own `memory(...)` letting a read and an `errno` write pass, `envPasses`, `errnoPasses`; all decided
on the literal module), a base `0` or in `2..36`, from a caller state `s₀` of `StrtolArgsOK`, with
the string `q` of the bytes `xs` (no zero byte) and its terminator owned at any permission and the
`errno` object holding `v` owned in full, the call returns the subject's value (`strtolRet`),
leaves in `errno` what `StrtolErrno` says (`ERANGE` on a range error, `v` on success, `v` or
`EINVAL` on an empty subject), keeps the string, and changes only the memory's `errno` bytes and
the oracle counters (`MemTicksOnly`, the global part kept); no UB, no divergence. Any other owned
memory passes the call (the frame rule). -/
theorem ltripleL_call_strtol {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl} {u ll : Bool}
    {nm : Libc.StrtolName} (hnm : nm ≠ .internal)
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.conv (.strtol u ll nm)))
    {site : FnAttrs} (hok : callOK (.conv (.strtol u ll nm)) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrDeclOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (hen : envPasses (dc.attrs.meet site) false = true)
    (hew : errnoPasses (dc.attrs.meet site) = true)
    (base : BitVec 32) (hb : base.toInt = 0 ∨ (2 ≤ base.toInt ∧ base.toInt ≤ 36))
    (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (hx : ∀ x ∈ xs, x ≠ 0#8) (b : BlockId)
    (v : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val q), .ptr (.val Ptr.null),
        .int 32 (.val base)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrtolArgsOK dc q xs.length b s) ∧
        (ownBytes q π (xs ++ [0#8]) ∗ ownErrno b v) r)
      (fun r _ s _ o => ((∃ w, r = .ret w ∧
          w = .int 64 (.val (strtolRet u (nm == .isoc23) base.toInt.toNat (cBytes xs)))) ∧
        MemTicksOnly s₀ s ∧ globOf s.mem = globOf s₀.mem) ∧
        (∃ v', StrtolErrno u (nm == .isoc23) base.toInt.toNat (cBytes xs) v v' ∧
          (ownBytes q π (xs ++ [0#8]) ∗ ownErrno b v') o))
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl
    (StrtolArgsOK dc q xs.length b) _ _ _
    (fun t s => MemTicksOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun _ _ h => ⟨MemTicksOnly.pop _ h.1, h.2⟩) rfl ?_ ?_ s₀
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 q o s hc.2.1
    · exact run_checkAttrs_ptrDecl hp1 Ptr.null o s hc.2.2.1
    · exact run_checkAttrs_intParam hp2 _ o s
  · intro s₁ hc
    let e := envOf d dc [.ptr (.val q), .ptr (.val Ptr.null), .int 32 (.val base)] tys site
    let t := pushEnv e s₁
    have hE : ErrnoAt t b := hc.2.2.2.1.pushEnv e
    have hW := errnoSet_passes (e := e) (s := s₁) hew hc.2.2.2.2
    simp only [Libc.exec, Libc.execConv]
    -- The base.
    refine ltripleL_bind_run (fun o => run_natArg32 base o t) ?_
    simp only [strtol_base_ok hb, ↓reduceIte]
    -- The string's read.
    refine LTriple.bind (ltripleL_readStr_own q π xs hx (fun s => s = t) (fun s hs => by
      subst hs; exact ⟨hc.1.1, passesPtr_pushEnv hc.1.2 hen⟩) (ownErrno b v) _ _) fun a => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun ha => ?_
    subst ha
    simp only
    rw [show (cBytes xs).length = xs.length by simp [cBytes]]
    -- The `captures` bar on the string.
    refine LTriple.bind (Q := fun _ _ s _ r => s = t ∧ (ownBytes q π (xs ++ [0#8]) ∗ ownErrno b v) r)
      ((ltripleL_barCheck_own q π xs (fun s => s = t) (fun s hs => by
      subst hs; exact hc.1.1) (ownErrno b v) _ _).conseq
      (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => ?_
    -- No `group` argument under these names.
    cases nm
    case internal => exact absurd rfl hnm
    all_goals
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      generalize hc23 : (_ == Libc.StrtolName.isoc23) = c23
      cases hsc : Libc.scanInt c23 base.toInt.toNat (cBytes xs) with
      | none =>
        -- No subject: the environment's choice of `errno`, `EINVAL` or unchanged.
        refine LTriple.bind ((ltripleL_chooseEnv_mem t
          (ownBytes q π (xs ++ [0#8]) ∗ ownErrno b v) _ _).pre
          fun _ s _ r (h : s = t ∧ _) =>
            ⟨by obtain ⟨rfl, -⟩ := h; exact ⟨MemTicksOnly.refl _, rfl⟩, h.2⟩) fun k => ?_
        rw [convEnd_null]
        refine (LTriple.exists (A := St) (P := fun t' _ s _ r =>
          (MemTicksOnly t t' ∧ t'.mem = t.mem) ∧ s = t' ∧
            (ownBytes q π (xs ++ [0#8]) ∗ ownErrno b v) r) fun t' => ?_).pre
          fun _ s _ _ ⟨h, hr⟩ => ⟨s, h, rfl, hr⟩
        refine LTriple.pure_pre fun ⟨hM, hm⟩ => ?_
        have hA : t'.addrs = t.addrs := (congrArg (·.addrs) hM.symm : _)
        have hacts : t'.acts = t.acts := (congrArg (·.acts) hM.symm : _)
        have htg : t'.tagged = t.tagged := (congrArg (·.tagged) hM.symm : _)
        have hE' : ErrnoAt t' b := hE.congr (by rw [hA]) (by rw [hm])
        refine LTriple.bind ((ltripleL_errnoSet_own e dc (if k % 2 = 1 then some Libc.einval else none) t' hE'
          (fun _ => by rw [hacts]; exact hW)
          (fun _ => errnoUnaliased_pushEnv hc.2.2.2.2 hacts htg b) v
          (ownBytes q π (xs ++ [0#8]))).conseq
          (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_comm]; exact hr⟩)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
        refine LTriple.ret fun _ s _ r ⟨⟨hM', hg⟩, hr⟩ => ⟨⟨⟨_, rfl, by simp [strtolRet, hsc]⟩,
          hM.memOnly hM', by rw [hg, hm]⟩, _, ?_, by rw [MProp.sep_comm]; exact hr⟩
        simp only [StrtolErrno, hsc]
        by_cases hk : k % 2 = 1 <;> simp [hk, errnoAfter]
      | some r =>
        obtain ⟨neg, mag, k⟩ := r
        simp only
        rw [convEnd_null]
        refine LTriple.bind ((ltripleL_errnoSet_own e dc
          (if (Libc.strtolVal u neg mag).2 = true then some Libc.erange else none) t hE
          (fun _ => hW) (fun _ => errnoUnaliased_pushEnv hc.2.2.2.2 rfl rfl b) v
          (ownBytes q π (xs ++ [0#8]))).conseq
          (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_comm]; exact hr⟩)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
        refine LTriple.ret fun _ s _ r ⟨⟨hM', hg⟩, hr⟩ => ⟨⟨⟨_, rfl, by simp [strtolRet, hsc]⟩,
          hM'.memTicksOnly, hg⟩, _, ?_, by rw [MProp.sep_comm]; exact hr⟩
        simp only [StrtolErrno, hsc]
        cases (Libc.strtolVal u neg mag).2 <;> simp [errnoAfter]

/-- **Where `strtol`'s subject ends**, from the string's start: `0` without a subject (the end
pointer is the string itself, C17 7.22.1.4p7), otherwise after the subject (`Libc.scanInt`). -/
def strtolEnd (c23 : Bool) (base : Nat) (bs : List UInt8) : Nat :=
  match Libc.scanInt c23 base bs with
  | none => 0
  | some (_, _, k) => k

/-- **What `strtol(q, &end, base)` asks of the state**, `ep` the address of `end`: what
`strtol(q, NULL, base)` asks with `ep` for the null pointer, and `ep`'s cell alive, passing the
effect check of a write and the guard of an aligned pointer store (`AccessOK`). -/
def StrtolEndArgsOK [Who] (dc : Decl) (q : Ptr) (n : Nat) (ep : Ptr) (b : BlockId) (s : St) : Prop :=
  (CStrOK q n s ∧ DeclPtrOK (paramAt dc.paramAttrs 0) s.mem q ∧
    DeclPtrOK (paramAt dc.paramAttrs 1) s.mem ep ∧ ErrnoAt s b ∧ ErrnoWritable s) ∧
  AccessOK (globOf s.mem) ep 8 8 .write ∧ infoOf s.mem ep.blk = some .alive ∧
    s.passesPtr ep true = true

/-- An access guard at alignment 8 is one at alignment 1. -/
theorem AccessOK.align_one {g : Glob} {q : Ptr} {n : Nat} {acc : Mem.Access}
    (h : AccessOK g q n 8 acc) : AccessOK g q n 1 acc := by
  obtain ⟨h0, k, hk, hh, hro, hsz, hal, -⟩ := h
  exact ⟨h0, k, hk, hh, hro, hsz, ⟨hal.1, .inl (Nat.mod_one _)⟩, .inl (Nat.mod_one _)⟩

/-- **`strtol(q, &end, base)` and `strtoul`, called**, over owned memory, total: as
`ltripleL_call_strtol`, with `end`'s address `ep` for the null `endptr` (not null, `hep`), the
call's own `memory(...)` letting it write its arguments' memory (`envPasses`, `harg`), and `ep`'s
8 bytes outside the string and its NUL (`hdis`; an overlap is UB by `restrict`, C17 7.22.1.4p1)
and owned in full whatever they hold (`ownOut`). The call also stores in `ep`'s cell the pointer
to the subject's end (`strtolEnd`, C17 7.22.1.4p7), which it then holds (`ownArr`). -/
theorem ltripleL_call_strtol_end {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    {u ll : Bool} {nm : Libc.StrtolName} (hnm : nm ≠ .internal)
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.conv (.strtol u ll nm)))
    {site : FnAttrs} (hok : callOK (.conv (.strtol u ll nm)) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrDeclOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (hen : envPasses (dc.attrs.meet site) false = true)
    (henw : envPasses (dc.attrs.meet site) true = true)
    (hew : errnoPasses (dc.attrs.meet site) = true)
    (harg : (dc.attrs.meet site).mem.argmem.excludes .write = false)
    (base : BitVec 32) (hb : base.toInt = 0 ∨ (2 ≤ base.toInt ∧ base.toInt ≤ 36))
    (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (hx : ∀ x ∈ xs, x ≠ 0#8) (ep : Ptr)
    (hep : ep ≠ Ptr.null)
    (hdis : ¬(ep.blk = q.blk ∧ ep.off.toNat < q.off.toNat + xs.length + 1 ∧
      q.off.toNat < ep.off.toNat + 8))
    (f : BlockId × Nat → Option Byte) (b : BlockId) (v : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val q), .ptr (.val ep),
        .int 32 (.val base)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrtolEndArgsOK dc q xs.length ep b s) ∧
        (ownBytes q π (xs ++ [0#8]) ∗ (ownOut ep 8 f ∗ ownErrno b v)) r)
      (fun r _ s _ o => ((∃ w, r = .ret w ∧
          w = .int 64 (.val (strtolRet u (nm == .isoc23) base.toInt.toNat (cBytes xs)))) ∧
        MemTicksOnly s₀ s ∧ globOf s.mem = globOf s₀.mem) ∧
        (∃ v', StrtolErrno u (nm == .isoc23) base.toInt.toNat (cBytes xs) v v' ∧
          (ownBytes q π (xs ++ [0#8]) ∗ (ownArr ep Perm.full (encode .ptr (Libc.ptrAt q
            (some (strtolEnd (nm == .isoc23) base.toInt.toNat (cBytes xs))))) ∗
            ownErrno b v')) o))
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl
    (StrtolEndArgsOK dc q xs.length ep b) _ _ _
    (fun t s => MemTicksOnly t s ∧ globOf s.mem = globOf t.mem)
    (fun _ _ h => ⟨MemTicksOnly.pop _ h.1, h.2⟩) rfl ?_ ?_ s₀
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 q o s hc.1.2.1
    · exact run_checkAttrs_ptrDecl hp1 ep o s hc.1.2.2.1
    · exact run_checkAttrs_intParam hp2 _ o s
  · intro s₁ hc
    obtain ⟨hc, hA, hinfo, hpe⟩ := hc
    let e := envOf d dc [.ptr (.val q), .ptr (.val ep), .int 32 (.val base)] tys site
    let t := pushEnv e s₁
    have hE : ErrnoAt t b := hc.2.2.2.1.pushEnv e
    have hW := errnoSet_passes (e := e) (s := s₁) hew hc.2.2.2.2
    have hpt : t.passesPtr ep true = true := passesPtr_pushEnv hpe henw
    obtain ⟨kk, -, hkl, hckk⟩ := check_of_guard (m := t.mem) (AccessOK.align_one hA) hinfo rfl (fun _ => rfl)
    simp only [Libc.exec, Libc.execConv]
    -- The base.
    refine ltripleL_bind_run (fun o => run_natArg32 base o t) ?_
    simp only [strtol_base_ok hb, ↓reduceIte]
    -- The string's read.
    refine LTriple.bind (ltripleL_readStr_own q π xs hx (fun s => s = t) (fun s hs => by
      subst hs; exact ⟨hc.1.1, passesPtr_pushEnv hc.1.2 hen⟩) (ownOut ep 8 f ∗ ownErrno b v)
      _ _) fun a => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun ha => ?_
    subst ha
    simp only
    rw [show (cBytes xs).length = xs.length by simp [cBytes]]
    -- The `captures` bar on the string.
    refine LTriple.bind (Q := fun _ _ s _ r => s = t ∧
        (ownBytes q π (xs ++ [0#8]) ∗ (ownOut ep 8 f ∗ ownErrno b v)) r)
      ((ltripleL_barCheck_own q π xs (fun s => s = t) (fun s hs => by
      subst hs; exact hc.1.1) (ownOut ep 8 f ∗ ownErrno b v) _ _).conseq
      (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => ?_
    -- No `group` argument under these names.
    cases nm
    case internal => exact absurd rfl hnm
    all_goals
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      generalize hc23 : (_ == Libc.StrtolName.isoc23) = c23
      cases hsc : Libc.scanInt c23 base.toInt.toNat (cBytes xs) with
      | none =>
        -- No subject: the environment's choice of `errno`, `EINVAL` or unchanged.
        have hend : strtolEnd c23 base.toInt.toNat (cBytes xs) = 0 := by simp [strtolEnd, hsc]
        refine LTriple.bind ((ltripleL_chooseEnv_mem t
          (ownBytes q π (xs ++ [0#8]) ∗ (ownOut ep 8 f ∗ ownErrno b v)) _ _).pre
          fun _ s _ r (h : s = t ∧ _) =>
            ⟨by obtain ⟨rfl, -⟩ := h; exact ⟨MemTicksOnly.refl _, rfl⟩, h.2⟩) fun k => ?_
        refine (LTriple.exists (A := St) (P := fun t' _ s _ r =>
          (MemTicksOnly t t' ∧ t'.mem = t.mem) ∧ s = t' ∧
            (ownBytes q π (xs ++ [0#8]) ∗ (ownOut ep 8 f ∗ ownErrno b v)) r) fun t' => ?_).pre
          fun _ s _ _ ⟨h, hr⟩ => ⟨s, h, rfl, hr⟩
        refine LTriple.pure_pre fun ⟨hM, hm⟩ => ?_
        have hA' : t'.addrs = t.addrs := (congrArg (·.addrs) hM.symm : _)
        have hacts : t'.acts = t.acts := (congrArg (·.acts) hM.symm : _)
        have htg : t'.tagged = t.tagged := (congrArg (·.tagged) hM.symm : _)
        have hE' : ErrnoAt t' b := hE.congr (by rw [hA']) (by rw [hm])
        have hpt' : t'.passesPtr ep true = true := by rw [← hM, hm]; exact hpt
        refine LTriple.bind ((ltripleL_convEnd_ptr e dc q ep xs.length 0
          (if k % 2 = 1 then some Libc.einval else none) t' hE' hep (by rw [hm]; exact hA)
          ⟨kk, by rw [hm]; exact hckk, by rw [hkl]; decide⟩ hpt' harg hdis
          (fun _ => by rw [hacts]; exact hW)
          (fun _ => errnoUnaliased_pushEnv hc.2.2.2.2 hacts htg b) f v
          (ownBytes q π (xs ++ [0#8]))).conseq
          (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_comm]; exact hr⟩)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
        refine LTriple.ret fun _ s _ r ⟨⟨hM', hg⟩, hr⟩ => ⟨⟨⟨_, rfl, by simp [strtolRet, hsc]⟩,
          hM.memOnly hM', by rw [hg, hm]⟩, _, ?_, by rw [hend, MProp.sep_comm]; exact hr⟩
        simp only [StrtolErrno, hsc]
        by_cases hk : k % 2 = 1 <;> simp [hk, errnoAfter]
      | some r =>
        obtain ⟨neg, mag, k⟩ := r
        have hend : strtolEnd c23 base.toInt.toNat (cBytes xs) = k := by simp [strtolEnd, hsc]
        simp only
        refine LTriple.bind ((ltripleL_convEnd_ptr e dc q ep xs.length k
          (if (Libc.strtolVal u neg mag).2 = true then some Libc.erange else none) t hE hep hA
          ⟨kk, hckk, by rw [hkl]; decide⟩ hpt harg hdis (fun _ => hW)
          (fun _ => errnoUnaliased_pushEnv hc.2.2.2.2 rfl rfl b) f v
          (ownBytes q π (xs ++ [0#8]))).conseq
          (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_comm]; exact hr⟩)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
        refine LTriple.ret fun _ s _ r ⟨⟨hM', hg⟩, hr⟩ => ⟨⟨⟨_, rfl, by simp [strtolRet, hsc]⟩,
          hM'.memTicksOnly, hg⟩, _, ?_, by rw [hend, MProp.sep_comm]; exact hr⟩
        simp only [StrtolErrno, hsc]
        cases (Libc.strtolVal u neg mag).2 <;> simp [errnoAfter]

end

/-! ## `atoi`, called -/

section
variable {w : Who}

/-- **`atoi`, called**, over owned memory, total: for a declaration of the module that is the
built-in `atoi` (`hd`, `hf`), whose static checks pass at the call site (`callOK`, the argument's
declared attributes `ptrDeclOK`, the call's own `memory(...)` letting a read pass, `envPasses`;
all decided on the literal module), from a caller state `s₀` of `AtoiArgsOK`, with the string `q`
of the bytes `xs` (no zero byte) and its terminator owned at any permission, the subject's value
fitting an `int` (`AtoiFits`; out of range the call is UB, L09), the call returns that value
(`atoiInt`, `0` without a subject) and leaves the state as it was: `atoi` never writes `errno`;
no UB, no divergence. Any other owned memory passes the call (the frame rule). -/
theorem ltripleL_call_atoi {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.conv .atoi)) {site : FnAttrs}
    (hok : callOK (.conv .atoi) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hen : envPasses (dc.attrs.meet site) false = true)
    (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (hx : ∀ x ∈ xs, x ≠ 0#8)
    (hfit : AtoiFits (cBytes xs)) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val q)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ AtoiArgsOK dc q xs.length s) ∧ ownBytes q π (xs ++ [0#8]) r)
      (fun v _ s _ r => ((∃ w, v = .ret w ∧
          w = .int 32 (.val (BitVec.ofInt 32 (atoiInt (cBytes xs))))) ∧
        MemOnly s₀ s ∧ s.mem = s₀.mem) ∧ ownBytes q π (xs ++ [0#8]) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl
    (AtoiArgsOK dc q xs.length) _ _ _ (fun t s => MemOnly t s ∧ s.mem = t.mem)
    (fun _ _ h => ⟨MemOnly.pop _ h.1, h.2⟩) rfl ?_ ?_ s₀
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    subst hx
    exact run_checkAttrs_ptrDecl hp0 q o s hc.2
  · intro s₁ hc
    let t := pushEnv (envOf d dc [.ptr (.val q)] tys site) s₁
    simp only [Libc.exec, Libc.execConv]
    -- The string's read.
    refine LTriple.bind ((ltripleL_readStr_own q π xs hx (fun s => s = t) (fun s hs => by
      subst hs; exact ⟨hc.1.1, passesPtr_pushEnv hc.1.2 hen⟩) emp _ _).conseq
      (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_emp]; exact hr⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun a => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun ha => ?_
    subst ha
    simp only
    rw [show (cBytes xs).length = xs.length by simp [cBytes]]
    -- The `captures` bar on the string.
    refine LTriple.bind (Q := fun _ _ s _ r => s = t ∧ (ownBytes q π (xs ++ [0#8]) ∗ emp) r)
      ((ltripleL_barCheck_own q π xs (fun s => s = t) (fun s hs => by
      subst hs; exact hc.1.1) emp _ _).conseq
      (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => ?_
    simp only [↓reduceIte]
    cases hsc : Libc.scanInt false 10 (cBytes xs) with
    | none =>
      exact LTriple.ret fun _ s _ r ⟨hs, hr⟩ => ⟨⟨⟨_, rfl, by simp [atoiInt, hsc]⟩,
        hs ▸ MemOnly.refl _, by rw [hs]⟩, by rw [MProp.sep_emp] at hr; exact hr⟩
    | some r =>
      obtain ⟨neg, mag, k⟩ := r
      have hv : atoiInt (cBytes xs) = if neg then -(mag : Int) else mag := by simp [atoiInt, hsc]
      have hfit' := hfit
      unfold AtoiFits at hfit'
      rw [hv] at hfit'
      simp only [show ¬((if neg then -(mag : Int) else mag) < -(2 ^ (32 - 1) : Int) ∨
          (2 ^ (32 - 1) : Int) ≤ (if neg then -(mag : Int) else mag)) by omega, ↓reduceIte]
      exact LTriple.ret fun _ s _ r ⟨hs, hr⟩ => ⟨⟨⟨_, rfl, by rw [hv]; rfl⟩,
        hs ▸ MemOnly.refl _, by rw [hs]⟩, by rw [MProp.sep_emp] at hr; exact hr⟩

end

end LLVM2Lean.IR.Own
