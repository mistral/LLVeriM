import LLVM2Lean.IR.Own.BuiltinMem

/-!
# The string readers, called, over owned memory

The C library's comparisons and searches (`Libc.Fn.strRead`, `IR/Sem/Libc/StrRead.lean`): their
contracts over owned bytes, each built from a local triple of its semantics under the built-in's
activation (`ltripleL_call_builtin_of`).

**What each contract asks.** The bytes the built-in reads, owned at any permission: a string with
its NUL (`ownBytes q π (xs ++ [0])`, `strcmp`, `strchr`) or an area of `n` bytes (`memcmp`,
`memchr`, `strncmp`); each read let through unchanged by every live activation (`StG.passesPtr`,
the caller's `memory(...)` among them, which excludes the `errno` block); the declaration's checks
of each pointer argument (`DeclPtrOK`: its `nonnull`, `align` and `dereferenceable` on the
argument).

**The `captures` bar** (`Libc.barCheck`) is discharged from ownership: owned integer bytes are data
bits, no fragment of a pointer, so the bar's load passes and changes nothing
(`ltripleL_barCheck_own`). A contract needs no hypothesis for it.

**The areas.** `memcmp` reads both arrays whole (`Libc.readPair`); `memchr` and `strncmp` read up
to where `Libc.scan` stops (L03), then that many bytes whole (`Libc.readArea`, `Libc.readPair`).
Each load of an owned byte answers it (`run_areaBytes_own`, `run_scan_none`, `run_scan_some`), and
where the scan stops is the pure `scanIdx`.

**The comparisons' value** is the environment's choice of the sign C fixes (L01, `Libc.cmpVal`): a
contract states the sign (`CmpSign`), not the value. Their call advances the oracle counters
(`MemTicksOnly`); the searches change nothing (`MemOnly`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## Equal strings -/

/-- The case-sensitive comparison is `.eq` exactly on equal byte strings. -/
theorem cmpBytes_id_eq_iff : ∀ a b : List UInt8, Libc.cmpBytes id a b = .eq ↔ a = b
  | [], [] => by simp [Libc.cmpBytes]
  | [], _ :: _ => by simp [Libc.cmpBytes]
  | _ :: _, [] => by simp [Libc.cmpBytes]
  | x :: xs, y :: ys => by
    simp only [Libc.cmpBytes, id, List.cons.injEq]
    split
    · rename_i h
      rw [cmpBytes_id_eq_iff xs ys]
      simp [h]
    · rename_i h
      simp only [h, false_and, iff_false]
      intro hc
      exact h (Std.LawfulEqOrd.eq_of_compare hc)

/-- A byte read back as `unsigned char` determines the byte. -/
theorem toUInt8_inj {b c : BitVec 8} (h : b.toNat.toUInt8 = c.toNat.toUInt8) : b = c := by
  have key : ∀ n, n < 256 → n.toUInt8.toNat = n := by decide +kernel
  have h' := congrArg UInt8.toNat h
  rw [key _ b.isLt, key _ c.isLt] at h'
  exact BitVec.eq_of_toNat_eq h'

/-- `cBytes` is injective. -/
theorem cBytes_inj : ∀ {xs ys : List (BitVec 8)}, cBytes xs = cBytes ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cBytes] at h
  | _ :: _, [], h => by simp [cBytes] at h
  | x :: xs, y :: ys, h => by
    simp only [cBytes, List.map_cons, List.cons.injEq] at h
    rw [toUInt8_inj h.1, cBytes_inj h.2]

/-- **A result of `strcmp`'s sign is `0` exactly when the strings are equal**: `CmpSign` at the
comparison of `cBytes xs` and `cBytes ys` (`CmpSign.eq_zero_iff`, `cmpBytes_id_eq_iff`,
`cBytes_inj`). -/
theorem cmpSign_strcmp_zero_iff {xs ys : List (BitVec 8)} {x : BitVec 32}
    (h : CmpSign (Libc.cmpBytes id (cBytes xs) (cBytes ys)) (.int 32 (.val x))) :
    x = 0 ↔ xs = ys := by
  rw [show (x = 0) ↔ (Val.int 32 (.val x) = .int 32 (.val 0)) from
    ⟨fun hx => hx ▸ rfl, fun hx => by cases hx; rfl⟩, h.eq_zero_iff, cmpBytes_id_eq_iff]
  exact ⟨cBytes_inj, fun hx => hx ▸ rfl⟩

section
variable {w : Who}

/-- **The environment's choice, the memory kept**: `ltripleL_chooseEnv` with the memory of the
state `t` it started from. -/
theorem ltripleL_chooseEnv_mem (t : St) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (chooseEnv : M Nat) (fun _ s _ r => (MemTicksOnly t s ∧ s.mem = t.mem) ∧ F r)
      (fun _ _ s _ r => (MemTicksOnly t s ∧ s.mem = t.mem) ∧ F r) QE D :=
  ltripleL_of_run (fun s => MemTicksOnly t s ∧ s.mem = t.mem)
    (fun _ s => MemTicksOnly t s ∧ s.mem = t.mem)
    (fun o s ⟨hs, hm⟩ => by
      obtain ⟨a, t', h⟩ := OnlyTicks.chooseEnv o s
      refine ⟨a, _, h, rfl, ?_, hm⟩
      unfold MemTicksOnly at hs ⊢
      rw [← hs]; rfl) F QE D

end

section
variable [Who]

/-- **What `strcmp` of the strings `p` (`nx` bytes before its NUL) and `q` (`ny`) asks of the
state**: both strings' reads (`CStrOK`), and the declaration's checks of both pointers
(`DeclPtrOK`). -/
def StrcmpArgsOK (dc : Decl) (p q : Ptr) (nx ny : Nat) (s : St) : Prop :=
  CStrOK p nx s ∧ CStrOK q ny s ∧ DeclPtrOK (paramAt dc.paramAttrs 0) s.mem p ∧
    DeclPtrOK (paramAt dc.paramAttrs 1) s.mem q

/-- **What `strchr` of the string `q` (`n` bytes before its NUL) asks of the state**: the
string's read (`CStrOK`) and the declaration's check of the pointer (`DeclPtrOK`). -/
def StrchrArgsOK (dc : Decl) (q : Ptr) (n : Nat) (s : St) : Prop :=
  CStrOK q n s ∧ DeclPtrOK (paramAt dc.paramAttrs 0) s.mem q

end

section
variable {w : Who}

/-- **`strcmp`, called**, over owned memory, total: for a declaration of the module that is the
built-in `strcmp` (`hd`, `hf`), whose static checks pass at the call site (`callOK`, the
pointers' declared attributes `ptrDeclOK`, the built-in's own `memory(...)` letting a read pass,
`envPasses`; all decided on the literal module), from a caller state `s₀` where the strings `p` of
the bytes `xs` and `q` of the bytes `ys` (no zero byte) and their terminators are readable, their
reads let through unchanged by every live activation and the declaration's checks of both pointers
pass (`StrcmpArgsOK`), the bytes owned at any permissions, the call returns an `int` of the sign
of the comparison of `xs` and `ys` (`CmpSign`: the environment chooses which, C17 7.24.4p1) and
changes nothing but the oracle's counters (`MemTicksOnly`, the memory kept); no UB, no divergence.
The `captures` bar on the bytes read passes on owned integer bytes, which hold no fragment of a
pointer (`ltripleL_barCheck_own`). Any other owned memory passes the call (the frame rule). -/
theorem ltripleL_call_strcmp {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strRead .strcmp)) {site : FnAttrs}
    (hok : callOK (.strRead .strcmp) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrDeclOK (paramAt dc.paramAttrs 1) = true)
    (hen : envPasses (dc.attrs.meet site) false = true) (p q : Ptr) (π₁ π₂ : Perm)
    (xs ys : List (BitVec 8)) (hx : ∀ x ∈ xs, x ≠ 0#8) (hy : ∀ y ∈ ys, y ≠ 0#8) (tys : List Ty)
    (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val p), .ptr (.val q)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrcmpArgsOK dc p q xs.length ys.length s) ∧
        (ownBytes p π₁ (xs ++ [0#8]) ∗ ownBytes q π₂ (ys ++ [0#8])) r)
      (fun v _ s _ r => ((∃ w, v = .ret w ∧ CmpSign (Libc.cmpBytes id (cBytes xs) (cBytes ys)) w) ∧
        MemTicksOnly s₀ s ∧ s.mem = s₀.mem) ∧
        (ownBytes p π₁ (xs ++ [0#8]) ∗ ownBytes q π₂ (ys ++ [0#8])) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl
    (StrcmpArgsOK dc p q xs.length ys.length) _ _ _ (fun t s => MemTicksOnly t s ∧ s.mem = t.mem)
    (fun _ _ h => ⟨MemTicksOnly.pop _ h.1, h.2⟩) rfl ?_ ?_ s₀
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 p o s hc.2.2.1
    · exact run_checkAttrs_ptrDecl hp1 q o s hc.2.2.2
  · intro s₀ hc
    let t := pushEnv (envOf d dc [.ptr (.val p), .ptr (.val q)] tys site) s₀
    simp only [Libc.exec, Libc.execStrRead, Libc.readStrPair, derefFirst_val, pure_bind,
      bind_assoc, reduceCtorEq, ↓reduceIte]
    -- The first string's read.
    refine LTriple.bind (ltripleL_readStr_own p π₁ xs hx (fun s => s = t) (fun s hs => by
      subst hs; exact ⟨hc.1.1, passesPtr_pushEnv hc.1.2 hen⟩) (ownBytes q π₂ (ys ++ [0#8])) _ _)
      fun a => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun ha => ?_
    subst ha
    simp only
    -- The second string's read.
    refine LTriple.bind (Q := fun v _ s _ r => (v = (q, cBytes ys) ∧ s = t) ∧
        (ownBytes p π₁ (xs ++ [0#8]) ∗ ownBytes q π₂ (ys ++ [0#8])) r)
      ((ltripleL_readStr_own q π₂ ys hy (fun s => s = t) (fun s hs => by
      subst hs; exact ⟨hc.2.1.1, passesPtr_pushEnv hc.2.1.2 hen⟩)
        (ownBytes p π₁ (xs ++ [0#8])) _ _).conseq
      (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, by rw [MProp.sep_comm]; exact hr⟩)
      (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, by rw [MProp.sep_comm]; exact hr⟩)
      (fun _ _ _ _ h => h)) fun b => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hb => ?_
    subst hb
    simp only
    rw [show (cBytes xs).length = xs.length by simp [cBytes],
      show (cBytes ys).length = ys.length by simp [cBytes]]
    -- The `captures` bar on both strings passes on the owned bytes.
    refine LTriple.bind (Q := fun _ _ s _ r => s = t ∧
        (ownBytes p π₁ (xs ++ [0#8]) ∗ ownBytes q π₂ (ys ++ [0#8])) r)
      ((ltripleL_barCheck_own p π₁ xs (fun s => s = t) (fun s hs => by
      subst hs; exact hc.1.1) (ownBytes q π₂ (ys ++ [0#8])) _ _).conseq
      (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => ?_
    refine LTriple.bind (Q := fun _ _ s _ r => s = t ∧
        (ownBytes p π₁ (xs ++ [0#8]) ∗ ownBytes q π₂ (ys ++ [0#8])) r)
      ((ltripleL_barCheck_own q π₂ ys (fun s => s = t) (fun s hs => by
      subst hs; exact hc.2.1.1) (ownBytes p π₁ (xs ++ [0#8])) _ _).conseq
      (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_comm]; exact hr⟩)
      (fun _ _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_comm]; exact hr⟩)
      (fun _ _ _ _ h => h)) fun _ => ?_
    -- The environment's choice of the result.
    refine LTriple.bind ((ltripleL_chooseEnv_mem t
        (ownBytes p π₁ (xs ++ [0#8]) ∗ ownBytes q π₂ (ys ++ [0#8])) _ _).pre
      fun _ s _ r (h : s = t ∧ (ownBytes p π₁ (xs ++ [0#8]) ∗ ownBytes q π₂ (ys ++ [0#8])) r) =>
        ⟨by obtain ⟨rfl, -⟩ := h; exact ⟨MemTicksOnly.refl _, rfl⟩, h.2⟩) fun k => ?_
    exact LTriple.ret fun _ _ _ _ ⟨hk, hr⟩ => ⟨⟨⟨_, rfl, cmpSign_cmpVal _ k⟩, hk⟩, hr⟩

/-- **`strchr`, called**, over owned memory, total: for a declaration of the module that is the
built-in `strchr` (`hd`, `hf`), whose static checks pass at the call site (`callOK`, the pointer's
declared attributes `ptrDeclOK`, the integer's `intParamOK`, `envPasses`; all decided on the
literal module), from a caller state `s₀` where the string `q` of the bytes `xs` (no zero byte)
and its terminator is readable, its read let through unchanged by every live activation and the
declaration's check of the pointer passes (`StrchrArgsOK`), the bytes owned at any permission, the
call returns the pointer to the first byte of the string, its NUL included, equal to `c` converted
to `unsigned char` (C17 7.24.5.2p2), or null, and leaves the state as it was; no UB, no
divergence. The `captures` bar on the bytes read passes on owned integer bytes, which hold no
fragment of a pointer (`ltripleL_barCheck_own`). Any other owned memory passes the call. -/
theorem ltripleL_call_strchr {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strRead .strchr)) {site : FnAttrs}
    (hok : callOK (.strRead .strchr) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : intParamOK (paramAt dc.paramAttrs 1) = true)
    (hen : envPasses (dc.attrs.meet site) false = true) (q : Ptr) (c : BitVec 32) (π : Perm)
    (xs : List (BitVec 8)) (hx : ∀ x ∈ xs, x ≠ 0#8) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val q), .int 32 (.val c)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ StrchrArgsOK dc q xs.length s) ∧ ownBytes q π (xs ++ [0#8]) r)
      (fun v _ s _ r => (v = .ret (Libc.ptrAt q ((cBytes xs ++ [0]).findIdx?
          (· = (c.toNat % 256).toUInt8))) ∧ s = s₀) ∧ ownBytes q π (xs ++ [0#8]) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl
    (StrchrArgsOK dc q xs.length) _ _
    (fun w => w = Libc.ptrAt q ((cBytes xs ++ [0]).findIdx? (· = (c.toNat % 256).toUInt8)))
    (fun t s => MemOnly t s ∧ s.mem = t.mem)
    (fun _ _ h => ⟨MemOnly.pop _ h.1, h.2⟩) rfl ?_ ?_ s₀).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨w, hv, hw⟩, hM, hm⟩, hr⟩ => ⟨⟨by rw [hv, hw], hM.eq hm⟩, hr⟩)
    (fun _ _ _ _ h => h)
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 q o s hc.2
    · exact run_checkAttrs_intParam hp1 c o s
  · intro s₀ hc
    let t := pushEnv (envOf d dc [.ptr (.val q), .int 32 (.val c)] tys site) s₀
    simp only [Libc.exec, Libc.execStrRead]
    refine LTriple.bind (ltripleL_of_run (fun s => s = t) (fun n s => n = c.toNat ∧ s = t)
      (fun o s hs => ⟨c.toNat, s, by simp [Libc.natArg, Val.asInt], rfl, rfl, hs⟩) _ _ _)
      fun n => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hn => ?_
    subst hn
    refine LTriple.bind (Q := fun v _ s _ r => (v = (q, cBytes xs) ∧ s = t) ∧
        ownBytes q π (xs ++ [0#8]) r)
      ((ltripleL_readStr_own q π xs hx (fun s => s = t) (fun s hs => by
      subst hs; exact ⟨hc.1.1, passesPtr_pushEnv hc.1.2 hen⟩) MProp.emp _ _).conseq
      (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, by rw [MProp.sep_emp]; exact hr⟩)
      (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, by rw [MProp.sep_emp] at hr; exact hr⟩)
      (fun _ _ _ _ h => h)) fun a => ?_
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun ha => ?_
    subst ha
    simp only
    rw [show (cBytes xs).length = xs.length by simp [cBytes]]
    refine LTriple.bind (Q := fun _ _ s _ r => s = t ∧ ownBytes q π (xs ++ [0#8]) r)
      ((ltripleL_barCheck_own q π xs (fun s => s = t) (fun s hs => by
      subst hs; exact hc.1.1) MProp.emp _ _).conseq
      (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, by rw [MProp.sep_emp]; exact hr⟩)
      (fun _ _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_emp] at hr; exact hr⟩)
      (fun _ _ _ _ h => h)) fun _ => ?_
    exact LTriple.ret fun _ s _ _ ⟨hs, hr⟩ =>
      ⟨⟨⟨_, rfl, rfl⟩, by subst hs; exact MemOnly.refl _, by subst hs; rfl⟩, hr⟩

end

/-! ## The readers that read areas: `memcmp`, `memchr`, `strncmp` -/

/-! ## Where a stopping reader stops -/

/-- **Where `Libc.scan` stops**, from byte `i`, over the bytes `xs` at the first pointer and `ys` at
the second (a missing byte read as `0`, as a missing second pointer): one past the first position
where `stop` holds, or `i + fuel`. -/
def scanIdx (stop : UInt8 → UInt8 → Bool) (xs ys : List UInt8) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if stop (xs.getD i 0) (ys.getD i 0) then i + 1 else scanIdx stop xs ys fuel (i + 1)

/-- **`strncmp`'s stop** over `n` bytes of `xs` and `ys`: one past the first difference or NUL of
`xs`, or `n` (`Libc.execStrRead`'s `scan`). -/
def strncmpStop (xs ys : List UInt8) (n : Nat) : Nat :=
  scanIdx (fun x y => x ≠ y || x = 0) xs ys n 0

theorem scanIdx_le (stop : UInt8 → UInt8 → Bool) (xs ys : List UInt8) :
    ∀ fuel i, scanIdx stop xs ys fuel i ≤ i + fuel
  | 0, i => by rw [scanIdx]; omega
  | fuel + 1, i => by
    rw [scanIdx]
    split
    · omega
    · have := scanIdx_le stop xs ys fuel (i + 1); omega

/-- **A search's stop** is the end, or one past a byte that matches. -/
theorem scanIdx_spec (P : UInt8 → Bool) (L M : List UInt8) :
    ∀ fuel i, i + fuel = L.length →
      scanIdx (fun x _ => P x) L M fuel i = L.length ∨
      ∃ j, scanIdx (fun x _ => P x) L M fuel i = j + 1 ∧ j < L.length ∧ P (L.getD j 0) = true
  | 0, i, h => Or.inl (by rw [scanIdx]; omega)
  | fuel + 1, i, h => by
    rw [scanIdx]
    split
    · rename_i hp
      exact Or.inr ⟨i, rfl, by omega, hp⟩
    · exact scanIdx_spec P L M fuel (i + 1) (by omega)

/-- **The bytes a search reads find its first match**: the prefix up to `scanIdx`'s stop has the
same first match as the whole array. -/
theorem findIdx?_take_scanIdx (P : UInt8 → Bool) (L M : List UInt8) (n : Nat) (hn : L.length = n) :
    (L.take (scanIdx (fun x _ => P x) L M n 0)).findIdx? P = L.findIdx? P := by
  rcases scanIdx_spec P L M n 0 (by omega) with hk | ⟨j, hk, hj, hP⟩
  · rw [hk, List.take_of_length_le (Nat.le_refl _)]
  · rw [hk]
    have hs : ((L.take (j + 1)).findIdx? P).isSome = true := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      refine ⟨L.getD j 0, ?_, hP⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hlt : j < (L.take (j + 1)).length := by simp; omega
      have := List.getElem_mem hlt
      rwa [List.getElem_take] at this
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    conv => rhs; rw [← List.take_append_drop (j + 1) L]
    rw [List.findIdx?_append, hr]
    rfl

/-! ## Owned bytes, read -/

theorem cBytes_getD (xs : List (BitVec 8)) (i : Nat) :
    (cBytes xs).getD i 0 = (xs.getD i 0#8).toNat.toUInt8 := by
  simp only [cBytes, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

theorem cBytes_take (xs : List (BitVec 8)) (k : Nat) : cBytes (xs.take k) = (cBytes xs).take k := by
  simp [cBytes, List.map_take]

theorem intBytes8_cons (x : BitVec 8) (xs : List (BitVec 8)) :
    intBytes 8 (x :: xs) = encode (.int 8) (.int 8 (.val x)) ++ intBytes 8 xs := by
  simp [intBytes]

theorem intBytes8_take : ∀ (xs : List (BitVec 8)) (k : Nat),
    (intBytes 8 xs).take k = intBytes 8 (xs.take k)
  | [], k => by simp [intBytes]
  | x :: xs, 0 => by simp [intBytes]
  | x :: xs, k + 1 => by
    have h1 : (encode (.int 8) (.int 8 (.val x))).length = 1 := length_encode _ _
    rw [List.take_succ_cons, intBytes8_cons, intBytes8_cons,
      show k + 1 = (encode (.int 8) (.int 8 (.val x))).length + k by rw [h1]; omega, List.take_append,
      List.take_of_length_le (Nat.le_add_right (encode (.int 8) (.int 8 (.val x))).length k),
      Nat.add_sub_cancel_left, intBytes8_take xs k]

/-- The bytes of an `[n x i8]` value of the bytes `ys`, `|ys| = n`: their encodings. -/
theorem encode_arr_ints {ys : List (BitVec 8)} {n : Nat} (hn : ys.length = n) :
    encode (.arr n (.int 8)) (.agg (ys.map fun x => .int 8 (.val x))) = intBytes 8 ys := by
  subst hn
  simp only [encode, List.length_map, ↓reduceIte, intBytes, List.map_map]
  congr 1
  all_goals (try (apply List.map_congr_left; intro x _; simp [Byte.poisons]))

theorem admits_arr_ints {ys : List (BitVec 8)} {n : Nat} (hn : ys.length = n) :
    (Ty.arr n (.int 8)).admits (.agg (ys.map fun x => .int 8 (.val x))) = true := by
  subst hn
  simp [Ty.admits]

theorem resFree_ints (ys : List (BitVec 8)) :
    (Val.agg (ys.map fun x => .int 8 (.val x))).resFree = true := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simpa [Val.resFree, Val.resFreeList] using ih

theorem bytesOfVal_ints (xs : List (BitVec 8)) :
    Libc.bytesOfVal (.agg (xs.map fun x => .int 8 (.val x))) = some (cBytes xs) := by
  show List.mapM _ (xs.map fun x => Val.int 8 (PVal.val x)) = some (cBytes xs)
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl

/-- **The answer of an `[k x i8]` load at the start of owned bytes `xs`**, `k ≤ |xs|`: the first `k`
bytes. -/
theorem loadAns_bytesArr (g : Glob) {q : Ptr} {xs : List (BitVec 8)} {k : Nat}
    (hk : k ≤ xs.length) (hnw : q.off.toNat + xs.length < 2 ^ 64) :
    loadAns g (.arr k (.int 8)) q (arrCells q (intBytes 8 xs)) .alive =
      .agg ((xs.take k).map fun x => .int 8 (.val x)) := by
  have hlk : (xs.take k).length = k := by simp [hk]
  have hst : (Ty.arr k (.int 8)).storeSize = k := by
    rw [Ty.storeSize_arr, show (Ty.int 8).allocSize = 1 from rfl, Nat.mul_one]
  have h := loadAns_arr g (t := .arr k (.int 8)) (q := q) (bs := intBytes 8 xs) (d := 0)
    (v := .agg ((xs.take k).map fun x => .int 8 (.val x))) (by simp [Ty.storable])
    (admits_arr_ints hlk) (by rw [hst, length_intBytes8]; omega)
    (by rw [length_intBytes8]; exact hnw)
    (by rw [List.drop_zero, hst, intBytes8_take]; exact (encode_arr_ints hlk).symm) (resFree_ints _)
  rwa [Ptr.add_zero] at h

/-- The guard of a read of the first `k` bytes of a readable range. -/
theorem RangeOK.accessOK_take {g : Glob} {q : Ptr} {n k : Nat} (h : RangeOK g q n) (hk : k ≤ n) :
    AccessOK g q k 1 .read := by
  have := h.accessOK (d := 0) (sz := k) (a := 1) (by omega) (fun _ _ => Nat.mod_one _)
    (Nat.mod_one _)
  rwa [Ptr.add_zero] at this

theorem own_sep {P₁ P₂ : LProp} {m : Mem} (h : own (P₁ ∗ P₂) m) : own P₁ m ∧ own P₂ m := by
  obtain ⟨bb, c, hj, b1, b2, hjb, h1, h2⟩ := h
  obtain ⟨c1, hc1⟩ := (ViewPart.split hjb ⟨c, hj⟩).1
  obtain ⟨c2, hc2⟩ := (ViewPart.split hjb ⟨c, hj⟩).2
  exact ⟨⟨b1, c1, hc1, h1⟩, ⟨b2, c2, hc2, h2⟩⟩

theorem bulk_mono {cfg : SemCfg} {n k : Nat} (h : cfg.bulkLimit.any (· < n) = false) (hk : k ≤ n) :
    cfg.bulkLimit.any (· < k) = false := by
  cases hb : cfg.bulkLimit with
  | none => rfl
  | some L =>
    rw [hb] at h
    simp only [Option.any_some, decide_eq_false_iff_not, Nat.not_lt] at h ⊢
    omega

section
variable {w : Who}

/-- **The memory's check of the first `k` owned bytes** passes, on an alive block. -/
theorem check_ownBytes {m : Mem} {q : Ptr} {π : Perm} {xs : List (BitVec 8)} {k : Nat}
    (ho : own (ownBytes q π xs) m) (hG : RangeOK (globOf m) q xs.length) (hk : k ≤ xs.length) :
    ∃ kk, m.check q k 1 .read = .ok kk ∧ kk.live = .alive := by
  obtain ⟨b, c, hj, hb⟩ := ho
  have hi : infoOf m q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨kk, -, hkl, hck⟩ := check_of_guard (hG.accessOK_take hk) hi (by decide)
    (fun h => nomatch h)
  exact ⟨kk, hck, hkl⟩

/-- **An `[k x i8]` load of the first `k` owned bytes**: no refusal, and `load` answers the bytes. -/
theorem load_ownBytes_arr {m : Mem} {q : Ptr} {π : Perm} {xs : List (BitVec 8)} {k : Nat}
    (ho : own (ownBytes q π xs) m) (hG : RangeOK (globOf m) q xs.length) (hk : k ≤ xs.length) :
    ∃ kk, m.check q (Ty.arr k (.int 8)).storeSize 1 .read = .ok kk ∧
      Fixed.loadRefusal m.fixedOf (.arr k (.int 8)) (m.bytesOf kk q (Ty.arr k (.int 8)).storeSize)
        = none ∧
      m.load (.arr k (.int 8)) (.val q) 1 = .ok (.agg ((xs.take k).map fun x => .int 8 (.val x))) := by
  have hst : (Ty.arr k (.int 8)).storeSize = k := by
    rw [Ty.storeSize_arr, show (Ty.int 8).allocSize = 1 from rfl, Nat.mul_one]
  have ht : (Ty.arr k (.int 8)).storable = true := by simp [Ty.storable]
  obtain ⟨b, c, hj, hb⟩ := ho
  have hi : infoOf m q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨kk, -, hkl, hck⟩ := check_of_guard (m := m) (n := (Ty.arr k (.int 8)).storeSize)
    (a := 1) (acc := .read) (by rw [hst]; exact hG.accessOK_take hk) hi rfl (fun h => nomatch h)
  have hc : ∀ l, cellsIn q.blk q.off.toNat (Ty.arr k (.int 8)).storeSize l →
      cellOf m l = some (arrCells q (intBytes 8 xs) l) := fun l hl =>
    Res.cell_of_join hj (hb.1 l (by
      rw [hst] at hl
      obtain ⟨h1, h2, h3⟩ := hl
      exact ⟨h1, h2, by show l.2 < _; rw [length_intBytes8]; omega⟩))
  refine ⟨kk, hck, ?_, ?_⟩
  · rw [bytesOf_eq_readOwned hkl hc]
    exact Fixed.loadRefusal_of_allBits (allBits_of_notBits (readOwned_all rfl
      (fun _ _ b hb => arrCells_all (intBytes_bits 8 _) _ b hb)))
  · rw [← loadAns_bytesArr (globOf m) hk hG.2, Mem.load_eq ht hck]
    unfold loadAns
    rw [loadBytes_toMem, bytesOf_eq_readOwned hkl hc]

/-- **`Libc.areaBytes` over owned bytes**: the first `k ≤ |xs|` owned bytes `xs` answer
`cBytes (xs.take k)`; the state unchanged, no event. -/
theorem run_areaBytes_own {q : Ptr} {π : Perm} {xs : List (BitVec 8)} {k : Nat} {o : Orc} {s : St}
    (hk : k ≤ xs.length) (hG : RangeOK (globOf s.mem) q xs.length)
    (ho : own (ownBytes q π xs) s.mem) :
    (Libc.areaBytes q k [] none : M (List UInt8)).run o s =
      .ret [] (.ok (cBytes (xs.take k)), s) := by
  by_cases hz : k = 0
  · subst hz
    simp only [Libc.areaBytes, ↓reduceIte, poisonInits_none, List.take_zero]
    rfl
  have ht : (Ty.arr k (.int 8)).storable = true := by simp [Ty.storable]
  obtain ⟨kk, hck, hr, hload⟩ := load_ownBytes_arr ho hG hk
  have h1 : (LHeap.access w (.load {} (.arr k (.int 8)) (.val q) 1 [] none) : M Val).run o s =
      .ret [] (.ok (.agg ((xs.take k).map fun x => .int 8 (.val x))), s) := by
    rw [access_mem, memAccess_load, run_memRead, Mem.maskUnread_nil, Mem.loadViaU_generic,
      Mem.loadU_eq_load ht hck hr, hload]
  simp only [Libc.areaBytes, hz, ↓reduceIte, poisonInits_none, pure_bind]
  rw [run_bind_ok h1, T.prepend_nil]
  simp only [bytesOfVal_ints]
  rfl

/-- **The `captures` bar on the first `k ≤ |xs|` owned bytes `xs`** passes: owned integer bytes are
data bits (`run_barCheck_own` for any prefix of owned bytes). -/
theorem run_barCheck_ownBytes {q : Ptr} {π : Perm} {xs : List (BitVec 8)} {k : Nat} {o : Orc}
    {s : St} (hk : k ≤ xs.length) (hG : RangeOK (globOf s.mem) q xs.length)
    (ho : own (ownBytes q π xs) s.mem) :
    (Libc.barCheck (.val q) k : M Unit).run o s = .ret [] (.ok (), s) := by
  by_cases hz : k = 0
  · subst hz; simp only [Libc.barCheck, ↓reduceIte]; rfl
  have hst : (Ty.arr k (.int 8)).storeSize = k := by
    rw [Ty.storeSize_arr, show (Ty.int 8).allocSize = 1 from rfl, Nat.mul_one]
  have ht : (Ty.arr k (.int 8)).storable = true := by simp [Ty.storable]
  have hI : IntReadOK s (.arr k (.int 8)) (.val q) 1 := by
    have h := intReadOK_of_ownArr (t := .arr k (.int 8)) (d := 0) (a := 1) ho
      (by rw [hst, length_intBytes8]; omega) (by rw [length_intBytes8]; exact hG.2)
      (NoArgFrag.intBytes 8 _)
    rwa [Ptr.add_zero] at h
  obtain ⟨kk, hck, hr, hload⟩ := load_ownBytes_arr ho hG hk
  have hU : s.mem.loadUB s.addrBarSet (.arr k (.int 8)) (.val q) 1 =
      .ok (.agg ((xs.take k).map fun x => .int 8 (.val x))) := by
    rw [hI, Mem.loadU_eq_load ht hck hr, hload]
  have h1 : (LHeap.access w (.load {} (.arr k (.int 8)) (.val q) 1 [] none
      s.addrBarSet) : M Val).run o s =
        .ret [] (.ok (.agg ((xs.take k).map fun x => .int 8 (.val x))), s) := by
    rw [access_mem, memAccess_loadB, run_memRead, Mem.maskUnread_nil,
      show ∀ (m : Mem) bar t p a, m.loadViaUB bar {} t p a = m.loadUB bar t p a from
        fun _ _ _ _ _ => rfl, hU]
  unfold Libc.barCheck
  simp only [hz, ↓reduceIte]
  rw [M.run_get_bind, run_bind_ok h1, T.prepend_nil]
  rfl

/-- **`Libc.readArea` over owned bytes**: the first `k ≤ |xs|` owned bytes, read whole, answer the
pointer and `cBytes (xs.take k)`; the state unchanged, no event. -/
theorem run_readArea_own {cfg : SemCfg} {what : String} {q : Ptr} {π : Perm}
    {xs : List (BitVec 8)} {k : Nat} {o : Orc} {s : St} (hk : k ≤ xs.length)
    (hbulk : cfg.bulkLimit.any (· < k) = false) (hG : RangeOK (globOf s.mem) q xs.length)
    (hp : s.passesPtr q false = true) (ho : own (ownBytes q π xs) s.mem) :
    (Libc.readArea cfg what (.ptr (.val q)) k : M (Ptr × List UInt8)).run o s =
      .ret [] (.ok (q, cBytes (xs.take k)), s) := by
  obtain ⟨kk, hck, hkl⟩ := check_ownBytes ho hG hk
  unfold Libc.readArea
  rw [run_bind_ok (run_cArea hck (by rw [hkl]; decide) hp), T.prepend_nil]
  try dsimp only
  rw [run_bind_ok (run_bulkGuard hbulk), T.prepend_nil, run_bind_ok (run_areaBytes_own hk hG ho),
    T.prepend_nil, run_bind_ok (run_barCheck_ownBytes hk hG ho), T.prepend_nil]
  rfl

/-- **`Libc.readPair` over owned bytes**: the first `k` owned bytes of each array, read whole,
answer `cBytes (xs.take k)` and `cBytes (ys.take k)`; the state unchanged, no event. -/
theorem run_readPair_own {cfg : SemCfg} {what : String} {a b : Ptr} {π₁ π₂ : Perm}
    {xs ys : List (BitVec 8)} {k : Nat} {o : Orc} {s : St} (hk : k ≤ xs.length)
    (hky : k ≤ ys.length) (hbulk : cfg.bulkLimit.any (· < k) = false)
    (hA : RangeOK (globOf s.mem) a xs.length) (hB : RangeOK (globOf s.mem) b ys.length)
    (hpa : s.passesPtr a false = true) (hpb : s.passesPtr b false = true)
    (hoa : own (ownBytes a π₁ xs) s.mem) (hob : own (ownBytes b π₂ ys) s.mem) :
    (Libc.readPair cfg what (.ptr (.val a)) (.ptr (.val b)) k :
        M (List UInt8 × List UInt8)).run o s =
      .ret [] (.ok (cBytes (xs.take k), cBytes (ys.take k)), s) := by
  obtain ⟨ka, hcka, hkla⟩ := check_ownBytes hoa hA hk
  obtain ⟨kb, hckb, hklb⟩ := check_ownBytes hob hB hky
  unfold Libc.readPair
  rw [derefFirst_val, pure_bind, run_bind_ok (run_cArea hcka (by rw [hkla]; decide) hpa),
    T.prepend_nil]
  try dsimp only
  rw [run_bind_ok (run_cArea hckb (by rw [hklb]; decide) hpb), T.prepend_nil]
  try dsimp only
  rw [run_bind_ok (run_bulkGuard hbulk), T.prepend_nil,
    run_bind_ok (run_areaBytes_own hk hA hoa), T.prepend_nil,
    run_bind_ok (run_areaBytes_own hky hB hob), T.prepend_nil,
    run_bind_ok (run_barCheck_ownBytes hk hA hoa), T.prepend_nil,
    run_bind_ok (run_barCheck_ownBytes hky hB hob), T.prepend_nil]
  rfl

/-- **An `i8` load of byte `i` of owned bytes** answers the byte (`Mem.loadU`). -/
theorem loadU_ownBytes {m : Mem} (hwf : m.Wf) {q : Ptr} {π : Perm} {xs : List (BitVec 8)}
    (ho : own (ownBytes q π xs) m) (hG : RangeOK (globOf m) q xs.length) {i : Nat}
    (hi : i < xs.length) :
    m.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val (xs.getD i 0#8))) := by
  have hd : i * (Ty.int 8).storeSize + (Ty.int 8).storeSize ≤ (intBytes 8 xs).length := by
    rw [length_intBytes8]; show i * 1 + 1 ≤ _; omega
  have hnw : q.off.toNat + (intBytes 8 xs).length < 2 ^ 64 := by
    rw [length_intBytes8]; exact hG.2
  have hans := loadAns_arr (globOf m) (t := .int 8) (q := q) (bs := intBytes 8 xs)
    (d := i * (Ty.int 8).storeSize) (v := .int 8 (.val xs[i])) (by decide)
    (by simp [Ty.admits]) hd hnw (take_drop_intBytes xs hi)
  have hl := load_of_cells (t := .int 8) (d := i * (Ty.int 8).storeSize) (a := 1) (by decide) hwf
    ho hd hnw (by
      rw [show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one]; exact hG.accessOK_byte hi)
  rw [hans] at hl
  simp only [show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one] at hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact Mem.loadU_of_load_int hl

/-- **`Libc.scan` over one array** (`memchr`): where the `i8` loads answer the bytes `xs`, the scan
stops at `scanIdx`; the state unchanged, no event. -/
theorem run_scan_none {stop : UInt8 → UInt8 → Bool} {q : Ptr} {xs : List (BitVec 8)} {o : Orc}
    {s : St}
    (hx : ∀ i < xs.length,
      s.mem.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val (xs.getD i 0#8)))) :
    ∀ fuel i, i + fuel ≤ xs.length →
      (Libc.scan stop q none fuel i : M Nat).run o s =
        .ret [] (.ok (scanIdx stop (cBytes xs) [] fuel i), s)
  | 0, i, _ => by rw [Libc.scan, scanIdx]; rfl
  | fuel + 1, i, h => by
    have hi : i < xs.length := by omega
    have ih := run_scan_none (stop := stop) (o := o) hx fuel (i + 1) (by omega)
    have hl1 : (LHeap.access w (.load {} (.int 8) (.val (q.add i)) 1 [] none) : M Val).run o s =
        .ret [] (.ok (.int 8 (.val (xs.getD i 0#8))), s) := by
      rw [access_mem, memAccess_load, run_memRead, Mem.maskUnread_nil, Mem.loadViaU_generic,
        hx i hi]
    have h0 : (0 : BitVec 8).toNat.toUInt8 = 0 := rfl
    rw [Libc.scan, scanIdx, cBytes_getD, List.getD_nil]
    simp only [show ({ q with off := q.off + BitVec.ofNat 64 i } : Ptr) = q.add i from rfl]
    rw [run_bind_ok hl1, T.prepend_nil]
    simp only [pure_bind, h0]
    by_cases hc : stop (xs.getD i 0#8).toNat.toUInt8 0 = true
    · simp only [hc, ↓reduceIte]; rfl
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact ih

/-- **`Libc.scan` over two arrays in step** (`strncmp`): where the `i8` loads answer the bytes `xs`
and `ys`, the scan stops at `scanIdx`; the state unchanged, no event. -/
theorem run_scan_some {stop : UInt8 → UInt8 → Bool} {q q₂ : Ptr} {xs ys : List (BitVec 8)}
    {o : Orc} {s : St}
    (hx : ∀ i < xs.length,
      s.mem.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val (xs.getD i 0#8))))
    (hy : ∀ i < xs.length,
      s.mem.loadU (.int 8) (.val (q₂.add i)) 1 = .ok (.int 8 (.val (ys.getD i 0#8)))) :
    ∀ fuel i, i + fuel ≤ xs.length →
      (Libc.scan stop q (some q₂) fuel i : M Nat).run o s =
        .ret [] (.ok (scanIdx stop (cBytes xs) (cBytes ys) fuel i), s)
  | 0, i, _ => by rw [Libc.scan, scanIdx]; rfl
  | fuel + 1, i, h => by
    have hi : i < xs.length := by omega
    have ih := run_scan_some (stop := stop) (o := o) hx hy fuel (i + 1) (by omega)
    have hl1 : (LHeap.access w (.load {} (.int 8) (.val (q.add i)) 1 [] none) : M Val).run o s =
        .ret [] (.ok (.int 8 (.val (xs.getD i 0#8))), s) := by
      rw [access_mem, memAccess_load, run_memRead, Mem.maskUnread_nil, Mem.loadViaU_generic,
        hx i hi]
    have hl2 : (LHeap.access w (.load {} (.int 8) (.val (q₂.add i)) 1 [] none) : M Val).run o s =
        .ret [] (.ok (.int 8 (.val (ys.getD i 0#8))), s) := by
      rw [access_mem, memAccess_load, run_memRead, Mem.maskUnread_nil, Mem.loadViaU_generic,
        hy i hi]
    rw [Libc.scan, scanIdx, cBytes_getD, cBytes_getD]
    simp only [show ({ q with off := q.off + BitVec.ofNat 64 i } : Ptr) = q.add i from rfl,
      show ({ q₂ with off := q₂.off + BitVec.ofNat 64 i } : Ptr) = q₂.add i from rfl]
    rw [run_bind_ok hl1, T.prepend_nil, run_bind_ok hl2, T.prepend_nil]
    by_cases hc : stop (xs.getD i 0#8).toNat.toUInt8 (ys.getD i 0#8).toNat.toUInt8 = true
    · simp only [hc, ↓reduceIte]; rfl
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact ih

/-- `Libc.natArg` of a defined `i64` below `2⁶⁴`: its value. -/
theorem run_natArg64 {N : Nat} (hN : N < 2 ^ 64) (o : Orc) (s : St) :
    (Libc.natArg 64 (.int 64 (.val (BitVec.ofNat 64 N))) : M Nat).run o s = .ret [] (.ok N, s) := by
  simp only [Libc.natArg, Val.asInt]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]

/-- `Libc.natArg` of a defined `i32`: its value. -/
theorem run_natArg32 (c : BitVec 32) (o : Orc) (s : St) :
    (Libc.natArg 32 (.int 32 (.val c)) : M Nat).run o s = .ret [] (.ok c.toNat, s) := by
  simp only [Libc.natArg, Val.asInt]
  simp

/-- **A step whose run from `t` is known**, then the rest: the state `t` and the owned `P` pass to
the rest with the step's value. -/
theorem ltripleL_bind_run {α β : Type} {x : M α} {f : α → M β} {v : α} {t : St} {P : LProp}
    {Q : β → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hx : ∀ o, x.run o t = .ret [] (.ok v, t))
    (h : LTriple stL (f v) (fun _ s _ r => s = t ∧ P r) Q QE D) :
    LTriple stL (x >>= f) (fun _ s _ r => s = t ∧ P r) Q QE D :=
  LTriple.bind (ltripleL_of_run (fun s => s = t) (fun v' s => v' = v ∧ s = t)
    (fun o s hs => ⟨v, s, by subst hs; exact hx o, rfl, rfl, hs⟩) P QE D) fun _ =>
    ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hv => by
      subst hv; exact h.pre fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, hr⟩

/-- **The owned `P` in the view of the state `t`**, with the memory's invariant, as hypotheses. -/
theorem ltripleL_of_own {α : Type} {x : M α} {t : St} {P : LProp}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : t.mem.Wf → own P t.mem → LTriple stL x (fun _ s _ r => s = t ∧ P r) Q QE D) :
    LTriple stL x (fun _ s _ r => s = t ∧ P r) Q QE D := by
  refine ltripleL_fact_of_own (fun s => s.mem.Wf ∧ own P s.mem)
    (fun s c b hwf hj hb _ => ⟨hwf, b, c, hj, hb⟩) ?_
  refine ltripleL_pure_of (φ := t.mem.Wf ∧ own P t.mem)
    (fun _ s _ _ ⟨⟨hs, hφ⟩, _⟩ => by subst hs; exact hφ) fun ⟨hwf, ho⟩ => ?_
  exact (h hwf ho).pre fun _ _ _ _ ⟨⟨hs, _⟩, hr⟩ => ⟨hs, hr⟩

end

/-! ## The calls -/

section
variable [Who]

/-- **What `memcmp` (or `strncmp`) of `n` bytes at `a` and `b` asks of the state**: both ranges
readable (`RangeOK`), `n` an `i64`, both reads let through unchanged by every live activation
(`StG.passesPtr`, stricter than `checkEffect`), and both pointers passing the declaration's
pointer attributes (`DeclPtrOK`). -/
def MemcmpArgsOK (dc : Decl) (a b : Ptr) (n : Nat) (s : St) : Prop :=
  RangeOK (globOf s.mem) a n ∧ RangeOK (globOf s.mem) b n ∧ n < 2 ^ 64 ∧
    s.passesPtr a false = true ∧ s.passesPtr b false = true ∧
    DeclPtrOK (paramAt dc.paramAttrs 0) s.mem a ∧ DeclPtrOK (paramAt dc.paramAttrs 1) s.mem b

/-- **What `memchr` over `n` bytes at `q` asks of the state**: the range readable, `n` an `i64`,
the read let through unchanged by every live activation, and the pointer passing the declaration's
pointer attributes. -/
def MemchrArgsOK (dc : Decl) (q : Ptr) (n : Nat) (s : St) : Prop :=
  RangeOK (globOf s.mem) q n ∧ n < 2 ^ 64 ∧ s.passesPtr q false = true ∧
    DeclPtrOK (paramAt dc.paramAttrs 0) s.mem q

end

section
variable {w : Who}

/-- **`memcmp`, called**, over owned memory, total: for a declaration of the module that is the
built-in `memcmp` whose static checks pass at the call site (`callOK`; the pointer parameters'
declared attributes `ptrDeclOK`, the length's `intParamOK`; the built-in's own `memory(...)`
letting a read pass, `envPasses`), the bytes `xs` and `ys` of one length `n` owned at any
permissions, the interpreter's cap allowing `n` bytes, from a caller state `s₀` of `MemcmpArgsOK`,
the call returns an `int` of the sign of the bytes' comparison as `unsigned char` (`CmpSign`, L01),
changes only the oracle counters, and keeps the bytes; no UB, no divergence. -/
theorem ltripleL_call_memcmp {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strRead .memcmp))
    (hr : m.replaces? (.strRead .memcmp) = none) {site : FnAttrs}
    (hok : callOK (.strRead .memcmp) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrDeclOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (hen : envPasses (dc.attrs.meet site) false = true) (a b : Ptr) (π₁ π₂ : Perm)
    (xs ys : List (BitVec 8)) (hl : ys.length = xs.length)
    (hbulk : cfg.bulkLimit.any (· < xs.length) = false) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val a), .ptr (.val b),
        .int 64 (.val (BitVec.ofNat 64 xs.length))], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ MemcmpArgsOK dc a b xs.length s) ∧
        (ownBytes a π₁ xs ∗ ownBytes b π₂ ys) r)
      (fun v _ s _ r => ((∃ w, v = .ret w ∧ CmpSign (Libc.cmpBytes id (cBytes xs) (cBytes ys)) w) ∧
          MemTicksOnly s₀ s ∧ s.mem = s₀.mem) ∧ (ownBytes a π₁ xs ∗ ownBytes b π₂ ys) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin_of hd hf hr hok rfl rfl rfl (MemcmpArgsOK dc a b xs.length) _ _ _
    (fun t s => MemTicksOnly t s ∧ s.mem = t.mem) (fun _ _ ⟨h1, h2⟩ => ⟨MemTicksOnly.pop _ h1, h2⟩)
    rfl ?_ ?_ s₀
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 a o s hc.2.2.2.2.2.1
    · exact run_checkAttrs_ptrDecl hp1 b o s hc.2.2.2.2.2.2
    · exact run_checkAttrs_intParam hp2 _ o s
  · intro s₁ hc
    obtain ⟨hA, hB, hn, hpa, hpb, -, -⟩ := hc
    let t := pushEnv (envOf d dc [.ptr (.val a), .ptr (.val b),
      .int 64 (.val (BitVec.ofNat 64 xs.length))] tys site) s₁
    have hB' : RangeOK (globOf t.mem) b ys.length := by rw [hl]; exact hB
    refine ltripleL_of_own fun hwf ho => ?_
    obtain ⟨hoa, hob⟩ := own_sep ho
    simp only [Libc.exec, Libc.execStrRead]
    refine ltripleL_bind_run (fun o => run_natArg64 hn o t) ?_
    refine ltripleL_bind_run (fun o => run_readPair_own (cfg := cfg) (what := "memcmp") (s := t)
      (o := o) (Nat.le_refl _) (Nat.le_of_eq hl.symm) hbulk hA hB' (passesPtr_pushEnv hpa hen)
      (passesPtr_pushEnv hpb hen) hoa hob) ?_
    try dsimp only
    refine LTriple.bind ((ltripleL_chooseEnv_mem t _ _ _).pre fun _ s _ _ ⟨hs, hr⟩ =>
      ⟨⟨by rw [hs]; exact MemTicksOnly.refl _, by rw [hs]⟩, hr⟩) fun k => ?_
    exact LTriple.ret fun _ s _ _ ⟨hK, hr⟩ => ⟨⟨⟨_, rfl, by
      rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_of_eq hl)]
      exact cmpSign_cmpVal _ _⟩, hK⟩, hr⟩

/-- **`memchr` over owned bytes, run**: the bytes `xs` at `q`, `n = |xs|`, answer the pointer to
the first byte equal to `c` as `unsigned char`, or null; the state unchanged, no event. -/
theorem run_memchr_own {cfg : SemCfg} {q : Ptr} {π : Perm} {xs : List (BitVec 8)} {c : BitVec 32}
    {o : Orc} {s : St} (hwf : s.mem.Wf) (hn : xs.length < 2 ^ 64)
    (hbulk : cfg.bulkLimit.any (· < xs.length) = false) (hG : RangeOK (globOf s.mem) q xs.length)
    (hp : s.passesPtr q false = true) (ho : own (ownBytes q π xs) s.mem) :
    (Libc.execStrRead cfg .memchr [.ptr (.val q), .int 32 (.val c),
        .int 64 (.val (BitVec.ofNat 64 xs.length))] : M Libc.Res).run o s =
      .ret [] (.ok (.ret (Libc.ptrAt q ((cBytes xs).findIdx? (· = (c.toNat % 256).toUInt8)))), s) := by
  obtain ⟨k0, hck0, hkl0⟩ := check_ownBytes ho hG (Nat.zero_le _)
  have hscan := run_scan_none (w := w) (stop := fun x _ => decide (x = (c.toNat % 256).toUInt8)) (q := q)
    (o := o) (s := s) (fun i hi => loadU_ownBytes hwf ho hG hi) xs.length 0 (by omega)
  have hk := scanIdx_le (fun x _ => decide (x = (c.toNat % 256).toUInt8)) (cBytes xs) []
    xs.length 0
  simp only [Libc.execStrRead]
  rw [run_bind_ok (run_natArg32 c o s), T.prepend_nil]
  try dsimp only
  rw [run_bind_ok (run_natArg64 hn o s), T.prepend_nil,
    run_bind_ok (run_cArea hck0 (by rw [hkl0]; decide) hp), T.prepend_nil]
  try dsimp only
  rw [run_bind_ok hscan, T.prepend_nil,
    run_bind_ok (run_readArea_own (by omega) (bulk_mono hbulk (by omega)) hG hp ho), T.prepend_nil]
  try dsimp only
  rw [cBytes_take, findIdx?_take_scanIdx (fun x => decide (x = (c.toNat % 256).toUInt8)) (cBytes xs)
    [] xs.length (by simp [cBytes])]
  rfl

/-- **`memchr`, called**, over owned memory, total: for a declaration of the module that is the
built-in `memchr` whose static checks pass at the call site, the bytes `xs` owned at any
permission, `n = |xs|`, the interpreter's cap allowing `n` bytes, from a caller state `s₀` of
`MemchrArgsOK`, the call returns the pointer to the first byte equal to `c` as `unsigned char`
(C17 7.24.5.1), or null, and leaves the state as it was; no UB, no divergence. -/
theorem ltripleL_call_memchr {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strRead .memchr))
    (hr : m.replaces? (.strRead .memchr) = none) {site : FnAttrs}
    (hok : callOK (.strRead .memchr) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : intParamOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (hen : envPasses (dc.attrs.meet site) false = true) (q : Ptr) (π : Perm)
    (xs : List (BitVec 8)) (c : BitVec 32) (hbulk : cfg.bulkLimit.any (· < xs.length) = false)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val q), .int 32 (.val c),
        .int 64 (.val (BitVec.ofNat 64 xs.length))], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ MemchrArgsOK dc q xs.length s) ∧ ownBytes q π xs r)
      (fun v _ s _ r => ((∃ w, v = .ret w ∧
          w = Libc.ptrAt q ((cBytes xs).findIdx? (· = (c.toNat % 256).toUInt8))) ∧
          MemOnly s₀ s ∧ s.mem = s₀.mem) ∧ ownBytes q π xs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin_of hd hf hr hok rfl rfl rfl (MemchrArgsOK dc q xs.length) _ _ _
    (fun t s => MemOnly t s ∧ s.mem = t.mem) (fun _ _ ⟨h1, h2⟩ => ⟨MemOnly.pop _ h1, h2⟩)
    rfl ?_ ?_ s₀
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 q o s hc.2.2.2
    · exact run_checkAttrs_intParam hp1 _ o s
    · exact run_checkAttrs_intParam hp2 _ o s
  · intro s₁ hc
    obtain ⟨hG, hn, hp, -⟩ := hc
    let t := pushEnv (envOf d dc [.ptr (.val q), .int 32 (.val c),
      .int 64 (.val (BitVec.ofNat 64 xs.length))] tys site) s₁
    refine ltripleL_of_own (t := t) fun hwf ho => ?_
    refine (ltripleL_of_run (fun s => s = t) (fun v s => v = .ret (Libc.ptrAt q
        ((cBytes xs).findIdx? (· = (c.toNat % 256).toUInt8))) ∧ s = t)
      (fun o s hs => ⟨_, s, by
        subst hs
        simp only [Libc.exec]
        exact run_memchr_own (s := t) hwf hn hbulk hG (passesPtr_pushEnv hp hen) ho,
        rfl, rfl, hs⟩) _ _ _).conseq (fun _ _ _ _ h => h)
      (fun _ _ s _ _ ⟨⟨hv, hs⟩, hr⟩ => ⟨⟨⟨_, hv, rfl⟩, by rw [hs]; exact MemOnly.refl _,
        by rw [hs]⟩, hr⟩) (fun _ _ _ _ h => h)

/-- **`strncmp`, called**, over owned memory, total: for a declaration of the module that is the
built-in `strncmp` whose static checks pass at the call site, `n` bytes `xs` and `ys` owned at any
permissions on each side (NULs allowed inside), the interpreter's cap allowing `n` bytes, from a
caller state `s₀` of `MemcmpArgsOK`, the call returns an `int` of the sign of the comparison of
the bytes up to the first difference or NUL (`strncmpStop`, L03), changes only the oracle
counters, and keeps the bytes; no UB, no divergence. -/
theorem ltripleL_call_strncmp {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some (.strRead .strncmp))
    (hr : m.replaces? (.strRead .strncmp) = none) {site : FnAttrs}
    (hok : callOK (.strRead .strncmp) dc site = true)
    (hp0 : ptrDeclOK (paramAt dc.paramAttrs 0) = true)
    (hp1 : ptrDeclOK (paramAt dc.paramAttrs 1) = true)
    (hp2 : intParamOK (paramAt dc.paramAttrs 2) = true)
    (hen : envPasses (dc.attrs.meet site) false = true) (a b : Ptr) (π₁ π₂ : Perm)
    (xs ys : List (BitVec 8)) (hl : ys.length = xs.length)
    (hbulk : cfg.bulkLimit.any (· < xs.length) = false) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val a), .ptr (.val b),
        .int 64 (.val (BitVec.ofNat 64 xs.length))], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ MemcmpArgsOK dc a b xs.length s) ∧
        (ownBytes a π₁ xs ∗ ownBytes b π₂ ys) r)
      (fun v _ s _ r => ((∃ w, v = .ret w ∧ CmpSign (Libc.cmpBytes id
          ((cBytes xs).take (strncmpStop (cBytes xs) (cBytes ys) xs.length))
          ((cBytes ys).take (strncmpStop (cBytes xs) (cBytes ys) xs.length))) w) ∧
          MemTicksOnly s₀ s ∧ s.mem = s₀.mem) ∧ (ownBytes a π₁ xs ∗ ownBytes b π₂ ys) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin_of hd hf hr hok rfl rfl rfl (MemcmpArgsOK dc a b xs.length) _ _ _
    (fun t s => MemTicksOnly t s ∧ s.mem = t.mem) (fun _ _ ⟨h1, h2⟩ => ⟨MemTicksOnly.pop _ h1, h2⟩)
    rfl ?_ ?_ s₀
  · intro o s hc
    refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact run_checkAttrs_ptrDecl hp0 a o s hc.2.2.2.2.2.1
    · exact run_checkAttrs_ptrDecl hp1 b o s hc.2.2.2.2.2.2
    · exact run_checkAttrs_intParam hp2 _ o s
  · intro s₁ hc
    obtain ⟨hA, hB, hn, hpa, hpb, -, -⟩ := hc
    let t := pushEnv (envOf d dc [.ptr (.val a), .ptr (.val b),
      .int 64 (.val (BitVec.ofNat 64 xs.length))] tys site) s₁
    have hB' : RangeOK (globOf t.mem) b ys.length := by rw [hl]; exact hB
    refine ltripleL_of_own (t := t) fun hwf ho => ?_
    obtain ⟨hoa, hob⟩ := own_sep ho
    obtain ⟨ka, hcka, hkla⟩ := check_ownBytes hoa hA (Nat.zero_le _)
    obtain ⟨kb, hckb, hklb⟩ := check_ownBytes hob hB' (Nat.zero_le _)
    have hpa' := passesPtr_pushEnv (e := envOf d dc [.ptr (.val a), .ptr (.val b),
      .int 64 (.val (BitVec.ofNat 64 xs.length))] tys site) hpa hen
    have hpb' := passesPtr_pushEnv (e := envOf d dc [.ptr (.val a), .ptr (.val b),
      .int 64 (.val (BitVec.ofNat 64 xs.length))] tys site) hpb hen
    have hk := scanIdx_le (fun x y => id x ≠ id y || x = 0) (cBytes xs) (cBytes ys) xs.length 0
    simp only [Libc.exec, Libc.execStrRead, reduceCtorEq, ↓reduceIte, derefFirst_val, pure_bind]
    refine ltripleL_bind_run (fun o => run_natArg64 hn o t) ?_
    refine ltripleL_bind_run (fun o => run_cArea (o := o) hcka (by rw [hkla]; decide) hpa') ?_
    try dsimp only
    refine ltripleL_bind_run (fun o => run_cArea (o := o) hckb (by rw [hklb]; decide) hpb') ?_
    try dsimp only
    refine ltripleL_bind_run (fun o => run_scan_some (o := o)
      (fun i hi => loadU_ownBytes hwf hoa hA hi)
      (fun i hi => loadU_ownBytes hwf hob hB' (by omega)) xs.length 0 (by omega)) ?_
    refine ltripleL_bind_run (fun o => run_readPair_own (cfg := cfg) (what := "strncmp") (s := t)
      (o := o) (by omega) (by omega) (bulk_mono hbulk (by omega)) hA hB' hpa' hpb' hoa hob) ?_
    try dsimp only
    refine LTriple.bind ((ltripleL_chooseEnv_mem t _ _ _).pre fun _ s _ _ ⟨hs, hr⟩ =>
      ⟨⟨by rw [hs]; exact MemTicksOnly.refl _, by rw [hs]⟩, hr⟩) fun k => ?_
    exact LTriple.ret fun _ s _ _ ⟨hK, hr⟩ => ⟨⟨⟨_, rfl, by
      rw [cBytes_take, cBytes_take]
      exact cmpSign_cmpVal _ _⟩, hK⟩, hr⟩

end

end LLVM2Lean.IR.Own
