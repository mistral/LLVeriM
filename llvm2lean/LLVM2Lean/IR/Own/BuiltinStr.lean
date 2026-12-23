import LLVM2Lean.IR.Own.Builtin
import LLVM2Lean.IR.Own.Bytes
import LLVM2Lean.IR.Memory.Model.LawsCStr
import LLVM2Lean.IR.Own.Guarded

/-!
# A C string read by a built-in, over owned memory

The built-ins that read a C string (`strlen`, `puts`, `printf`'s format and `%s`) read it with
`Libc.cStr`: the memory's string read (`Mem.readCStr`, one `i8` load per byte up to the
terminator, the operation `Op.cStr`), the effect check of the bytes it read as one read of the
caller's (`checkEffect`), then the read again under the check's mask.

**The string's local specification**, byte by byte: with the bytes `xs` and their terminator
owned at any permission (`ownBytes q π (xs ++ [0])`, `xs` without a zero byte) in a readable range
(`RangeOK`, a fact on the global part), each `i8` load of the read answers the owned byte
(`load_localG_sub`, at the owner's view), so the memory's string read answers `xs`
(`readCStr_go_of_loads`, `readCStr_of_own`). `Libc.cStr` reads it, runs the effect check, and reads
it again under the check's mask: with a check that lets the read pass unchanged (`StG.passesPtr`,
`checkEffect_passesPtr_run`), its run answers `xs` and keeps the state (`run_cStr_own`), so any
owned frame and any fact on the state cross it (`ltripleL_cStr_own`). `StG.passesPtr` is stricter
than what `checkEffect` decides: it excludes an activation that restricts the read to its own
writes (`memory(write)`, `argmem: write`, a `writeonly` parameter, on a block it does not exempt),
where the check lets the read through with poison bytes.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- The bytes a C string `xs` reads as (`Mem.readCStr`'s answer). -/
abbrev cBytes (xs : List (BitVec 8)) : List UInt8 := xs.map fun b => b.toNat.toUInt8

/-- **The string read, byte by byte**: where the loads of byte `i ≤ |xs|` from `q` answer the
string's byte and the terminator after it, the read from byte `i` answers the rest of `xs`. -/
theorem readCStr_go_of_loads (m : Mem) (q : Ptr) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hl : ∀ i ≤ xs.length,
      m.load (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8)))) :
    ∀ (fuel i : Nat) (acc : Array UInt8) (left : Nat), i ≤ xs.length → xs.length < left →
      xs.length + 1 ≤ i + fuel →
      Mem.readCStr.go m q left fuel i acc = .ok (acc.toList ++ cBytes (xs.drop i))
  | 0, i, _, _, hi, _, hf => absurd hf (by omega)
  | fuel + 1, i, acc, left, hi, hleft, hf => by
    unfold Mem.readCStr.go
    simp only [show ¬(left ≤ i) from by omega, ↓reduceIte,
      show ({ q with off := q.off + BitVec.ofNat 64 i } : Ptr) = q.add i from rfl,
      Mem.loadU_of_load_int (hl i hi)]
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · have hb : (xs ++ [0#8]).getD i 0#8 = xs[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
          Option.getD_some]
      have hne : xs[i] ≠ 0#8 := hnz _ (List.getElem_mem hlt)
      have hne' : ¬ (xs[i] = 0) := hne
      simp only [hb, bind, Except.bind, hne', ↓reduceIte]
      rw [readCStr_go_of_loads m q xs hnz hl fuel (i + 1) _ left (by omega) hleft (by omega)]
      simp only [cBytes, List.drop_eq_getElem_cons hlt, List.map_cons, Array.toList_push,
        List.append_assoc, List.singleton_append]
    · have he : i = xs.length := by omega
      subst he
      have hb : (xs ++ [0#8]).getD xs.length 0#8 = 0#8 := by simp
      simp only [hb, bind, Except.bind, List.drop_length, List.map_nil, List.append_nil]
      rfl

/-- **The C string at `q`, read with a bound past it**, from its owner: the bytes `xs` (no zero
byte) and the terminator owned at any permission, in a readable range (`RangeOK`), make the
memory's string read answer `xs`, with no bound or a bound above `|xs|` (`strncpy`'s read of a
source shorter than `n`). -/
theorem readCStr_of_own_max {m : Mem} {b c : MemInst.LRes} (hwf : m.Wf) {q : Ptr} {π : Perm}
    {xs : List (BitVec 8)} (hnz : ∀ x ∈ xs, x ≠ 0#8) (hG : RangeOK (globOf m) q (xs.length + 1))
    (hj : InView c b m) (hb : ownBytes q π (xs ++ [0#8]) b) (mx : Option Nat)
    (hmx : ∀ n, mx = some n → xs.length < n) :
    m.readCStr (.val q) mx = .ok (cBytes xs) := by
  have hlen : (xs ++ [0#8]).length = xs.length + 1 := by simp
  have hlenB : (intBytes 8 (xs ++ [0#8])).length = (xs ++ [0#8]).length := by
    rw [length_intBytes, show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one]
  have hi : infoOf m q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  have hnw : q.off.toNat + (xs ++ [0#8]).length < 2 ^ 64 := by rw [hlen]; exact hG.2
  have hl : ∀ i ≤ xs.length,
      m.load (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8))) := by
    intro i hi'
    have hlt : i < (xs ++ [0#8]).length := by rw [hlen]; omega
    have ho : (q.add i).off.toNat = q.off.toNat + i := Ptr.add_off_toNat q (by omega)
    have hd : i + (Ty.int 8).storeSize ≤ (intBytes 8 (xs ++ [0#8])).length := by
      rw [hlenB]; exact hlt
    have hans : ∀ g, loadAns g (.int 8) (q.add i) (arrCells q (intBytes 8 (xs ++ [0#8]))) .alive =
        .int 8 (.val ((xs ++ [0#8]).getD i 0#8)) := fun g => by
      have := loadAns_arr g (t := .int 8) (q := q) (bs := intBytes 8 (xs ++ [0#8]))
        (d := i * (Ty.int 8).storeSize) (v := .int 8 (.val ((xs ++ [0#8])[i]'hlt))) (by decide)
        (by simp [Ty.admits]) (by simpa using hd) (by rw [hlenB]; exact hnw)
        (by simpa using take_drop_intBytes (xs ++ [0#8]) hlt)
      simp only [show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hL := load_localG_sub (.int 8) (q.add i) 1 (by decide)
      (cellsIn q.blk q.off.toNat (intBytes 8 (xs ++ [0#8])).length)
      (fun l ⟨h1, h2, h3⟩ => ⟨h1, by rw [ho] at h2; omega, by
        rw [ho] at h3; show l.2 < _; rw [hlenB]; exact Nat.lt_of_lt_of_le h3 (by
          show q.off.toNat + i + 1 ≤ _; omega)⟩)
      π π (arrCells q (intBytes 8 (xs ++ [0#8]))) .alive (by decide)
    obtain ⟨v, m', hrun, ⟨-, hv⟩, -⟩ := hL.run_ok hwf
      ⟨hG.accessOK_byte (by omega), LoadOK.of_int_val (hans _)⟩ hj hb
    have hrun' : MemModel.run (μ := Mem) (Op.load {} (.int 8) (.val (q.add i)) 1) m =
        withMem m (m.loadU (.int 8) (.val (q.add i)) 1) := rfl
    rw [hrun'] at hrun
    apply Mem.load_of_loadU
    revert hrun
    cases hld : m.loadU (.int 8) (.val (q.add i)) 1 with
    | error e => intro h; cases h
    | ok v' =>
      intro h
      simp only [withMem, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [hv, hans]
  obtain ⟨k, hk, hkl, hck⟩ := check_of_guard (hG.accessOK_byte (i := 0) (by omega))
    hi (by decide) (fun h => nomatch h)
  have hq0 : q.add 0 = q := by simp [Ptr.add]
  rw [hq0] at hck hk
  have hsz : q.off.toNat + (xs.length + 1) ≤ k.size := by
    obtain ⟨-, kg, hkg, -, -, hs, -⟩ := hG.1
    simp only [globOf, Array.getElem?_map] at hkg
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hkg
    have : k' = k := Option.some.inj ((show m.meta? q.blk = some k' from hk').symm.trans hk)
    subst this
    exact hs
  have hleft : xs.length < mx.getD (k.size + 1) := by
    cases mx with
    | none => simp only [Option.getD_none]; omega
    | some n => exact hmx n rfl
  unfold Mem.readCStr
  simp only [Mem.deref, bind, Except.bind, hck, hkl, hk, Option.map_some, Option.getD_some,
    reduceCtorEq, Mem.hiddenAt_of_check_ok hck, Bool.false_eq_true, ↓reduceIte]
  rw [readCStr_go_of_loads m q xs hnz hl _ 0 #[] _ (by omega) hleft (by omega)]
  simp

/-- **The C string at `q`**, from its owner: the bytes `xs` (no zero byte) and the terminator
owned at any permission, in a readable range (`RangeOK`), make the memory's string read answer
`xs`. -/
theorem readCStr_of_own {m : Mem} {b c : MemInst.LRes} (hwf : m.Wf) {q : Ptr} {π : Perm}
    {xs : List (BitVec 8)} (hnz : ∀ x ∈ xs, x ≠ 0#8) (hG : RangeOK (globOf m) q (xs.length + 1))
    (hj : InView c b m) (hb : ownBytes q π (xs ++ [0#8]) b) :
    m.readCStr (.val q) none = .ok (cBytes xs) :=
  readCStr_of_own_max hwf hnz hG hj hb none (fun _ h => nomatch h)


/-- **`Libc.cStr` on a string the memory holds**, under an effect check that lets the read pass
(`StG.passesPtr`): the string's bytes, the state unchanged, no event. -/
theorem run_cStr_own {q : Ptr} {o : Orc} {s : St} {bs : List UInt8}
    (hr : s.mem.readCStr (.val q) none = .ok bs) (hp : s.passesPtr q false = true) :
    (Libc.cStr (.val q) none : M (List UInt8)).run o s = .ret [] (.ok bs, s) := by
  unfold Libc.cStr
  have h1 : (LHeap.access w (.readCStr (.val q) none []) : M (List UInt8)).run o s =
      .ret [] (.ok bs, s) := by
    rw [access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]
  rw [run_bind_ok h1, T.prepend_nil]
  simp only [Libc.cStrBytes, Option.any_none, Bool.false_eq_true, ↓reduceIte]
  simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, ↓reduceIte]
  rw [run_bind_ok (checkEffect_passesPtr_run _ false o s hp), T.prepend_nil,
    access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]

/-- **A built-in's read of the C string at `q`, over its owner** (`Libc.cStr`): from a fact `Φ` on
the state that makes the string's range readable (`RangeOK`) and lets the read pass the effect
check (`StG.passesPtr`: the activations' `memory(...)`, the caller's among them), with the bytes
`xs` (no zero byte) and the terminator owned at any permission `π`, the read answers `xs`; the
state, the string and any framed `F` are kept; no error. -/
theorem ltripleL_cStr_own (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → RangeOK (globOf s.mem) q (xs.length + 1) ∧ s.passesPtr q false = true)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (Libc.cStr (.val q) none : M (List UInt8))
      (fun _ s _ r => Φ s ∧ (ownBytes q π (xs ++ [0#8]) ∗ F) r)
      (fun v _ s _ r => (v = cBytes xs ∧ Φ s) ∧ (ownBytes q π (xs ++ [0#8]) ∗ F) r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦs, hOF⟩ => ?_⟩
  obtain ⟨a, f, haf, ha, hf⟩ := hOF
  obtain ⟨c', hc'⟩ := ViewPart.of_join haf (ViewPart.split hr hj.viewPart).2
  have hrd := readCStr_of_own hwf hnz (hΦ s hΦs).1 hc' ha
  rw [wp_eq, run_cStr_own hrd (hΦ s hΦs).2]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, ⟨rfl, hΦs⟩, a, f, haf, ha, hf⟩

/-! ## The `captures` bar on an owned string

`strlen` computes its result from the bytes' values, so it applies the `captures` bar to the bytes
it read (`Libc.barCheck`): one `[n x i8]` load with the pairs a live `captures` keeps private. Owned
integer bytes are data bits, no fragment of a pointer: the load passes and changes nothing. -/

/-- A byte that is not data bits: a pointer fragment or an unspecified byte. -/
def notBits : Byte → Bool
  | .bits .. => false
  | _ => true

/-- The bytes `Bytes.ofRaw` makes are data bits. -/
theorem ofRaw_bits : ∀ (k v pm : Nat), ∀ b ∈ Bytes.ofRaw k v pm, notBits b = false
  | 0, _, _, b, hb => by simp [Bytes.ofRaw] at hb
  | k + 1, v, pm, b, hb => by
    simp only [Bytes.ofRaw, List.mem_cons] at hb
    rcases hb with rfl | hb
    · rfl
    · exact ofRaw_bits k _ _ b hb

/-- The bytes of an integer array are data bits. -/
theorem intBytes_bits (w : Nat) (xs : List (BitVec w)) :
    ∀ b ∈ intBytes w xs, notBits b = false := by
  intro b hb
  simp only [intBytes, List.mem_flatten, List.mem_map] at hb
  obtain ⟨_, ⟨x, -, rfl⟩, hb⟩ := hb
  simp only [encode, ↓reduceIte, PVal.encode] at hb
  exact ofRaw_bits _ _ _ b hb

theorem allBits_of_notBits {bs : List Byte} (h : ∀ b ∈ bs, notBits b = false) :
    Bytes.AllBits bs := by
  intro b hb
  have hn := h b hb
  cases b <;> first | exact ⟨_, _, rfl⟩ | simp [notBits] at hn

/-- **The `captures` bar on a string the memory holds as owned integers** (`Libc.barCheck`): the
bytes are no fragment of a pointer (`NoArgFrag.intBytes`), so the bar's load reads them as
`Mem.loadU` does (`intReadOK_of_ownArr`), and data bytes need no refusal
(`Fixed.loadRefusal_of_allBits`): the state unchanged, no event. -/
theorem run_barCheck_own {q : Ptr} {π : Perm} {xs : List (BitVec 8)} {o : Orc} {s : St}
    (hG : RangeOK (globOf s.mem) q (xs.length + 1))
    (ho : own (ownBytes q π (xs ++ [0#8])) s.mem) :
    (Libc.barCheck (.val q) (xs.length + 1) : M Unit).run o s = .ret [] (.ok (), s) := by
  have hlen : (intBytes 8 (xs ++ [0#8])).length = xs.length + 1 := by
    rw [length_intBytes]; simp
  have hst : (Ty.arr (xs.length + 1) (.int 8)).storeSize = xs.length + 1 := by
    rw [Ty.storeSize_arr, show (Ty.int 8).allocSize = 1 from rfl, Nat.mul_one]
  have ht : (Ty.arr (xs.length + 1) (.int 8)).storable = true := by simp [Ty.storable]
  have hI : IntReadOK s (.arr (xs.length + 1) (.int 8)) (.val q) 1 := by
    have h := intReadOK_of_ownArr (t := .arr (xs.length + 1) (.int 8)) (d := 0) (a := 1) ho
      (by rw [hst, hlen]; omega) (by rw [hlen]; exact hG.2) (NoArgFrag.intBytes 8 _)
    rwa [Ptr.add_zero] at h
  obtain ⟨b, c, hj, hb⟩ := ho
  have hi : infoOf s.mem q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨k, -, hkl, hck⟩ := check_of_guard (m := s.mem)
    (n := (Ty.arr (xs.length + 1) (.int 8)).storeSize) (a := 1) (acc := .read)
    (by rw [hst]; exact hG.1) hi rfl (fun h => nomatch h)
  have hc : ∀ l, cellsIn q.blk q.off.toNat (Ty.arr (xs.length + 1) (.int 8)).storeSize l →
      cellOf s.mem l = some (arrCells q (intBytes 8 (xs ++ [0#8])) l) := fun l hl =>
    Res.cell_of_join hj (hb.1 l (by rw [hst] at hl; rw [hlen]; exact hl))
  have hr : Fixed.loadRefusal s.mem.fixedOf (.arr (xs.length + 1) (.int 8))
      (s.mem.bytesOf k q (Ty.arr (xs.length + 1) (.int 8)).storeSize) = none := by
    rw [bytesOf_eq_readOwned hkl hc]
    exact Fixed.loadRefusal_of_allBits (allBits_of_notBits (readOwned_all rfl
      (fun _ _ b hb => arrCells_all (intBytes_bits 8 _) _ b hb)))
  have hU : s.mem.loadUB s.addrBarSet (.arr (xs.length + 1) (.int 8)) (.val q) 1 =
      s.mem.load (.arr (xs.length + 1) (.int 8)) (.val q) 1 := by
    rw [hI, Mem.loadU_eq_load ht hck hr]
  rw [Mem.load_eq ht hck] at hU
  obtain ⟨v, hv⟩ : ∃ v, s.mem.loadUB s.addrBarSet (.arr (xs.length + 1) (.int 8)) (.val q) 1 =
      .ok v := ⟨_, hU⟩
  have h1 : (LHeap.access w (.load {} (.arr (xs.length + 1) (.int 8)) (.val q) 1 [] none
      s.addrBarSet) : M Val).run o s = .ret [] (.ok v, s) := by
    rw [access_mem, memAccess_loadB, run_memRead, Mem.maskUnread_nil,
      show ∀ (m : Mem) bar t p a, m.loadViaUB bar {} t p a = m.loadUB bar t p a from
        fun _ _ _ _ _ => rfl, hv]
  unfold Libc.barCheck
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  rw [M.run_get_bind, run_bind_ok h1, T.prepend_nil]
  rfl

/-- **The `captures` bar on the string of `ltripleL_cStr_own`** (`run_barCheck_own`): from a fact
`Φ` on the state that makes the string's range readable, with the bytes `xs` and the terminator
owned at any permission `π`, the bar passes; the state, the string and any framed `F` are kept. -/
theorem ltripleL_barCheck_own (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → RangeOK (globOf s.mem) q (xs.length + 1))
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (Libc.barCheck (.val q) (xs.length + 1) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownBytes q π (xs ++ [0#8]) ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownBytes q π (xs ++ [0#8]) ∗ F) r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦs, hOF⟩ => ?_⟩
  obtain ⟨a, f, haf, ha, hf⟩ := hOF
  obtain ⟨c', hc'⟩ := ViewPart.of_join haf (ViewPart.split hr hj.viewPart).2
  rw [wp_eq, run_barCheck_own (hΦ s hΦs) ⟨a, c', hc', ha⟩]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦs, a, f, haf, ha, hf⟩


/-- The block of a readable range exists. -/
theorem RangeOK.meta_isSome {m : Mem} {q : Ptr} {n : Nat} (h : RangeOK (globOf m) q n) :
    (m.meta? q.blk).isSome = true := by
  obtain ⟨⟨-, kg, hkg, -⟩, -⟩ := h
  simp only [globOf, Array.getElem?_map] at hkg
  obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp hkg
  exact Option.isSome_iff_exists.mpr ⟨k, hk⟩


/-- **A call-site pointer check with `dereferenceable(n)`** (`PtrArgsOK`, the VC the walk leaves at
an argument such as Clang's `noundef nonnull dereferenceable(1)`), from a readable range of at
least `n` bytes (`RangeOK`), the block alive, and a nonzero address: no `align` asked. -/
theorem ptrArgsOK_of_range {m : Mem} {as : List ParamAttrs} {q : Ptr} {L : Nat} {ad : BitVec 64}
    (hal : as.filterMap (·.align) = []) (hn : ParamAttrs.derefNeed as ≤ L)
    (hr : RangeOK (globOf m) q L) (hlv : ∃ k, m.meta? q.blk = some k ∧ k.live = .alive)
    (had : m.addrOf q = some ad) (h0 : ad ≠ 0) : PtrArgsOK m as q := by
  by_cases hz : ParamAttrs.derefNeed as = 0
  · exact PtrArgsOK.of_addr hal hz had h0
  · obtain ⟨k, hk, hkl⟩ := hlv
    have hG := hr.accessOK (d := 0) (sz := ParamAttrs.derefNeed as) (a := 1) (by omega)
      (fun _ _ => Nat.mod_one _) (Nat.mod_one _)
    have hq0 : q.add 0 = q := by simp [Ptr.add]
    rw [hq0] at hG
    have hi : infoOf m q.blk = some .alive := by simp [infoOf, hk, hkl]
    obtain ⟨k', -, -, hck⟩ := check_of_guard hG hi (by decide) (fun h => nomatch h)
    exact PtrArgsOK.of_check hal rfl had h0 (fun _ h => by cases h) hck


/-- The block of owned bytes is alive. -/
theorem ownBytes_alive {m : Mem} {b c : MemInst.LRes} {q : Ptr} {π : Perm} {ys : List (BitVec 8)}
    (hj : InView c b m) (hb : ownBytes q π ys b) :
    ∃ k, m.meta? q.blk = some k ∧ k.live = .alive := by
  have hi : infoOf m q.blk = some .alive := Res.info_of_join hj hb.2.2.1
  cases hk : m.meta? q.blk with
  | none => simp [infoOf, hk] at hi
  | some k => exact ⟨k, rfl, by simpa [infoOf, hk] using hi⟩

/-- **A fact the owned memory gives, added to the precondition**: a fact `φ` on the state that
holds wherever the owned part `F` is in the view of an invariant memory (a block alive, an
address) may be assumed. -/
theorem ltripleL_fact_of_own {α : Type} {x : M α} {A : St → Prop} {F : LProp}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (φ : St → Prop) (hφ : ∀ s c b, s.mem.Wf → InView c b s.mem → F b → A s → φ s)
    (h : LTriple stL x (fun _ s _ r => (A s ∧ φ s) ∧ F r) Q QE D) :
    LTriple stL x (fun _ s _ r => A s ∧ F r) Q QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hA, hF⟩ => ?_⟩
  obtain ⟨c', hc'⟩ := (ViewPart.split hr hj.viewPart).2
  exact (h R).le_wp o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, ⟨hA, hφ s c' r₂ hwf hc' hF hA⟩, hF⟩

/-- A readable range stays readable in a memory with the same blocks. -/
theorem RangeOK.of_blocks {m m' : Mem} {q : Ptr} {n : Nat} (h : RangeOK (globOf m) q n)
    (hb : m'.blocks = m.blocks) : RangeOK (globOf m') q n := by
  have hg : (globOf m').blocks = (globOf m).blocks := by simp only [globOf, hb]
  obtain ⟨⟨h0, k, hk, rest⟩, hn⟩ := h
  exact ⟨⟨h0, k, by rw [hg]; exact hk, rest⟩, hn⟩

end

/-! ## The readers' shared steps -/

section
variable {w : Who}

/-- `Libc.derefFirst` on two pointers with provenance: nothing (neither refusal arises). -/
theorem derefFirst_val (p q : Ptr) (na nb : Nat) :
    (Libc.derefFirst (.ptr (.val p)) (.ptr (.val q)) na nb : M Unit) = pure () := by
  simp only [Libc.derefFirst, Val.asPtr_ptr, pure_bind, Mem.deref]

/-- `Libc.readStr` on a pointer with provenance: `Libc.cStr`'s read, and the pointer. -/
theorem readStr_val (q : Ptr) :
    (Libc.readStr (.ptr (.val q)) : M (Ptr × List UInt8)) =
      (Libc.cStr (.val q) none >>= fun bs => pure (q, bs)) := by
  simp [Libc.readStr, Mem.deref]

/-- **A reader's read of the C string at `q` to its NUL, over its owner** (`Libc.readStr`,
`ltripleL_cStr_own`): the pointer and the string's bytes; the state, the string and any framed `F`
are kept; no error. -/
theorem ltripleL_readStr_own (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → RangeOK (globOf s.mem) q (xs.length + 1) ∧ s.passesPtr q false = true)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (Libc.readStr (.ptr (.val q)) : M (Ptr × List UInt8))
      (fun _ s _ r => Φ s ∧ (ownBytes q π (xs ++ [0#8]) ∗ F) r)
      (fun v _ s _ r => (v = (q, cBytes xs) ∧ Φ s) ∧ (ownBytes q π (xs ++ [0#8]) ∗ F) r) QE D := by
  rw [readStr_val]
  exact LTriple.bind (ltripleL_cStr_own q π xs hnz Φ hΦ F QE D) fun _ =>
    LTriple.ret fun _ _ _ _ ⟨⟨hv, hs⟩, hr⟩ => ⟨⟨by rw [hv], hs⟩, hr⟩

/-- **The environment's choice** (`chooseEnv`: a comparison's value), as a local triple: some
answer, the oracle counters advanced (`MemTicksOnly` of the state `t` it started from), the
memory unchanged; any owned frame passes; no error. -/
theorem ltripleL_chooseEnv (t : St) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (chooseEnv : M Nat) (fun _ s _ r => MemTicksOnly t s ∧ F r)
      (fun _ _ s _ r => MemTicksOnly t s ∧ F r) QE D :=
  ltripleL_of_run (fun s => MemTicksOnly t s) (fun _ s => MemTicksOnly t s)
    (fun o s hs => by
      obtain ⟨a, t', h⟩ := OnlyTicks.chooseEnv o s
      refine ⟨a, _, h, rfl, ?_⟩
      unfold MemTicksOnly at hs ⊢
      rw [← hs]; rfl) F QE D

end

/-! ## A comparison's sign -/

/-- **A comparison's result of the sign of `o`** (L01: C17 7.24.4p1 fixes only the sign): an
`int` that is negative, zero or positive as `o` is `lt`, `eq` or `gt`. Which one is the
environment's choice (`Libc.cmpVal`). -/
def CmpSign (o : Ordering) (w : Val) : Prop :=
  ∃ x : BitVec 32, w = .int 32 (.val x) ∧
    match o with
    | .lt => x.toInt < 0
    | .eq => x = 0
    | .gt => 0 < x.toInt

/-- Every result the environment may choose has the comparison's sign. -/
theorem cmpSign_cmpVal (o : Ordering) (k : Nat) : CmpSign o (Libc.cmpVal o k) := by
  cases o with
  | lt =>
    refine ⟨_, rfl, ?_⟩
    simp only [BitVec.toInt_ofInt, Int.bmod]
    split <;> omega
  | eq => exact ⟨_, rfl, rfl⟩
  | gt =>
    refine ⟨_, rfl, ?_⟩
    show 0 < (BitVec.ofNat 32 (k % (2 ^ 31 - 1) + 1)).toInt
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    split <;> omega

/-- A result of the comparison's sign is `0` exactly when the two compare equal. -/
theorem CmpSign.eq_zero_iff {o : Ordering} {w : Val} (h : CmpSign o w) :
    w = .int 32 (.val 0) ↔ o = .eq := by
  obtain ⟨x, rfl, hx⟩ := h
  cases o with
  | lt => exact ⟨fun h => by cases h; simp at hx, fun h => by cases h⟩
  | eq => exact ⟨fun _ => rfl, fun _ => by rw [show x = 0 from hx]⟩
  | gt => exact ⟨fun h => by cases h; simp at hx, fun h => by cases h⟩

section
variable [Who]

/-- **What a built-in's read of the C string `q` of `n` bytes before its terminator asks of the
state**: the range readable (`RangeOK`), and the read let through unchanged by every live
activation (`StG.passesPtr`), the caller's `memory(...)` among them: a
built-in's accesses count as the caller's (docs: attributes and operand bundles, "The effect
check"). `StG.passesPtr` is stricter than `checkEffect`: it excludes a caller stack with an
activation that restricts the read to its own writes (`memory(write)`, `argmem: write`, `writeonly`,
on a block it does not exempt), where the check lets the read through, the bytes not yet written
read as poison. -/
def CStrOK (q : Ptr) (n : Nat) (s : St) : Prop :=
  RangeOK (globOf s.mem) q (n + 1) ∧ s.passesPtr q false = true

end

section
variable {w : Who}

/-- **`strlen`, called**, over owned memory, total: for a declaration of the module that is the
built-in `strlen` (`hd`, `hf`), whose static checks pass at the call site (`callOK`, the argument's
declared attributes `ptrParamOK`, the built-in's own `memory(...)` letting a read pass,
`envPasses`; all decided on the literal module), from a caller state `s₀` where the string `q` of
the bytes `xs` (no zero byte) and its terminator is readable and its read let through unchanged by
every live activation (`CStrOK`: stricter than `checkEffect`, it excludes an activation restricting
the read to its own writes), the bytes owned at any permission, the call returns `|xs|` and leaves
the state as it was; no UB, no divergence. Any other owned memory passes the call (the frame
rule). -/
theorem ltripleL_call_strlen {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some .strlen) {site : FnAttrs}
    (hok : callOK .strlen dc site = true) (hpa : ptrParamOK (paramAt dc.paramAttrs 0) = true)
    (hen : envPasses (dc.attrs.meet site) false = true) (q : Ptr) (π : Perm)
    (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [.ptr (.val q)], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ CStrOK q xs.length s) ∧ ownBytes q π (xs ++ [0#8]) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧ s = s₀) ∧
        ownBytes q π (xs ++ [0#8]) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_builtin hd hf rfl
    (A := fun as _ s _ r => (as = [.ptr (.val q)] ∧ s = s₀ ∧ CStrOK q xs.length s₀) ∧
      ownBytes q π (xs ++ [0#8]) r)
    (B := fun _ v _ s _ r => (v = .int 64 (.val (BitVec.ofNat 64 xs.length)) ∧ s = s₀) ∧
      ownBytes q π (xs ++ [0#8]) r) ?_
    (fun _ _ _ _ _ _ => callOK.pending hok rfl _ _ _ _ _) (fun as => ?_) (fun as v => ?_)
  · refine ltripleL_of_run (fun s => s = s₀ ∧ CStrOK q xs.length s)
      (fun as s => as = [.ptr (.val q)] ∧ s = s₀ ∧ CStrOK q xs.length s₀)
      (fun o s ⟨hs, hc⟩ => ⟨_, s, run_prelude ?_ rfl (callOK.prelude hok _ _ _) ?_, rfl, rfl, hs,
        hs ▸ hc⟩) _ _ _
    · refine run_checkArgs_of _ _ _ _ o s fun x hx => ?_
      simp only [envOf, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact run_checkAttrs_ptrParam hpa q o s hc.1.meta_isSome
    · exact kindExcluded?_of_none _ rfl rfl
  · refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun has => ?_
    subst has
    refine ltripleL_pure_of (fun _ _ _ _ h => h.1.2.2) fun hc => ?_
    have hx : LTriple stL (Libc.exec cfg m .strlen (envOf d dc [.ptr (.val q)] tys site) dc
          [.ptr (.val q)] : M Libc.Res)
        (fun _ s _ r => s = pushEnv (envOf d dc [.ptr (.val q)] tys site) s₀ ∧
          ownBytes q π (xs ++ [0#8]) r)
        (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
          MemOnly (pushEnv (envOf d dc [.ptr (.val q)] tys site) s₀) s ∧ s.mem = s₀.mem) ∧
          ownBytes q π (xs ++ [0#8]) r)
        (fun _ _ _ _ => False) DivPost.total := by
      have he : (Libc.exec cfg m .strlen (envOf d dc [.ptr (.val q)] tys site) dc [.ptr (.val q)] :
          M Libc.Res) = (Libc.cStr (.val q) none >>= fun bs =>
            Libc.barCheck (.val q) (bs.length + 1) >>= fun _ =>
            pure (.ret (.int 64 (.val (BitVec.ofNat 64 bs.length))))) := by
        simp [Libc.exec, Libc.execString]
      rw [he]
      refine LTriple.bind (Q := fun bs _ s _ r => (bs = cBytes xs ∧
          s = pushEnv (envOf d dc [.ptr (.val q)] tys site) s₀) ∧ ownBytes q π (xs ++ [0#8]) r)
        ((ltripleL_cStr_own q π xs hnz
        (fun s => s = pushEnv (envOf d dc [.ptr (.val q)] tys site) s₀) (fun s hs => by
          subst hs
          exact ⟨hc.1, passesPtr_pushEnv hc.2 hen⟩) MProp.emp _ _).conseq
        (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_emp]; exact hr⟩)
        (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, by rw [MProp.sep_emp] at hr; exact hr⟩)
        (fun _ _ _ _ h => h)) fun bs => ?_
      refine ltripleL_pure_of (fun _ _ _ _ h => h.1.1) fun hbs => ?_
      subst hbs
      rw [show (cBytes xs).length = xs.length by simp [cBytes]]
      -- The NUL scan's `captures` bar passes on the owned bytes (`ltripleL_barCheck_own`).
      refine LTriple.bind (Q := fun _ _ s _ r =>
          (s = pushEnv (envOf d dc [.ptr (.val q)] tys site) s₀) ∧ ownBytes q π (xs ++ [0#8]) r)
        ((ltripleL_barCheck_own q π xs
        (fun s => s = pushEnv (envOf d dc [.ptr (.val q)] tys site) s₀) (fun s hs => by
          subst hs
          exact hc.1) MProp.emp _ _).conseq
        (fun _ _ _ _ ⟨⟨_, hs⟩, hr⟩ => ⟨hs, by rw [MProp.sep_emp]; exact hr⟩)
        (fun _ _ _ _ _ ⟨hs, hr⟩ => ⟨hs, by rw [MProp.sep_emp] at hr; exact hr⟩)
        (fun _ _ _ _ h => h)) fun _ => ?_
      refine LTriple.ret fun _ s _ _ ⟨hs, hr⟩ => ⟨⟨?_, ?_, ?_⟩, hr⟩
      · rfl
      · subst hs; exact MemOnly.refl _
      · subst hs; rfl
    refine (ltripleL_withLimits _ _ _ s₀
      (B := fun v => v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))))
      (C := fun mm => mm = s₀.mem) hx fun v hv => by subst hv; rfl).conseq
      (fun _ _ _ _ ⟨⟨_, hs, _⟩, hr⟩ => ⟨hs, hr⟩)
      (fun v _ s _ _ ⟨⟨hv, hM, hm⟩, hr⟩ => Or.inl ⟨_, hv, ⟨rfl, hM.eq hm⟩, hr⟩) (fun _ _ _ _ h => h)
  · exact ltripleL_of_run (fun s => v = .int 64 (.val (BitVec.ofNat 64 xs.length)) ∧ s = s₀)
      (fun v' s => Ret.ret v' = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧ s = s₀)
      (fun o s ⟨hv, hs⟩ => ⟨v, s, run_builtinResult (callOK.result hok _ _ _), rfl, by rw [hv], hs⟩)
      _ _ _

end

end LLVM2Lean.IR.Own
