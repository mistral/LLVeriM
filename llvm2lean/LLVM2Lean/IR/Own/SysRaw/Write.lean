import LLVM2Lean.IR.Own.SysRaw

/-!
# `write` to an outside stream through the raw entry

The contract of `write` (system call 1) through the raw entry (`Intrinsic.syscall`), on a
descriptor whose description is an outside stream, through the pair of the memory and the OS state
(`stOsL`): `ltripleO_raw_write`. The call's two sections run within the caller's step
(`Sys.rawWhole`), as the POSIX entry's run in two steps (`IR/Own/Sys/Write.lean`):

* **The lookup** copies nothing (`Sys.quietSection`), so it is the POSIX entry's section
  (`run_quietSection_lookup_write`, as `run_lookup_write`): it reads the table's sharers and
  the slot and goes on with the operation on the slot's description, the state unchanged.
* **The operation** (`run_operate_write_raw`) copies the caller's bytes in through the address word
  (`Sys.rawCopyIn`, `run_rawCopyIn_own`: the word resolved by exposure to owned bytes, the read
  checked against the activations as `llvm.memcpy`'s), draws the environment's answer, emits the
  output event and sets the description to itself; then the result as the kernel's register: the
  count, or the error number negated. No `errno`.
* **The resources** are those of the POSIX contract, but `errno`: the table and the description's
  cell at fractions, the buffer's bytes, all given back exactly as owned (`rawWriteRes`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst
open scoped FVM.Memory.Product

section Runs
variable {w : Who}

/-- **The bytes of an owned `[n x i8]` load**, as the raw entry reads them (`Sys.rawBytesOf`). -/
theorem rawBytesOf_ints (xs : List (BitVec 8)) :
    Sys.rawBytesOf (.agg (xs.map fun x => .int 8 (.val x))) = some (cBytes xs) :=
  bytesOfVal_ints xs

/-- **The raw entry's copy-in of owned bytes** (`Sys.rawCopyIn`, `copy_from_user`): the address
word resolves to `q` (`RawResolves`), whose first `k ≠ 0` of the owned bytes `xs` the live
activations let a read through (`hp`), within the interpreter's cap; they answer `cBytes (xs.take
k)`, the state unchanged, no event. -/
theorem run_rawCopyIn_own {bulk : Option Nat} {s₀ t : St} {a : Nat} {q : Ptr} {π : Perm}
    {xs : List (BitVec 8)} {k : Nat} {o : Orc} (hk0 : k ≠ 0) (hk : k ≤ xs.length)
    (hres : RawResolves s₀ t a k q) (hbulk : bulk.any (· < k) = false)
    (hG : RangeOK (globOf t.mem) q xs.length) (hp : t.passesPtr q false = true)
    (ho : own (ownBytes q π xs) t.mem) :
    (Sys.rawCopyIn bulk (Sys.rawPointer s₀ a) k : M (List UInt8)).run o t =
      .ret [] (.ok (cBytes (xs.take k)), t) := by
  obtain ⟨kk, hck, hr, hload⟩ := load_ownBytes_arr ho hG hk
  have ht : (Ty.arr k (.int 8)).storable = true := by simp [Ty.storable]
  have h1 : (LHeap.access w (.load {} (.arr k (.int 8)) (.val q) 1 [] none) : M Val).run o t =
      .ret [] (.ok (.agg ((xs.take k).map fun x => .int 8 (.val x))), t) := by
    rw [access_mem, memAccess_load, run_memRead, Mem.maskUnread_nil, Mem.loadViaU_generic,
      Mem.loadU_eq_load ht hck hr, hload]
  have hptr : ((Sys.rawPointer s₀ a).asPtr : M PPtr) = pure (rawPtr s₀ a) := rfl
  unfold Sys.rawCopyIn
  simp only [hk0, ↓reduceIte, hptr, pure_bind]
  rw [run_bind_ret (run_resolveP_raw hres o),
    run_bind_ret (checkRead_run_of_polRead (polRead_of_passesPtr k hp) o)]
  simp only [hbulk, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret h1]
  simp only [poisonInits_none, pure_bind, rawBytesOf_ints]
  rfl

/-- **The lookup section of `write` at the raw entry** on a slot that names description `dd`, an
outside stream, in a table no other thread shares: the operation on `dd` next, without a
reference; the state unchanged, no event (the POSIX entry's, `run_lookup_write`). -/
theorem run_quietSection_lookup_write {cfg : SemCfg} {o : Orc} {t : St} {k dd : Nat}
    {fl : Bool} {e : OS.Description} {x : Nat} {buf : Val} {n : Nat}
    (hsl : t.os.slots.getD k .free = .open dd fl) (hsh : t.os.counterAt .tableSharers ≤ 1)
    (hdesc : t.os.descriptionAt dd = some e) (htgt : e.target = .stream x) :
    (Sys.quietSection cfg (.descriptor (.lookup k (.write buf n))) : M Sys.Ret).run o t =
      .ret [] (.ok (.next (.descriptor (.operate dd false false (.write buf n)))), t) := by
  have hsh' : ¬ (1 < t.os.counterAt .tableSharers) := Int.not_lt.mpr hsh
  have hset : t.setOs t.os = t := by cases t; rfl
  unfold Sys.quietSection OS.OSOps.run
  simp only [Sys.quietOps, Sys.rawOps, Sys.retOf, osReq_mem, osReqPlain, OS.Linux.Table.spec,
    OS.Spec.select, OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
    OS.Linux.Descriptor.lookup, OS.OSOps.lockAll, OS.OSOps.peekAll, OS.OSOps.unlockAll,
    OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M, List.mapM_cons, List.mapM_nil,
    M.run_modify_bind, bind_assoc, pure_bind, ite_true, M.run_get_bind, OS.State.wordValue,
    OS.State.slotAt, hsl, hsh', ite_false, OS.slotDescription_succ, OS.Linux.Descriptor.found,
    hdesc, htgt, OS.Linux.Descriptor.atomicPosition, Bool.and_false, Bool.false_eq_true,
    Sys.answer, OS.give, OS.Spec.writes, OS.State.bumpAll, List.map_nil, List.reverse_nil,
    List.foldl_nil, OS.Outcome.mapResult, OS.Linux.Next.map, List.append_nil, hset,
    SemM.run_pure]

/-- **The operation of `write` at the raw entry**, on description `dd`, an outside stream: the
caller's bytes copied in (`hread`), the environment's answer drawn; the call returns a count of at
most `n` bytes, or an error. Only the OS state and the oracle counters change; the OS state is the
one it was, or the one with `dd`'s description set to itself (`run_operate_write`). -/
theorem run_operate_write_raw {cfg : SemCfg} {o : Orc} {t : St} {dd x n : Nat}
    {e : OS.Description} {buf : Val} {bs : List UInt8}
    (hdesc : t.os.descriptionAt dd = some e) (htgt : e.target = .stream x)
    (hplan : OS.Linux.ReadWrite.writePlan n (some e) =
      .ask (.output x (OS.Linux.ReadWrite.moved n)))
    (hoff : e.offset = none)
    (hread : (Sys.rawCopyIn cfg.bulkLimit buf (OS.Linux.ReadWrite.moved n) :
      M (List UInt8)).run o t = .ret [] (.ok bs, t)) (hsrc : cfg.osSource = .oracle) :
    ∃ (r : OS.Result) (evs : List Event) (t' : St),
      (Sys.rawSection cfg (.descriptor (.operate dd false false (.write buf n))) :
        M Sys.Ret).run o t = .ret evs (.ok (.done r), t') ∧
      (t'.setOs t.os).setTicks t.ticks = t ∧
      (t'.os = t.os ∨ t'.os = t.os.setDescription dd e) ∧
      ((∃ k : Nat, k ≤ n ∧ r = .value k) ∨ ∃ er, r = .error er) := by
  obtain ⟨c, tk, hce⟩ := OnlyTicks.chooseEnv o t
  have h0 : (chooseEnvs 0 : M (List Nat)) = pure [] := rfl
  have hto : (t.setTicks tk).os = t.os := rfl
  have hmn : OS.Linux.ReadWrite.moved n ≤ n := Nat.min_le_left _ _
  unfold Sys.rawSection OS.OSOps.run
  by_cases hc : c % 2 = 1
  all_goals
    simp only [Sys.rawOps, Sys.retOf, osReq_mem, osReqPlain, OS.Linux.Table.spec,
      OS.Spec.select, OS.Linux.Table.sectionOf, OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf,
      OS.Linux.Descriptor.operate, OS.Linux.DescriptorCall.operation,
      OS.Linux.DescriptorCall.body, OS.Linux.ReadWrite.write, OS.OSOps.lockAll,
      OS.OSOps.peekAll, OS.OSOps.unlockAll, OS.OSOps.putAll, OS.OSOps.emitAll, forM_nil_M,
      List.mapM_nil, M.run_modify_bind, bind_assoc, pure_bind, ite_true, M.run_get_bind, hdesc,
      hplan, ite_false, Sys.answer, Sys.src, hsrc, Sys.draw, Bool.false_eq_true,
      List.append_nil,
      run_bind_ok hread, T.prepend_nil, OS.Linux.ReadWrite.Plan.question, run_bind_ok hce, h0,
      Sys.need, Sys.answerOf, hc, hto, OS.Spec.writes, OS.State.bumpAll, OS.give,
      OS.Outcome.mapResult, OS.Linux.Descriptor.afterOperation, OS.Linux.Next.map,
      OS.Linux.ReadWrite.streamEvents, htgt, List.map_nil, List.reverse_nil, List.foldl_nil,
      advance_of_offset hoff]
  · exact ⟨_, _, _, rfl, by cases t; rfl, Or.inl rfl, Or.inr ⟨_, rfl⟩⟩
  · exact ⟨_, [Sys.event (.output x (List.take (min (Sys.taken (OS.Linux.ReadWrite.moved n) c)
      (OS.Linux.ReadWrite.moved n)) bs))], _, rfl, by cases t; rfl, Or.inr rfl,
      Or.inl ⟨_, Nat.le_trans (Nat.min_le_right _ _) hmn, rfl⟩⟩

/-- **The copying sections from an operation that ends the call**: its one section. -/
theorem run_rawCopying_done {cfg : SemCfg} {dd : Nat} {op : OS.Linux.DescriptorCall Val}
    {o : Orc} {t t' : St} {evs : List Event} {r : OS.Result}
    (h : (Sys.rawSection cfg (.descriptor (.operate dd false false op)) : M Sys.Ret).run o t =
      .ret evs (.ok (.done r), t')) :
    (Sys.rawCopying cfg (.descriptor (.operate dd false false op)) : M Sys.Ret).run o t =
      .ret evs (.ok (.done r), t') := by
  unfold Sys.rawCopying
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [SemM.run_bind, h, T.ret_bind]
  show T.prepend evs (T.ret [] (Except.ok (Sys.Ret.done r), t')) = _
  rw [T.prepend_ret, List.append_nil]

end Runs

/-! ## The contract -/

/-- **What a raw `write` of `n` bytes returns**: a count `k ≤ n`, or an error number negated,
as the kernel's register. -/
def RawWriteOut (n : Nat) (v : Val) : Prop :=
  (∃ k, k ≤ n ∧ v = rawReg (Sys.rawWord (.value k))) ∨
    ∃ er, v = rawReg (Sys.rawWord (.error er))

/-- **The resources of a raw `write`**: the descriptor table and the description's cell `c` at
fractions, the buffer's bytes in the memory, a frame `F`. -/
abbrev rawWriteRes (p qd : Perm) (slots : List OS.Slot) (dd : Nat) (c : OS.Contents PosixExt)
    (q : Ptr) (π : Perm) (xs : List (BitVec 8)) (F : OProp) : OProp :=
  fdTable p slots ∗ osPt (.description dd) qd c ∗ (ownBytes q π xs).inl ∗ F

/-- The registers of a raw `write` of `cnt` bytes at address word `a` to descriptor `fd`. -/
abbrev rawWriteRegs (fd a cnt : BitVec 64) : List Val :=
  rawReg 1 :: [fd, a, cnt].map rawReg

section Contract
variable {w : Who}

/-- **`write` to an outside stream through the raw entry**, with the `~{memory}` clobber: on the
main thread, in a started OS state, for a descriptor `fd` whose slot names description `dd`, an
outside stream open for writing with no offset (`hsl`, `hmode`, `htgt`, `hoff`, `hce`), the table
unshared; `cnt` bytes, `0 < cnt ≤ largestSigned`, at the address word `a`, which resolves to `q`
(`hres`) where the caller owns the bytes `xs` (any permission), readable (`hG`) and let through by
the live activations (`hpass`), within the interpreter's cap (`hbulk`): the call returns a count
`k ≤ cnt` or an error number negated (`RawWriteOut`); only the OS state and the oracle counters
change, the OS state's cells and the resources kept exactly (`rawWriteRes`); any frame `F`
passes; no error, no divergence. -/
theorem ltripleO_raw_write {n : Nat} {fty : FnTy} {cfg : SemCfg}
    {fd a cnt : BitVec 64} {s₀ : St} (hm : Sys.mainOnly w = true) (hst : s₀.os.started = true)
    {p qd : Perm} {slots : List OS.Slot} {dd : Nat} {fl : Bool} {e : OS.Description} {x : Nat}
    (hsl : slots.getD (OS.Linux.unsigned32 fd.toNat) .free = .open dd fl)
    (hmode : OS.Linux.ReadWrite.writable e.mode = true) (htgt : e.target = .stream x)
    (hoff : e.offset = none) {c : OS.Contents PosixExt} (hce : c.object = .description e)
    {q : Ptr} {π : Perm} {xs : List (BitVec 8)} (hlen : xs.length = cnt.toNat)
    (hn0 : cnt.toNat ≠ 0) (hmax : cnt.toNat ≤ OS.Linux.largestSigned)
    (hres : RawResolves s₀ s₀ a.toNat (OS.Linux.ReadWrite.moved cnt.toNat) q)
    (hG : RangeOK (globOf s₀.mem) q xs.length) (hpass : s₀.passesPtr q false = true)
    (hbulk : cfg.bulkLimit.any (· < cnt.toNat) = false) (hsrc : cfg.osSource = .oracle)
    (F : OProp) :
    LTriple stOsL (Intrinsic.exec (.syscall n true) (rawWriteRegs fd a cnt) fty cfg : M Val)
      (fun _ s _ r => s = s₀ ∧ rawWriteRes p qd slots dd c q π xs F r)
      (fun v _ s _ r => (OsTicksOnly s₀ s ∧ RawWriteOut cnt.toNat v) ∧
        rawWriteRes p qd slots dd c q π xs F r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hm0 : OS.Linux.ReadWrite.moved cnt.toNat ≠ 0 := by
    unfold OS.Linux.ReadWrite.moved OS.Linux.X86_64.MAX_RW_COUNT; omega
  have hmn : OS.Linux.ReadWrite.moved cnt.toNat ≤ cnt.toNat := Nat.min_le_left _ _
  have hbulk' : cfg.bulkLimit.any (· < OS.Linux.ReadWrite.moved cnt.toNat) = false := by
    cases hl : cfg.bulkLimit with
    | none => rfl
    | some l =>
      simp only [hl, Option.any_some, decide_eq_false_iff_not, Nat.not_lt] at hbulk ⊢
      omega
  have hplan := writePlan_stream hmode htgt hoff hn0 hmax
  refine ltripleO_of_runOwn (fun s => s = s₀)
    (fun v s => OsTicksOnly s₀ s ∧ RawWriteOut cnt.toNat v)
    (rawWriteRes p qd slots dd c q π xs F) (fun o s R hs hown => ?_) _ _
  subst hs
  obtain ⟨hslots, hsh, hdesc, hbuf⟩ := write_facts hce hown
  have hread := run_rawCopyIn_own (w := w) (bulk := cfg.bulkLimit) (o := o) hm0
    (by rw [hlen]; exact hmn) hres hbulk' hG hpass hbuf
  obtain ⟨r, evs, t', hrun, hrel, hos, hout⟩ :=
    run_operate_write_raw (cfg := cfg) hdesc htgt hplan hoff hread hsrc
  have hlk := run_quietSection_lookup_write (w := w) (cfg := cfg) (o := o) (t := s)
    (buf := Sys.rawPointer s a.toNat) (n := cnt.toNat) (by rw [hslots]; exact hsl) hsh hdesc
    htgt
  have hquiet : (Sys.rawQuiet cfg Sys.rawFuel (.descriptor
      (.lookup (OS.Linux.unsigned32 fd.toNat) (.write (Sys.rawPointer s a.toNat) cnt.toNat))) :
        M Sys.Ret).run o s =
      .ret [] (.ok (.next (.descriptor (.operate dd false false
        (.write (Sys.rawPointer s a.toNat) cnt.toNat)))), s) := by
    rw [show Sys.rawFuel = 14 + 1 + 1 from rfl, run_rawQuiet_step _ _ rfl hlk,
      run_rawQuiet_copies _ _ rfl]
  have hexec := run_exec_syscall_done (n := n) (fty := fty) (by
    rw [run_raw hm hst hsrc (run_rawDecode (mem := true) (nu := 1) (ws := [fd, a, cnt])
      (c := .descriptor (.lookup (OS.Linux.unsigned32 fd.toNat)
        (.write (Sys.rawPointer s a.toNat) cnt.toNat))) rfl rfl),
      run_rawWhole_copying _ hquiet, run_rawCopying_done hrun])
  have hst' : t'.os.started = true := by rcases hos with h | h <;> rw [h] <;> exact hst
  refine ⟨_, evs, t', hexec, (OsTicksOnly.kept ⟨hrel, hst'⟩).1, fun k => ?_, ?_,
    ⟨hrel, hst'⟩, ?_⟩
  · rcases hos with h | h <;> rw [h]
    exact contents_setDescription_self hdesc k
  · rcases hos with h | h <;> rw [h] <;> rfl
  · rcases hout with ⟨k, hk, rfl⟩ | ⟨er, rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨er, rfl⟩

end Contract

end LLVM2Lean.IR.Own
