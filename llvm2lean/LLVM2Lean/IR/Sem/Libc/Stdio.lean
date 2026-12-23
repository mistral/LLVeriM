import LLVM2Lean.IR.Sem.Libc.Base

/-!
# `<stdio.h>`'s built-ins: `puts`, `putchar`, `printf`

(docs: library functions, "Built-in C library functions")

`Libc.execStdio` runs the output functions: each writes its bytes as one `Event.out 1` event, and
the write may fail (`writeOrFail`); before it, after the call's checks and reads, the environment
may end the process or block the call for ever, unless it is `willreturn` (`outEnd?`); `printf`
formats with `Libc.format`
(`IR/Sem/Libc/Format.lean`). `Libc.exec` (`IR/Sem/Libc.lean`) dispatches to it; the rules are
listed in that file's module documentation.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

namespace Libc

/-- Run the output built-in `f` (external declaration `dc`, environment frame `e`) on the arguments
`prelude` checked. An output error sets `errno` (`errnoSet`). -/
def execStdio (cfg : SemCfg) (f : Fn) (e : EnvFrame) (dc : Decl) (args : List Val) : MG H Res := do
  match f, args with
  | .puts, [s] => do
    -- C17 7.21.7.9p3: "EOF if a write error occurs; otherwise ... a nonnegative value", which
    -- the environment chooses: the rest `j` of the answer gives `(j + 1) mod 2³¹`, so the
    -- all-zero oracle (llubi's `det`) gives llubi's `1`.
    let bs ← cStr (← liftExcept (ptrVal s))
    if let some r := ← outEnd? e then return r
    match ← writeOrFail ((bs.map byteChar).toArray.push '\n') with
    | .ok j => return .ret (.int 32 (.val (BitVec.ofNat 32 ((j + 1) % 2 ^ 31))))
    | .error _ => do errnoSet e dc (code := none); return .ret eof
  | .putchar, [c] => do
    let b := (← natArg 32 c) % 256
    if let some r := ← outEnd? e then return r
    -- C17 7.21.7.8p3 (with 7.21.7.3p3): the character written, or EOF on a write error.
    match ← writeOrFail #[Char.ofNat b] with
    | .ok _ => return .ret (.int 32 (.val (BitVec.ofNat 32 b)))
    | .error _ => do errnoSet e dc (code := none); return .ret eof
  | .printf, fmt :: rest =>
    -- `format` reads and writes the memory as a whole (`LHeap.wholeMem`).
    match LHeap.wholeMem H with
    | none => unsupported "printf: the heap is not the whole memory"
    | some _ => do
      unless e.argTys.length = args.length do
        throwIllFormed "printf: the call site's argument types are missing"
      -- The format string, then the accesses of the conversions, in order, are the caller's
      -- accesses (`cStr`, `checkEffect`): a first pass finds them,
      -- the effect check judges them (marking `initializes` bytes a `%n` writes before a later `%s`
      -- reads them), and the output is formatted from the memory after the checks. A `%s` reads
      -- every byte of its access (`cStrBytes`), so one the check finds unwritten under
      -- `memory(write)`/`writeonly`, read as poison, is UB (as `cStr`, `readCStr`).
      -- A read only a right `none` forbids (the format's, a `%s`'s) passes the check, and is UB
      -- (`noneReadWhy`) after the other UB the call decides, before any refusal (`readNone`, from
      -- the state before the reads: the rights do not change during the call).
      let s₀ ← get
      let fp ← liftExcept (ptrVal fmt)
      let fbs ← cStr fp none true
      let f := fbs.map byteChar
      let tys := e.argTys.drop 1 |>.zip rest
      let (out₀, _, accs) ← liftExcept (format (← getMem) f tys cfg.bulkLimit)
      -- Bound, not a `let`: the proof walkers then see one name, not the expression in each branch.
      let nr ← pure ((cStrNone s₀ fp fbs.length).orElse fun _ =>
        accs.findSome? fun (p, n, w) => if w then none else readNone s₀ p n)
      for (p, n, w) in accs do
        if n ≠ 0 then
          unless (← checkEffect p n w (!w)).isEmpty do ub "C string: a byte is poison"
      -- A `%n` after a conversion the semantics does not run (`deferredConv`'s `nAfter`) stores a
      -- count that is no standard's. `format` decided what does not depend on it (the format, every
      -- argument's kind, each `%n`'s target, the reads before it) and read nothing after it; the
      -- step refuses here, after the accesses' checks and the UB the call decides whatever the
      -- deferred conversions print: unless the environment ends or blocks the call (`outEnd?`),
      -- the write's answer is drawn, a write error sets `errno` (`errnoSet`), and the call
      -- returns, which `noreturn` forbids; then a read only a right `none` forbids. A term, not a
      -- `do` branch: what follows stays out of its alternatives (the proof walkers split it alone).
      let _ ← (if (deferredConv f tys cfg.bulkLimit).2 then do
          let _ ← (match ← outEnd? e with
            | some _ => pure ()
            | none => do
              let k ← chooseEnv
              errnoSet e dc (k % 2 == 1 && (!out₀.isEmpty || deferredPrints f tys cfg.bulkLimit))
                none
              if e.attrs.noreturn then ub s!"@{dc.name} returned, but is noreturn" : MG H Unit)
          let _ ← (match nr with | some w => ub w | none => pure () : MG H Unit)
          unsupported ((deferredReason f tys cfg.bulkLimit).getD
            "printf: %n after a conversion not modelled")
        else pure () : MG H Unit)
      -- The environment may end the call or keep it from returning (`outEnd?`), after the
      -- accesses' checks, before its effects (the `%n` stores, the output, `errno`); a read only a
      -- right `none` forbids is UB first.
      let stop ← outEnd? e
      let _ ← (match stop, nr with
        | some _, some w => ub w
        | _, _ => pure () : MG H Unit)
      if let some r := stop then return r
      let (out, mem, _) ← liftExcept (format (← getMem) f tys cfg.bulkLimit)
      setMem mem
      -- The conversions the semantics does not run (`deferredConv`: `%p` with provenance,
      -- `%lc`, `%ls`, `L`, `%a`, a width or precision over the bulk cap): no output event, since
      -- the bytes are no standard's, but the UB the call decides whatever they print comes first:
      -- the write's answer is drawn, a write error sets `errno` (`errnoSet`; all but `%ls` and a
      -- `%s` over the cap by its precision alone print something), and the call returns, which
      -- `noreturn` forbids; then a read only a right `none` forbids. (A `%n` after one was refused
      -- above.) Terms, not `do` branches: what follows stays out of their alternatives.
      let _ ← (match deferredReason f tys cfg.bulkLimit with
        | some why => do
          let k ← chooseEnv
          errnoSet e dc (k % 2 == 1 && (!out.isEmpty || deferredPrints f tys cfg.bulkLimit))
            none
          if e.attrs.noreturn then ub s!"@{dc.name} returned, but is noreturn"
          let _ ← (match nr with | some w => ub w | none => pure () : MG H Unit)
          unsupported why
        | none => pure () : MG H Unit)
      -- More bytes than `int` holds: POSIX's EOVERFLOW failure (C17 7.21.6.1p14 gives no result),
      -- which sets `errno` and returns; the result is not modelled, after the UB the call decides
      -- (`noreturn`, a read only a right `none` forbids).
      let _ ← (if 2 ^ 31 ≤ out.size then do
          errnoSet e dc true none
          if e.attrs.noreturn then ub s!"@{dc.name} returned, but is noreturn"
          let _ ← (match nr with | some w => ub w | none => pure () : MG H Unit)
          unsupported "printf: more than INT_MAX bytes (POSIX EOVERFLOW: not modelled)"
        else pure () : MG H Unit)
      -- `%n` writes through an argument: under a `memory(...)` that forbids argument writes, the
      -- semantics would have to tell `%n` apart; it does not (`unsupported`, rarely declared),
      -- after the UB the call decides (it returns, which `noreturn` forbids; a read only a right
      -- `none` forbids).
      let _ ← (if !e.attrs.mem.argmem.covers .write && hasConvN f then do
          if e.attrs.noreturn then ub s!"@{dc.name} returned, but is noreturn"
          let _ ← (match nr with | some w => ub w | none => pure () : MG H Unit)
          unsupported "printf: a format with %n under memory(argmem: read)"
        else pure () : MG H Unit)
      -- C17 7.21.6.3p3: the number of bytes, or a negative value on an output error, which the
      -- environment chooses (the rest `q` of the answer gives `-1 - q mod 2³¹`).
      let r ← (match ← writeOrFail out with
        | .ok _ => pure (.int 32 (.val (BitVec.ofNat 32 out.size)))
        | .error q => do
          errnoSet e dc (code := none)
          pure (.int 32 (.val (BitVec.ofInt 32 (-1 - ((q % 2 ^ 31 : Nat) : Int))))) : MG H Val)
      -- A read only a right `none` forbids: UB (LLVM's reading, `noneReadWhy`), after the call's
      -- other checks (the write's `errno`, and the return `noreturn` forbids). Terms, not `do`
      -- branches.
      let _ ← (if e.attrs.noreturn && nr.isSome then ub s!"@{dc.name} returned, but is noreturn"
        else pure () : MG H Unit)
      let _ ← (match nr with | some w => ub w | none => pure () : MG H Unit)
      return .ret r
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
