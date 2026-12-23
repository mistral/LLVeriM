import VellvmDriver.ReprAST

/-!
# Reading dumps that lack the numbers of calling conventions (not a port)

Vellvm's `ReprAST` prints `CC_Cc n` (the calling convention `cc n`) as `CC_Cc cc`, without `n`,
so such a dump does not read back (`VellvmDriver.ReprAST`). The numbers are in the program's
source: `readProgram` reads the `cc n` of the `.ll` file (outside comments), in order; when there
are as many as `CC_Cc cc` in the dump, it decodes the dump with a placeholder convention for them
(`CC_cfguard_checkcc`, when the dump has none) and puts `CC_Cc n` back in their place, in the
dump's order (which is the source's). Only the annotations hold calling conventions (`ANN_cconv`).
-/

namespace VellvmDriver

open Vellvm.Syntax.LLVMAst

/-- The numbers `n` of the `cc n` of an LLVM source, in order (comments and strings skipped). -/
def ccNumbers (src : String) : List String := Id.run do
  let mut out : Array String := #[]
  for line in src.splitOn "\n" do
    -- the line without its comment (a `;` outside a string literal)
    let mut code := ""
    let mut inStr := false
    for c in line.toList do
      if c == '"' then inStr := !inStr
      if c == ';' && !inStr then break
      code := code.push c
    let ws := ((code.replace "\t" " ").splitOn " ").filter (· ≠ "")
    let mut prev := ""
    for w in ws do
      if prev == "cc" && !w.isEmpty && w.all Char.isDigit then out := out.push w
      prev := w
  return out.toList

/-- The decimal numeral `n` as an `int_syntax`, as the parser makes it. -/
def intSyntaxOf (digits : String) : Except String int_syntax :=
  let u := digits.foldr (fun d acc => s!"(Decimal.D{d} {acc})") "Decimal.Nil"
  RocqRepr.ofBytes s!"(Number.IntDecimal (Decimal.Pos {u}))".toUTF8

/-- Replace each placeholder convention of the annotations by the next number. -/
def fillAnn (a : annotation typ) : StateM (List cconv) (annotation typ) :=
  match a with
  | ANN_cconv CC_cfguard_checkcc => do
    match ← get with
    | c :: cs => set cs; pure (ANN_cconv c)
    | [] => pure a
  | _ => pure a

def fillAnns (anns : List (annotation typ)) : StateM (List cconv) (List (annotation typ)) :=
  anns.mapM fillAnn

def fillDecl (d : declaration typ) : StateM (List cconv) (declaration typ) := do
  pure { d with dc_annotations := ← fillAnns d.dc_annotations }

def fillInstr (i : instr typ) : StateM (List cconv) (instr typ) :=
  match i with
  | INSTR_Call fn args anns obs => do pure (INSTR_Call fn args (← fillAnns anns) obs)
  | INSTR_Alloca t anns => do pure (INSTR_Alloca t (← fillAnns anns))
  | INSTR_Load t p anns => do pure (INSTR_Load t p (← fillAnns anns))
  | INSTR_Store v p anns => do pure (INSTR_Store v p (← fillAnns anns))
  | i => pure i

def fillTerm (t : terminator typ) : StateM (List cconv) (terminator typ) :=
  match t with
  | TERM_Invoke f args l u anns obs => do pure (TERM_Invoke f args l u (← fillAnns anns) obs)
  | t => pure t

def fillBlock (b : block typ) : StateM (List cconv) (block typ) := do
  let code ← b.blk_code.mapM fun ((id, i), md) => do pure ((id, ← fillInstr i), md)
  let ((tid, t), md) := b.blk_term
  let t ← fillTerm t
  pure { b with blk_code := code, blk_term := ((tid, t), md) }

def fillTle (tle : toplevel_entity typ (block typ × List (block typ))) :
    StateM (List cconv) (toplevel_entity typ (block typ × List (block typ))) :=
  match tle with
  | TLE_Global g => do pure (TLE_Global { g with g_annotations := ← fillAnns g.g_annotations })
  | TLE_Declaration d => do pure (TLE_Declaration (← fillDecl d))
  | TLE_Definition df => do
    let proto ← fillDecl df.df_prototype
    let b ← fillBlock df.df_instrs.1
    let bs ← df.df_instrs.2.mapM fillBlock
    pure (TLE_Definition { df with df_prototype := proto, df_instrs := (b, bs) })
  | tle => pure tle

/-- The occurrences of `pat` in `b`. -/
def countOcc (b : ByteArray) (pat : ByteArray) : Nat := Id.run do
  let mut n := 0
  let mut i := 0
  while i + pat.size ≤ b.size do
    if b.extract i (i + pat.size) == pat then n := n + 1; i := i + pat.size else i := i + 1
  return n

/-- `b` with every occurrence of `pat` replaced by `rep`. -/
def replaceAll (b : ByteArray) (pat rep : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  let mut i := 0
  while i < b.size do
    if i + pat.size ≤ b.size && b.extract i (i + pat.size) == pat then
      out := out ++ rep; i := i + pat.size
    else
      out := out.push b[i]!; i := i + 1
  return out

/-- Read a program from its dump; `source` is the path of its `.ll` file, if known (see above). -/
def readProgram (dump : ByteArray) (source : Option String) : IO (Except String Program) := do
  match readASTBytes dump with
  | .ok p => return .ok p
  | .error e =>
    let some source := source | return .error e
    let lost := "CC_Cc cc".toUTF8
    let holder := "CC_cfguard_checkcc".toUTF8
    let k := countOcc dump lost
    if k == 0 || countOcc dump holder > 0 then return .error e
    let ns := ccNumbers (← IO.FS.readFile source)
    if ns.length != k then
      return .error s!"{e} (and {ns.length} `cc n` in the source for {k} in the dump)"
    let ccs ← match ns.mapM intSyntaxOf with
      | .ok is => pure (is.map CC_Cc)
      | .error e' => return .error e'
    match readASTBytes (replaceAll dump lost holder) with
    | .error e' => return .error e'
    | .ok p =>
      let (p', left) := (p.mapM fillTle).run ccs
      if left.isEmpty then return .ok p' else return .error s!"{e} (placeholders not all found)"

end VellvmDriver
