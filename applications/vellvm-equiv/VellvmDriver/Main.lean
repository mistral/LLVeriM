import VellvmDriver.ReprAST
import VellvmDriver.LossyDump
import VellvmDriver.Interpreter

/-!
# `vellvm-lean`: the ported interpreter on a program dump (`vellvm -i` for the Lean port)

Usage: `vellvm-lean [--source <file.ll>] [-l <dump>]… <dump>… [-args <arg>…]`

Each `<dump>` is a program as `vellvm -print-ast` writes it (`VellvmDriver.readAST`). As Vellvm's
`main.ml` does for `vellvm -i <files>`, the programs are linked by `TopLevel.link_all` (each file
is a linked file, the last one given first; `-l` files are linked the same way), and
`TopLevel.interpreter` runs the result from `main`, with `argv` `["todo"]` or the arguments after
`-args`. The output is Vellvm's: `Program terminated with: <show_dvalue>`, or, when the run ends
otherwise, the uncaught `Failure` of `main.ml` (`Fatal error: exception Failure("…")` on stderr,
exit code 2). A dump that lacks the numbers of its calling conventions `cc n` (Vellvm's `ReprAST`
prints `CC_Cc cc`) is read with the numbers of the program's source, given by `--source`
(`VellvmDriver.readProgram`).
-/

open VellvmDriver VellvmDriver.Interpreter

def usage : String :=
  "USAGE: vellvm-lean [--source <file.ll>] [-l <dump>]... <dump>... [-args <arg>...]"

def main (argv : List String) : IO UInt32 := do
  IO.println "(* -------- Vellvm Test Harness -------- *)"
  let rec parse (as : List String) (files : List String) (src : Option String) :
      Except String (List String × List String × Option String) :=
    match as with
    | [] => .ok (files, ["todo"], src)
    | "-args" :: rest => .ok (files, rest, src)
    | "-l" :: f :: rest => parse rest (f :: files) src
    | "--source" :: f :: rest => parse rest files (some f)
    | "-i" :: rest => parse rest files src
    | f :: rest =>
      if f.startsWith "-" then .error s!"unknown option {f}" else parse rest (f :: files) src
  match parse argv [] none with
  | .error e =>
    IO.eprintln e
    IO.eprintln usage
    return 2
  | .ok (files, args, source) =>
    if files.isEmpty then
      IO.eprintln usage
      return 2
    -- `link_files` of main.ml: the last file processed comes first
    let mut linked : List Program := []
    for f in files.reverse do
      let text ← IO.FS.readBinFile f
      match ← readProgram text source with
      | .ok p => linked := p :: linked
      | .error e =>
        IO.eprintln s!"{f}: cannot read the AST dump: {e}"
        return 2
    let prog := Vellvm.Semantics.TopLevel.link_all linked []
    match ← interpret args prog with
    | .ok dv =>
      IO.println s!"Program terminated with: {string_of_dvalue dv}"
      return 0
    | .error e =>
      IO.eprintln s!"Fatal error: exception Failure(\"{string_of_exit_condition e}\")"
      return 2
