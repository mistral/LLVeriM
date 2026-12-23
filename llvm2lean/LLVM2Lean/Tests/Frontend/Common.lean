import LLVM2Lean.Frontend

/-!
# Shared helpers for the front-end tests
-/

namespace LLVM2Lean.Tests.Frontend

open LLVM2Lean.Frontend
open LLVM2Lean.Frontend.Raw

/-- The parsed module, or a dummy module with the error in `sourceFilename` (so that `#guard`s
on failing parses show the message). -/
def parse! (s : String) : Module :=
  match parseModule s with
  | .ok m => m
  | .error e => { sourceFilename := some ("ERROR: " ++ e) }

def ok (s : String) : Bool := (parseModule s).toBool

def errorOf (s : String) : String :=
  match parseModule s with
  | .ok _ => ""
  | .error e => e

/-- The statements of the first function's first block. -/
def insts (s : String) : List Inst :=
  match (parse! s).functions with
  | f :: _ => match f.body with
    | some (b :: _) => b.insts.map (·.op)
    | _ => []
  | [] => []

/-- `parse (print (parse s)) = parse s`: the printer is a right inverse of the parser on parsed
modules. -/
def fixpoint (s : String) : Bool :=
  match parseModule s with
  | .ok m => match parseModule (print m) with
    | .ok m' => m == m'
    | .error _ => false
  | .error _ => false

def wrap (body : String) : String :=
  "define i32 @f(i32 %a, i64 %w, ptr %p) {\n" ++ body ++ "\n  ret i32 0\n}\n"

end LLVM2Lean.Tests.Frontend
