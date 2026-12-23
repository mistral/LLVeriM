import LLVM2Lean.Tests.Frontend.Common
import LLVM2Lean.Frontend.Elab

/-!
# Tests of `LLVM2Lean.Frontend.Strip` (the strip contract) and `LLVM2Lean.Frontend.Sha256`

On `strip/all-kinds.ll` (one of each kind, valid for `llvm-as` 23.1.3) and the Clang output
`strip/parallel.O0.ll` (access groups from `#pragma clang loop vectorize(assume_safety)`):

* the census counts each kind; `strip` leaves none, and is idempotent;
* `strip` keeps everything else: the other attachments (`!range`, `!llvm.loop` and its other
  properties), every metadata node, the `llvm.experimental.noalias.scope.decl` call;
* the printer is faithful on the stripped module: `parse (print (strip M)) = strip M`;
* **the contract**: `elaborate (strip M)` is `elaborate M` (compared by `Repr`, as `ll_def`
  re-reads a module), and with the alias table (`Elab.elabModuleAA`) the module is the same and
  the table of `strip M` is empty, while `M`'s records each kind it carries;
* `Options.noAliasMd` rejects `M` with an `unsupported` message naming the kinds, and accepts
  `strip M`.

The `llvm-as`/`opt -S` side (the printed text is valid and otherwise the same program) is
`LLVM2Lean/Tests/InterpCli/emit.sh`. SHA-256 is checked on the FIPS 180-4 examples (one block, two blocks)
and the empty message.
-/

namespace LLVM2Lean.Tests.Frontend.Strip

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.Frontend.Raw LLVM2Lean.Tests.Frontend

def allKinds : String := include_str "strip/all-kinds.ll"
def parallel : String := include_str "strip/parallel.O0.ll"

/-- The census as `(kind, count)` pairs. -/
def census (s : String) : List (String × Nat) := aliasMdCensus (parse! s)

/-- The attachment kinds of every statement of the first function, in order. -/
def kinds (m : Raw.Module) : List (List String) :=
  m.attachmentLists.map (·.map (·.1))

/-- The text of the module's elaboration under `opts`, or the error. -/
def elabRepr (m : Raw.Module) (opts : Elab.Options := {}) : String :=
  match elaborateWith opts m with
  | .ok im => reprStr im
  | .error e => "error: " ++ e

/-- The texts of the module and the alias table of the module's elaboration with its table, or
the error. -/
def elabAARepr (m : Raw.Module) (opts : Elab.Options := {}) : String × String :=
  match Elab.elabModuleAA m opts with
  | .ok (im, t) => (reprStr im, reprStr t)
  | .error e => ("error: " ++ e, "")

/-- The alias table of a module's elaboration (empty on an error). -/
def tableOf (m : Raw.Module) : IR.AATable :=
  match Elab.elabModuleAA m with
  | .ok (_, t) => t
  | .error _ => {}

/-- `parse (print m) = m`. -/
def printFixpoint (m : Raw.Module) : Bool :=
  match parseModule (print m) with
  | .ok m' => m' == m
  | .error _ => false

/-! ## The census -/

#guard census allKinds == [("tbaa", 2), ("tbaa.struct", 1), ("alias.scope", 1), ("noalias", 1),
  ("llvm.access.group", 1), ("llvm.errno.tbaa", 1), ("llvm.loop.parallel_accesses", 2)]
#guard census parallel == [("tbaa", 0), ("tbaa.struct", 0), ("alias.scope", 0), ("noalias", 0),
  ("llvm.access.group", 2), ("llvm.errno.tbaa", 0), ("llvm.loop.parallel_accesses", 1)]
#guard (census "define i32 @main() {\n  ret i32 0\n}\n").all (·.2 == 0)
#guard (aliasMdCensus (parse! allKinds)).describe.startsWith "tbaa ×2, tbaa.struct ×1"

/-! ## What `strip` removes and keeps -/

#guard (aliasMdCensus (strip (parse! allKinds))).all (·.2 == 0)
#guard (aliasMdCensus (strip (parse! parallel))).all (·.2 == 0)
#guard strip (strip (parse! allKinds)) == strip (parse! allKinds)
-- The attachments, statement by statement (`entry`: the scope declaration's call, the store, the
-- `memcpy`, the branch; `loop`: the phi, the load, `add`, `icmp`, the latch; `exit`): the load
-- keeps only `!range`, the latch `!llvm.loop`.
#guard kinds (parse! allKinds) == [[], ["tbaa", "alias.scope", "noalias"], ["tbaa.struct"], [],
  [], ["tbaa", "llvm.access.group", "range"], [], [], ["llvm.loop"], []]
#guard kinds (strip (parse! allKinds)) == [[], [], [], [], [], ["range"], [], [], ["llvm.loop"], []]
-- Every node is kept; the loop identifier `!18` loses both `parallel_accesses` properties, the
-- inline one and the reference `!23`, and keeps its self-reference and `unroll.disable`.
#guard (strip (parse! allKinds)).mdNodes.length == (parse! allKinds).mdNodes.length
#guard (strip (parse! allKinds)).mdNode? 18 == some (.tuple true [.ref 18, .ref 19])
#guard (strip (parse! allKinds)).mdNode? 23 == (parse! allKinds).mdNode? 23
#guard (strip (parse! allKinds)).namedMd.isEmpty && !(parse! allKinds).namedMd.isEmpty
-- The scope declaration's call stays, with its operand.
#guard ((strip (parse! allKinds)).functions.head?.bind (·.body) |>.bind (·.head?) |>.map
  (·.insts.length)) == some 3

/-! ## The printer and the contract -/

#guard printFixpoint (strip (parse! allKinds))
#guard printFixpoint (strip (parse! parallel))
#guard elabRepr (strip (parse! allKinds)) == elabRepr (parse! allKinds)
#guard elabRepr (strip (parse! parallel)) == elabRepr (parse! parallel)
#guard !(elabRepr (parse! allKinds)).startsWith "error"
-- With the alias table: the same module, and the empty table for `strip M`.
#guard elabAARepr (strip (parse! allKinds)) == (elabRepr (parse! allKinds), reprStr ({} : IR.AATable))
#guard elabAARepr (strip (parse! parallel)) == (elabRepr (parse! parallel), reprStr ({} : IR.AATable))
#guard (elabAARepr (parse! allKinds)).1 == elabRepr (parse! allKinds)
#guard (elabAARepr (parse! parallel)).1 == elabRepr (parse! parallel)
-- `M`'s table: the store (after the scope declaration's call) with its tag and the scoped kinds,
-- which the module carries both of; the `memcpy`, whose `!tbaa.struct` leaves bytes 4 to 7 of its
-- 16 uncovered; the load with its tag and a group `llvm.loop.parallel_accesses` lists.
#guard (tableOf (parse! allKinds)).tags == [5]
#guard (tableOf (parse! allKinds)).stmts == [
  ((0, 0, 1), { tbaa := some (.tag 5), unjudged := [.scoped] }),
  ((0, 0, 2), { unjudged := [.tbaaStruct true] }),
  ((0, 1, 0), { tbaa := some (.tag 5), unjudged := [.accessGroup] })]
#guard !(tableOf (parse! parallel)).stmts.isEmpty &&
  (tableOf (parse! parallel)).stmts.all (·.2 == { unjudged := [.accessGroup] })

/-! ## `--require-no-alias-md` -/

#guard (elabRepr (parse! allKinds) { noAliasMd := true }).startsWith
  "error: unsupported alias metadata (tbaa ×2, tbaa.struct ×1, alias.scope ×1, noalias ×1, \
  llvm.access.group ×1, llvm.errno.tbaa ×1, llvm.loop.parallel_accesses ×2)"
#guard (elabRepr (parse! parallel) { noAliasMd := true }).startsWith
  "error: unsupported alias metadata (llvm.access.group ×2, llvm.loop.parallel_accesses ×1)"
#guard elabRepr (strip (parse! allKinds)) { noAliasMd := true } == elabRepr (parse! allKinds)
-- The message classifies as an unsupported construct (`Elab.ErrKind`, `compare.py`).
#guard Elab.ErrKind.of ((elabRepr (parse! allKinds) { noAliasMd := true }).drop 7).toString ==
  .unsupported

/-! ## The verified module's text and digest (`Frontend/Verified.lean`) -/

#guard (verifiedText allKinds).toOption == some (print (strip (parse! allKinds)))
#guard (verifiedDigest allKinds).toOption == some (sha256Hex (print (strip (parse! allKinds))).toUTF8)
#guard (verifiedDigest "define i32 @main() {\n").toBool == false
#guard (buildRecipe "o.ll").head? == some "llc -O2 -filetype=obj o.ll -o o.ll.o"

/-! ## SHA-256 (FIPS 180-4 examples) -/

#guard sha256Hex "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256Hex "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256Hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
-- 55, 56 and 64 bytes: the padding edges (one block, two blocks, a full block of data).
#guard sha256Hex (String.ofList (List.replicate 55 'a')).toUTF8 ==
  "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard sha256Hex (String.ofList (List.replicate 56 'a')).toUTF8 ==
  "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard sha256Hex (String.ofList (List.replicate 64 'a')).toUTF8 ==
  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"

end LLVM2Lean.Tests.Frontend.Strip
