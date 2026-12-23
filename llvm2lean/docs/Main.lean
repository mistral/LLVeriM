import VersoManual
import LLVM2LeanManual

open Verso.Genre Manual
open Verso.Genre.Manual (RenderConfig manualMain)
open Verso.Doc (Part)

/-- The tags of the parts that hold chapters: the semantics, its sub-part on instructions, the
proofs and the reference. -/
def groupTags : List String := ["semantics", "instructions", "proofs", "reference"]

/-- Marks every part under `p` whose tag is not in `groupTags`, each a chapter, as never split, so
that a chapter is one HTML page at whatever depth it sits (as FVM's manual does). -/
partial def chapterPages (p : Part Manual) : Part Manual :=
  { p with subParts := p.subParts.map fun c =>
      if (c.metadata.bind (·.tag)).any groupTags.contains then
        chapterPages c
      else
        let m : Manual.PartMetadata := c.metadata.getD {}
        { c with metadata := some { m with htmlSplit := .never } } }

/-- Multi-page HTML only (no TeX, no single-page HTML): a page for the front page, each part and
each chapter. `htmlDepth` reaches a chapter of the instructions sub-part. -/
def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 3

def main := manualMain (chapterPages (%doc LLVM2LeanManual)) (config := config)
