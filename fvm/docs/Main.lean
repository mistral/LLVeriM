import VersoManual
import FVMManual

open Verso.Genre Manual
open Verso.Genre.Manual (RenderConfig manualMain)
open Verso.Doc (Part)

/-- The tags of the parts that hold chapters: the two parts, then each group of libraries. -/
def groupTags : List String :=
  ["core", "libraries", "concurrency-libraries", "memory-libraries"]

/-- Marks every part under `p` whose tag is not in `groupTags`, each a chapter, as never split, so
that a chapter is one HTML page at whatever depth it sits. A section of the front page would be a
page of its own, so the front page has none. -/
partial def chapterPages (p : Part Manual) : Part Manual :=
  { p with subParts := p.subParts.map fun c =>
      if (c.metadata.bind (·.tag)).any groupTags.contains then
        chapterPages c
      else
        let m : Manual.PartMetadata := c.metadata.getD {}
        { c with metadata := some { m with htmlSplit := .never } } }

/-- Multi-page HTML only (no TeX, no single-page HTML): a page for the front page, each part, each
group of libraries and each chapter. `htmlDepth` reaches a chapter of a group. -/
def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 3

def main := manualMain (chapterPages (%doc FVMManual)) (config := config)
