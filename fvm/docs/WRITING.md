# Writing the FVM manual

The rules that every package's manual follows, FVM's included, are in the repository's writing
guide, `../../WRITING.md`: what the explanation is for, examples, form, house rules, and how to
write and check a chapter. This guide adds the rules of FVM's manual alone: what its text speaks
of, how its chapters connect, and the shapes of a layer's and a library's chapter. `README.md` says
how to build the manual and how its markup works.

## FVM's chapters

- The text is generic: a chapter of a layer or a library speaks of "a language" and its definition
  ("the language's definition"), never of one language.
- **Connect the chapter** to the layers and libraries it builds on and to those that build on it.
  A library's chapter names, in its opening, the core's layers and the libraries it builds on.

## The shape of a chapter

1. **The problem** (one paragraph): what the layer lets one compute or prove that the layers
   below cannot; for a library, what it gives the languages that share it.
2. **A roadmap** (a few bullets, or a small table of the parts and what each gives).
3. **One section per concept**, each in the order need, intuition, definition, consequence:
   - *need*: the computation or the proof that the concept makes possible;
   - *intuition*: one or two sentences in terms of programs, runs, steps and states;
   - *definition*: the type class, structure or judgement, shown by its signature or in words;
   - *consequence*: the theorem it gives, stated in words, with its central name.
4. **How the parts fit**: the key laws or rules of the layer or library in one table or displayed
   block, referred to by name.
5. **What the layer or library leaves open**, if anything, in a short list.
6. Then the **Reference**. In the longest chapters, the section of each module is a file of its
   own, a section module that the chapter includes (`README.md`, "Section modules"); it is written
   as if it were in the chapter.
7. The Reference ends with a section on **using the layer**, headed "Using" and the layer's name:
   what a language that builds on the layer has, what it gets, and the declarations that give it,
   in a table with the columns _you have_, _you get_ and _how_, or in a short list of tasks, so
   that a reader who knows the design finds, for a task, the declarations to start from.

## A library's chapter

A core chapter teaches a design to a reader who wants to understand FVM. A library's chapter serves
a reader who builds a language on FVM and wants to use the library, so its explanation answers that
reader's questions, in this order:

1. **What it gives** (one paragraph): what the library offers, which languages need it, and the
   core's layers and the libraries it builds on.
2. **What a language supplies**: the structures, instances and choices a language provides to use
   it, each with what it is for, gathered in one section.
3. **What it offers**: its operations, calls or definitions by name, in one compact table of what
   each takes and gives, with links to the Reference for the signatures.
4. **One example of use**: a small language, or one operation of one, wired to the library from
   the parts it supplies to a checked result, introduced as the running example.
5. **What it guarantees**: the theorems and tests a language relies on, each with its name, and
   what is proved apart from what is only tested.
6. **Limits**: what the library does not give or does not report, next to the guarantees rather
   than at the end, since a user must see them before relying on the library.
7. **How it works**: as much of the design as a user needs to choose well; the rest goes to the
   Reference.
8. Then the **Reference**.

**The headings are the same in every library's chapter** but those of the Concurrency libraries, so
that a reader who has learned where
to look in one finds each part in the same place in the next. The explanation's top-level headings
are these, in this order and word for word: What a language supplies, What it offers, the
example's own title, What it guarantees, Limits, How it works; then Reference. The opening is what
it gives, under no heading of its own. A part may have subsections, but no part sits inside
another: Limits is a top-level section, right after What it guarantees. A chapter with nothing to
say under one of these headings keeps it and says so in one line, and a link from another chapter
to one of these sections names the library, since every library's chapter has a section of that
name.

Everything else in this guide and in the repository's holds for a library's chapter too.

The chapters of the Concurrency libraries keep a core chapter's shape instead, with its headings.
These libraries give threads a meaning and a program logic, a design that a concurrent language and
the libraries built on them, such as Synchronisation objects, use, so their chapters teach it as a
core chapter teaches a layer; each opening still names the core's layers and the libraries it builds
on.

