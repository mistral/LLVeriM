import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `Model.Modes`

The mode filter on the tests' memory orders (the `ModeClass Mo` instance of
`FVM.Tests.Concurrency.Model.Support`), the classifiers' defaults, and the label predicates;
apartness, symmetric at those orders, and one-sided at the modes `OM` of the support module.
-/

namespace FVM.Tests.Concurrency.Model

open FVM.Concurrency

#guard (Lab.upd Mo.ar 0 0 1 : L).md ModeClass.rel && (Lab.upd Mo.ar 0 0 1 : L).md ModeClass.acq
#guard !(Lab.upd Mo.ar 0 0 1 : L).md ModeClass.sc
#guard !(Lab.wr Mo.na 0 0 : L).md ModeClass.atomic
#guard (Lab.upd Mo.rlx 0 0 1 : L).isU && (Lab.upd Mo.rlx 0 0 1 : L).isMem
#guard !(Lab.fence Mo.sc : L).isMem
#guard (Lab.join 3 : L).joined? == some 3 && (Lab.spawn 3 : L).joined? == none

example (l : L) (h : l.md ModeClass.sc = true) : l.md ModeClass.acq = true :=
  Lab.md_mono (fun m hm => by cases m <;> simp_all [ModeClass.sc, ModeClass.acq]) l h

/-! ### The classifiers of ordering models, by default

The tests' orders give no instance of their own for `orders`, `excl`, `deps` and `pair?`: the fence
classifier comes from release, acquire and sequential consistency (an acquire fence orders reads
before it with every access after it, a release fence every access before it with writes after it,
an acquire-release fence every pair but a write then a read, a sequentially consistent fence every
pair), and no access is exclusive, depends on another or is paired. -/

#guard ModeClass.orders Mo.acq .read .read && ModeClass.orders Mo.acq .read .write &&
  !ModeClass.orders Mo.acq .write .read && !ModeClass.orders Mo.acq .write .write
#guard !ModeClass.orders Mo.rel .read .read && ModeClass.orders Mo.rel .read .write &&
  !ModeClass.orders Mo.rel .write .read && ModeClass.orders Mo.rel .write .write
#guard ModeClass.orders Mo.ar .read .read && ModeClass.orders Mo.ar .read .write &&
  !ModeClass.orders Mo.ar .write .read && ModeClass.orders Mo.ar .write .write
#guard ModeClass.orders Mo.sc .write .read && !ModeClass.orders Mo.rlx .read .read
#guard !ModeClass.excl Mo.sc && ModeClass.deps Mo.rlx == [] && ModeClass.pair? Mo.rlx == none

/-! ### The classifiers of instruction sets, coherence and scopes, by default

The tests' orders leave every newer classifier at its default: every event is explicit, coherent,
neither context-synchronising nor a bookkeeping access, names no instruction, has scope `0` at the
empty place through proxy `0`, and no fence bridges proxies. The default fence classifier orders
reads and writes only, never the finer classes of an instruction set. -/

#guard ModeClass.kind Mo.rlx == .explicit && ModeClass.coherent Mo.na &&
  !ModeClass.contextSynchronising Mo.sc && !ModeClass.bookkeeping Mo.sc
#guard ModeClass.instruction? Mo.sc == none && ModeClass.scope Mo.sc == 0 &&
  ModeClass.place Mo.sc == [] && ModeClass.proxy Mo.sc == 0 && !ModeClass.bridges Mo.sc 0 1
#guard !ModeClass.orders Mo.sc .write .fetch && !ModeClass.orders Mo.sc .maintenance .read &&
  ModeClass.orders Mo.sc .write .write

/-! ### Label predicates on the classifiers -/

#guard (Lab.rd Mo.rlx 0 0 : L).kind? == some .explicit && (Lab.spawn 1 : L).kind? == none
#guard (Lab.rd Mo.rlx 0 0 : L).isExplicit && !(Lab.rd Mo.rlx 0 0 : L).isImplicit
#guard !(Lab.fence Mo.sc : L).isExplicit && !(Lab.fence Mo.sc : L).isSystem
#guard (Lab.upd Mo.rlx 0 0 1 : L).ofKind .read && (Lab.upd Mo.rlx 0 0 1 : L).ofKind .write
#guard !(Lab.rd Mo.rlx 0 0 : L).ofKind .fetch && !(Lab.fence Mo.sc : L).ofKind .maintenance
#guard (Lab.wr Mo.rel 0 0 : L).isCoherent && !(Lab.wr Mo.rel 0 0 : L).isBookkeeping
#guard !(Lab.rd Mo.rlx 0 0 : L).sameInstruction (Lab.rd Mo.rlx 0 0 : L)

example (l : L) : l.ofKind .read = l.isR := Lab.ofKind_read_of_explicit (fun _ => rfl) l

/-! ### The untorn modes, by default

The tests' orders leave `untorn` at its default: the atomic orders are untorn, the non-atomic one is
not, and the untorn modes are the atomic ones by `rfl`. -/

#guard ModeClass.untorn Mo.rlx && ModeClass.untorn Mo.sc && !ModeClass.untorn Mo.na

example : ModeClass.UntornAtomic Mo := fun _ => rfl

/-! ### Apartness is symmetric

The tests' orders have no apart modes, so their apartness is symmetric, and so is that of labels. -/

instance : ModeClass.ApartSymm Mo := .of_noApart fun _ _ => rfl

example (l l' : L) : l.apart l' = l'.apart l := Lab.apart_comm l l'

/-! ### Apartness in one direction

At the one-sided modes (`OM`), a low mode is apart from a high one and not the other way round, so
apartness is not symmetric; on labels it reads the first label's mode first. -/

#guard ModeClass.apart (OM.low .rlx) (OM.high .rlx) && !ModeClass.apart (OM.high .rlx) (OM.low .rlx)
#guard (Lab.wr (OM.low .rel) 0 1 : OL).apart (.rd (OM.high .acq) 0 1) &&
  !(Lab.wr (OM.high .rel) 0 1 : OL).apart (.rd (OM.low .acq) 0 1)

example : ¬ ModeClass.ApartSymm OM :=
  fun h => absurd (h.apart_comm (OM.low .rlx) (OM.high .rlx)) (by decide)

end FVM.Tests.Concurrency.Model
