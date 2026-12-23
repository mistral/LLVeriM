import FVM.Libraries.Memory.WeakModels.Coh
import FVM.Libraries.Concurrency.Model.Sink

/-!
# RC11's and coherence-only's axioms are sinks

Where program order is a sink at a new event (`PoSink`, `FVM.Libraries.Concurrency.Model.Sink`) and
the release sequence only loops at it, every relation of RC11 is a sink: synchronises-with and
happens-before (`RC11.sw_leaves`, `RC11.hb_leaves`), the SC-before order and the partial SC order
(`RC11.scb_leaves`, `RC11.psc_leaves`). So RC11's axioms (`RC11.cohAxs_leaves`, `RC11.axs_leaves`)
and coherence-only's (`Coh.axs_leaves`) survive the extension (`Cat.cons_of_sink`; docs: graphs and
models, "Extension by a sink"; weak memory models, "What a binding needs of the models"). Both
release sequences only loop (`RC11.rs20_leaves`, `RC11.rs11_leaves`).
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} {G G' : Graph Md X V O} {e : Eid}

section RC11
variable [ModeClass Md]

theorem RC11.rs20_leaves : (RC11.rs20 : RE Md X V O).Leaves G' e .loop :=
  .seqL (leaves_filt _) (leaves_star (.loop (.seqS leaves_rfS (leaves_filt _))))

variable {rs : RE Md X V O}

/-- **Synchronises-with is a sink** when the release sequence only loops: it ends in a read
reading from a write. -/
theorem RC11.sw_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) :
    (RC11.sw rs).Leaves G' e .sink :=
  .seqLS (leaves_filt _) (.seqLS (leaves_opt (.loop (.seqLS (leaves_filt _) h.sb)))
    (.seqLS hrs (.seqS leaves_rfS (.seqL (leaves_filt _) (.seqL
      (leaves_opt (.loop (.seqS h.sb (leaves_filt _)))) (leaves_filt _))))))

theorem RC11.hb_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) :
    (RC11.hb rs).Leaves G' e .sink :=
  .plusS (.union h.po (RC11.sw_leaves h hrs))

variable [DecidableEq X]

namespace RC11

variable {rs : RE Md X V O}

theorem rs11_leaves (h : PoSink G' e) : (rs11 : RE Md X V O).Leaves G' e .loop :=
  .seqL (leaves_filt _) (.seqL (leaves_opt (.loop (.interL h.sb (leaves_stat _))))
    (.seqL (leaves_filt _) (leaves_star (.loop (.seqS leaves_rfS (leaves_filt _))))))

theorem scb_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) : (scb rs).Leaves G' e .sink :=
  have hh := hb_leaves h hrs
  have hpol : (pol : RE Md X V O).Leaves G' e .sink := .interL h.po (leaves_stat _)
  .union h.po (.union (.seqS hpol (.loop (.seqS hh (.loop hpol))))
    (.union (.interL hh (leaves_stat _)) (.union .co leaves_frAll)))

theorem psc_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) : (psc rs).Leaves G' e .sink :=
  have hh := hb_leaves h hrs
  .union
    (.seqLS (.union (leaves_filt _) (.seqL (leaves_filt _) (leaves_opt (.loop hh))))
      (.seqS (scb_leaves h hrs) (.union (leaves_filt _) (.seqL (leaves_opt (.loop hh))
        (leaves_filt _)))))
    (.seqLS (leaves_filt _) (.seqS (.union hh (.seqS hh (.loop (.seqS leaves_eco (.loop hh)))))
      (leaves_filt _)))

/-- **RC11's coherence axioms are sinks** where program order is, when the release sequence only
loops. -/
theorem cohAxs_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) :
    ∀ ax ∈ cohAxs rs, ax.Leaves G' e := by
  intro ax hm
  simp only [cohAxs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact .seqS (hb_leaves h hrs) (leaves_opt (.loop leaves_eco))
  · exact .seqLS (leaves_filt _) leaves_eco
  · exact leaves_atomicity
  · exact psc_leaves h hrs

/-- **RC11's axioms are sinks** where program order is, when the release sequence only loops. -/
theorem axs_leaves (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) :
    ∀ ax ∈ (cat rs).axs, ax.Leaves G' e := by
  intro ax hm
  rcases List.mem_append.mp hm with hm | hm
  · exact cohAxs_leaves h hrs ax hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .union h.po .rf
    · exact Cat.causalAx_leaves h.po h.not_cau

end RC11

/-- **The coherence-only models' axioms are sinks** where program order is. -/
theorem Coh.axs_leaves {rs : RE Md X V O} (h : PoSink G' e) (hrs : rs.Leaves G' e .loop) :
    ∀ ax ∈ (Coh.cat rs).axs, ax.Leaves G' e := by
  intro ax hm
  rcases List.mem_append.mp hm with hm | hm
  · exact RC11.cohAxs_leaves h hrs ax hm
  · simp only [List.mem_singleton] at hm; subst hm; exact Cat.causalAx_leaves h.po h.not_cau

end RC11

end FVM.Memory.WeakModels
