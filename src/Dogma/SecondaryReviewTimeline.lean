import Dogma.SecondaryReviewPrimary
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


variable {i : Integrated.Request} {r : Integrated.Report}

def Coherent (i : Integrated.Request) (r : Integrated.Report) :=
  ∃ π, PlanCheck.Compatible r.answer π ∧ PlanCheck.Across i.input r.answer π




theorem through (h : Primary i r) {π} (e : PlanCheck.Compatible r.answer π) :
    PlanCheck.Across i.input r.answer π := by
  have run := h.established
  have base := (Model.graph ..).mp run
  intro xs ys cut
  obtain ⟨b,c⟩ := B.prefixes run _ _ cut
  have st : E.State (principalInput i.input.story).rules b := by
    apply E.reached _ c.actual
    intro x m toWho who n
    have ev : x ∈ r.answer.principal.h.events := by
      rw [← ((Timeline.prepare_iff ..).mp base.prepared).2.2]
      change x ∈ Life.visible (principalInput i.input.story).raw
      rw [cut]
      exact List.mem_append_of_mem_left _ m
    have no := Compare.D.noCreditor run ev (toWho:=toWho) (whom:=who) (n:=n)
    rw [← ((Timeline.prepare_iff ..).mp base.prepared).2.2] at no
    exact no
  unfold PlanCheck.Compatible at e
  rw [base.reading,h.evidence] at e
  exact ⟨b,c,E.local_plan (E.run_extends c.suffixRun) st (E.calculated run) e⟩

theorem established (h : Primary i r) :
    E.State r.answer.principal.rules r.answer.principal.book := by
  rw [((Model.graph ..).mp h.established).reading]
  exact E.calculated h.established

theorem plan (h : Primary i r) :
    r.planIssues=[] ↔ Coherent i r := by
  rw [h.problems,paidPlan (established h),← E.consistent_iff (established h)]
  constructor
  · rintro ⟨π,e⟩
    exact ⟨π,e,through h e⟩
  · rintro ⟨π,e,_⟩
    exact ⟨π,e⟩

theorem objection (h : Primary i r) {x} (p : x ∈ r.planIssues) :
    ¬ Coherent i r := by
  intro a
  rw [(plan h).mpr a] at p
  contradiction

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
