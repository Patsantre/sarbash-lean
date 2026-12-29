import Dogma.ReceiverRoster
set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Receiver
def confirmed (a b : Moment) (p : Fault.Finding) :=
  p.atTime.inside a b=true ∧ p.fact=.yes
def support (s : Statement) (u : Moment) :=
  (∃ e, s.event=some e ∧ Fault.force .text (attempt s) u e=true ∧
      confirmed s.subject.start u e.makesImpossible) ∨
  (s.standard=.fault ∧ confirmed s.subject.start u s.acts.diligence ∧
    confirmed s.subject.start u s.acts.allMeasures)

theorem onTime (s u) : proven s u=.yes ↔ bad s u=false ∧ support s u := by
  rw [basis]
  have direction (e : Fault.Event) :
      Fault.force .text (attempt s) u
        {e with makesImpossible:=finding s.subject.start e.makesImpossible}=true ↔
      Fault.force .text (attempt s) u e=true ∧ confirmed s.subject.start u e.makesImpossible := by
    have v : confirmed s.subject.start u e.makesImpossible →
        Fault.visible e.makesImpossible u=.yes := by
      intro h
      obtain ⟨atU,yes⟩ := h
      simp only [Moment.inside,Bool.and_eq_true] at atU
      simp [Fault.visible,atU.2,yes]
    rw [Fault.force_iff,Fault.force_iff]
    simp only [dated,← show confirmed s.subject.start u e.makesImpossible =
      (e.makesImpossible.atTime.inside s.subject.start u=true ∧ e.makesImpossible.fact=.yes) from rfl]
    constructor
    · rintro ⟨a,b,c,d,k,f,g,w,z⟩
      exact ⟨⟨a,b,c,d,k,f,g,v w,z⟩,w⟩
    · rintro ⟨⟨a,b,c,d,k,f,g,_,z⟩,w⟩
      exact ⟨a,b,c,d,k,f,g,w,z⟩
  cases h : s.event <;> simp [support,eventAt,h,actsAt,dated,direction,confirmed]

theorem allTimely (x c t) (h : Linked x c t) : state x t=.no ↔
    (bad x.owner (k x t)=false ∧ support x.owner (k x t)) ∧
    ∀ r ∈ x.roster, bad r.proof (k x t)=false ∧ support r.proof (k x t) := by
  simp only [everyoneCleared x c t h,onTime]

theorem earlyDelegate (x c t) (h : Linked x c t) (r) (m : r ∈ x.roster)
    (v : r.proof.event=none)
    (a : r.proof.acts.allMeasures.atTime.earlier x.issue.start=true) :
    state x t≠.no := by
  intro no
  have w := (((allTimely _ _ _ h).mp no).2 r m).2
  have u := h.2.2.2.2.2.2.2.2 r m
  simp [appointed,and_assoc] at u
  rcases w with ⟨e,m,_⟩|⟨_,_,p,_⟩
  · rw [v] at m;cases m
  · rw [u.2.2.2.2.2.1,Moment.inside,Bool.and_eq_true] at p
    have pp := p.1
    rw [Moment.through_iff] at pp
    rw [Moment.before_iff] at a
    omega
end Dogma.Redress.Cooperate.Receiver
