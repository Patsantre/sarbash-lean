import Dogma.FaultChance
import Dogma.DelayClaim



set_option autoImplicit false
namespace Dogma.Redress.Fault.Chance.Beginning
def clock (x : Case) : Delay.Calendar := ⟨x.facts.breach.debt,x.due,[],[]⟩
def whole (x : Case) : Delay.Part := ⟨0,x.facts.breach.debt.units⟩
def audit (x : Case) (t : Moment) : Delay.Edge.Record := ⟨(initial x).breach,whole x,x.loss,t⟩

theorem timing (x t) (h : Fits x t) :
    Delay.Edge.Established (clock x) (whole x) (initial x) t (audit x t) := by
  obtain ⟨k,_,_,p,_,u,m,_⟩ := h
  have q := m.2.1
  simp only [Moment.inside,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at u q
  simp [Delay.Edge.Established,audit,whole,clock,initial,k,p,Delay.openAt,Delay.paused,
    Moment.through_iff,Moment.before_iff]
  all_goals omega

theorem synchronized (x t) (h : Fits x t) :
    Delay.Edge.calculate (clock x) (whole x) (initial x) t (audit x t)=
      award .business .text (initial x) t x.loss := by
  rw [Delay.Edge.calculate,if_pos ((Delay.Edge.ready_iff ..).mpr (timing x t h))]
  rfl

theorem firstClaim (x t r) (h : review .business .text x t=some r) :
    r.claim=some r.harm.openAmount ↔
    ∃ b, Delay.Edge.calculate (clock x) (whole x) (initial x) t (audit x t)=some b := by
  obtain ⟨a,d,_,_,c⟩ := (state ..).mp h
  have m := (sameDebt _ _ a.2.2.2.2.2.1 a.2.2.2.2.2.2.1).1
  have n : x.loss.id≠(initial x).breach.debt.key := a.2.2.2.2.2.2.2.1
  rw [c,d,synchronized x t a]
  simp only [attach,m,n]
  split <;> simp_all

theorem period (x t e v) (h : force v (initial x).breach (record x.facts.close t) e=true) :
    e.start.through x.due=true ∧ (∀ s,e.stop=some s → x.due.earlier s=true) :=
  let r := (force_iff ..).mp h
  ⟨r.2.2.2.1,r.2.2.2.2.1⟩

theorem later (u v x t r) (h : review u v x t=some r)
    (ok : Ground.Record v (initial x) t)
    (careful : Ground.effort (initial x) t=.yes)
    (grade : Ground.observed (initial x) t=none)
    (special : standard u x.facts.facts x.due=.risk)
    (endOfReview : locked x.facts.close t=true)
    (late : ∀ e∈x.facts.events,x.due.earlier e.start=true) :
    r.claim=some r.harm.openAmount := by
  apply (risk _ _ _ _ _ h ok careful grade special endOfReview).mpr
  rintro ⟨e,he,f⟩
  have j := (period x t e v f).1
  have g := late e he
  simp only [Moment.through_iff,Moment.before_iff] at g j
  omega
end Dogma.Redress.Fault.Chance.Beginning
