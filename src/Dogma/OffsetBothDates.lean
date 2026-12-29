import Dogma.OffsetRecourse
set_option autoImplicit false
namespace Dogma.Plural.Against.Timeline
open Passive

def policy (q : Inquiry) : Offset.Hearing.Policy := {view:={expiry:=q.rule}}

theorem independent (q : Inquiry) (birth : Moment) :
    Offset.Hearing.adjusted (policy q) (hearing q birth)=paired q ∧
    (paired q).passive.permittedEarly=q.canPrepay ∧
    (paired q).active.permittedEarly=
      (match q.a.speaker with | .borrower => q.a.price.permittedEarly | .lender => q.loanLaw) := by
  cases s : q.a.speaker <;>
    simp [Offset.Hearing.adjusted,hearing,policy,paired,named,Assess.dated,counter,net,s]

theorem bothRoles (q : Inquiry) :
    ((named q).active.permittedEarly,(named q).passive.permittedEarly)=
      (match q.a.speaker with
      | .borrower => (q.a.price.permittedEarly,q.loanLaw)
      | .lender => (q.loanLaw,q.a.price.permittedEarly)) := by
  cases s : q.a.speaker <;> simp [named,Assess.dated,counter,net,s]

theorem bothDates (q : Inquiry) (z : AccountPair) (born : Moment) (h : run q=some z)
    (loan : born.through q.a.said.time=true) :
    (Offset.Hearing.verdict (policy q) (hearing q born) q.t).allows true=true ↔ enough q := by
  have order := (Project.origin ..).mp ((gate ..).mp ((gives ..).mp h).1).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,time⟩ := order
  have ok : (hearing q born).availableRight=.yes ∧ (hearing q born).prohibited=false ∧
      (hearing q born).d=named q := by
    cases e : q.a.speaker <;> simp [hearing,e]
  have ab (k : Moment) (s : (named q).notice.time.through k=true) :
      (hearing q born).bornActive.through k=true ∧
      (hearing q born).bornPassive.through k=true := by
    have eq : (named q).notice=q.a.said := recorded q
    rw [eq] at s
    cases e : q.a.speaker <;> simp only [hearing,e]
    all_goals simp only [Moment.through_iff,Moment.before_iff] at *;omega
  rw [Offset.Hearing.possible]
  have factor (k) :
      (named q).notice.time.through k=true ∧ k.through q.t=true ∧
        (hearing q born).bornActive.through k=true ∧ (hearing q born).bornPassive.through k=true ∧
        Offset.Clear {expiry:=q.rule} (paired q) k ↔
      (named q).notice.time.through k=true ∧ k.through q.t=true ∧
        Offset.Clear {expiry:=q.rule} (paired q) k := by
    exact ⟨fun r => ⟨r.1,r.2.1,r.2.2.2.2⟩,fun r =>
      ⟨r.1,r.2.1,(ab k r.1).1,(ab k r.1).2,r.2.2⟩⟩
  simp only [Offset.Hearing.Test,ok.1,ok.2.1,ok.2.2,Offset.Hearing.point,
    (independent q born).1,enough,Offset.Eligible]
  simp [policy,Offset.operative,Evidence.allows,factor]
  <;> rfl

theorem byReceipt {q z} (born : Moment) (h : run q=some z)
    (s : born.through q.a.said.time=true) :
    0<z.extinguished ↔
      (Offset.Hearing.verdict (policy q) (hearing q born) q.t).allows true=true ∧
      0<(prior q).due ∧ 0<q.a.said.what.amount ∧
      feePaid q.a q.t (q.es.filter (earlier q.a))<q.a.price.b.units := by
  rw [(size h).1,bothDates q z born h s]

end Dogma.Plural.Against.Timeline
