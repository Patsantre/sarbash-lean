import Dogma.ChannelPayment
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)

variable {i : Integrated.Request} {s s' : Packet} {q : Question} {z z' : Integrated.Report}
  {u u' : Answer} {b b' : Hearing} {ys ys' : List Rated} {k k' : Series.Version}
  {x y : Series.Entry}

def context (x : Series.Entry) :=
  (x.row.facts.noRetention,x.row.facts.otherKnowledge,x.row.facts.avertible)

theorem responds (m : Case i s q z u ys b k) (p : x ∈ k.course) :
    Bundle.OfLetters s.asOf (atEvent x.history.e.second) ys x.row.facts ∧
    decideRights q.plan.notice x.row.facts=x.row.rights ∧
    assess x.history q.plan (Hearing.rights s q b x)=x.row.result := by
  have w := witness m
  have v := determined w p
  have e := v.2.2.2.1
  simp only [Hearing.rights,sameGate] at e
  have dates := lettersAtCost w p
  exact ⟨dates,(rights_iff ..).mpr v.2.1,e⟩

theorem rightsFixed (a : Case i s q z u ys b k) (w : Case i s' q z' u' ys' b' k')
    (g : Fixed q s ys s' ys') (hx : x ∈ k.course) (hy : y ∈ k'.course)
    (money : abstractMail x.history=abstractMail y.history) (outside : context x=context y) :
    Hearing.rights s q b x=Hearing.rights s' q b' y := by
  have time := congrArg (fun h : Common.History => h.e.second) money
  change x.history.e.second=y.history.e.second at time
  obtain ⟨⟨_,got,l,r⟩,px,_⟩ := responds a hx
  obtain ⟨⟨_,got',l',r'⟩,py,_⟩ := responds w hy
  rw [time] at got l r
  have gateEq := (gate_unchanged a w g).2
  simp only [Hearing.rights,gateEq,←px,←py]
  have h := (unchanged g.1 (atEvent y.history.e.second)).2.1
  simp only [context,Prod.mk.injEq] at outside
  have k : q.plan.notice.test≠.literal → x.row.facts.delivered=y.row.facts.delivered := by
    intro n
    exact got.trans ((unchanged (g.2 n) _).1.trans got'.symm)
  cases e : q.plan.notice.trigger with
  | dispatch =>
    rw [e] at h
    have same := l.trans (h.trans l'.symm)
    simp only [decideRights,e,same,outside.1,outside.2.1,outside.2.2]
    cases t : q.plan.notice.test <;> first | rfl | rw [k (by simp [t])]
  | delivery =>
    rw [e] at h
    have same := r.trans (h.trans r'.symm)
    simp only [decideRights,e,same,outside.1,outside.2.1,outside.2.2]
    cases t : q.plan.notice.test <;> first | rfl | rw [k (by simp [t])]

open ReturnToDebtor (view View)

theorem viewFixed (a : Case i s q z u ys b k) (w : Case i s' q z' u' ys' b' k')
    (g : Fixed q s ys s' ys') (hx : x ∈ k.course) (hy : y ∈ k'.course)
    (money : abstractMail x.history=abstractMail y.history) (outside : context x=context y) :
    ReturnToDebtor.view s q b x=ReturnToDebtor.view s' q b' y := by
  have right := rightsFixed a w g hx hy money outside
  let tuple (h : Common.History) (v : Rights) : ReturnToDebtor.View :=
    ⟨⟨h.e.claim.source,h.actual.proposed,h.actual.payments,h.actual.paid,h.file.received,
      h.returned,h.filedFully,h.pick q.plan.election,v,assess h q.plan v⟩,
      h.e.claim.debtor,h.file.creditor,h.e.claim.limit,h.cash.fromCreditor⟩
  have left : ReturnToDebtor.view s q b x=tuple (abstractMail x.history) (Hearing.rights s q b x) := by
    simp only [ReturnToDebtor.view,inspectLine,←(responds a hx).2.2]
    rfl
  have right' : ReturnToDebtor.view s' q b' y=tuple (abstractMail y.history) (Hearing.rights s' q b' y) := by
    simp only [ReturnToDebtor.view,inspectLine,←(responds w hy).2.2]
    rfl
  rw [left,right',right,money]

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
