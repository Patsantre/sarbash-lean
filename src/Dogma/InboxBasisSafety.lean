import Dogma.InboxBasisProof
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)



variable {v : Reading} {s : Packet} {q : Question} {l : Pair.Letter}
    {i : Integrated.Request} {d : Stamp} {z : Integrated.Report} {xs : List Cell}
    {a b : Cell} {ys : List Rated}

theorem byID {f h} (p : Pair.From z f h) :
    FilingReview.basis z.answer.principal h.e.claim.source=
      .eligible h.e.second h.e.claim := by
  rw [(Pair.matchSource _ _ _ p).2.2.1]
  have g := p.1
  simp only [extract,bind,Except.bind,pure,Except.pure] at g
  split at g <;> try contradiction
  split at g <;> try contradiction
  split at g <;> try contradiction
  split at g <;> try contradiction
  rw [← Except.ok.inj g]
  assumption

theorem oneID (h : PathOK v s q z l xs) (x : a ∈ xs) (y : b ∈ xs)
    (same : a.history.e.claim.source=b.history.e.claim.source) : a=b := by
  obtain ⟨_,_,_,_,_,all⟩ := source _ _ _ _ _ _ h
  obtain ⟨_,_,u⟩ := all _ x
  obtain ⟨_,_,w⟩ := all _ y
  have left := byID u
  rw [same,byID w] at left
  have eq := (FilingReview.Basis.eligible.inj left).1
  obtain ⟨_,_,_,g⟩ := h
  rcases relative _ _ _ _ _ g _ _ x y with eq'|j|j
  · exact eq'
  · have lt : before a.history.e.second b.history.e.second=true := j.1
    simp [eq,before] at lt
  · have lt : before b.history.e.second a.history.e.second=true := j.1
    simp [eq,before] at lt

theorem uniqueReceipt (r : Observed v i d z) (g : PathOK v s q z l xs)
    (u : a ∈ xs) (w : b ∈ xs) {m n : Model.Recourse}
    (x : m ∈ a.history.actual.payments) (y : n ∈ b.history.actual.payments)
    (same : m.payment=n.payment) : a=b ∧ m=n := by
  obtain ⟨eq,h⟩ := (noReuse r g a b u w m n x y).1 same
  exact ⟨oneID g u w h,eq⟩

theorem once (h : Valid v s q l a) :
    a.history.actual.paid≤a.history.e.claim.limit ∧
    (a.history.cash.fromCreditor=0 ∨ a.history.cash.fromDebtor=0) := by
  have j := h.2.2.2
  unfold Agrees at j
  split at j
  · next g =>
    have ok := j.1
    unfold Common.History.permitted at ok
    rw [Bool.and_eq_true,g.2] at ok
    obtain ⟨sum,p⟩ := ok
    have fits := only_once (Bool.and_eq_true _ _ |>.mp p).2
    rw [←(beq_iff_eq ..).mp sum]
    exact fits
  · exact Pair.limit _ _ _ j.2

theorem budget (h : Joint v s q l xs) :
    Series.nowPaid (xs.map previousRow)≤Series.limits (xs.map previousRow) := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons j _ _ ih => exact Nat.add_le_add (once j).1 ih

theorem letters (g : Admissible s ys)
    (h : PathOK v s q z (digest s.asOf ys) xs) (m : a ∈ xs) :
    Bundle.OfLetters s.asOf (atEvent a.history.e.second) ys a.facts := by
  obtain ⟨_,_,_,_,_,all⟩ := source _ _ _ _ _ _ h
  obtain ⟨_,_,u⟩ := all _ m
  obtain ⟨_,_,_,j⟩ := h
  have k := (localValid _ _ _ _ _ j a m).2.1
  obtain ⟨r,p,t,y,_⟩ := ((Positions.actual _ _ _ u.1 _).mp k).1
  have snd := supportedFacts s ys .dispatch g (instant a.history.e.obligation.paid)
    (atEvent a.history.e.second) a.facts.sent a.facts.timelySend r p
  have got := supportedFacts s ys .delivery g (instant a.history.e.obligation.paid)
    (atEvent a.history.e.second) a.facts.delivered a.facts.timelyDelivery
    ((Evidence.meet_iff ..).mp t).1 y
  exact ⟨snd.1,got.1,snd.2,got.2⟩

theorem criteria (g : Admissible s ys) (h : Valid v s q (digest s.asOf ys) a) :
    let p := useRights s q (digest s.asOf ys) a
    let expired := Breach s ys q.plan.notice.trigger
    (p.refund=true ↔ a.facts.noRetention=true ∧ (q.basis≠.both ∨ expired)) ∧
    (p.regress=true ↔ ((v=.separate ∨ a.facts.noRetention=true) ∧
      Grounds.Independent q.plan.notice a.facts) ∧ (q.basis=.atExpense ∨ expired)) := by
  have n := (narrow_iff s q (digest s.asOf ys) a.prima (useRights s q (digest s.asOf ys) a)).mp rfl
  dsimp only
  rw [←lapse _ _ _ g,←h.2.2.1.2,←h.2.2.1.1]
  exact n

theorem restitution (h : Valid v s q l a) (debtor creditor value balance) :
    a.consequence=.regular (.due debtor creditor value balance) ↔
      a.facts.noRetention=true ∧
      Supported a.history q.plan (useRights s q l a) debtor creditor value balance := by
  rw [← ((decision_iff ..).mpr h.2.2.2).1]
  exact back ..

theorem withheld (h : Valid v s q l a) :
    a.consequence=.retention ↔ a.facts.noRetention=false ∧
      a.history.pick q.plan.election=some .repeatRegress := by
  have j := h.2.2.2
  unfold Agrees at j
  split at j
  · next k => exact iff_of_true j.2.2 k
  · next k => rw [j.1];simp [k]


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
