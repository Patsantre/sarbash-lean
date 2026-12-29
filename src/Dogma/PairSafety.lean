import Dogma.PairReport
set_option autoImplicit false
namespace Dogma.Repeat.Common.Pair
open Life Life.Ledger Mixed Revision Integrated

theorem actual (i z s h) (r : Integrated.Recorded i z) (fromZ : From z s h)
    (m : Model.Recourse) (seen : m ∈ h.actual.payments) :
    m.source=s.source ∧ h.recorded=some m.path ∧
    i.input.story.rules.reimbursements.filter (fun a => a.payment==m.payment)=[m] := by
  rw [fromZ.2] at seen ⊢
  change m ∈ z.answer.receipts.filter (fun a => a.source==s.source && a.path.pool==.excess) at seen
  obtain ⟨row,scope⟩ := List.mem_filter.mp seen
  simp only [Bool.and_eq_true,beq_iff_eq] at scope
  have source := scope.1
  have locked := (ProposalCheck.receipt_locks r.primary row).1
  refine ⟨source,?_,?_⟩
  · change z.answer.choice s.source=_
    rw [← source,Revision.Answer.choice,locked]; rfl
  rw [ProposalCheck.receipt_list r.primary] at row
  obtain ⟨e,inside,hit⟩ := Joint.collect.mp row
  obtain ⟨_,auth,_⟩ := DerivedReturn.row_authorized (b:=fun _ => {}) (fun _ => Nat.zero_le _)
    (accepted r.primary).2.2.1 inside
  obtain ⟨tag,_,_,_,_,_,_,_,mark,_⟩ := DerivedReturn.details auth
  have event := (beq_iff_eq ..).mp (List.mem_filter.mp hit).2
  rw [mark] at hit
  have eq : m=tag := by simpa using hit
  rw [event,eq]
  exact mark

theorem noReuse (i v f d) (ok : examine i v f=some d) (m n : Model.Recourse)
    (left : m ∈ d.a.actual.payments) (right : n ∈ d.b.actual.payments) :
    m.payment≠n.payment ∧ m.source≠n.source ∧
    (∀ p, d.a.pick p=some m.path ∧ d.b.pick p=some n.path) := by
  obtain ⟨z,r,_,a,b,ne,_⟩ := (examine_iff ..).mp ok
  obtain ⟨s,p,x⟩ := actual _ _ _ _ r a m left
  obtain ⟨t,q,y⟩ := actual _ _ _ _ r b n right
  have other : m.source≠n.source := by rw [s,t]; exact ne
  refine ⟨?_,other,fun k => ⟨bindingPayment _ k _ p left,bindingPayment _ k _ q right⟩⟩
  intro same
  rw [same,y] at x
  have h : n=m := (List.cons.inj x).1
  exact other (congrArg Model.Recourse.source h.symm)

theorem limit (h : History) (q : Plan) (p : Rights)
    (ok : assess h q p ≠ .incompatible) :
    h.actual.paid ≤ h.e.claim.limit ∧ (h.cash.fromCreditor=0 ∨ h.cash.fromDebtor=0) := by
  have pay : h.permitted q.election p=true := by
    unfold assess at ok
    split at ok
    · assumption
    contradiction
  unfold History.permitted at pay
  rw [Bool.and_eq_true] at pay
  obtain ⟨sum,good⟩ := pay
  rw [beq_iff_eq] at sum
  rw [← sum]
  split at good
  · rw [beq_iff_eq] at good
    have z : h.cash.fromCreditor + h.cash.fromDebtor=0 := sum.trans good
    exact ⟨by rw [z]; exact Nat.zero_le _,.inl (by omega)⟩
  · rw [Bool.and_eq_true] at good
    exact only_once good.2
  · rw [Bool.and_eq_true] at good
    exact only_once good.2
  contradiction

theorem twoLimits (i v f d) (ok : examine i v f=some d) (x y : Row)
    (mem : (x,y) ∈ d.both) :
    d.a.actual.paid ≤ d.a.e.claim.limit ∧ d.b.actual.paid ≤ d.b.e.claim.limit ∧
    d.a.actual.paid+d.b.actual.paid ≤ d.a.e.claim.limit+d.b.e.claim.limit ∧
    (d.a.cash.fromCreditor=0 ∨ d.a.cash.fromDebtor=0) ∧
    (d.b.cash.fromCreditor=0 ∨ d.b.cash.fromDebtor=0) := by
  obtain ⟨⟨_,_,_,u⟩,⟨_,_,_,w⟩,p,q,_⟩ := ((oneDuty _ _ _ _ ok).2.2.2.2.2 _ _).mp mem
  rw [← u] at p
  rw [← w] at q
  obtain ⟨l,lc⟩ := limit _ _ _ p
  obtain ⟨r,rc⟩ := limit _ _ _ q
  exact ⟨l,r,Nat.add_le_add l r,lc,rc⟩

theorem sameRoute (i v f d) (ok : examine i v f=some d) (x y : Row) (mem : (x,y) ∈ d.both)
    (u : f.unit=.together) (m n : Model.Recourse)
    (left : m ∈ d.a.actual.payments) (right : n ∈ d.b.actual.payments) : m.path=n.path := by
  obtain ⟨_,_,_,_,_,policy⟩ := ((oneDuty _ _ _ _ ok).2.2.2.2.2 _ _).mp mem
  obtain ⟨l,r⟩ := (noReuse _ _ _ _ ok m n left right).2.2 f.plan.election
  exact policy u _ _ l r

end Dogma.Repeat.Common.Pair
