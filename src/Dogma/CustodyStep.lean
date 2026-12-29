import Dogma.CustodyPaper



set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference


def inspect (u : Relation) (w : Past.Sequence) (clock : Window) (v : When)
    (scope : Scope) (c : Cause) (d : DebtPaper) (cs : Citations) (i : Input) (g : Meeting.Step) := do
  let o ← i.offer
  let a ← view u cs w clock v scope c i
  let z ← a.2.protectedPart
  if Meeting.matchOffer i o g && reconcile i d o g then
    let y ← inspectFor d u cs v (Meeting.append i g)
    if y.1.original==a.2.account.original then some (a,z,y) else none
  else none

theorem inspect_iff (u w clock v scope c d cs i g a z y) :
    inspect u w clock v scope c d cs i g = some (a,z,y) ↔
      (∃ o, i.offer=some o ∧ Meeting.Follows i o g ∧ Intact i d o g) ∧
      view u cs w clock v scope c i=some a ∧ a.2.protectedPart=some z ∧
      OnlyPaper d cs (Meeting.append i g) ∧
      EarlyReceiptReference.inspect u cs v (Meeting.append i g)=some y ∧
      y.1.original=a.2.account.original := by
  simp only [Custody.inspect,bind,Option.bind_eq_some,Defects.if_result,beq_iff_eq,
    Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,Meeting.follows_iff,intact,inspectFor_iff]
  constructor
  · rintro ⟨o,m,_,b,_,p,u,_,⟨x,k⟩,l,rfl,rfl,rfl⟩
    exact ⟨⟨o,m,u⟩,b,p,x,k,l⟩
  · rintro ⟨⟨o,m,k⟩,b,p,x,t,l⟩
    exact ⟨o,m,_,b,_,p,k,_,⟨x,t⟩,l,rfl,rfl,rfl⟩


theorem paidOnce {u w clock v scope c d cs i g h r z s n m ns}
    (e : Custody.inspect u w clock v scope c d cs i g=some ((h,r),z,s,n,m,ns)) :
    z.lo=total i.ledger.entries ∧ z.hi=z.lo+g.item.paid.what.units ∧
    n+m=z.hi ∧ s.left+g.item.paid.what.units=r.account.left ∧
    n+m+s.left=s.original.units := by
  obtain ⟨⟨o,k,j,_⟩,a,p,_,t,l⟩ := (Custody.inspect_iff ..).mp e
  obtain ⟨x,_,f⟩ := (range u cs w clock v scope c i z).mp (by rw [a];exact p)
  obtain ⟨o',q,_,_,_,rfl⟩ := f
  change i.offer=some o' at q
  cases Option.some.inj (q.symm.trans k)
  obtain ⟨b,_,m1,m2,_,_,m3,_⟩ := (EarlyReceiptReference.inspect_iff ..).mp t
  have m4 := (money a).2
  change s.original=r.account.original at l
  have units := congrArg Delivery.units j.2.2.1
  change n+m=total (i.ledger.entries++[g.item]) at m3
  change total (i.ledger.entries++[g.item])+s.left=b.base.units at m2
  rw [Meeting.volume] at m2 m3
  change total i.ledger.entries=total i.ledger.entries ∧
    total i.ledger.entries+o.act.what.units=total i.ledger.entries+g.item.paid.what.units ∧
    n+m=total i.ledger.entries+o.act.what.units ∧ _
  rw [←m1,l] at m2
  rw [l]
  omega

theorem rejected {u w clock v scope c d cs} {i : Input} {g : Meeting.Step} {o r k}
    (m : i.offer=some o) (a : o.reply=some r) (b : statedNumber r=some k)
    (again : (visible g.cut g.item).bind statedNumber=some k) :
    Custody.inspect u w clock v scope c d cs i g=none := by
  cases j : Custody.inspect u w clock v scope c d cs i g with
  | none => rfl
  | some y =>
    obtain ⟨z,f,h⟩ := y
    obtain ⟨⟨o',q,_,l⟩,_⟩ := (Custody.inspect_iff ..).mp j
    have e := Option.some.inj (m.symm.trans q)
    subst o'
    exact False.elim (forbidden _ _ m a b l g.item (by simp [Meeting.append,Joint.append]) again)

theorem previous {u w clock v scope c d cs i g a z y}
    (e : Meeting.inspect u w clock v scope c d cs i g=some (a,z,y)) :
    Custody.inspect u w clock v scope c d cs i g=some (a,z,y) ↔
      ∃ o,i.offer=some o ∧ Intact i d o g := by
  obtain ⟨⟨o,q,j⟩,h,l,t⟩ := (Meeting.inspect_iff ..).mp e
  rw [Custody.inspect_iff]
  constructor
  · rintro ⟨⟨o',m,_,k⟩,_⟩
    exact ⟨o',m,k⟩
  rintro ⟨o',m,k⟩
  cases Option.some.inj (m.symm.trans q)
  obtain ⟨b,r⟩ := a
  exact ⟨⟨_,m,j,k⟩,preserve _ h,l,t⟩
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
