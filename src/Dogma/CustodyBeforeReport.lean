import Dogma.CustodyBeforeOffer
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared.PreRequest
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference

def record (k0 : Timing) (mode : Identification) (u : Relation) (w : Past.Sequence) (clock : Window) (v : When)
    (scope : Scope) (c : Cause) (d : DebtPaper) (cs : Citations) (i : Input) (g : Meeting.Step) := do
  let o ← i.offer
  let a ← screen k0 u cs w clock v scope c i
  let z ← a.2.protectedPart
  if Meeting.matchOffer i o g && reconcile i d o g then
    let y ← inspectFor d u cs v (index mode d i g)
    if y.1.original==a.2.account.original then some (a,z,y) else none
  else none

theorem record_iff (k0 mode u w clock v scope c d cs i g a z y) :
    record k0 mode u w clock v scope c d cs i g = some (a,z,y) ↔
      (∃ o, i.offer=some o ∧ Meeting.Follows i o g ∧ Intact i d o g) ∧
      screen k0 u cs w clock v scope c i=some a ∧ a.2.protectedPart=some z ∧
      OnlyPaper d cs (index mode d i g) ∧
      EarlyReceiptReference.inspect u cs v (index mode d i g)=some y ∧
      y.1.original=a.2.account.original := by
  simp only [record,bind,Option.bind_eq_some,Defects.if_result,beq_iff_eq,
    Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,Meeting.follows_iff,intact,inspectFor_iff]
  constructor
  · rintro ⟨o,m,_,b,_,p,u,_,⟨x,k⟩,l,rfl,rfl,rfl⟩
    exact ⟨⟨o,m,u⟩,b,p,x,k,l⟩
  · rintro ⟨⟨o,m,k⟩,b,p,x,t,l⟩
    exact ⟨o,m,_,b,_,p,k,_,⟨x,t⟩,l,rfl,rfl,rfl⟩


theorem paidOnce {k0 mode u w clock v scope c d cs i g h r z s n m ns}
    (e : record k0 mode u w clock v scope c d cs i g=some ((h,r),z,s,n,m,ns)) :
    z.lo=total i.ledger.entries ∧ z.hi=z.lo+g.item.paid.what.units ∧
    n+m=z.hi ∧ s.left+g.item.paid.what.units=r.account.left ∧
    n+m+s.left=s.original.units := by
  obtain ⟨⟨o,k,j,_⟩,a,p,_,t,l⟩ := (record_iff ..).mp e
  obtain ⟨x,_,f⟩ := (range_iff k0 u cs w clock v scope c i z).mp (by rw [a];exact p)
  obtain ⟨o',q,_,_,_,rfl⟩ := f
  change i.offer=some o' at q
  cases Option.some.inj (q.symm.trans k)
  obtain ⟨b,_,m1,m2,_,_,m3,_⟩ := (EarlyReceiptReference.inspect_iff ..).mp t
  obtain ⟨_,kbook,_,e₁⟩ := (screen_iff ..).mp a
  have m4 := (Copies.money kbook.1 v).2
  have debt : total i.ledger.entries + r.account.left = r.account.original.units := by
    rw [←e₁]; exact m4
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

theorem rejected {k0 mode u w clock v scope c d cs} {i : Input} {g : Meeting.Step} {o r k}
    (m : i.offer=some o) (a : o.reply=some r) (b : statedNumber r=some k)
    (again : (visible g.cut g.item).bind statedNumber=some k) :
    record k0 mode u w clock v scope c d cs i g=none := by
  cases j : record k0 mode u w clock v scope c d cs i g with
  | none => rfl
  | some y =>
    obtain ⟨z,f,h⟩ := y
    obtain ⟨⟨o',q,_,l⟩,_⟩ := (record_iff ..).mp j
    have e := Option.some.inj (m.symm.trans q)
    subst o'
    exact False.elim (forbidden _ _ m a b l g.item (by simp [Meeting.append,Joint.append]) again)


def overview (k0 mode u w clock v scope c d cs i g) :=
  (record k0 mode u w clock v scope c d cs i g).map fun y =>
    let a := build i g
    (a,y.1,y.2.1,actual a y.2.2)

theorem overview_iff (k0 mode u w clock v scope c d cs i g a r z s) :
    overview k0 mode u w clock v scope c d cs i g=some (a,r,z,s) ↔
      a=build i g ∧ (∃ o,i.offer=some o ∧ Meeting.Follows i o g ∧ Intact i d o g) ∧
      screen k0 u cs w clock v scope c i=some r ∧ r.2.protectedPart=some z ∧
      OnlyPaper d cs (index mode d i g) ∧
      ∃ y,EarlyReceiptReference.inspect u cs v (index mode d i g)=some y ∧
        y.1.original=r.2.account.original ∧ s=actual a y := by
  rw [overview,Option.map_eq_some']
  constructor
  · rintro ⟨⟨r',z',y⟩,j,p⟩
    simp only [Prod.mk.injEq] at p
    obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    obtain ⟨t,k,f,h,b,l⟩ := (record_iff ..).mp j
    exact ⟨rfl,t,k,f,h,y,b,l,rfl⟩
  rintro ⟨rfl,t,k,f,h,y,b,l,rfl⟩
  exact ⟨(r,z,y),(record_iff ..).mpr ⟨t,k,f,h,b,l⟩,rfl⟩

theorem once {k0 mode u w clock v scope c d cs i g a r z s k}
    (h : overview k0 mode u w clock v scope c d cs i g=some (a,r,z,s))
    (m : retainedNumber a=some k) :
    Unused a ∧ (∀ n ∈ s.2.2.2,n.original=false) ∧
    s.2.1+s.2.2.1=z.hi ∧ s.1.left+g.item.paid.what.units=r.2.account.left := by
  obtain ⟨rfl,⟨o,e,t,j⟩,f,p,n,y,k',l,rfl⟩ := (overview_iff ..).mp h
  obtain ⟨b,v'⟩ := r
  obtain ⟨a',g',c',ds⟩ := y
  have ok := (record_iff ..).mpr ⟨⟨o,e,t,j⟩,f,p,n,k',l⟩
  have bal := (paidOnce ok).2.2
  refine ⟨j.2,?_,bal.1,bal.2.1⟩
  intro d u
  obtain ⟨_,_,_,p',_⟩ := (separate ..).mp u
  simp [p',m]

theorem twice {i : Input} {g : Meeting.Step} {o r k}
    (m : i.offer=some o) (a : o.reply=some r) (b : statedNumber r=some k)
    (again : (visible g.cut g.item).bind statedNumber=some k)
    (k0 mode u w clock v scope c d cs) : overview k0 mode u w clock v scope c d cs i g=none := by
  unfold overview
  rw [rejected m a b again]
  rfl

theorem sameReport (k0 mode u w clock v scope c d cs) (i : Input) (g : Meeting.Step)
    (e : ∀ o, i.offer=some o → early o=false) :
    overview k0 mode u w clock v scope c d cs i g =
      Shared.overview mode u w clock v scope c d cs i g := by
  simp only [overview,Shared.overview,record,Shared.record,legacy k0 u cs w clock v scope c i e]

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared.PreRequest
