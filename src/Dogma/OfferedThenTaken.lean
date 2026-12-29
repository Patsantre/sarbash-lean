import Dogma.EarlyReceiptReferenceDomain
import Dogma.RefusalPastClaim




set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Meeting
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference

structure Step where
  item : Entry
  cut : Moment
  extra : List Sheet

def append (i : Input) (g : Step) : Ledger :=
  let a := i.ledger
  ⟨{a.file with cut:=g.cut},a.entries++[g.item],a.sheets++g.extra⟩

def matchOffer (i : Input) (o : Offer) (g : Step) :=
  let e := g.item
  e.paid.uid==o.act.uid && e.paid.deal==o.act.deal && e.paid.what==o.act.what &&
  e.papers==o.papers && i.ledger.file.cut.earlier e.paid.time &&
  e.paid.time.through g.cut && o.ended.all (fun d => e.paid.time.through d) &&
  g.extra.all (fun s => i.ledger.file.cut.earlier s.time && s.time.through g.cut)

def Follows (i : Input) (o : Offer) (g : Step) :=
  let e := g.item
  e.paid.uid=o.act.uid ∧ e.paid.deal=o.act.deal ∧ e.paid.what=o.act.what ∧
  e.papers=o.papers ∧ i.ledger.file.cut.earlier e.paid.time=true ∧
  e.paid.time.through g.cut=true ∧ (∀ d, o.ended=some d → e.paid.time.through d=true) ∧
  ∀ s ∈ g.extra, i.ledger.file.cut.earlier s.time=true ∧ s.time.through g.cut=true

theorem follows_iff (i o g) : matchOffer i o g=true ↔ Follows i o g := by
  cases j : o.ended <;> simp [matchOffer,Follows,List.all_eq_true,Option.all,j,and_assoc]

def inspect (u : Relation) (w : Past.Sequence) (clock : Window) (v : When)
    (scope : Scope) (c : Cause) (d : DebtPaper) (cs : Citations) (i : Input) (g : Step) := do
  let o ← i.offer
  let a ← Past.read u w clock v scope c i
  let z ← a.2.protectedPart
  if matchOffer i o g then
    let y ← inspectFor d u cs v (append i g)
    if y.1.original==a.2.account.original then some (a,z,y) else none
  else none

theorem inspect_iff (u w clock v scope c d cs i g a z y) :
    inspect u w clock v scope c d cs i g = some (a,z,y) ↔
      (∃ o, i.offer=some o ∧ Follows i o g) ∧
      Past.read u w clock v scope c i=some a ∧ a.2.protectedPart=some z ∧
      OnlyPaper d cs (append i g) ∧
      EarlyReceiptReference.inspect u cs v (append i g)=some y ∧
      y.1.original=a.2.account.original := by
  simp only [inspect,bind,Option.bind_eq_some,Defects.if_result,beq_iff_eq,
    Option.some.injEq,Prod.mk.injEq,follows_iff,inspectFor_iff]
  constructor
  · rintro ⟨o,m,_,b,_,p,u,_,⟨x,k⟩,l,rfl,rfl,rfl⟩
    exact ⟨⟨o,m,u⟩,b,p,x,k,l⟩
  · rintro ⟨⟨o,m,k⟩,b,p,x,t,l⟩
    exact ⟨o,m,_,b,_,p,k,_,⟨x,t⟩,l,rfl,rfl,rfl⟩

theorem volume (xs : List Entry) (e : Entry) :
    total (xs++[e])=total xs+e.paid.what.units := by
  induction xs with
  | nil => simp [total]
  | cons x xs h => simp [total,h,Nat.add_assoc]

theorem paidOnce {u w clock v scope c d cs i g h r z s n m ns}
    (e : inspect u w clock v scope c d cs i g=some ((h,r),z,s,n,m,ns)) :
    z.lo=total i.ledger.entries ∧ z.hi=z.lo+g.item.paid.what.units ∧
    n+m=z.hi ∧ s.left+g.item.paid.what.units=r.account.left ∧
    n+m+s.left=s.original.units := by
  obtain ⟨⟨o,k,j⟩,a,p,_,t,l⟩ := (inspect_iff ..).mp e
  obtain ⟨x,_,f⟩ := (Past.range_iff u w clock v scope c i z).mp (by rw [a];exact p)
  obtain ⟨o',q,_,_,_,rfl⟩ := f
  change i.offer=some o' at q
  cases Option.some.inj (q.symm.trans k)
  obtain ⟨b,_,m1,m2,_,_,m3,_⟩ := (EarlyReceiptReference.inspect_iff ..).mp t
  have m4 := (Past.money a).2
  change s.original=r.account.original at l
  have units := congrArg Delivery.units j.2.2.1
  change n+m=total (i.ledger.entries++[g.item]) at m3
  change total (i.ledger.entries++[g.item])+s.left=b.base.units at m2
  rw [volume] at m2 m3
  change total i.ledger.entries=total i.ledger.entries ∧
    total i.ledger.entries+o.act.what.units=total i.ledger.entries+g.item.paid.what.units ∧
    n+m=total i.ledger.entries+o.act.what.units ∧ _
  rw [←m1,l] at m2
  rw [l]
  omega
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Meeting
