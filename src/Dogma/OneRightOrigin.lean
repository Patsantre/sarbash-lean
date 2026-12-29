import Dogma.OneRightView



set_option autoImplicit false
namespace Dogma.Backing.Return.RetainedRight.Common
open Cession (Right Share)
open Cession.Votes (Facts)

structure Origin where
  title : Right
  issueRow : Item Delivery
  permission : Facts
  issued : Share
  surety : Person

def trace (o : Origin) (f : File) (r : Right) (e : Item Delivery) (facts : Facts) :=
  if o.surety == f.first.link.provider && decide (accept o.issueRow ∈ (current f).rows) &&
    (issue f.first.link.main).direct o.issueRow &&
    decide (shares o.title o.issueRow o.permission=some o.issued) &&
    decide (o.issued.acquired=r) && f.first.link.main.direct e && e.time.through f.cut &&
    !(e.time.through o.issueRow.time)
  then shares r e facts else none

def Proven (o : Origin) (f : File) (r : Right) (e : Item Delivery) (facts : Facts) (p : Share) :=
  o.surety=f.first.link.provider ∧ Signed (current f).rows o.issueRow ∧
    Qualifies (issue f.first.link.main) o.issueRow ∧
    shares o.title o.issueRow o.permission=some o.issued ∧ o.issued.acquired=r ∧
    Qualifies f.first.link.main e ∧ e.time.through f.cut=true ∧
    e.time.through o.issueRow.time=false ∧ shares r e facts=some p

theorem trace_iff (o f r e facts p) :
    trace o f r e facts=some p ↔ Proven o f r e facts p := by
  unfold trace
  have gate (z : Bool) (w : Option Share) :
      (if z then w else none) = some p ↔ z=true ∧ w=some p := by cases z <;> simp
  rw [gate]
  simp [Proven,Signed,accept,direct_iff,and_assoc]

theorem retains (o f r e facts p) (h : trace o f r e facts=some p) :
    r={o.title with b:={o.title.b with creditor:=o.issueRow.what.recipient, units:=o.issueRow.what.units}} ∧
    p.acquired={o.title with b:={o.title.b with creditor:=e.what.recipient, units:=e.what.units}} ∧
    p.prior={o.title with b:={o.title.b with creditor:=o.issueRow.what.recipient, units:=o.issueRow.what.units-e.what.units}} ∧
    o.issued.source=o.issueRow.uid ∧ o.issued.atDate=o.issueRow.time ∧
    p.source=e.uid ∧ p.atDate=e.time := by
  obtain ⟨_,_,_,issued,eq,_,_,_,back⟩ := (trace_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,old,id,date⟩ := (shares_iff ..).mp issued
  obtain ⟨_,_,_,_,_,left,ret,uid,t⟩ := (shares_iff ..).mp back
  rw [← eq,old] at left ret ⊢
  exact ⟨rfl,ret,left,id,date,uid,t⟩

theorem uniqueHeld (o f r t e facts p q)
    (a : trace o f r e facts=some p) (b : trace o f t e facts=some q) :
    r=t ∧ p=q := by
  have eq := (retains _ _ _ _ _ _ a).1.trans (retains _ _ _ _ _ _ b).1.symm
  subst t
  exact ⟨rfl,Option.some.inj (a.symm.trans b)⟩

theorem current_add (f : File) (e : Item Delivery) (h : e.time.through f.cut=true) :
    current (add f e) = add (current f) e := by
  have lemma1 (ys : List Entry) :
      (ys++[accept e]).filter (fun a => a.act.time.through f.cut)=
        (ys.filter (fun a => a.act.time.through f.cut))++[accept e] := by
    induction ys with
    | nil => simp [List.filter,accept,h]
    | cons a as ih =>
      cases k : a.act.time.through f.cut <;> simp [List.filter,k,ih]
  simp [current,add,lemma1]

def certify (v : Reading) (id : Evidence) (o : Origin) (f : File)
    (r : Right) (e : Item Delivery) (facts : Facts) :=
  match trace o f r e facts with
  | none => []
  | some p => (together v id f).bind fun (a,b) =>
    ((together v id (add f e)).filter fun z : Report × Report =>
      r.b.units == a.debt.balance && z.1.applies == a.applies &&
      z.2.applies == b.applies).map fun k : Report × Report => (a,b,k.1,k.2,p)

theorem certify_iff (v id o f r e facts a b c d p) :
    (a,b,c,d,p) ∈ certify v id o f r e facts ↔
      Proven o f r e facts p ∧ Whole v id f a b ∧ Whole v id (add f e) c d ∧
      r.b.units=a.debt.balance ∧ c.applies=a.applies ∧ d.applies=b.applies := by
  rw [← trace_iff,← pair_iff,← pair_iff]
  have ex (P : Report × Report → Prop) : (∃ z, P z) ↔ ∃ a b, P (a,b) := by
    constructor
    · rintro ⟨⟨x,y⟩,k⟩; exact ⟨x,y,k⟩
    · rintro ⟨x,y,k⟩; exact ⟨(x,y),k⟩
  unfold certify
  cases trace o f r e facts <;>
    simp [Joint.collect,ex,List.mem_map,List.mem_filter,and_assoc]

  constructor
  · rintro ⟨x,y,one,u,w,two,qty,xu,yw,rfl,rfl,rfl,rfl,eq⟩
    exact ⟨eq,one,two,qty,xu,yw⟩
  rintro ⟨eq,one,two,qty,xu,yw⟩
  exact ⟨a,b,one,c,d,two,qty,xu,yw,rfl,rfl,rfl,rfl,eq⟩

theorem oneReturn {v id o f r e facts a b c d p}
    (u : (a,b,c,d,p) ∈ certify v id o f r e facts) :
    a.subject=.right o.title.b.key ∧ c.subject=a.subject ∧ d=b ∧
    c.debt.balance+e.what.units=a.debt.balance ∧
    p.prior={o.title with b:={o.title.b with creditor:=a.debt.debtor, units:=c.debt.balance}} ∧
    p.acquired={o.title with b:={o.title.b with creditor:=a.debt.creditor, units:=e.what.units}} ∧ c.rights.contractual=0 := by
  obtain ⟨t,old,new,qty,_,same⟩ := (certify_iff ..).mp u
  have k := (retains _ _ _ _ _ _ ((trace_iff ..).mpr t)).1
  obtain ⟨_,_,_,_,_,back,time,_,checked⟩ := t
  have x := (List.mem_filter.mp ((pair_iff ..).mpr old)).1
  have y := (List.mem_filter.mp ((pair_iff ..).mpr new)).1
  rw [current_add f e time] at y
  obtain ⟨_,_,_,amt,_,counter⟩ := partialReturn x y same time back
  obtain ⟨first,second,deb,left,right,_,_,end1⟩ :=
    returnShare x y same time back qty checked
  change p.prior={r with b:={r.b with units:=c.debt.balance}} at left
  have dd : o.issueRow.what.recipient=a.debt.debtor := by rw [k] at deb; exact deb
  rw [k] at first left right
  rw [← dd]
  exact ⟨first,second,counter,amt,left,right,end1⟩
end Dogma.Backing.Return.RetainedRight.Common
