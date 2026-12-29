import Dogma.OriginalReceipt



set_option autoImplicit false
namespace Dogma.Personal.OriginalReceipt
open Transfer Transfer.SuretyOutcome Papers
open Listing (Sheet Viewpoint Status required relevant matching)
open Listing.Bundle (Packet inventory filing packages unissued account)



structure Duty where
  creditor : Person
  surety : Person
  debt : Bond
  instrument : Key
  receipt : Key
  since : Moment
  amount : Nat
  reading : Viewpoint
  deriving Repr, DecidableEq

structure Report where
  title : Result
  payment : Cession.Receipt
  excess : Nat
  duty : Option Duty
  papers : Status
  deriving Repr, DecidableEq

def rule (c : Cover) := Exceptions.retains c.reading c.i .documents c.rules

def obligation (c : Cover) (a : Joint) (v : Viewpoint) (z : Result) : Option Duty :=
  if rule c = some true then
    some ⟨c.i.creditor,c.i.surety,c.original,c.i.id,a.actual.uid,z.date,z.successor.units,v⟩
  else none

def report (c : Cover) (a : Joint) (v : Viewpoint) (f : Listing.File)
    (es : List Packet) (z : Result) : Report :=
  ⟨z,⟨c.i.id,a.actual,z.successor.units⟩,a.actual.what.units-z.successor.units,
    obligation c a v z,inventory c a v f es⟩

def read (c a v f es) := (transfer c a).map (report c a v f es)

theorem read_iff (c a v f es r) :
    read c a v f es = some r ↔ Established c a r.title ∧
      r.payment = (record c a).payment.paid ∧ r.excess = a.actual.what.units - booked c a ∧
      r.duty = obligation c a v r.title ∧ r.papers = inventory c a v f es := by
  rw [← transfer_iff]
  constructor
  · intro hr
    obtain ⟨z,h,rfl⟩ := Option.map_eq_some'.mp hr
    exact ⟨h,(payment h).1.symm,by simp only [report,(amounts h).2.2.2.2.1],rfl,rfl⟩
  · cases r with
    | mk z p x d s =>
      change transfer c a = some z ∧ p = _ ∧ x = _ ∧ d = obligation c a v z ∧ s = _ → _
      rintro ⟨h,rfl,rfl,rfl,rfl⟩
      simp only [read,h,Option.map,report,(payment h).1,(amounts h).2.2.2.2.1]

theorem independent (c a v f es) :
    (read c a v f es).map Report.title = transfer c a := by
  cases h : transfer c a <;> simp [read,h,report]

def projection (r : Report) := (r.title,r.papers)



theorem previous (c a v f es y) :
    Listing.Bundle.read c a v f es = some y ↔
      Fits c a ∧ (read c a v f es).map projection = some y := by
  simp only [Listing.Bundle.read,read,Option.map_eq_some',old_iff]
  constructor
  · rintro ⟨z,⟨fits,t⟩,rfl⟩
    exact ⟨fits,_,⟨_,t,rfl⟩,rfl⟩
  rintro ⟨fits,_,⟨_,h,rfl⟩,rfl⟩
  exact ⟨_,⟨fits,h⟩,rfl⟩

theorem unchanged (c a v f es) (fits : Fits c a) :
    (read c a v f es).map projection = Listing.Bundle.read c a v f es := by
  have e : joint c a = transfer c a := by
    cases j : joint c a with
    | some z => exact ((old_iff ..).mp j).2.symm
    | none =>
      cases t : transfer c a with
      | none => rfl
      | some z => rw [(old_iff ..).mpr ⟨fits,t⟩] at j; contradiction
  cases t : transfer c a <;> simp [Listing.Bundle.read,e,t,read,projection,report]



theorem obligation_iff (c a v f es z d) :
    (∃ r, read c a v f es = some r ∧ r.title = z ∧ r.duty = some d) ↔
      Established c a z ∧ rule c = some true ∧
      d = ⟨c.original.creditor,c.i.surety,c.original,c.i.id,a.actual.uid,
        a.actual.time,booked c a,v⟩ := by
  rw [← transfer_iff]
  have key (h : transfer c a = some z) :
      obligation c a v z = some d ↔ rule c = some true ∧
        d = ⟨c.original.creditor,c.i.surety,c.original,c.i.id,a.actual.uid,
          a.actual.time,booked c a,v⟩ := by
    simp [obligation,(payment h).2.2.2.2.2.2.2,(amounts h).2.1,
      (amounts h).2.2.2.2.1,eq_comm (a:=d)]
  constructor
  · rintro ⟨r,hr,rfl,u⟩
    obtain ⟨h,_,_,b,_⟩ := (read_iff ..).mp hr
    have t := (transfer_iff ..).mpr h
    exact ⟨t,(key t).mp (b.symm.trans u)⟩
  rintro ⟨h,k⟩
  exact ⟨_,Option.map_eq_some'.mpr ⟨_,h,rfl⟩,rfl,(key h).mpr k⟩

theorem atCut {c a z} (h : transfer c a = some z) (t : Moment) :
    transfer c {a with cut := t} = some z ↔ a.actual.time.through t = true := by
  constructor
  · exact fun g => (payment g).2.2.2.2.2.2.1
  intro time
  obtain ⟨ok,k⟩ := (convey_iff ..).mp h
  obtain ⟨b,u,⟨i,s,active,m,d,g,_,other⟩,eq⟩ := (Papers.convey_iff ..).mp k
  exact (convey_iff ..).mpr ⟨ok,(Papers.convey_iff ..).mpr
    ⟨b,u,⟨i,s,active,m,d,g,time,other⟩,eq⟩⟩

theorem dutyAt {c a z} (h : transfer c a = some z) (t v f es) :
    (∃ r d, read c {a with cut := t} v f es = some r ∧ r.title = z ∧ r.duty = some d) ↔
      a.actual.time.through t = true ∧ rule c = some true := by
  rw [← atCut h,transfer_iff]
  constructor
  · rintro ⟨r,d,j,k,l⟩
    have p := (obligation_iff ..).mp ⟨r,j,k,l⟩
    exact ⟨p.1,p.2.1⟩
  rintro ⟨k,l⟩
  obtain ⟨r,j,q,u⟩ := (obligation_iff ..).mpr ⟨k,l,rfl⟩
  exact ⟨_,_,j,q,u⟩

def Describes (c : Cover) (p : Sheet) : Prop :=
  p.debt = c.original ∧ (p.testifies = .main ∨
    (∃ k, p.testifies = .extra k ∧ c.terms.security = some k) ∨
    p.testifies = .surety c.i.id)

theorem identity (c a p) :
    matching (account c a c.original.units) p = true ↔ Describes c p := by
  cases h : p.testifies <;>
    simp [matching,account,fund,h,Describes,eq_comm (a:=c.i.id)]



def Verified (c : Cover) (a : Joint) (v : Viewpoint) (f : Listing.File) (es : List Packet) :=
  f.complete = .yes ∧ EventKeys.Unique (f.papers.map Listing.Sheet.id) ∧
  (∀ p ∈ f.papers, Describes c p) ∧ required v f ≠ [] ∧
  Trace.Admissible (packages c a es) ∧
  ∀ e ∈ packages c a es, ∀ m ∈ a.actual :: a.previous, e.uid ≠ m.uid

theorem verified_iff (c a v f es) :
    filing c a v f es = true ↔ Verified c a v f es := by
  simp [filing,Listing.valid,Listing.visible,Trace.ordered,EventKeys.distinct_iff,
    identity,List.all_eq_true,Trace.ordered_iff,EventKeys.disjoint_iff,Verified,and_assoc]

def Needed (v : Viewpoint) (f : Listing.File) (p : Sheet) :=
  p ∈ f.papers ∧ relevant v p.testifies = true



def Given (c : Cover) (a : Joint) (es : List Packet) (p : Sheet) :=
  ∃ e ∈ es, e.time.through a.cut = true ∧ e.deal = c.original.deal ∧
    e.what.giver = c.i.creditor ∧ e.what.recipient = c.i.surety ∧
    e.what.basis = c.i.id ∧ e.what.receipt = a.actual.uid ∧
    p ∈ e.what.contents ∧ a.actual.time.earlier e.time = true

theorem unissued_iff (c a v f es p) :
    p ∈ unissued c a v f es ↔ Needed v f p ∧ ¬ Given c a es p := by
  rw [Listing.Bundle.receipt, ← and_assoc]
  rfl

def StatusFacts (c : Cover) (a : Joint) (v : Viewpoint) (f : Listing.File) (es : List Packet) : Status → Prop
  | .openFacts => rule c = none ∨ (rule c = some true ∧ ¬ Verified c a v f es)
  | .changed => rule c = some false
  | .remaining ps => rule c = some true ∧ Verified c a v f es ∧ unissued c a v f es = ps

theorem inventory_iff (c a v f es s) : inventory c a v f es = s ↔ StatusFacts c a v f es s := by
    unfold inventory
    change (match rule c with
      | none => Status.openFacts
      | some false => .changed
      | some true => if filing c a v f es then .remaining (unissued c a v f es)
                     else .openFacts) = s ↔ _
    cases g : rule c with
    | none => cases s <;> simp [StatusFacts,g]
    | some b => cases b <;> cases s <;> cases j : filing c a v f es <;>
        simp [StatusFacts,g,← verified_iff,j]

theorem status_iff (c a v f es z s) :
    (∃ r, read c a v f es = some r ∧ r.title = z ∧ r.papers = s) ↔
      Established c a z ∧ StatusFacts c a v f es s := by
  rw [← inventory_iff,← transfer_iff]
  constructor
  · rintro ⟨r,k,rfl,rfl⟩
    obtain ⟨_,h,rfl⟩ := Option.map_eq_some'.mp k
    exact ⟨h,rfl⟩
  rintro ⟨h,rfl⟩
  exact ⟨_,Option.map_eq_some'.mpr ⟨_,h,rfl⟩,rfl,rfl⟩

theorem sheet_iff (c a v f es z p) :
    (∃ r ps, read c a v f es = some r ∧ r.title = z ∧ r.papers = .remaining ps ∧ p ∈ ps) ↔
      Established c a z ∧ rule c = some true ∧ Verified c a v f es ∧
        Needed v f p ∧ ¬ Given c a es p := by
  rw [← unissued_iff]
  constructor
  · rintro ⟨r,ps,h,j,k,m⟩
    obtain ⟨t,u,w,eq⟩ := (status_iff ..).mp ⟨r,h,j,k⟩
    exact ⟨t,u,w,eq.symm ▸ m⟩
  rintro ⟨t,u,w,m⟩
  obtain ⟨r,h,j,k⟩ := (status_iff c a v f es z (.remaining _)).mpr ⟨t,u,w,rfl⟩
  exact ⟨r,_,h,j,k,m⟩

theorem every_iff (c a v f es z) :
    (∃ r, read c a v f es = some r ∧ r.title = z ∧ r.papers = .remaining []) ↔
      Established c a z ∧ rule c = some true ∧ Verified c a v f es ∧
        ∀ p, Needed v f p → Given c a es p := by
  have empty (ps : List Sheet) : ps = [] ↔ ∀ p, p ∉ ps := by
    cases ps with
    | nil => simp
    | cons p ps => exact iff_of_false (by intro h; cases h) (fun h => h p (List.mem_cons_self ..))
  rw [status_iff]
  simp only [StatusFacts,empty (unissued c a v f es),unissued_iff,not_and,Classical.not_not]

theorem strict (c a es p) (h : Given c a es p) : a.actual.time.earlier a.cut = true := by
  obtain ⟨e,_,t,_,_,_,_,_,_,u⟩ := h
  rw [Moment.before_iff] at u ⊢
  rw [Moment.through_iff] at t
  omega

theorem noPacket (c a v f) : unissued c a v f [] = required v f := by
  simp [unissued,packages]
  induction required v f with
  | nil => rfl
  | cons p ps ih => simp [ih]



theorem simultaneous (c a v f es p) (t : a.cut = a.actual.time) :
    p ∈ unissued c a v f es ↔ Needed v f p := by
  rw [unissued_iff]
  refine and_iff_left ?_
  intro given
  have earlier := strict _ _ _ _ given
  simp [t,Moment.before_iff] at earlier

theorem face {c a v f es z ps} (h : ∃ r, read c a v f es = some r ∧
    r.title = z ∧ r.papers = .remaining ps) (p) (m : p ∈ ps) :
    Describes c p ∧ p.debt.units = z.held + z.successor.units +
      volume c.original a.actual.time a.previous ∧
    z.successor = {p.debt with creditor := c.i.surety, units := booked c a} ∧
    ¬ Given c a es p := by
  obtain ⟨g,_,w,rfl⟩ := (status_iff ..).mp h
  obtain ⟨⟨i,_⟩,notGiven⟩ := (unissued_iff ..).mp m
  have desc := w.2.2.1 p i
  obtain ⟨s,_,_,_,_,_,_,_,n,pay,sum⟩ := amounts ((transfer_iff ..).mpr g)
  rw [desc.1,(received_iff ..).mpr pay]
  exact ⟨desc,by omega,s,notGiven⟩



def Due (c : Cover) (a : Joint) (v : Viewpoint) (d : Duty) : Prop :=
  Grounded c a d.amount ∧ Usual c .documents ∧
  d = ⟨c.original.creditor,c.i.surety,c.original,c.i.id,a.actual.uid,a.actual.time,d.amount,v⟩

theorem due_iff (c a v f es d) :
    (∃ r, read c a v f es = some r ∧ r.duty = some d) ↔ Due c a v d := by
  constructor
  · rintro ⟨r,h,g⟩
    obtain ⟨ok,normal,identity⟩ := (obligation_iff c a v f es r.title d).mp ⟨r,h,rfl,g⟩
    have t := (transfer_iff ..).mpr ok
    have size : d.amount = booked c a := congrArg Duty.amount identity
    exact ⟨(grounded_iff ..).mp ⟨_,t,((amounts t).2.2.2.2.1).trans size.symm⟩,
      (usual_iff ..).mp normal,by rw [size]; exact identity⟩
  rintro ⟨ok,normal,identity⟩
  obtain ⟨z,h,num⟩ := (grounded_iff ..).mpr ok
  have right : d.amount = booked c a := num.symm.trans (amounts h).2.2.2.2.1
  rw [right] at identity
  obtain ⟨r,p,_,q⟩ := (obligation_iff c a v f es z d).mpr
    ⟨(transfer_iff ..).mp h,(usual_iff ..).mpr normal,identity⟩
  exact ⟨r,p,q⟩

theorem outstanding_iff (c a v f es d p) :
    (∃ r ps, read c a v f es = some r ∧ r.duty = some d ∧ r.papers = .remaining ps ∧ p ∈ ps) ↔
    Due c a v d ∧ Verified c a v f es ∧ Needed v f p ∧ ¬ Given c a es p := by
  constructor
  · rintro ⟨r,ps,t,k,s,m⟩
    have g := (sheet_iff c a v f es r.title p).mp ⟨r,ps,t,rfl,s,m⟩
    exact ⟨(due_iff ..).mp ⟨r,t,k⟩,g.2.2⟩
  rintro ⟨ok,w,m⟩
  obtain ⟨r,t,h⟩ := (due_iff c a v f es d).mpr ok
  have inv := ((read_iff ..).mp t).2.2.2.2
  exact ⟨r,_,t,h,inv.trans ((inventory_iff ..).mpr
    ⟨(usual_iff ..).mpr ok.2.1,w,rfl⟩),(unissued_iff ..).mpr m⟩

theorem linked {c a v f es r d} (h : read c a v f es = some r) (duty : r.duty = some d) :
    r.payment.delivery = a.actual ∧ r.payment.basis = d.instrument ∧
    r.payment.delivery.uid = d.receipt ∧ r.title.date = d.since ∧
    r.payment.attributed = d.amount ∧ d.amount = r.title.successor.units ∧
    d.amount + r.excess = r.payment.delivery.what.units ∧
    d.debt.units = volume c.original a.actual.time a.previous + r.title.held + d.amount ∧
    r.title.successor = {d.debt with creditor := d.surety, units := d.amount} := by
  obtain ⟨ok,money,extra,_⟩ := (read_iff ..).mp h
  obtain ⟨_,_,identity⟩ := (obligation_iff c a v f es r.title d).mp ⟨r,h,rfl,duty⟩
  obtain ⟨succ,date,_,_,amount,_,_,sum,n,paid,bal⟩ := amounts ((transfer_iff ..).mpr ok)
  rw [money,extra,identity,(received_iff ..).mpr paid]
  rw [amount] at sum bal
  exact ⟨rfl,rfl,rfl,date,rfl,amount.symm,sum,bal.symm,succ⟩



theorem quantified {c a v f es r d} (h : read c a v f es = some r) (duty : r.duty = some d)
    (act : Act) (main : act.category = .underlying) (n y : Nat) :
    Papers.deliver c.reading .forDebtor (record c a).payment (record c a).claim
      (record c a).paid c.rules a.cut .underlying act = some (n,y) ↔
    act.quantity ≤ d.amount ∧ n = d.amount ∧
      Papers.amount r.title c.i .underlying a.cut act + y = d.amount := by
  have t := (transfer_iff ..).mpr ((read_iff ..).mp h).1
  have base := (Papers.convey_iff ..).mp ((convey_iff ..).mp t).2
  have applies := (usual_iff ..).mpr ((due_iff ..).mp ⟨r,h,duty⟩).2.1
  have eq := (linked h duty).2.2.2.2.2.1
  have bound : Papers.bound (record c a).payment (record c a).claim (record c a).paid = true :=
    base.1
  have doc : Exceptions.retains c.reading (record c a).payment.i
      (topic .underlying) c.rules = some true := applies
  rw [Papers.deliver_iff]
  simp only [bound,base.2.1,doc,true_and,Option.some.injEq,exists_eq_left,respond_iff,
    titleFacts t,main,false_implies,eq,exists_eq_left']
  change (act.quantity ≤ r.title.successor.units ∧ n = r.title.successor.units ∧
    y = r.title.successor.units - Papers.amount r.title c.i .underlying a.cut act) ↔ _
  have le : Papers.amount r.title c.i .underlying a.cut act ≤ act.quantity := by
    simp [Papers.amount,main]
    split <;> omega
  omega

end Dogma.Personal.OriginalReceipt
