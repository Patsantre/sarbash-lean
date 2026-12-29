import Dogma.DocumentPortion




set_option autoImplicit false
namespace Dogma.Personal.DocumentPortion
open Transfer Transfer.SuretyOutcome
open Papers.Listing (Sheet Viewpoint Status required)
open Papers.Listing.Bundle (Packet filing packages delivered unissued)
open OriginalReceipt (Duty Report Needed Given Verified rule Usual usual_iff applied_iff)
abbrev File := Papers.Listing.File

inductive Repeat where
  | perReceipt
  | retained
  deriving Repr, DecidableEq


structure Act where
  key : Key
  packet : Packet
  deriving Repr, DecidableEq

structure Acts where
  events : List Act
  complete : Evidence
  deriving Repr, DecidableEq

def packets (es : Acts) := es.events.map Act.packet
def own (x : Input) (es : Acts) :=
  (es.events.filter fun e => e.key == x.c.original.key).map Act.packet

def check (x : Input) (v : Viewpoint) (f : File) (es : Acts) :=
  filing x.c x.a v f (packets es) && es.complete == .yes &&
    EventKeys.disjoint (packages x.c x.a (packets es)) (priorCash x ++ otherCash x)

def Known (x : Input) (v : Viewpoint) (f : File) (es : Acts) :=
  Verified x.c x.a v f (packets es) ∧ es.complete = .yes ∧
    ∀ e ∈ packages x.c x.a (packets es), ∀ m ∈ priorCash x ++ otherCash x, e.uid ≠ m.uid

theorem check_iff (x v f es) : check x v f es = true ↔ Known x v f es := by
  simp only [check,Known,Bool.and_eq_true,OriginalReceipt.verified_iff,beq_iff_eq,
    EventKeys.disjoint_iff,and_assoc]


def composition (x : Input) (v : Viewpoint) (f : File) : Option (List Sheet) :=
  if rule x.c = some true ∧ filing x.c x.a v f [] = true then some (required v f) else none

theorem composition_iff (x v f ps) :
    composition x v f = some ps ↔
    Usual x.c .documents ∧ Verified x.c x.a v f [] ∧ required v f = ps := by
  unfold composition
  have normal : Usual x.c .documents ↔ rule x.c = some true := (usual_iff ..).symm
  rw [normal,← OriginalReceipt.verified_iff]
  split <;> simp_all [and_assoc]




def priorAct (x : Input) (es : Acts) (p : Sheet) :=
  x.prior.any fun t =>
    (t.basis == x.c.i.id) && decide (target t.cash = address x.c.original) &&
      (packages x.c x.a (own x es)).any fun e =>
        e.time.earlier x.a.actual.time && decide (delivered x.c (atTender x.a t) p e)

def Earlier (x : Input) (es : Acts) (p : Sheet) :=
  ∃ t ∈ x.prior, t.basis = x.c.i.id ∧ target t.cash = address x.c.original ∧
  ∃ e ∈ es.events, e.key = x.c.original.key ∧ e.packet.time.through x.a.cut = true ∧
    e.packet.deal = x.c.original.deal ∧ e.packet.time.earlier x.a.actual.time = true ∧
    e.packet.what.giver = x.c.i.creditor ∧ e.packet.what.recipient = x.c.i.surety ∧
    e.packet.what.basis = x.c.i.id ∧ e.packet.what.receipt = t.cash.uid ∧
    p ∈ e.packet.what.contents ∧ t.cash.time.earlier e.packet.time = true

theorem own_iff (x es e) : e ∈ own x es ↔
    ∃ a ∈ es.events, a.key = x.c.original.key ∧ a.packet = e := by
  simp [own,List.mem_map,List.mem_filter,and_assoc]

theorem prior_iff (x es p) : priorAct x es p = true ↔ Earlier x es p := by
  simp only [priorAct,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    packages,List.mem_filter,own_iff,delivered,atTender,Earlier,and_assoc]
  constructor
  · rintro ⟨t,m,k,b,_,⟨e,a,d,rfl⟩,u⟩
    exact ⟨t,m,k,b,e,a,d,u⟩
  rintro ⟨t,m,k,b,e,a,d,g,j,u⟩
  exact ⟨t,m,k,b,_,⟨e,a,d,rfl⟩,g,j,u⟩

def Fresh (x : Input) (es : Acts) (p : Sheet) := Given x.c x.a (own x es) p

theorem fresh_iff (x es p) : Fresh x es p ↔
    ∃ e ∈ es.events, e.key = x.c.original.key ∧ e.packet.time.through x.a.cut = true ∧
      e.packet.deal = x.c.original.deal ∧ e.packet.what.giver = x.c.i.creditor ∧
      e.packet.what.recipient = x.c.i.surety ∧ e.packet.what.basis = x.c.i.id ∧
      e.packet.what.receipt = x.a.actual.uid ∧ p ∈ e.packet.what.contents ∧
      x.a.actual.time.earlier e.packet.time = true := by
  simp only [Fresh,Given,own_iff]
  constructor
  · rintro ⟨_,⟨e,a,d,rfl⟩,g⟩
    exact ⟨e,a,d,g⟩
  rintro ⟨e,a,d,g⟩
  exact ⟨_,⟨e,a,d,rfl⟩,g⟩

theorem previousReceipt {x rs es p} (h : History x rs) (g : Earlier x es p) :
    ∃ e ∈ rs, e.basis = x.c.i.id ∧ target e.delivery = address x.c.original ∧
      ∃ a ∈ es.events, a.key = x.c.original.key ∧ a.packet.what.receipt = e.delivery.uid ∧
        e.delivery.time.earlier a.packet.time = true ∧
        a.packet.time.earlier x.a.actual.time = true ∧ p ∈ a.packet.what.contents := by
  obtain ⟨t,m,k,b,a,v,d,_,_,s,_,_,_,r,l,u⟩ := g
  have rev (ts : List Tender) : t ∈ ts → t ∈ ts.reverse := by
    induction ts with
    | nil => exact id
    | cons q qs ih =>
      rw [List.reverse_cons,Dogma.Joint.append,List.mem_cons]
      exact fun j => j.elim (fun k => Or.inr (by simp [k])) (fun k => Or.inl (ih k))
  have mem : t ∈ rs.map original := by rw [receipts h]; exact rev _ m
  obtain ⟨e,q,rfl⟩ := List.mem_map.mp mem
  exact ⟨e,q,k,b,a,v,d,r,u,s,l⟩

structure Issued where
  earlier : List Sheet
  fresh : List Sheet
  deriving Repr, DecidableEq

def seen (x : Input) (v : Viewpoint) (f : File) (es : Acts) : Issued :=
  ⟨(required v f).filter (priorAct x es),
   (required v f).filter fun p =>
     (packages x.c x.a (own x es)).any fun e => decide (delivered x.c x.a p e)⟩

def observations (x v f es) := if check x v f es then some (seen x v f es) else none

theorem seen_iff (x v f es p) :
    (p ∈ (seen x v f es).earlier ↔ Needed v f p ∧ Earlier x es p) ∧
    (p ∈ (seen x v f es).fresh ↔ Needed v f p ∧ Fresh x es p) := by
  simp [seen,required,List.mem_filter,prior_iff,Needed,Fresh,Given,packages,
    List.any_eq_true,delivered,and_assoc]

theorem observed_iff (x v f es s) :
    observations x v f es = some s ↔ Known x v f es ∧ seen x v f es = s := by
  cases g : check x v f es <;> simp [observations,g,← check_iff]

def pending (x : Input) (v : Viewpoint) (f : File) (es : Acts) : Repeat → List Sheet
  | .perReceipt => unissued x.c x.a v f (own x es)
  | .retained => (unissued x.c x.a v f (own x es)).filter fun p => !(priorAct x es p)

def Satisfied (x : Input) (es : Acts) (w : Repeat) (p : Sheet) :=
  Fresh x es p ∨ (w = .retained ∧ Earlier x es p)

theorem pending_iff (x v f es w p) :
    p ∈ pending x v f es w ↔ Needed v f p ∧ ¬ Satisfied x es w p := by
  cases w <;> simp [pending,OriginalReceipt.unissued_iff,List.mem_filter,
    Satisfied,Fresh,← prior_iff,not_or,and_assoc]

theorem atPayment (x v f es w p) (now : x.a.cut = x.a.actual.time) :
    p ∉ (seen x v f es).fresh ∧
    (p ∈ pending x v f es w ↔ Needed v f p ∧ ¬ (w = .retained ∧ Earlier x es p)) := by
  have g : ¬ Fresh x es p := by
    intro give
    have late := OriginalReceipt.strict _ _ _ _ give
    simp [now,Moment.before_iff] at late
  simp [(seen_iff ..).2,pending_iff,Satisfied,g]

def status (x : Input) (v : Viewpoint) (f : File) (es : Acts) (w : Repeat) :=
  match rule x.c with
  | none => Status.openFacts
  | some false => .changed
  | some true => if check x v f es then .remaining (pending x v f es w) else .openFacts

def StatusFacts (x : Input) (v : Viewpoint) (f : File) (es : Acts) (w : Repeat) : Status → Prop
  | .openFacts => rule x.c = none ∨ (Usual x.c .documents ∧ ¬ Known x v f es)
  | .changed => rule x.c = some false
  | .remaining ps => Usual x.c .documents ∧ Known x v f es ∧ pending x v f es w = ps

theorem status_iff (x v f es w s) : status x v f es w = s ↔ StatusFacts x v f es w s := by
  have normal : Usual x.c .documents ↔ rule x.c = some true := (usual_iff ..).symm
  cases g : rule x.c with
  | none => cases s <;> simp [status,StatusFacts,normal,g]
  | some k => cases k <;> cases s <;> cases j : check x v f es <;>
      simp [status,StatusFacts,normal,g,← check_iff,j]

structure Answer where
  previous : Book
  report : Report
  sheets : Option (List Sheet)
  issued : Option Issued
  deriving Repr, DecidableEq

def answer (x : Input) (v : Viewpoint) (f : File) (es : Acts) (w : Repeat)
    (rs : Book) (z : Result) : Answer :=
  ⟨rs,{OriginalReceipt.report x.c x.a v f (own x es) z with papers := status x v f es w},
   composition x v f,observations x v f es⟩

def read (x v f es w) := (transfer x).map fun t => answer x v f es w t.1 t.2

theorem independent (x v f es w) :
    (read x v f es w).map (fun r => (r.previous,r.report.title)) = transfer x := by
  cases g : transfer x with
  | none => simp [read,g]
  | some t => cases t; simp [read,g,answer,OriginalReceipt.report]

theorem read_iff (x v f es w r) : read x v f es w = some r ↔
    Established x r.previous r.report.title ∧
    r.report.payment = (current x.c x.a r.previous).payment.paid ∧
    r.report.excess = x.a.actual.what.units - share x.c x.a r.previous ∧
    r.report.duty = OriginalReceipt.obligation x.c x.a v r.report.title ∧
    StatusFacts x v f es w r.report.papers ∧ r.sheets = composition x v f ∧
    r.issued = observations x v f es := by
  rw [← status_iff]
  constructor
  · intro h
    obtain ⟨⟨rs,z⟩,q,rfl⟩ := Option.map_eq_some'.mp h
    have t := (transfer_iff ..).mp q
    have g := (amounts t.2).2.2.2.2.1
    refine ⟨t,?_,?_,rfl,rfl,rfl,rfl⟩
    · exact congrArg (Cession.Receipt.mk x.c.i.id x.a.actual) g
    · exact congrArg (x.a.actual.what.units - ·) g
  rcases r with ⟨rs,⟨z,c,e,d,s⟩,i,j⟩
  change Established x rs z ∧ c = (current x.c x.a rs).payment.paid ∧
    e = x.a.actual.what.units - share x.c x.a rs ∧ d = OriginalReceipt.obligation x.c x.a v z ∧
    _ = s ∧ i = _ ∧ j = _ → _
  rintro ⟨h,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine Option.map_eq_some'.mpr ⟨_,(transfer_iff ..).mpr h,?_⟩
  simp only [answer,OriginalReceipt.report,(amounts h.2).2.2.2.2.1]
  rfl


def Grounded (x : Input) (u : Nat) :=
  ∃ rs, History x rs ∧ ∃ n, Received x.c.original x.a.actual.time x.a.previous n ∧
    Basis x.c x.a rs n u

theorem grounded_iff (x u) :
    (∃ rs z, transfer x = some (rs,z) ∧ z.successor.units = u) ↔ Grounded x u := by
  constructor
  · rintro ⟨rs,z,t,rfl⟩
    obtain ⟨b,p⟩ := (transfer_iff ..).mp t
    have num := (amounts p).2.2.2.2.1
    obtain ⟨n,d,v,g,_⟩ := p
    have nEq := (received_iff ..).mpr d
    have a := (applied_iff ..).mp g.1
    have vv : share x.c x.a rs = v := by unfold share balance direct; rw [nEq]; exact a
    exact ⟨rs,b,n,d,by rw [num,vv]; exact g⟩
  rintro ⟨rs,b,n,d,g⟩
  let z := made (posting x.c x.a rs (left x.c rs n) u).payment
  have p : Portion x.c x.a rs z := ⟨n,d,u,g,rfl⟩
  refine ⟨rs,z,(transfer_iff ..).mpr ⟨b,p⟩,?_⟩
  rw [(amounts p).2.2.2.2.1]
  unfold share balance direct
  rw [(received_iff ..).mpr d]
  exact (applied_iff ..).mp g.1

def mandate (x : Input) (v : Viewpoint) (u : Nat) : Duty :=
  ⟨x.c.original.creditor,x.c.i.surety,x.c.original,x.c.i.id,x.a.actual.uid,
    x.a.actual.time,u,v⟩

def Due (x : Input) (v : Viewpoint) (d : Duty) :=
  Grounded x d.amount ∧ Usual x.c .documents ∧ d = mandate x v d.amount

theorem obligation_iff {x rs z} (t : Established x rs z) (v d) :
    OriginalReceipt.obligation x.c x.a v z = some d ↔
    Usual x.c .documents ∧ d = mandate x v z.successor.units := by
  have normal : Usual x.c .documents ↔ rule x.c = some true := (usual_iff ..).symm
  simp [OriginalReceipt.obligation,normal,mandate,(parties t.2).2.2.2.2.1,
    (amounts t.2).2.1,eq_comm (a:=d)]

theorem due_iff (x v f es w d) :
    (∃ r, read x v f es w = some r ∧ r.report.duty = some d) ↔ Due x v d := by
  constructor
  · rintro ⟨r,h,k⟩
    obtain ⟨t,_,_,eq,_⟩ := (read_iff ..).mp h
    obtain ⟨u,id⟩ := (obligation_iff t v d).mp (eq.symm.trans k)
    have size : d.amount = r.report.title.successor.units := congrArg Duty.amount id
    exact ⟨(grounded_iff ..).mp ⟨_,_,(transfer_iff ..).mpr t,size.symm⟩,u,by rw [size]; exact id⟩
  rintro ⟨g,u,id⟩
  obtain ⟨rs,z,p,e⟩ := (grounded_iff ..).mpr g
  exact ⟨_,Option.map_eq_some'.mpr ⟨_,p,rfl⟩,
    (obligation_iff ((transfer_iff ..).mp p) v d).mpr ⟨u,by rw [e]; exact id⟩⟩

theorem linked {x v f es w r d} (h : read x v f es w = some r) (k : r.report.duty = some d) :
    r.previous.map original = x.prior.reverse ∧
    r.report.payment = ⟨d.instrument,x.a.actual,d.amount⟩ ∧
    d = mandate x v r.report.title.successor.units ∧
    d.amount + r.report.excess = x.a.actual.what.units ∧
    d.debt.units = direct x.c x.a + moved x.c r.previous + r.report.title.held + d.amount ∧
    r.report.title.successor = {d.debt with creditor := d.surety, units := d.amount} ∧
    r.report.title.date = d.since ∧ r.report.title.terms = x.c.terms := by
  obtain ⟨t,m,e,q,_⟩ := (read_iff ..).mp h
  have id := ((obligation_iff t v d).mp (q.symm.trans k)).2
  obtain ⟨same,when,terms,_,num,_,sum,extra⟩ := amounts t.2
  rw [id,m,e,← num]
  refine ⟨receipts t.1,?_,rfl,extra,?_,?_,when,terms⟩
  · rw [num]; rfl
  · change x.c.original.units = _ + r.report.title.successor.units
    omega
  · rw [num]; exact same

theorem sheets_iff (x v f es w d p) :
    (∃ r ps, read x v f es w = some r ∧ r.report.duty = some d ∧
      r.sheets = some ps ∧ p ∈ ps) ↔
    Due x v d ∧ Verified x.c x.a v f [] ∧ Needed v f p := by
  have mem : p ∈ required v f ↔ Needed v f p := List.mem_filter
  constructor
  · rintro ⟨r,ps,h,k,s,m⟩
    have q := ((read_iff ..).mp h).2.2.2.2.2.1
    obtain ⟨_,valid,rfl⟩ := (composition_iff ..).mp (q.symm.trans s)
    exact ⟨(due_iff ..).mp ⟨r,h,k⟩,valid,mem.mp m⟩
  rintro ⟨g,a,m⟩
  obtain ⟨r,h,k⟩ := (due_iff x v f es w d).mpr g
  have q := ((read_iff ..).mp h).2.2.2.2.2.1
  exact ⟨r,_,h,k,q.trans ((composition_iff ..).mpr ⟨g.2.1,a,rfl⟩),mem.mpr m⟩

theorem issued_iff (x v f es w rs z s) :
    (∃ r, read x v f es w = some r ∧ r.previous = rs ∧ r.report.title = z ∧ r.issued = some s) ↔
    Established x rs z ∧ Known x v f es ∧ seen x v f es = s := by
  constructor
  · rintro ⟨r,h,rfl,rfl,k⟩
    obtain ⟨t,_,_,_,_,_,j⟩ := (read_iff ..).mp h
    exact ⟨t,(observed_iff ..).mp (j.symm.trans k)⟩
  rintro ⟨t,g⟩
  exact ⟨_,Option.map_eq_some'.mpr ⟨_,(transfer_iff ..).mpr t,rfl⟩,rfl,rfl,
    (observed_iff ..).mpr g⟩

theorem remaining_iff (x v f es w d ps) :
    (∃ r, read x v f es w = some r ∧ r.report.duty = some d ∧
       r.report.papers = .remaining ps) ↔
    Due x v d ∧ Known x v f es ∧ pending x v f es w = ps := by
  constructor
  · rintro ⟨r,h,k,s⟩
    have g := ((read_iff ..).mp h).2.2.2.2.1
    rw [s] at g
    exact ⟨(due_iff ..).mp ⟨r,h,k⟩,g.2⟩
  rintro ⟨due,a,b⟩
  obtain ⟨r,h,k⟩ := (due_iff x v f es w d).mpr due
  have g := ((read_iff ..).mp h).2.2.2.2.1
  exact ⟨r,h,k,((status_iff ..).mpr g).symm.trans
    ((status_iff ..).mpr ⟨due.2.1,a,b⟩)⟩

def Outstanding (x : Input) (v : Viewpoint) (f : File) (es : Acts) (w : Repeat) (d : Duty)
    (p : Sheet) :=
  ∃ r ps, read x v f es w = some r ∧ r.report.duty = some d ∧
    r.report.papers = .remaining ps ∧ p ∈ ps

theorem outstanding_iff (x v f es w d p) :
    Outstanding x v f es w d p ↔
    Due x v d ∧ Known x v f es ∧ Needed v f p ∧ ¬ Satisfied x es w p := by
  rw [← pending_iff]
  constructor
  · rintro ⟨r,ps,h,k,s,m⟩
    obtain ⟨u,a,rfl⟩ := (remaining_iff ..).mp ⟨r,h,k,s⟩
    exact ⟨u,a,m⟩
  rintro ⟨u,a,m⟩
  obtain ⟨r,h,k,g⟩ := (remaining_iff x v f es w d _).mpr ⟨u,a,rfl⟩
  exact ⟨r,_,h,k,g,m⟩

theorem every_iff (x v f es w d) :
    (∃ r, read x v f es w = some r ∧ r.report.duty = some d ∧ r.report.papers = .remaining []) ↔
    Due x v d ∧ Known x v f es ∧ ∀ p, Needed v f p → Satisfied x es w p := by
  have empty (ps : List Sheet) : ps = [] ↔ ∀ p, p ∉ ps := by
    cases ps with
    | nil => simp
    | cons p ps => exact iff_of_false (by intro h; cases h) (fun h => h p (List.mem_cons_self ..))
  rw [remaining_iff,empty]
  simp only [pending_iff,not_and,Classical.not_not]

theorem difference (x v f es d p) :
    (Outstanding x v f es .perReceipt d p ∧ ¬ Outstanding x v f es .retained d p) ↔
      Due x v d ∧ Known x v f es ∧ Needed v f p ∧ Earlier x es p ∧ ¬ Fresh x es p := by
  have ne : Repeat.perReceipt ≠ .retained := by decide
  simp only [outstanding_iff,Satisfied,ne,false_and,true_and,or_false,not_or]
  constructor
  · rintro ⟨⟨u,g,m,l⟩,no⟩
    exact ⟨u,g,m,Classical.byContradiction (fun j => no ⟨u,g,m,l,j⟩),l⟩
  rintro ⟨u,g,m,was,l⟩
  exact ⟨⟨u,g,m,l⟩,fun h => h.2.2.2.2 was⟩

theorem atPayment_iff (x v f es w d p) (now : x.a.cut = x.a.actual.time) :
    Outstanding x v f es w d p ↔ Due x v d ∧ Known x v f es ∧
      Needed v f p ∧ ¬ (w = .retained ∧ Earlier x es p) := by
  rw [outstanding_iff,← pending_iff,(atPayment x v f es w p now).2]

theorem face {x v f es w d p} (h : Outstanding x v f es w d p) :
    OriginalReceipt.Describes x.c p ∧ p.debt = d.debt ∧
    ∃ rs z, Established x rs z ∧
      p.debt.units = direct x.c x.a + moved x.c rs + z.held + d.amount ∧
      z.successor = {p.debt with creditor := d.surety, units := d.amount} := by
  obtain ⟨_,k,m,_⟩ := (outstanding_iff ..).mp h
  have desc := k.1.2.2.1 p m.1
  obtain ⟨r,_,q,g,_⟩ := h
  obtain ⟨_,_,id,_,sum,s,_⟩ := linked q g
  have eq : p.debt = d.debt := desc.1.trans (congrArg Duty.debt id).symm
  rw [eq]
  exact ⟨desc,rfl,_,_,((read_iff ..).mp q).1,sum,s⟩

end Dogma.Personal.DocumentPortion
