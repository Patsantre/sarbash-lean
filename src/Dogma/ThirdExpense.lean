import Dogma.CessionStatute




set_option autoImplicit false
namespace Dogma.Cession.Third
open Replacement

def title (f : Facts) (l : Limits) (a : Attributes) : Right :=
  ⟨f.bond,.ordinary,{a with security:=related l a}⟩

def move (f : Facts) (id : Key) : Move :=
  ⟨id,f.bond.deal,f.bond.key,f.bond.debtor,f.bond.creditor,f.person,f.act.time⟩

def cause (f : Facts) (id : Key) : Basis :=
  .expense (.third (f.t.frame.remote && f.received)) ⟨id,f.act,f.act.what.units⟩

def file (f : Facts) (id : Key) : Event :=
  ⟨move f id,cause f id,some f.act.time⟩

def withinLimit (f : Facts) := decide (f.act.what.units ≤ f.bond.units)

theorem performed (f l a id) :
    dueTo (title f l a) (move f id) (cause f id)=true ∧ withinLimit f=true ↔
    Executed f := by
  simp [trigger_iff,title,move,cause,Trigger,Support,Paid,Suitable,withinLimit,Executed,
    Actor.remote_iff,Actor.Same,Qualifies,Owes,Actor.Frame.asDebtor,Facts.person,Facts.act,Facts.bond,
    and_assoc]
  intro _
  constructor
  · rintro ⟨a,b,c,d,e,g,h,i⟩
    exact ⟨b,c,d.symm,h,e.symm,g,i,a⟩
  rintro ⟨b,c,d,h,e,g,i,a⟩
  exact ⟨a,b,c,d.symm,e.symm,g,h,i⟩

def withinScope (f : Facts) (l : Limits) (a : Attributes) :=
  withinLimit f && consistent f && ordinary l f.bond f.act.what.units && a.due==f.t.due && separate f.bond a

def project (x : Share) : Portion :=
  ⟨x.prior.b.creditor,x.prior.b.units,x.acquired.b,x.acquired.terms⟩

def transfer (f : Facts) (l : Limits) (a : Attributes) (id : Key) :=
  (change (title f l a) (file f id) f.act.time (withinScope f l a)).map project

theorem tested (f l a id) :
    (certain (file f id) f.act.time &&
      inspect (title f l a) (move f id) f.act.time == Gate.pass &&
      dueTo (title f l a) (move f id) (cause f id) &&
      decide (0 < count (title f l a) (cause f id)) && withinScope f l a) = true ↔
    consistent f=true ∧ Foreign.taken f.t f.received=true ∧
      ordinary l f.bond f.act.what.units=true ∧ a.due=f.t.due ∧ separate f.bond a=true := by
  simp only [Bool.and_eq_true,beq_iff_eq,withinScope,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨_,_⟩,p⟩,_⟩,⟨⟨⟨⟨w,c⟩,h⟩,d⟩,s⟩⟩
    exact ⟨c,(Foreign.receipt_iff ..).mpr ((performed ..).mp ⟨p,w⟩),h,d,s⟩
  rintro ⟨c,h,g,j,s⟩
  have e : Executed f := (Foreign.receipt_iff ..).mp h
  obtain ⟨p,w⟩ := (performed f l a id).mpr e
  have z := paid_bounds f e
  simp only [Facts.paid,h,if_true] at z
  have diff := ((consistent_iff ..).mp c).2.2.2.2.1
  refine ⟨⟨⟨⟨?_,?_⟩,p⟩,?_⟩,⟨⟨⟨⟨w,c⟩,g⟩,j⟩,s⟩⟩
  · simp [certain,file,move,Moment.through,Option.any]
  · apply (pass_iff ..).mpr
    exact ⟨by simp [move,Moment.through],
      ⟨rfl,rfl,rfl,rfl,Ne.symm e.1.2.2,Ne.symm e.1.1,Ne.symm diff⟩,
      Nat.lt_of_lt_of_le z.1 z.2,rfl⟩
  · exact Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le z.1 z.2,z.1⟩

theorem common (f l a id) :
    transfer f l a id = issue .quotation f l a := by
  have check := tested f l a id
  unfold transfer change
  simp only [show (file f id).move=move f id from rfl,
    show (file f id).cause=cause f id from rfl,check]
  cases h : consistent f
  · simp [issue,solution,h]
  cases p : Foreign.taken f.t f.received
  · simp [issue,solution,h,p]
  have bound := (paid_bounds f ((Foreign.receipt_iff ..).mp p)).2
  simp only [Facts.paid,p,if_true] at bound
  simp [issue,solution,h,p,Facts.paid]
  split
  · simp [project,splitAt,title,count,cause,move,moved,Facts.paid,p,Nat.min_eq_right bound]
  · rfl

def test (f : Facts) :=
  (transfer f {} details 15).map fun v => (v.remaining,v.acquired.units,v.acquired.creditor)
def refrain : Facts :=
  let f := initiativePayment 40
  {f with t:={f.t with frame:={f.t.frame with principal:={f.bond with conduct:=.abstain}}}}

def bare (q : Nat) :=
  let f := initiativePayment q
  (change (title f {} details) (file f 15) f.act.time true).map project
theorem twiceChecked :
    bare 101 = none ∧ test (initiativePayment 101)=none ∧
    (bare 100).map (fun x => x.acquired.units)=some 100 ∧
    (bare 60).map (fun x => x.acquired.units)=some 60 := by decide

theorem contrasting :
    test (initiativePayment 40)=some (60,40,30) ∧ test refrain=none ∧
    test {initiativePayment 40 with received:=false}=none ∧
    test (initiativePayment 101)=none ∧ test (initiativePayment 100)=some (0,100,30) ∧
    test generous=some (0,100,30) ∧ issue .explanation generous {} details=none := by decide
end Dogma.Cession.Third
