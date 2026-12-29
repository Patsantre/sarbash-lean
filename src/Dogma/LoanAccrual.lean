import Dogma.LoanLate
import Dogma.CreditPrice




set_option autoImplicit false
namespace Dogma.LoanAccrual
open Bilateral.History
open Redress.Delay (Span)
open Interest (Term Activity Relation)
open Interest.PricePeriod (Exchange)

inductive OriginOfDebt where
  | issue
  | service (supply : Bond) (inExchange : Bool)
  deriving Repr, DecidableEq

structure Terms where
  debt : Bond
  fromAct : OriginOfDebt
  due : Moment
  fee : Term
  penalty : Bool := false
  deriving Repr, DecidableEq




structure Context where
  debtor : Activity
  creditor : Activity
  law : Term := .silent
  prerequisites : Evidence := .unknown
  retainInterest : Bool := false
  obstacles : List Span := []
  deriving Repr, DecidableEq

structure File where
  paper : Terms
  approvals : List (Person × Terms)
  facts : Context
  agreement : Option (Item Bilateral.LoanTerms)
  delivery : Item Delivery
  paid : List (Item Delivery)
  cut : Moment
  deriving Repr, DecidableEq

def File.debt (x : File) := x.paper.debt
def File.link (x : File) : Relation :=
  ⟨x.debt,x.facts.debtor,x.facts.creditor,
    match x.paper.fromAct with | .issue => .loan | .service .. => .price,
    x.facts.law,x.paper.fee⟩

def File.book (x : File) : Late.Book :=
  ⟨⟨x.agreement,x.debt.key,x.delivery⟩,x.paid,x.cut⟩

def File.conditions (x : File) (fee late : Option Bool) : Late.Conditions :=
  ⟨x.debt,x.paper.due,fee,late⟩

def File.ledger (x : File) (es : List (Item Delivery)) : Interest.File :=
  ⟨x.link,⟨0,0,x.debt.units,0,0,0⟩,none,none,es⟩

def signed (x : File) :=
  decide ((x.debt.debtor,x.paper) ∈ x.approvals) &&
  decide ((x.debt.creditor,x.paper) ∈ x.approvals) &&
  x.approvals.all (fun a => a.2 == x.paper)

def Agreed (x : File) :=
  (x.debt.debtor,x.paper) ∈ x.approvals ∧ (x.debt.creditor,x.paper) ∈ x.approvals ∧
  ∀ a ∈ x.approvals, a.2=x.paper

theorem signed_iff (x) : signed x=true ↔ Agreed x := by
  simp [signed,Agreed,List.all_eq_true,and_assoc]




def service (x : File) (b : Bond) (reciprocal : Bool) :=
  reciprocal && x.agreement.isNone && b.basis==.agreement && x.debt.basis==.agreement &&
  b.source==x.debt.source && b.source != x.delivery.uid &&
  (match b.object with | .service _ => true | _ => false) &&
  Interest.PricePeriod.ready (x.ledger []) b x.delivery &&
  x.delivery.time.through x.cut && x.delivery.time.through x.paper.due &&
  Trace.ordered x.paid &&
  (x.paid.all fun e => e.uid != x.delivery.uid && e.uid != b.source &&
      x.debt.direct e && (x.delivery.time.earlier e.time ||
        (x.delivery.time==e.time && e.what.units==x.debt.units)) && e.time.through x.cut) &&
  decide (volume x.debt x.cut x.paid ≤ x.debt.units)

def Served (x : File) (b : Bond) (reciprocal : Bool) :=
  reciprocal=true ∧ x.agreement=none ∧ b.basis=.agreement ∧ x.debt.basis=.agreement ∧
  b.source=x.debt.source ∧ b.source≠x.delivery.uid ∧ (∃ k, b.object=.service k) ∧
  Exchange (x.ledger []) b x.delivery ∧ x.delivery.time.through x.cut=true ∧
  x.delivery.time.through x.paper.due=true ∧ Trace.Admissible x.paid ∧
  (∀ e ∈ x.paid, e.uid≠x.delivery.uid ∧ e.uid≠b.source ∧ Qualifies x.debt e ∧
    (x.delivery.time.earlier e.time=true ∨
      (x.delivery.time=e.time ∧ e.what.units=x.debt.units)) ∧ e.time.through x.cut=true) ∧
  volume x.debt x.cut x.paid ≤ x.debt.units

theorem service_iff (x b r) : service x b r=true ↔ Served x b r := by
  have kind (o : Object) :
      (match o with | .service _ => true | _ => false)=true ↔ ∃ k, o=.service k := by
    cases o <;> simp
  have absent (a : Option (Item Bilateral.LoanTerms)) :
      a.isNone=true ↔ a=none := by cases a <;> simp
  simp only [service,Served,Interest.PricePeriod.connection,Trace.ordered_iff,
    List.all_eq_true,direct_iff,kind,absent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,and_assoc]

def admissible (x : File) :=
  signed x &&
  (x.facts.obstacles.all fun s => s.debt==x.debt && s.part==⟨0,x.debt.units⟩ &&
     x.delivery.time.through s.start && s.start.earlier s.finish) &&
  match x.paper.fromAct with
  | .issue => Late.record (x.conditions none none) x.book
  | .service b r => service x b r

def Verified (x : File) :=
  Agreed x ∧
  (∀ s ∈ x.facts.obstacles, s.debt=x.debt ∧ s.part=⟨0,x.debt.units⟩ ∧
    x.delivery.time.through s.start=true ∧ s.start.earlier s.finish=true) ∧
  match x.paper.fromAct with
  | .issue => Late.Reliable (x.conditions none none) x.book
  | .service b r => Served x b r

theorem admissible_iff (x) : admissible x=true ↔ Verified x := by
  cases k : x.paper.fromAct <;>
    simp only [admissible,Verified,k,signed_iff,List.all_eq_true,Late.record_iff,
      service_iff,Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem verifiedFacts {x} (h : Verified x) :
    Foreign.cashBond x.debt=true ∧ x.debt.debtor≠x.debt.creditor ∧
    x.delivery.time.through x.cut=true ∧ x.delivery.time.through x.paper.due=true ∧
    volume x.debt x.cut x.paid ≤ x.debt.units := by
  have g := h.2.2
  cases k : x.paper.fromAct with
  | issue =>
    rw [k] at g
    obtain ⟨orig,d,_,_,n⟩ := g
    change Origin .exactAmount x.book.file x.cut x.debt at orig
    obtain ⟨a,_,_,_,_,_,_,_,_,cut,money,parties,_,eq⟩ := orig
    refine ⟨(Foreign.cashBond_iff ..).mpr ?_,?_,cut,d,n⟩
    · rw [eq]; exact ⟨rfl,_,money⟩
    · rw [eq]; exact Ne.symm parties
  | service b r =>
    rw [k] at g
    obtain ⟨_,_,_,_,_,_,_,u,c,d,_,_,n⟩ := g
    exact ⟨u.2.2.1,u.2.2.2.1,c,d,n⟩

theorem immediateFull {x b r} (h : Verified x) (a : x.paper.fromAct=.service b r)
    {e} (i : e ∈ x.paid) (same : x.delivery.time=e.time) : e.what.units=x.debt.units := by
  have u := h.2.2
  rw [a] at u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,es,_⟩ := u
  rcases (es e i).2.2.2.1 with earlier|g
  · simp [same,Moment.earlier] at earlier
  exact g.2



def deferred (x : File) :=
  x.paper.fromAct != .issue && x.delivery.time.earlier x.paper.due &&
  x.paid.all (fun e => x.delivery.time.earlier e.time)

def Gap (x : File) :=
  x.paper.fromAct≠.issue ∧ x.delivery.time.earlier x.paper.due=true ∧
  ∀ e ∈ x.paid, x.delivery.time.earlier e.time=true

theorem gap_iff (x) : deferred x=true ↔ Gap x := by
  simp [deferred,Gap,List.all_eq_true,and_assoc]

theorem loan_not_gap {x : File} (a : x.paper.fromAct=.issue) : ¬Gap x := by
  simp [Gap,a]

theorem exchange_iff {x b r} (h : Verified x) (a : x.paper.fromAct=.service b r) :
    deferred x=true ↔ x.delivery.time.earlier x.paper.due=true ∧
      Exchange (x.ledger x.paid) b x.delivery := by
  have u := h.2.2
  rw [a] at u
  obtain ⟨_,_,_,_,_,_,_,⟨p,q,m,j,n,d,i,c,f,g,t,_,_⟩,_,_,ord,all,_⟩ := u
  rw [gap_iff]
  constructor
  · rintro ⟨_,date,es⟩
    exact ⟨date,p,q,m,j,n,d,i,c,f,g,t,ord,fun e mem => ⟨(all e mem).1,fun _ => es e mem⟩⟩
  · rintro ⟨date,_,_,_,_,_,_,_,_,_,_,_,_,xs⟩
    exact ⟨by simp [a],date,fun e mem => (xs e mem).2 (all e mem).2.2.1⟩

theorem limit {x : File} {t : Moment} (h : Verified x) (k : t.through x.cut=true) :
    volume x.debt t x.paid ≤ x.debt.units :=
  Nat.le_trans (cut_monotone _ _ _ _ k) (verifiedFacts h).2.2.2.2

end Dogma.LoanAccrual
