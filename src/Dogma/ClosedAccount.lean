import Dogma.TwoInterests
import Dogma.CreditorIdentity
import Dogma.BankVenue



set_option autoImplicit false
namespace Dogma.Redress.ForcedUse.Bank
open Delay
open Venue (Service)
structure Letter where
  key : Key
  owner : Person
  toParty : Person
  bank : Key
  account : Key
  sent : Moment
  deriving DecidableEq, Repr
structure Funds where
  debt : Key
  owner : Person
  currency : Object
  amount : Nat
  deriving DecidableEq, Repr

inductive Terms where | usable | onReceipt | onSending deriving DecidableEq, Repr
structure Loan where
  relation : Interest.Relation
  received : Moment
  due : Moment
  old : Service
  closed : Moment
  next : Service
  opened : Moment
  message : Option (Item Letter)
  funds : Funds
  sole : Bool
  paid : Option (Item Delivery)
  cut : Moment
  throughCut : Option Moment
  early : Option Moment
  terms : Terms
  deriving DecidableEq, Repr

def bond (x : Loan) := x.relation.bond
def valid (b : Bond) (s : Service) :=
  s.client==b.creditor && s.chosenBy==b.creditor && s.clientAccount != s.bankAccount

def later (s t : Moment) := if s.through t then t else s

theorem timeOf (a b t) : (later a b).through t=true ↔
    a.through t=true ∧ b.through t=true := by
  unfold later
  split <;> simp only [Moment.through_iff] at * <;> omega

def returnFrom (x : Loan) := x.early.getD x.due
def beginAt (x : Loan) := later x.closed (returnFrom x)
def usable (x : Loan) (m : Item Letter) := later m.time x.opened
def live (x : Loan) (m : Item Letter) :=
  match x.terms with
  | .onSending => x.opened.through m.what.sent
  | .onReceipt => x.opened.through m.time
  | .usable => true

def correct (x : Loan) (m : Item Letter) :=
  m.deal==(bond x).deal && m.what.key==(bond x).key && m.what.owner==(bond x).creditor &&
    m.what.toParty==(bond x).debtor && m.what.bank==x.next.institution &&
    m.what.account==x.next.clientAccount && live x m &&
    m.what.sent.through m.time


def known (x : Loan) :=
  x.message.filter fun m => (usable x m).through x.cut && correct x m

def finish (x : Loan) : Moment :=
  match known x with
  | some m => usable x m
  | none => ⟨x.cut.day,x.cut.pos+1⟩

theorem learned (x t) (past : t.through x.cut=true) :
    (finish x).through t=true ↔ ∃ m, x.message=some m ∧ correct x m=true ∧
      (usable x m).through t=true := by
  cases a : x.message with
  | none =>
    simp [finish,known,a,Option.filter,Moment.through_iff] at past ⊢
    omega
  | some m =>
    cases e : (usable x m).through x.cut with
    | false =>
      have future : ¬(usable x m).through x.cut=true := by simp [e]
      rw [Moment.through_iff] at future
      simp [finish,known,a,Option.filter,e,Moment.through_iff] at past ⊢
      omega
    | true =>
      cases c : correct x m <;>
        simp [finish,known,a,Option.filter,c,e,Moment.through_iff] at past ⊢ <;> omega

def before (x : Loan) (t : Moment) := (beginAt x).through t && t.earlier (finish x)
def enough (x : Loan) := decide ((bond x).units ≤ x.funds.amount)

def form (x : Loan) :=
  (x.received.through x.due && x.relation.purpose==.loan && Foreign.cashBond (bond x) &&
    (bond x).creditor != (bond x).debtor && decide (0<(bond x).units)) &&
  valid (bond x) x.old && valid (bond x) x.next &&
  (x.old.institution != x.next.institution || x.old.clientAccount != x.next.clientAccount) &&
  x.funds.debt==(bond x).key && x.funds.owner==(bond x).debtor &&
  x.funds.currency==(bond x).object && ((returnFrom x).inside x.received x.due && x.received.through x.closed) &&
  x.closed.through x.cut && x.throughCut.any (x.cut.through ·)

theorem borrower (x) (h : form x=true) :
    Foreign.cashBond (bond x)=true ∧ (bond x).creditor≠(bond x).debtor ∧ 0<(bond x).units := by
  simp only [form,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,cash⟩,ne⟩,n⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact ⟨cash,ne,n⟩

def asOf (x : Loan) := x.paid.filter (fun e => e.time.through x.cut)
def inOrder (x : Loan) :=
  (asOf x).all fun e => (bond x).direct e && decide (e.what.units≤(bond x).units) &&
    (beginAt x).through e.time && (finish x).through e.time &&
    x.message.any fun m => m.uid != e.uid && m.time.earlier e.time

def entry (x : Loan) : DefaultTime.Block :=
  ⟨(bond x).key,(bond x).deal,(bond x).creditor,(bond x).debtor,
    beginAt x,some (finish x),.omission .terms true⟩
def desk (x : Loan) : DefaultTime.Case :=
  ⟨bond x,[],beginAt x,[],[entry x],enough x,x.sole⟩
def blocked (x : Loan) := Cooperate.ordinary true (desk x)
def span (x : Loan) : Span := ⟨bond x,⟨0,(bond x).units⟩,beginAt x,finish x,true,false⟩
def calendar (x : Loan) : Calendar :=
  ⟨bond x,x.due,(asOf x).toList.map (fun e => (⟨0,e.what.units⟩,e.time)),
    if blocked x then [span x] else []⟩

def inquiry (v : Interests.Reading) (x : Loan) (i : Nat) (t : Moment) (ground : Bool) :=
  if form x && inOrder x && x.received.through t && t.through x.cut && decide (i<(bond x).units) then
    Interests.report v (calendar x) x.relation i t ground
  else none

theorem omission (x) (h : form x=true) :
    blocked x=true ↔ enough x=true ∧ x.sole=true ∧ (beginAt x).earlier (finish x)=true := by
  obtain ⟨_,ne,pos⟩ := borrower x h
  have o : DefaultTime.Open (desk x) := ⟨.nil,0,.start,pos⟩
  have one : blocked x=Cooperate.current true (desk x) (entry x) := by simp [blocked,Cooperate.ordinary,desk]
  have kind : (entry x).response=.omission .terms true := rfl
  rw [one,Cooperate.omission_iff _ _ _ _ kind]
  simp only [o,true_and]
  simp [DefaultTime.Current,desk,entry,ne,Moment.through_iff,and_assoc,and_left_comm,and_comm]

end Dogma.Redress.ForcedUse.Bank
