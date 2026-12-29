import Dogma.EarnestOptions
import Dogma.EarnestRecovery


set_option autoImplicit false
namespace Dogma.Earnest.Right.Clause.Route
open Paper (Folder)

theorem parties (x b breach t d p r k i y)
    (a : altered x b breach t d p r k i=some y) :
    y.cashFrom=x.payment.recipient ∧ y.cashTo=x.payment.payer ∧
    y.obligor=b.liable ∧ y.obligor≠y.beneficiary ∧
    ((y.obligor=y.cashTo ∧ y.beneficiary=y.cashFrom) ∨
     (y.obligor=y.cashFrom ∧ y.beneficiary=y.cashTo)) := by
  obtain ⟨_,o,e,_,_,_,_,rfl⟩ := (Clause.exact ..).mp a
  obtain ⟨j,v,s,_⟩ := Right.parties x b t d o ((bill ..).mpr e)
  obtain ⟨_,_,_,_,rfl⟩ := e
  refine ⟨rfl,rfl,j,v,?_⟩
  rcases s with ⟨a,h,_⟩|⟨a,h,_⟩
  · exact .inl ⟨a,h⟩
  · exact .inr ⟨a,h⟩

inductive Purpose where | deposit | loss deriving Repr, DecidableEq
abbrev Record := Item (Purpose × Wire)
abbrev Tape := List Record
def read (w : Record) : Item Wire := ⟨w.uid,w.deal,w.time,w.what.2⟩
def account (y : Account) : Purpose → Account
  | .deposit => y
  | .loss => {y with cashFrom:=y.obligor,cashTo:=y.beneficiary}
def select (u : Purpose) (p : Pact) (w : Record) :=
  w.what.1==u && p.made.earlier w.time
def amountTo (p : Pact) (b : Incident) (y : Account) (t : Moment) (u : Purpose) (xs : Tape) :=
  actual b (account y u) t ((xs.filter (select u p)).map read)

theorem separate (p : Pact) (w : Record) :
    ¬(select .deposit p w=true ∧ select .loss p w=true) := by
  simp [select];intro a _; simp [a]

theorem one (p b y t u w xs) :
    amountTo p b y t u (w::xs)=
      (if select u p w && matchesAct b (account y u) t (read w) then w.what.2.units else 0)+
        amountTo p b y t u xs := by
  cases h : select u p w <;> simp [amountTo,List.filter,h,actual,read]

structure Receipt where
  right : Account
  deposit : Nat
  stillDue : Nat
  compensation : Nat
  missing : Nat
  deriving Repr, DecidableEq

def settle (b : Incident) (t : Moment) (p : Pact) (y : Account) (xs : Tape) :=
  let seen := xs.filter (fun w => w.time.through t)
  let n := amountTo p b y t .deposit seen
  let m := amountTo p b y t .loss seen
  if Trace.ordered seen && decide (n≤due y) && decide (m≤y.extra) then
    some (Receipt.mk y n (due y-n) m (y.extra-m))
  else none

def resolve (x : Folder) (b : Incident) (breach t d : Moment) (p : Pact)
    (r : Scope) (k : Base) (i : IntentFinding) (xs : Tape) :=
  (altered x b breach t d p r k i).bind (fun y => settle b t p y xs)

theorem complete (x b breach t d p r k i xs z) :
    resolve x b breach t d p r k i xs=some z ↔
    altered x b breach t d p r k i=some z.right ∧
    let seen := xs.filter (fun w => w.time.through t)
    Trace.Admissible seen ∧ z.deposit=amountTo p b z.right t .deposit seen ∧
    z.compensation=amountTo p b z.right t .loss seen ∧
    z.deposit+z.stillDue=due z.right ∧ z.compensation+z.missing=z.right.extra := by
  cases z with
  | mk y n o m g =>
    cases a : altered x b breach t d p r k i with
    | none => simp [resolve,a]
    | some h =>
      by_cases e : h=y
      · subst h
        simp [resolve,a,settle,Trace.ordered_iff]
        constructor
        · rintro ⟨⟨⟨v,w⟩,l⟩,j,h,u,c⟩;exact ⟨v,j.symm,u.symm,by omega,by omega⟩
        · rintro ⟨v,j,h,w,q⟩;exact ⟨⟨⟨v,by omega⟩,by omega⟩,j.symm,by omega,h.symm,by omega⟩
      · simp [resolve,a,settle,e]
end Dogma.Earnest.Right.Clause.Route
