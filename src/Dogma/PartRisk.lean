import Dogma.Instalments
import Dogma.PartRefusalTests



set_option autoImplicit false
namespace Dogma.Instalments.Risk
open Quality (Event)
structure Denial where
  proposal : Key
  creditor : Person
  toWhom : Person
  deriving Repr, DecidableEq
structure Review where
  required : Bool
  favorable : Bool
  denied : Bool
  creditorUsedRight : Bool
  remaining : Nat
  deriving Repr, DecidableEq

def recorded (b : Bond) (e : Event) (cut : Moment) (xs : List (Item Denial)) :=
  !e.received && xs.any (fun x => x.uid != e.act.uid && x.deal==b.deal &&
    x.what==Denial.mk e.act.uid b.creditor b.debtor &&
    e.act.time.earlier x.time && x.time.through cut)

theorem denies (b e cut xs) : recorded b e cut xs=true ↔
    e.received=false ∧ ∃ x∈xs, x.uid≠e.act.uid ∧ x.deal=b.deal ∧
      x.what.proposal=e.act.uid ∧ x.what.creditor=b.creditor ∧ x.what.toWhom=b.debtor ∧
      e.act.time.earlier x.time=true ∧ x.time.through cut=true := by
  have eq (x y : Denial) : x=y ↔
      x.proposal=y.proposal ∧ x.creditor=y.creditor ∧ x.toWhom=y.toWhom := by
    cases x; cases y; simp [and_assoc]
  simp only [recorded,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
    bne_iff_ne,beq_iff_eq,eq,and_assoc]

def data (p : Policy) (b : Bond) (e : Event) (t : Moment) (xs : List (Item Denial)) :=
  let c := p.forDebt b
  let r := recorded b e t xs
  let d := decidePart p.threshold c e.act
  Review.mk (d==Answer.mustAccept) (likelyFair c e.act) r (r && d==Answer.mayRefuse)
    (actual c e t).openAmount

def check (p : Policy) (b : Bond) (e : Event) (t : Moment) (xs : List (Item Denial)) :=
  if b.debtor != b.creditor && inside (p.forDebt b) e.act && e.act.time.through t &&
      Trace.ordered (xs.filter fun x => x.time.through t) &&
      (xs.filter fun x => x.time.through t).all (fun x => x.uid != e.act.uid)
  then some (data p b e t xs) else none

theorem linked (p b e t xs z) : check p b e t xs=some z ↔
    b.debtor≠b.creditor ∧ Divisible (p.forDebt b) e.act ∧ e.act.time.through t=true ∧
    Trace.Admissible (xs.filter fun x => x.time.through t) ∧
    (∀ x∈xs.filter (fun x => x.time.through t), x.uid≠e.act.uid) ∧ z=data p b e t xs := by
  unfold check
  rw [←inside_iff,←Trace.ordered_iff]
  have d (x : Bool) : (if x then some (data p b e t xs) else none)=some z ↔
      x=true ∧ z=data p b e t xs := by cases x <;> simp [eq_comm]
  rw [d]
  simp only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne,and_assoc]

theorem excluded (p b e t xs) (h : b.debtor=b.creditor) : check p b e t xs=none := by
  simp [check,h]

theorem remaining (p b e t xs z) (h : check p b e t xs=some z) :
    z.remaining=if e.received then b.units-e.act.what.units else b.units := by
  obtain ⟨_,u,v,_,_,rfl⟩ := (linked ..).mp h
  have d := (admissible_iff ..).mpr (Or.inr u)
  have l : (p.forDebt b).debt.direct e.act=true := (direct_iff ..).mpr u.1
  cases k : e.received <;> simp [data,actual,k,d,balance,volume,v,l,settle]
  all_goals rfl

theorem manifest (p b e t xs z) (h : check p b e t xs=some z)
    (v : p.threshold=.ordinary) :
    (z.creditorUsedRight=true ↔ recorded b e t xs=true ∧
        ¬∃ a∈p.provisions, (p.sources=.citation ∨ a.basis≠.act) ∧ Matches e.act a) ∧
    (z.favorable=true ↔ z.required=false ∧ p.inconvenience=false) := by
  obtain ⟨_,u,_,_,_,rfl⟩ := (linked ..).mp h
  constructor
  · simp only [data,v,Bool.and_eq_true,beq_iff_eq,denial_iff,u,true_and]
    simp [Policy.forDebt,List.mem_filter,and_assoc]
  · simp only [data,v,likelyFair,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
      denial_iff,u,true_and,←Bool.not_eq_true,required_iff]
    simp [Policy.forDebt]

end Dogma.Instalments.Risk
