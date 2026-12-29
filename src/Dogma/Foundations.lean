import Dogma.Shop
import Dogma.Rescue
import Dogma.Gain
import Dogma.Assistance
import Dogma.ReturnSale
import Dogma.Edition
import Dogma.ReadingLimits




set_option autoImplicit false
namespace Dogma.Rescue




def priorFile (day : Nat) (publication costs : Bool) (p : Person) : File :=
  ⟨7,if publication then some ⟨1,7,⟨2,1⟩,⟨20,2,⟨2,1⟩,30⟩⟩ else none,
   some ⟨p,2,⟨6,1⟩⟩,if costs then some ⟨2,7,⟨2,2⟩,⟨p,2,20,⟨2,2⟩,8,false⟩⟩ else none,
   some ⟨2,20,⟨6,2⟩⟩,⟨day,3⟩⟩

def prior (day knowledge : Nat) (publication costs : Bool) (person : Person) :=
  let people := if knowledge < 8 then [10,11] else [person]
  people.map fun p => together 10 (priorFile day publication costs p)

theorem common_amount (day : Nat) (publication costs : Bool) (person : Nat) :
    together 10 (priorFile day publication costs person) =
      (if 6 ≤ day ∧ person = 10 ∧ publication = true then 30 else 0,
       if 6 ≤ day ∧ person = 10 ∧ costs = true then 8 else 0) := by
  have six : (Moment.through ⟨6,1⟩ ⟨day,3⟩ = true ↔ 6 ≤ day) ∧
             (Moment.through ⟨6,2⟩ ⟨day,3⟩ = true ↔ 6 ≤ day) := by
    simp [Moment.through_iff]; omega
  by_cases h : 6 ≤ day
  · have two : Moment.through ⟨2,1⟩ ⟨day,3⟩ = true :=
      (Moment.through_iff _ _).mpr (Or.inl (by change 2 < day; omega))
    have a := six.1.mpr h
    have b := six.2.mpr h
    by_cases p : person = 10
    · subst person
      cases publication <;> cases costs <;> simp [together,owed,reward,expenses,priorFile,
        rewardDue,binding,expenseDue,two,a,b,h,Moment.earlier]
    · by_cases q : person = 20 <;> cases publication <;> cases costs <;>
        simp [together,owed,reward,expenses,priorFile,rewardDue,binding,expenseDue,
          two,a,b,h,p,q,Moment.earlier]
  · have a : Moment.through ⟨6,1⟩ ⟨day,3⟩ = false :=
      Bool.not_eq_true _ ▸ (mt six.1.mp h)
    have b : Moment.through ⟨6,2⟩ ⟨day,3⟩ = false :=
      Bool.not_eq_true _ ▸ (mt six.2.mp h)
    cases publication <;> cases costs <;>
      simp [together,owed,reward,expenses,priorFile,rewardDue,binding,expenseDue,a,b,h]

theorem old002_answers (day knowledge : Nat) (publication costs : Bool)
    (person : Person) (x y : Nat) :
    (x,y) ∈ prior day knowledge publication costs person ↔
    ∃ p, ((knowledge < 8 ∧ (p = 10 ∨ p = 11)) ∨ (8 ≤ knowledge ∧ p = person)) ∧
    x = (if 6 ≤ day ∧ p = 10 ∧ publication = true then 30 else 0) ∧
    y = (if 6 ≤ day ∧ p = 10 ∧ costs = true then 8 else 0) := by
  unfold prior
  simp only [List.mem_map,common_amount,Prod.mk.injEq]
  apply exists_congr
  intro p
  by_cases visible : knowledge < 8
  · have h : ¬(8 ≤ knowledge) := Nat.not_le.mpr visible
    simp [visible,h,eq_comm (a:=x),eq_comm (a:=y)]
  · have h : 8 ≤ knowledge := Nat.le_of_not_lt visible
    simp [visible,h,eq_comm (a:=x),eq_comm (a:=y)]

theorem disclosure :
    prior 6 7 true true 10 = [(30,8),(0,0)] ∧
    prior 6 8 true true 10 = [(30,8)] ∧
    prior 6 8 true true 11 = [(0,0)] ∧
    prior 5 8 true true 10 = [(0,0)] ∧
    prior 6 8 false true 10 = [(0,8)] ∧
    prior 6 8 true false 10 = [(30,0)] := by decide
end Dogma.Rescue

namespace Dogma.Foundations


def lifecycle (d : Sale.EndFile) (r : Faith.Reading) :=
  (Sale.run d.sale, Sale.assess d,
   Faith.duty ⟨d.sale.terms.deal,d.sale.terms.seller,d.sale.terms.buyer,.obligation⟩
     r .windingUp d.sale.terms.buyer d.sale.terms.seller .regard)

theorem same_sale (d : Sale.EndFile) (r : Faith.Reading) (a : Sale.Report)
    (x : Sale.Exit) (ok : lifecycle d r = (some a,some x,true)) :
    Sale.Result d.sale a ∧ Faith.Covered r.stages .windingUp := by
  simp only [lifecycle,Prod.mk.injEq,Sale.sale_iff,Faith.duty_iff] at ok
  have h := ok.2.2.2.2
  simp at h
  exact ⟨ok.1,h⟩

def liquidate := Sale.exampleEnd [Sale.pledge 5]

theorem after_payment :
    lifecycle liquidate Faith.writer =
      (some ⟨⟨1,0,0⟩,⟨5,0,0⟩,20,5⟩,
       some ⟨20,some (Sale.obligation liquidate),true⟩,true) ∧
    (lifecycle liquidate Faith.narrower).2.2 = false := by decide



structure Remittance where
  payer : Person
  payee : Person
  forWhom : Person
  amount : Nat
  deriving Repr, DecidableEq

def fromLedger (e : Life.Event) : Option (Item Remittance) :=
  match e.fact with
  | .paid p q d n => some ⟨e.id,e.debt,⟨e.day,e.order⟩,⟨p,q,d,n⟩⟩
  | _ => none

def toLedger (x : Item Remittance) : Life.Event :=
  ⟨x.uid,x.deal,x.time.day,x.time.pos,
    .paid x.what.payer x.what.payee x.what.forWhom x.what.amount⟩

theorem money_iff (e : Life.Event) (x : Item Remittance) :
    fromLedger e = some x ↔ e = toLedger x := by
  constructor
  · intro h
    cases e with
    | mk id d day pos a =>
      cases a <;> simp [fromLedger] at h
      subst x; rfl
  · rintro rfl; rfl

theorem same_time (x y : Item Remittance) :
    x.time.earlier y.time = Life.before (toLedger x) (toLedger y) := by rfl

def money (es : List Life.Event) := es.bind fun e => (fromLedger e).toList

theorem money_history (es : List Life.Event) (x : Item Remittance) :
    x ∈ money es ↔ toLedger x ∈ es := by
  rw [money,Joint.collect]
  constructor
  · rintro ⟨e,he,hx⟩
    have m : fromLedger e = some x := by cases k : fromLedger e <;> simp_all [Option.toList,eq_comm]
    exact (money_iff _ _).mp m ▸ he
  · exact fun h => ⟨toLedger x,h,by simp [(money_iff _ _).mpr (rfl : toLedger x = _)]⟩

def contents (q : Revision.Integrated.Request) (p : Revision.Integrated.Policy) :=
  (Revision.Integrated.evaluate q p).map fun z => money z.history

theorem delivered_iff (q : Revision.Integrated.Request) (p : Revision.Integrated.Policy)
    (x : Item Remittance) :
    (∃ xs, contents q p = .ok xs ∧ x ∈ xs) ↔
      ∃ z, Revision.Integrated.Recorded q z ∧ z.passes p = true ∧ toLedger x ∈ z.history := by
  simp only [← and_assoc,← Revision.Integrated.graph]
  unfold contents
  cases ev : Revision.Integrated.evaluate q p <;> simp [Except.map,ev,money_history]

theorem no_change_of_actors :
    fromLedger ⟨5,7,4,5,.paid 2 4 2 1⟩ = some ⟨5,7,⟨4,5⟩,⟨2,4,2,1⟩⟩ ∧
    fromLedger ⟨5,7,4,5,.paid 2 4 3 1⟩ ≠ fromLedger ⟨5,7,4,5,.paid 2 4 2 1⟩ ∧
    fromLedger ⟨5,7,4,5,.demand 2 1⟩ = none := by decide

end Dogma.Foundations
