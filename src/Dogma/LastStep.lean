import Dogma.ContractRank




set_option autoImplicit false
namespace Dogma.Priority.LastStep
open ContractRank

structure Levels where
  code : Finding
  otherLaw : Finding
  sale : Finding
  contract : Finding
  obligation : Finding
  transaction : Finding
  similar : Finding
  principles : Finding
  deriving DecidableEq, Repr

def rank (l : Levels) : Record := fun
  | .supply | .namedContract => combination l.code l.otherLaw
  | .sale => l.sale
  | .contract => l.contract
  | .obligation => l.obligation
  | .transaction => l.transaction
  | .similar => l.similar
  | .principles => l.principles
  | _ => .missing

structure File where
  duty : Bond
  law : Issue → Levels
  kind : Kind

def consult (d : File) (i : Issue) :=
  search (rank (d.law i)) (hierarchy (subject d.kind))

def GapsAbove (k : Kind) (l : Levels) :=
  l.code=.missing ∧ l.otherLaw=.missing ∧
    (k=.supply → l.sale=.missing) ∧ l.contract=.missing

theorem obligation_iff (d i a) :
    consult d i=.reached .obligation a ↔
      GapsAbove d.kind (d.law i) ∧ (d.law i).obligation=a ∧ a≠.missing := by
  have no (f : Record) : ¬At f [] .obligation a := by rw [←first_iff];simp [search]
  cases d with
  | mk b rules k =>
    cases k <;> simp [consult,first_iff,hierarchy,subject,at_head,rank,GapsAbove,
      special_free,and_assoc,no]

def ordinary (l : Levels) :=
  GapsAbove .supply l ∧ l.obligation=.missing ∧ l.transaction=.missing

theorem similar_iff (d i a) (k : d.kind=.supply) :
    consult d i=.reached .similar a ↔
      ordinary (d.law i) ∧ (d.law i).similar=a ∧ a≠.missing := by
  have no (f : Record) : ¬At f [] .similar a := by rw [←first_iff];simp [search]
  simp [no,consult,k,subject,hierarchy,first_iff,at_head,rank,special_free,ordinary,GapsAbove,and_assoc]

theorem principles_iff (d i a) (k : d.kind=.supply) :
    consult d i=.reached .principles a ↔
      ordinary (d.law i) ∧ (d.law i).similar=.missing ∧
      (d.law i).principles=a ∧ a≠.missing := by
  have no (f : Record) : ¬At f [] .principles a := by rw [←first_iff];simp [search]
  simp [no,consult,k,subject,hierarchy,first_iff,at_head,rank,special_free,ordinary,GapsAbove,and_assoc]

inductive Factor where
  | foundations | meaning | faith | reason | fairness
  deriving DecidableEq, Repr

structure Proposal where
  source : Bond
  question : Issue
  reasonID : Key
  result : Bond
  support : Factor → Evidence



def congruent (b : Bond) (i : Issue) (p : Proposal) :=
  p.source==b && p.question==i && p.result=={b with units:=p.result.units} &&
    b.debtor != b.creditor && decide (0<p.result.units)

def supported (p : Proposal) :=
  [Factor.foundations,.meaning,.faith,.reason,.fairness].all fun x => p.support x==.yes

theorem support_iff (p : Proposal) :
    supported p=true ↔ ∀ f, p.support f=.yes := by
  rw [supported,List.all_eq_true]
  exact ⟨fun h f => eq_of_beq (h f (by cases f <;> simp)),fun h f _ => by simp [h]⟩

def justified (d : File) (i : Issue) (p : Proposal) :=
  d.kind==.supply && congruent d.duty i p && supported p &&
    consult d i==.reached .principles (.resolved ⟨p.reasonID,p.result.units⟩)

theorem reasons (d i p) : justified d i p=true ↔
    d.kind=.supply ∧ p.source=d.duty ∧ p.question=i ∧
    p.result={d.duty with units:=p.result.units} ∧ d.duty.debtor≠d.duty.creditor ∧ 0<p.result.units ∧
    (∀ f, p.support f=.yes) ∧ ordinary (d.law i) ∧ (d.law i).similar=.missing ∧
    (d.law i).principles=.resolved ⟨p.reasonID,p.result.units⟩ := by
  cases k : d.kind with
  | named => simp [justified,k]
  | supply =>
    simp [justified,k,congruent,support_iff,principles_iff _ _ _ k,and_assoc]
theorem one_amount {d i p q} (x : justified d i p=true) (y : justified d i q=true) :
    p.reasonID=q.reasonID ∧ p.result=q.result := by
  obtain ⟨_,_,_,a,_,_,_,_,_,r⟩ := (reasons ..).mp x
  obtain ⟨_,_,_,b,_,_,_,_,_,s⟩ := (reasons ..).mp y
  have eq := Rule.mk.inj (Finding.resolved.inj (r.symm.trans s))
  exact ⟨eq.1,by rw [a,eq.2];exact b.symm⟩
end Dogma.Priority.LastStep
