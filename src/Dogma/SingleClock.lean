import Dogma.SingleAuthor



set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Guarantee.BankLeaves.Single
open Certificate (Paper)
open Obligations.IndependentGuarantee (Case Terms)
open Obligations.IndependentGuarantee.Commencement

def primary (c : Act.TimeData) : Act.TimeData :=
  {c with facts:={c.facts with handedToPrincipal:=none,sentOn:=none,issueHistory:=none}}

def facts (x : Act) (s : Reading) (c : Act.TimeData) := x.clock s (primary c)

theorem slots (x s c) : (facts x s c).issueHistory = some (x.docket s c) ∧
    (facts x s c).sentOn=none ∧ (facts x s c).handedToPrincipal=none := ⟨rfl,rfl,rfl⟩

theorem sameJournal (x s c) (date : Option Obligations.Surety.Moment) (day : Option Nat)
    (other : Option (History Key Person)) :
    facts x s {c with facts:={c.facts with handedToPrincipal:=date,sentOn:=day,issueHistory:=other}} =
      facts x s c := rfl

def extra (x : Act) (d : Paper) (c : Act.TimeData) :=
  c.facts.issueHistory.isNone &&
  c.facts.sentOn.all (fun n => n == x.step.atTime.day) &&
  c.facts.handedToPrincipal.all (fun u =>
    x.step.action==.handedOver && d.text.principal==some x.step.recipient && u==x.step.atTime) &&
  c.replies.all Act.follow

def Consistent (x : Act) (d : Paper) (c : Act.TimeData) :=
  c.facts.issueHistory=none ∧
  (∀ n, c.facts.sentOn=some n → n=x.step.atTime.day) ∧
  (∀ u, c.facts.handedToPrincipal=some u →
    x.step.action=.handedOver ∧ d.text.principal=some x.step.recipient ∧ u=x.step.atTime) ∧
  ∀ e ∈ c.replies, Act.follow e=true

theorem extra_iff (x d c) : extra x d c=true ↔ Consistent x d c := by
  have all {α : Type} (o : Option α) (p : α → Bool) :
      o.all p=true ↔ ∀ y, o=some y → p y=true := by cases o <;> simp [Option.all]
  have empty : c.facts.issueHistory.isNone=true ↔ c.facts.issueHistory=none := by
    cases c.facts.issueHistory <;> simp [Option.isNone]
  simp [extra,Consistent,all,List.all_eq_true,and_assoc,empty]

def people (g : Terms Key Person) : Obligations.IndependentGuarantee.Commencement.Parties Person :=
  ⟨g.guarantor,g.originalBeneficiary.getD g.beneficiary,g.principal⟩

def atStep (x : Act) (s : Reading) (c : Act.TimeData) (g : Terms Key Person) :=
  let h := x.docket s c
  h.first g.id (.atMoment x.step.atTime) (h.receivedBy (people g))

def Witness (x : Act) (s : Reading) (c : Act.TimeData) (g : Terms Key Person) :=
  atStep x s c g = .ok none ∨ atStep x s c g = .ok (some x.step.atTime)

def noEarlier (x : Act) (s : Reading) (c : Act.TimeData) (g : Terms Key Person) :=
  match atStep x s c g with
  | .ok none => true
  | .ok (some u) => u==x.step.atTime
  | .error _ => false

theorem witness_iff (x s c g) : noEarlier x s c g=true ↔ Witness x s c g := by
  unfold noEarlier Witness
  cases atStep x s c g with
  | error _ => simp
  | ok h => cases h <;> simp

def Same (d : Paper) (g : Terms Key Person) :=
  d.text.id=g.id ∧ d.text.guarantor=some g.guarantor ∧
  d.text.principal=some g.principal ∧
  d.text.beneficiary=some (g.originalBeneficiary.getD g.beneficiary) ∧
  d.text.issueDate=some g.issued

def same (d : Paper) (g : Terms Key Person) :=
  d.text.id==g.id && d.text.guarantor==some g.guarantor &&
  d.text.principal==some g.principal &&
  d.text.beneficiary==some (g.originalBeneficiary.getD g.beneficiary) &&
  d.text.issueDate==some g.issued

theorem same_iff (d g) : same d g=true ↔ Same d g := by simp [same,Same,and_assoc]

def whenAt (t : Moment) := When.atMoment ⟨t.day,t.pos⟩

theorem record {x : Act} {s t d} (h : x.left s t=some d)
    {g : Terms Key Person} (j : Same d g) {c : Act.TimeData} (full : t.day ≤ c.untilDay) :
    (x.docket s c).release g.id (people g) (whenAt t)=.ok (some x.step.atTime) ∧
    g.issued ≤ x.step.atTime.day := by
  obtain ⟨id,g1,p1,b1,k⟩ := j
  have m := Act.released h g1 p1 b1 c full
  rw [id] at m
  obtain ⟨_,_,_,r,_,_,_,e,_⟩ := ((Act.left_iff ..).mp h).2.1
  have z := Option.some.inj (k.symm.trans r)
  rw [z]
  exact ⟨m,(Moment.through_iff ..).mp e |>.elim Nat.le_of_lt (fun w => Nat.le_of_eq w.1)⟩

end Dogma.Guarantee.BankLeaves.Single
