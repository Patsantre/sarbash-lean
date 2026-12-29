import Dogma.GuaranteeEnd




set_option autoImplicit false
namespace Dogma.Guarantee.End
open Obligations.IndependentGuarantee.Commencement
open Guarantee.Sent

def first (pay expiry : Stamp) (paid expired : Bool) :=
  (paid && (!expired || may pay expiry),expired && (!paid || may expiry pay),
   paid && (!expired || must pay expiry),expired && (!paid || must expiry pay),!paid && !expired)
theorem which (p e paid expired) :
    (first p e paid expired).1=true ↔
      paid=true ∧ (expired=false ∨ Possible p e) := by
  simp [first,possible]
theorem definite (p e paid expired) :
    (first p e paid expired).2.2.1=true ↔
      paid=true ∧ (expired=false ∨ Answer p e) := by
  simp [first,required]
theorem expiryFirst (p e paid expired) :
    (first p e paid expired).2.2.2.1=true ↔
      expired=true ∧ (paid=false ∨ Answer e p) := by
  simp [first,required]
def priorTime (cut amount paidDay position : Nat) :=
  let (a,b,c,d,k) := first (entry paidDay position) ⟨21,some 0⟩
    (decide (400≤amount ∧ paidDay≤cut)) (decide (21≤cut))
  [a.toNat,b.toNat,c.toNat,d.toNat,k.toNat]
theorem lastDay :
    priorTime 20 399 20 1=[0,0,0,0,1] ∧ priorTime 20 400 20 1=[1,0,1,0,0] ∧
    priorTime 22 400 21 9=[1,1,0,1,0] ∧ priorTime 22 400 21 0=[1,1,1,1,0] ∧
    priorTime 22 400 21 1=[0,1,0,1,0] := by
  repeat' first | apply And.intro | rfl

structure Notice where
  guarantee : Key
  sender : Person
  recipient : Person
  sent : Moment
  received : Moment
  content : Bool
structure Case where
  doc : Undertaking
  endedAt : Moment
  cut : Moment
  last : Moment
  knowledge : Option Moment
  outgoing : List Notice

def about (x : Case) (m : Notice) :=
  m.guarantee==x.doc.id && m.sender==x.doc.parties.guarantor && m.content &&
    x.endedAt.through m.sent && m.sent.through x.cut
def knows (x : Case) :=
  x.knowledge.any (fun t => t.inside x.endedAt x.cut) || x.outgoing.any (about x)
def proper (x : Case) (m : Notice) :=
  about x m && m.recipient==x.doc.parties.principal && m.sent.through m.received &&
    m.received.through x.cut
def prompt (x : Case) :=
  x.outgoing.any fun m => proper x m && m.received.through x.last
theorem knows_iff (x) : knows x=true ↔
    (∃ t,x.knowledge=some t ∧ t.inside x.endedAt x.cut=true) ∨ ∃ m ∈ x.outgoing, about x m=true := by
  cases h : x.knowledge <;> simp [knows,h,Option.any,List.any_eq_true]
theorem delivery (x) : prompt x=true ↔
    ∃ m ∈ x.outgoing, about x m=true ∧ m.recipient=x.doc.parties.principal ∧
      m.sent.through m.received=true ∧ m.received.through x.cut=true ∧ m.received.through x.last=true := by
  simp [prompt,proper,List.any_eq_true,and_assoc]
theorem entails (x) (h : prompt x=true) : knows x=true := by
  obtain ⟨m,hm,a,_⟩ := (delivery _).mp h
  exact (knows_iff _).mpr (.inr ⟨m,hm,a⟩)

def priorKnowledge (record sent principal complete tick : Nat) :=
  let m : Notice := ⟨5,3,if principal=1 then 2 else 7,⟨21,1⟩,⟨21,tick⟩,complete==1⟩
  let d : Case := ⟨bank,⟨21,0⟩,⟨21,3⟩,⟨21,2⟩,if record=1 then some ⟨21,1⟩ else none,
    if sent=1 then [m] else []⟩
  [(knows d).toNat,(d.outgoing.any (proper d)).toNat,(knows d && !prompt d).toNat]
theorem recipient :
    priorKnowledge 0 1 0 1 2=[1,0,1] ∧ priorKnowledge 0 0 1 1 2=[0,0,0] ∧
    priorKnowledge 0 1 1 1 2=[1,1,0] ∧ priorKnowledge 0 1 1 1 3=[1,1,1] ∧
    priorKnowledge 1 1 1 0 2=[1,0,1] := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.End
