import Dogma.GuaranteeMatch

set_option autoImplicit false
namespace Dogma.Guarantee.Match
open Obligations.IndependentGuarantee Cession
abbrev Doc := Terms Key Person
abbrev Step := Cession.Deal Key Person
abbrev Under := Move Key Person
abbrev History := MainHistory Key Person
abbrev When := Obligations.Surety.Moment

def doc (c : AssignmentClause) : Doc :=
  {id:=5,kind:=.bankGuarantee,issued:=1,principal:=2,beneficiary:=1,guarantor:=3,
   secured:=11,subject:=.money 1,quantity:=.fixed 400,validity:={expiry:=.dated 20},callEvent:=14,
   assignment:=c}
def stamp : When := ⟨14,2⟩
def act (d : Occurrence) : Step :=
  {id:=d.id,instrument:=5,fromParty:=d.edge.origin,toParty:=d.edge.next,conditionalOnPermission:=true}
def underlying (d : Occurrence) : Under :=
  ⟨11,2,d.edge.origin,d.edge.next,⟨d.edge.stamp.day,d.edge.stamp.pos⟩⟩
def history (ms : List Under) (ordered : Bool) : History :=
  {moves:=ms,completeThrough:=some stamp,immediate:=if ordered then ms.zip (ms.drop 1) else []}
def grant (t : Nat) : Cession.Consent Key Person := ⟨5,4,3,1,4,⟨14,t⟩⟩
def step (t : Nat) := {act (ab 4) with consent:=some (grant t)}

def test (c : AssignmentClause) (s : Step) (m : Under) := s.assess (doc c) c 1 (history [m] true) stamp
def basis := underlying (ab 1)

theorem route (d : Step) (c : AssignmentClause) (g : Person) (title : Title Key Person) (t : When) :
    d.underClause c g title t = .transferred ↔
    (∃ m ∈ title.movesRev, m.effective=t ∧ m.fromParty=d.fromParty ∧ m.toParty=d.toParty) ∧
    (c=.withoutConsent ∨ c=.withConsent ∧ d.hasConsent g t=true) := by
  have u : d.paired title t=true ↔
      ∃ m ∈ title.movesRev, m.effective=t ∧ m.fromParty=d.fromParty ∧ m.toParty=d.toParty := by
    simp [Cession.Deal.paired,List.any_eq_true,and_assoc]
  rw [← u]
  cases c <;> cases p : d.paired title t <;> cases h : d.hasConsent g t <;>
    simp [Cession.Deal.underClause,p,h]

theorem specific (d : Step) (g t) :
    d.hasConsent g t = true ↔ ∃ a, d.consent=some a ∧ a.instrument=d.instrument ∧
      a.deal=d.id ∧ a.guarantor=g ∧ a.fromParty=d.fromParty ∧ a.toParty=d.toParty ∧
      t.before a.effective=false := by
  cases h : d.consent <;> simp [Cession.Deal.hasConsent,h,Option.any,and_assoc]

theorem difference :
    test .prohibited (step 1) basis = .ok .noClause ∧
    test .withConsent (step 2) basis = .ok .transferred ∧
    test .withConsent (step 3) basis = .ok .needsConsent ∧
    test .withConsent {step 2 with consent:=some {grant 2 with deal:=7}} basis = .ok .needsConsent ∧
    test .withConsent {step 2 with consent:=some {grant 2 with toParty:=6}} basis = .ok .needsConsent ∧
    test .withoutConsent (act (ab 4)) basis = .ok .transferred ∧
    test .withoutConsent (step 1) {basis with toParty:=6} = .ok .isolated ∧
    test .withoutConsent (step 1) {basis with right:=12} = .ok .isolated ∧
    test .withConsent (step 1) {basis with debtor:=7} = .ok .isolated ∧
    test .withConsent (step 1) {basis with effective:=⟨13,2⟩} = .ok .isolated ∧
    test .withConsent (step 1) {basis with effective:=⟨14,1⟩} = .ok .isolated ∧
    test .withConsent {step 1 with instrument:=8} basis = .ok .differentInstrument ∧
    test .withConsent {step 3 with conditionalOnPermission:=false} basis = .error .contestedEffect := by
  repeat' first | apply And.intro | rfl

def prior (clause assent date toB key : Nat) : Option (List Nat) :=
  let c := if clause=1 then AssignmentClause.withConsent else if clause=2 then .withoutConsent else .prohibited
  let s := {step assent with instrument:=if key=1 then 5 else 6}
  let m := {basis with effective:=⟨14,date⟩,toParty:=if toB=1 then 4 else 6}
  match test c s m with
  | .ok .transferred => some [1,1]
  | .ok .needsConsent => some [2,0]
  | .ok .isolated => some [3,0]
  | .ok .noClause => some [4,0]
  | .ok .differentInstrument => some [5,0]
  | _ => none



def follow (h : History) (p : Person) : List Occurrence → Option Person
  | [] => some p
  | d::ds =>
    if d.edge.stamp=⟨14,2⟩ then
      match (act d).assess (doc .withoutConsent) .withoutConsent p h stamp with
      | .ok .transferred => follow h d.edge.next ds
      | _ => none
    else none

def batch (xs ys : List Occurrence) (ordered : Bool) : List Nat :=
  let h := history (xs.map underlying) ordered
  match h.atTime (doc .withoutConsent) stamp with
  | .error _ => [0,4,2]
  | .ok _ =>
    match follow h 1 ys with
    | none => [0,3,2]
    | some p =>
      if together xs ys then [1,1,if p=1 then 0 else 1] else [1,2,2]

theorem batch_cases :
    batch (moves.take 2) deals true = [1,2,2] ∧
    batch moves deals true = [1,1,1] ∧
    batch moves deals false = [0,4,2] ∧
    batch [ab 1,ba 2,ab 1] deals true = [1,2,2] ∧
    batch [ab 1,ba 2] [ab 4,ba 4] true = [1,2,2] ∧
    batch [ab 1] [ba 4] true = [0,3,2] := by
  repeat' first | apply And.intro | rfl


def exposure (capital received claim : Nat) := claim-(capital-received)
theorem risk (x y cap due : Nat) (more : x ≤ y) :
    exposure cap x due ≤ exposure cap y due ∧
    exposure 150 0 100 = 0 ∧ exposure 150 100 100 = 50 := by
  unfold exposure
  omega
end Dogma.Guarantee.Match
