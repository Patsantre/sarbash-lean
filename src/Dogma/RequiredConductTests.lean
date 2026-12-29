import Dogma.RequiredCash
set_option autoImplicit false
namespace Dogma.SingleConform.Instruction
open Standard Standard.Conform Quality

namespace Tests
def bond : Bond := ⟨17,31,101,.agreement,1,2,.doAct,.thing 8,10⟩
def terms : Order := ⟨bond,⟨5,0⟩,[⟨.term,11⟩]⟩
def first : Moment := ⟨2,0⟩
def cut : Moment := ⟨6,0⟩
def delivery (d : Nat) (p : Nat := 0) : Event :=
  ⟨⟨102,31,⟨d,p⟩,⟨17,1,2,.thing 8,10⟩⟩,11,true⟩

open Revision

def wire (d n k : Nat) : Item Foundations.Remittance :=
  ⟨102,17,⟨d,0⟩,⟨1,k,1,n⟩⟩

def request (d n k : Nat) (through : Nat := 6) : Integrated.Request :=
  let raw : Life.History := ⟨⟨17,2,1,3,4,10,true⟩,6,
      [⟨101,17,1,1,.opened⟩,Foundations.toLedger (wire d n k)]⟩
  Integrated.Tests.recorded ⟨⟨raw,some through,OutsideRole.rules⟩,{},{}⟩

def extra : Cash.Extra := ⟨101,⟨1,1⟩,102,1,first,terms.due,terms.atPlace,11⟩
def payment (d n k : Nat) (s : Cash.Extra := extra) :=
  Cash.run (request d n k) Integrated.strict .jointly s

def origin : Moment := ⟨1,1⟩
def due6 := {terms with due:=cut}
def choice := {terms with atPlace:=[⟨.custom,11⟩,⟨.ordinary,12⟩]}
def impossible := {terms with atPlace:=[⟨.term,11⟩,⟨.law,12⟩]}
def unknown := {terms with atPlace:=[]}
def questionsFor (o : Order) := questions o (lower origin first)

theorem beforeAct :
    terms.claim.answer=due6.claim.answer ∧
    prescribes .jointly terms origin first=
      some ⟨bond.answer,first,⟨5,0⟩,terms.atPlace⟩ ∧
    prescribes .jointly due6 origin first=
      some ⟨bond.answer,first,cut,terms.atPlace⟩ ∧
    observe .jointly terms first cut none=none ∧
    judge .jointly (questionsFor terms) (delivery 6)=.no ∧
    judge .jointly (questionsFor due6) (delivery 6)=.yes := by
  repeat' first | apply And.intro | rfl

theorem lastDay :
    Required .jointly (questionsFor terms) (fun e => e.act.time.through terms.due=true) ∧
    ¬Required .jointly (questionsFor due6) (fun e => e.act.time.through terms.due=true) := by
  constructor
  · have h : prescribes .jointly terms origin first=
        some ⟨bond.answer,first,⟨5,0⟩,terms.atPlace⟩ := rfl
    exact (mandatory h _).mpr fun _ j => j.2.2.2.2.1
  intro h
  have bad := h.2 (delivery 6) ((yes_iff ..).mp rfl)
  contradiction

theorem onlySite :
    Required .jointly (questionsFor terms) (fun e => e.place=11) ∧
    ¬Required .anyRule (questionsFor choice) (fun e => e.place=11) ∧
    ¬Required .jointly (questionsFor impossible) (fun e => e.place=11) := by
  have h : prescribes .jointly terms origin first=
      some ⟨bond.answer,first,⟨5,0⟩,terms.atPlace⟩ := rfl
  refine ⟨(place h 11).mpr ?_,?_,?_⟩
  · intro m j
    have active : Primary ⟨.term,11⟩ := by simp [Primary]
    rcases j with ⟨_,k⟩|⟨k,_⟩
    · exact (k _ (.head _) active).symm
    · exact (k ⟨_,.head _,active⟩).elim
  · intro h
    have e := h.2 {delivery 5 with place:=12} ((yes_iff ..).mp rfl)
    contradiction
  · rintro ⟨⟨e,g⟩,_⟩
    have p : compatible .jointly impossible (lower origin first)=.yes :=
      (compatible_iff ..).mpr ⟨e,(yes_iff ..).mpr g⟩
    contradiction

def openingOnly := {extra with first:=origin,due:=origin}
def oneMore := {openingOnly with due:=⟨1,2⟩}
def showMoney (e : Cash.Extra) :=
  Payment.inspect (request 6 10 2) Integrated.strict .jointly e

theorem cashOpening :
    showMoney openingOnly=.ok (some (⟨.no,.yes⟩,false)) ∧
    showMoney oneMore=.ok (some (⟨.no,.yes⟩,true)) ∧
    showMoney {oneMore with place:=12}=.ok (some (⟨.no,.yes⟩,false)) ∧
    showMoney {extra with due:=cut}=.ok (some (⟨.yes,.yes⟩,true)) ∧
    showMoney {extra with paymentId:=103}=.ok none ∧
    consistency .jointly unknown origin first=.unknown ∧
    consistency .jointly impossible origin first=.no ∧
    consistency .anyRule choice origin first=.yes := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.SingleConform.Instruction
