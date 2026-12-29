import Dogma.AskRecipient
set_option autoImplicit false
namespace Dogma.Verification.Request.Tests
open Recipient
def asks : Item Ask := ⟨68,3,⟨4,0⟩,⟨debt,10,20,99,.delegate⟩⟩
def own : Item Ask := {asks with what:={asks.what with receiver:=20,about:=.personal}}
def report (xs : List (Item Ask)) (d : Nat) (l : Limits := {}) (s := Capacity.forged)
    (k : Person := 99) :=
  let ys := if k=20 then [] else remits k
  (assess .author l (agency k s) (paid k) ys xs ⟨d,2⟩).map fun z =>
    (z.entitled,z.asked,z.answerDue,z.bearsRisk,z.account.openAmount,z.claim.map Demand.quantity)

theorem presentation :
    report [] 4=some (true,false,false,true,100,some 100) ∧
    report [asks] 4=some (true,true,true,false,100,some 100) ∧
    report [{asks with time:=⟨4,1⟩}] 4=report [asks] 4 ∧
    report [{asks with time:=⟨4,2⟩}] 4=report [] 4 ∧
    report [{asks with what:={asks.what with toWhom:=98}}] 4=report [] 4 ∧
    report [{asks with what:={asks.what with byWhom:=98}}] 4=report [] 4 ∧
    report [{asks with what:={asks.what with forDebt:={debt with source:=99}}}] 4=report [] 4 ∧
    report [own] 4=report [] 4 ∧
    report [own] 4 {} .none 20=some (true,true,true,false,0,none) ∧
    report [asks] 4 {} .none 20=some (true,false,false,true,0,none) := by
  repeat' first | apply And.intro | rfl

theorem limits :
    report [] 4 {agreement:=true}=some (false,false,false,false,100,some 100) ∧
    report [asks] 4 {usage:=true}=some (false,true,false,false,100,some 100) ∧
    report [asks] 4 {nature:=true}=report [asks] 4 {usage:=true} ∧
    report [] 6=some (true,false,false,true,70,some 70) ∧
    report [] 8=some (true,false,false,true,0,none) ∧
    report [{asks with uid:=71}] 4=none ∧
    report [{asks with uid:=72}] 4=report [asks] 4 ∧
    report [{asks with uid:=72}] 6=none ∧
    report [] 4 {} .valid=some (true,false,false,true,0,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Verification.Request.Tests
