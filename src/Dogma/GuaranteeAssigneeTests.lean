import Dogma.GuaranteeAssignee
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Guarantee.Assignee.Tests
open Guarantee.Call Guarantee.Review Guarantee.Ledger
open Match (MainEntry SideEntry ab ba grant)
open Unified (withInspection eight audit)
def underlying : MainEntry := ⟨11,2,ab 1⟩
def side : SideEntry := ⟨5,ab 4,some (grant 2)⟩
def edition (g : Undertaking) (c : Obligations.IndependentGuarantee.AssignmentClause)
    (rule := prescribed) (since : Option Nat := none) : Edition :=
  ⟨⟨g,rule,Sent.send .dispatched 1,c,since⟩⟩
def case1 : File := ⟨bank,.withConsent,[underlying],[side],some (edition bank .withConsent)⟩
def pack (p : Person) :=
  {amended with main:={amended.main with fromParty:=p,sent:=⟨15,1⟩,delivery:=.received ⟨15,2⟩}}
def control := {audit with filed:=⟨15,1⟩,stamps:=[old,eight]}
def posted (p : Person) (n := 100) :=
  let v := money 6 15 3 8 n
  {v with what:={v.what with beneficiary:=p}}
def cut : Moment := ⟨15,4⟩
def ask (d : File) (fromWho paid : Person) (n := 100) :=
  settle d control (pack fromWho) (posted paid n) cut
def onlyOld := {bank with parties:={bank.parties with named:=4}}
def back (d i : Nat) : File :=
  ⟨bank,.withoutConsent,[underlying,⟨11,2,⟨2,⟨4,1,⟨d,i⟩⟩⟩⟩],
   [side,⟨5,⟨5,⟨4,1,⟨d,i⟩⟩⟩,none⟩],some (edition bank .withoutConsent)⟩

theorem successors :
    Match.recorded bank ⟨14,2⟩ .withConsent [underlying] [side]=true ∧
    withInspection control (pack 1) (posted 1) cut=some (0,0,100) ∧
    withInspection control (pack 4) (posted 4) cut=none ∧
    ask case1 4 4=some (4,0,0,100) ∧
    ask case1 4 4 40=some (4,60,60,40) ∧
    ask case1 4 4 101=none ∧
    ask case1 1 1=none ∧ ask case1 1 4=none ∧ ask case1 4 1=none ∧
    settle case1 {control with base:=onlyOld} (pack 4) (posted 4) cut=none ∧
    settle case1 {control with stamps:=[old]} (pack 4) (posted 4) cut=none ∧
    settle case1 control (pack 4) {posted 4 with time:=⟨15,2⟩} cut=none ∧
    settle case1 control (pack 4) {posted 4 with what:={(posted 4).what with received:=false}} cut=none ∧
    ask {case1 with primary:=[]} 4 4=none ∧
    ask {case1 with secondary:=[]} 1 1=some (1,0,0,100) ∧
    ask {case1 with secondary:=[]} 4 4=none := by
  repeat' first | apply And.intro | rfl

theorem permit :
    ask {case1 with clause:=.prohibited} 4 4=none ∧
    ask {case1 with secondary:=[{side with assent:=none}]} 4 4=none ∧
    ask {case1 with secondary:=[{side with assent:=some (grant 3)}]} 4 4=none ∧
    ask {case1 with clause:=.withoutConsent,secondary:=[{side with assent:=none}]} 4 4=none ∧
    ask {case1 with clause:=.withoutConsent,provided:=some (edition bank .withoutConsent),secondary:=[{side with assent:=none}]} 4 4=
      some (4,0,0,100) ∧
    ask (back 14 4) 1 1=some (1,0,0,100) ∧
    ask (back 14 4) 4 4=none ∧
    ask (back 15 1) 1 1=none ∧ ask (back 15 1) 4 4=none ∧
    ask (back 15 2) 1 1=none ∧ ask (back 15 2) 4 4=none ∧
    ask (back 15 3) 4 4=none ∧
    ask (back 15 4) 4 4=some (4,0,0,100) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Assignee.Tests
