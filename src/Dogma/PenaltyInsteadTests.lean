import Dogma.PenaltyInstead
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace Dogma.Redress.Release.Penalty.Tests
open Forfeit.Trials (fixed money allDays)

def account := fixed 3 true true false false
def cut := Moment.mk 5 0
def own : Nature.Suit := {Nature.Trials.claim (money 1000) with due:=⟨0,0⟩}
def payment (n : Nat) : Item Delivery := ⟨27,4,⟨4,0⟩,⟨8,2,3,.money 1,n⟩⟩
def fee : Clause :=
  ⟨own,8,8,⟨25,7,2,3,⟨0,0⟩,true,.substitute,.money 1,30,false⟩,25,payment 30,true,1⟩
def plain := {fee with terms:={fee.terms with intent:=.ordinary}}
def check (x : Clause) :=
  (receipt account allDays 3 x cut,closes account allDays 3 x cut)

theorem received :
    check fee=(some ⟨30,0,0⟩,true) ∧ check plain=(some ⟨30,0,0⟩,false) ∧
    check {fee with cash:=payment 29}=(some ⟨29,1,0⟩,false) ∧
    check {fee with cash:=payment 31}=(some ⟨30,0,1⟩,false) ∧
    check {fee with reached:=false}=(some ⟨0,30,0⟩,false) ∧
    check {fee with paper:=26}=(some ⟨30,0,0⟩,false) ∧
    check {fee with named:=9}=(some ⟨30,0,0⟩,false) ∧
    check {fee with terms:={fee.terms with both:=false}}=(some ⟨30,0,0⟩,false) := by
  repeat' first | apply And.intro | rfl

theorem address :
    check {fee with cash:={fee.cash with time:=⟨6,1⟩}}=(some ⟨0,30,0⟩,false) ∧
    check {fee with cash:={fee.cash with what:={fee.cash.what with recipient:=7}}}=(some ⟨0,30,0⟩,false) ∧
    check {fee with cash:={fee.cash with what:={fee.cash.what with forKey:=7}}}=(some ⟨0,30,0⟩,false) ∧
    check {fee with suit:={own with completed:=some ⟨4,0⟩}}=(some ⟨30,0,0⟩,false) ∧
    check {fee with suit:={own with completed:=some ⟨4,1⟩}}=(some ⟨30,0,0⟩,true) ∧
    check {fee with terms:={fee.terms with count:=29},cash:=payment 29}=(some ⟨29,1,0⟩,false) ∧
    closes account allDays 2 fee cut=false ∧
    volume own.obligation cut [fee.cash]=0 := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Penalty.Tests
