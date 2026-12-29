import Dogma.CivilExchange
import Dogma.LinkedDateTests
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 32000
namespace Dogma.ExchangeTime.Linked.CivilTerm.Trials
open Timing Timing.Civil
def jan (y : Nat) (n : Nat) : Day := ⟨12*y,n⟩
def feb (y : Nat) (n : Nat) : Day := ⟨12*y+1,n⟩
def mar (y : Nat) (n : Nat) : Day := ⟨12*y+2,n⟩
def zero := jan 2016 25

def stage (work := 13) (pos := 3) (n := 4) (id := 52) : Item Delivery :=
  ⟨id,2,⟨6,pos⟩,⟨7,10,20,.work work,n⟩⟩
def contract (u : UnitOfTime) (n : Nat) (xs : List (Item Delivery)) : Agreement :=
  let x := fact ⟨8,0⟩ xs
  let b := {x.advance.claim with object:=.work 13,units:=4}
  ⟨{x with advance:={x.advance with claim:=b},principal:={x.principal with object:=.money 1}},
    true,4,n,u⟩
def report (u n) (v := ShortMonth.last) (e := stage 13) (o := zero) :=
  inspect (contract u n [e]) ⟨7,0⟩ o v
def window (k : Nat) (d : Day) (e := stage 13) :=
  some (some (Outcome.mk e (.interval ⟨7,k⟩ d)))

theorem agreement :
    walk zero 6=jan 2016 31 ∧
    report .days 4=window 10 (feb 2016 4) ∧
    scheduled (journal (contract .days 4 [stage 13])) ⟨7,0⟩=some (some ⟨7,10⟩) ∧
    report .weeks 1=window 13 (feb 2016 7) ∧
    report .months 1=window 35 (feb 2016 29) ∧
    report .months 1 .unresolved=some (some ⟨stage 13,.absentNumber (12*2016+1) 31⟩) ∧
    report .months 2 .unresolved=window 66 (mar 2016 31) ∧
    report .days 30=window 36 (mar 2016 1) ∧
    Advance.nextDate [35,36] 35 3=some 37 ∧ Advance.nextDate [35,36] 35 2=none := by
  repeat' first | apply And.intro | rfl

theorem leapYears :
    date 1900 2 29=none ∧ date 2000 2 29=some (feb 2000 29) ∧
    date 2016 0 1=none ∧ date 2016 13 1=none ∧ date 2016 1 0=none ∧
    report .months 1 .last (stage 13) (jan 2015 25)=window 34 (feb 2015 28) ∧
    report .years 1 .last (stage 13) (feb 2016 23)=window 371 (feb 2017 28) ∧
    report .years 1 .unresolved (stage 13) (feb 2016 23)=
      some (some ⟨stage 13,.absentNumber (12*2017+1) 29⟩) ∧
    goal (goal (jan 2016 31) 1) 1=mar 2016 29 ∧
    goal (jan 2016 31) 2=mar 2016 31 ∧
    report .days 4 .last (stage 13) (feb 2015 29)=none := by
  repeat' first | apply And.intro | rfl

theorem hours :
    report .hours 1 .last (stage 13 1439)=
      some (some ⟨stage 13 1439,.clock ⟨7,59⟩ (feb 2016 1)⟩) ∧
    Hours.phase ⟨.contract,⟨6,1439⟩,1⟩ ⟨7,59⟩=.now ∧
    Hours.phase ⟨.contract,⟨6,1439⟩,1⟩ ⟨7,60⟩=.past ∧
    report .hours 1 .last (stage 13 1440)=some (some ⟨stage 13 1440,.invalidMinute⟩) ∧
    report .hours 0=none := by
  repeat' first | apply And.intro | rfl

def first := stage 13 1 3 51
def second := stage 13 3 1 52
def installments := contract .months 1 [first,second]
theorem title :
    report .months 1 .last (stage 14)=some none ∧
    report .months 1 .last {stage 13 with deal:=9}=some none ∧
    report .months 1 .last {stage 13 with what:={(stage 13).what with giver:=11}}=some none ∧
    inspect installments ⟨6,2⟩ zero .last=some none ∧
    inspect installments ⟨6,3⟩ zero .last=window 35 (feb 2016 29) second ∧
    inspect {installments with complete:=false} ⟨6,3⟩ zero .last=none ∧
    inspect (contract .months 1 [second,first]) ⟨6,3⟩ zero .last=none ∧
    inspect (ofDays (Linked.Tests.buy 100)) ⟨7,2⟩ zero .last=
      some (some ⟨remit 60 7 2 2,.interval ⟨8,12⟩ (feb 2016 6)⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.ExchangeTime.Linked.CivilTerm.Trials
