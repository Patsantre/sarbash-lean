import Dogma.WindUpDutyClaims

set_option autoImplicit false
namespace Dogma.Windup.Duty.Cases
open Mortal.Tests (day small)
open Windup.Tests (debtor paid petition backing cut)
open Windup.Order.Tests (yes next)

def claim := debtor.obligation
def start : Entry := ⟨54,2,day 3,.starting,.yes,day 3,.unknown⟩
def sheet (cash : Nat) (xs : List (Item Delivery)) : Sheet :=
  ⟨start,some debtor.entry,1,cash,[claim],xs,.yes⟩
def initial (cash : Nat) := {sheet cash [] with finish := none}
def suit (i : Nat) := {petition i with hi := 10}
def file (ds : List Personal.End.Demand) : File := ⟨backing.bond,ds,.yes⟩
def early := file [suit 1]
def firstSuit := file [{suit 1 with sent := ⟨3,1⟩}]


theorem original (cash : Nat) :
    inspect (initial cash) (day 3) (day 3) claim = some ⟨0,10,some claim⟩ ∧
    review (initial cash) (day 3) (day 3) claim (file []) =
      some ⟨⟨0,10,some claim⟩,10,.inProcess⟩ ∧
    ∀ p : Order.Estate, ∀ entry,
      book (initial cash) (day 3) claim entry ∈ p.claims → Order.ready p = false := by
  have h := beforeVsOld (f := initial cash) (c := day 3) (s := day 3) (b := claim)
    ((start_iff ..).mp rfl) rfl rfl (List.mem_cons_self ..)
  refine ⟨h.1,?_,h.2⟩
  simp only [review,h.1]
  rfl

theorem assets :
    inspect (initial 10) (day 3) (day 3) claim = some ⟨0,10,some claim⟩ ∧
    inspect (initial 9) (day 3) (day 3) claim = some ⟨0,10,some claim⟩ ∧
    inspect (initial 0) (day 3) (day 3) claim = some ⟨0,10,some claim⟩ :=
  ⟨(original 10).1,(original 9).1,(original 0).1⟩

def readAt (f : Sheet) (c : Moment) (u := early) := review f c cut claim u
def single (n : Nat) := sheet 10 [paid n]
def nine := sheet 9 [paid 9]
def splitPay := sheet 10 [paid 1,small 4 9 (day 5) 2 3]
def reversePay := sheet 10 [paid 9,small 4 1 (day 5) 2 3]
def finalTime := debtor.entry.when

theorem zeroNineTen :
    readAt (sheet 10 []) (day 5) = some ⟨⟨0,10,some claim⟩,10,.inProcess⟩ ∧
    readAt nine (day 5) = some ⟨⟨9,1,some {claim with units := 1}⟩,1,.inProcess⟩ ∧
    readAt (single 9) (day 5) = readAt nine (day 5) ∧
    readAt (single 10) (day 5) = some ⟨⟨10,0,none⟩,0,.paid⟩ ∧
    readAt (sheet 10 []) finalTime = some ⟨⟨0,10,none⟩,10,.liquidation 10⟩ ∧
    readAt nine finalTime = some ⟨⟨9,1,none⟩,1,.liquidation 1⟩ ∧
    readAt (single 10) finalTime = some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl



theorem installments :
    readAt splitPay ⟨3,1⟩ firstSuit = some ⟨⟨0,10,some claim⟩,10,.inProcess⟩ ∧
    readAt splitPay (day 4) firstSuit = some ⟨⟨1,9,some {claim with units := 9}⟩,9,.inProcess⟩ ∧
    readAt splitPay (day 5) firstSuit = some ⟨⟨10,0,none⟩,0,.paid⟩ ∧
    readAt splitPay finalTime firstSuit = some ⟨⟨10,0,none⟩,0,.paid⟩ ∧
    readAt reversePay (day 4) firstSuit = readAt nine (day 4) firstSuit ∧
    readAt reversePay finalTime firstSuit = readAt (single 10) finalTime firstSuit ∧
    readAt splitPay finalTime firstSuit = readAt (single 10) finalTime firstSuit ∧
    readAt (sheet 10 [paid 1,small 4 3 (day 5) 2 3,small 5 6 (day 6) 2 3])
      finalTime firstSuit = some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl

def atEnd (ds : List Personal.End.Demand) :=
  (readAt nine finalTime (file ds)).map Answer.effect

theorem timing :
    readAt nine ⟨12,1⟩ = some ⟨⟨9,1,some {claim with units := 1}⟩,1,.inProcess⟩ ∧
    finalTime = ⟨12,2⟩ ∧ atEnd [suit 1] = some (.liquidation 1) ∧
    atEnd [suit 2] = some (.liquidation 0) ∧ atEnd [suit 3] = some (.liquidation 0) ∧
    readAt nine finalTime (file []) = some ⟨⟨9,1,none⟩,1,.liquidation 0⟩ ∧
    review nine finalTime (day 13) claim early = none ∧
    review nine finalTime (day 14) claim early = some ⟨⟨9,1,none⟩,1,.liquidation 1⟩ ∧
    readAt nine finalTime {early with noSpecial := .unknown} =
      some ⟨⟨9,1,none⟩,1,.deferred .needFacts⟩ ∧
    readAt nine finalTime {early with noSpecial := .no} =
      some ⟨⟨9,1,none⟩,1,.deferred .special⟩ ∧
    readAt nine finalTime {early with noSpecial := .conflict} =
      some ⟨⟨9,1,none⟩,1,.deferred .invalid⟩ ∧
    readAt (single 10) finalTime {early with noSpecial := .unknown} =
      some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl

theorem competing :
    atEnd [suit 1,suit 1] = some (.liquidation 1) ∧
    atEnd [{suit 1 with hi := 9}] = some (.liquidation 0) ∧
    atEnd [{suit 1 with lo := 9}] = some (.liquidation 1) ∧
    atEnd [{suit 1 with target := 8}] = some (.liquidation 0) ∧
    atEnd [{suit 1 with sent := day 2}] = some (.liquidation 0) ∧
    atEnd [{suit 1 with route := .informalDemand}] = some (.liquidation 0) ∧
    readAt splitPay finalTime (file [suit 1,suit 1]) = some ⟨⟨10,0,none⟩,0,.paid⟩ ∧
    readAt (single 3) finalTime (file [petition 1,{suit 1 with lo := 7,hi := 9}]) =
      some ⟨⟨3,7,none⟩,7,.liquidation 6⟩ := by
  repeat' first | apply And.intro | rfl


theorem witnesses :
    Correct nine finalTime cut claim early ⟨⟨9,1,none⟩,1,.liquidation 1⟩ ∧
    Correct nine finalTime cut claim (file []) ⟨⟨9,1,none⟩,1,.liquidation 0⟩ ∧
    Correct splitPay (day 4) cut claim firstSuit
      ⟨⟨1,9,some {claim with units := 9}⟩,9,.inProcess⟩ ∧
    Correct splitPay finalTime cut claim firstSuit ⟨⟨10,0,none⟩,0,.paid⟩ :=
  ⟨(review_iff ..).mp rfl,(review_iff ..).mp rfl,(review_iff ..).mp rfl,(review_iff ..).mp rfl⟩


def neighbor := (next 4).obligation
def dual : Sheet :=
  {sheet 10 (paid 6 :: (next 4).settled) with debts := [claim,neighbor]}



theorem twoCreditors :
    inspect dual (day 3) cut neighbor = some ⟨0,4,some neighbor⟩ ∧
    inspect dual (day 3) cut claim = some ⟨0,10,some claim⟩ ∧
    cost (visible dual cut) = 10 ∧
    inspect dual cut cut neighbor = some ⟨4,0,none⟩ ∧
    readAt dual cut = some ⟨⟨6,4,none⟩,4,.liquidation 4⟩ ∧
    check {dual with assets := 9} cut cut = false ∧
    check {dual with debts := [claim]} cut cut = false ∧
    check {dual with debts := [claim,claim,neighbor]} cut cut = false := by
  repeat' first | apply And.intro | rfl

def invalidActs (xs : List (Item Delivery)) := inspect (sheet 20 xs) cut cut claim

theorem attacks :
    inspect {splitPay with assets := 9} cut cut claim = none ∧
    inspect {splitPay with assets := 9} (day 4) cut claim =
      some ⟨1,9,some {claim with units := 9}⟩ ∧
    invalidActs [paid 10,small 4 1 (day 5) 2 3] = none ∧
    invalidActs [paid 1,small 1 9 (day 5) 2 3] = none ∧
    invalidActs [paid 1,small 4 9 (day 4) 2 3] = none ∧
    invalidActs [paid 1,small 4 9 (day 5) 2 4] = none ∧
    invalidActs [small 1 10 (day 2) 2 3] = none ∧
    invalidActs [small 1 10 ⟨12,2⟩ 2 3] = none ∧
    invalidActs [small 1 10 ⟨12,3⟩ 2 3] = none ∧
    readAt (sheet 10 [small 1 10 ⟨12,1⟩ 2 3]) finalTime firstSuit =
      some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl

theorem prerequisites :
    inspect nine (day 2) cut claim = none ∧
    inspect {nine with opening := {start with entity := 3}} (day 3) cut claim = none ∧
    inspect {nine with opening := {start with kind := .reorganization}} (day 3) cut claim = none ∧
    inspect {nine with opening := {start with proof := .unknown}} (day 3) cut claim = none ∧
    inspect {nine with finish := some {debtor.entry with entity := 3}} cut cut claim = none ∧
    inspect {nine with complete := .unknown} cut cut claim = none ∧
    inspect nine cut cut neighbor = none ∧
    readAt nine cut {early with surety := {backing.bond with cap := 0}} = none ∧
    readAt nine cut {early with surety := {backing.bond with closes := day 11}} = none ∧
    readAt nine cut {early with surety := {backing.bond with lender := 4}} = none ∧
    inspect nine cut cut claim = some ⟨9,1,none⟩ := by
  repeat' first | apply And.intro | rfl


def partialFile := {early with surety := {backing.bond with cap := 3}}

theorem partialCoverage :
    readAt (single 7) (day 5) partialFile =
      some ⟨⟨7,3,some {claim with units := 3}⟩,3,.inProcess⟩ ∧
    readAt (single 8) finalTime partialFile = some ⟨⟨8,2,none⟩,2,.liquidation 2⟩ ∧
    readAt (single 10) finalTime partialFile = some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl



def previousBook (n : Nat) := book (single n) cut claim debtor.entry
def oldPair (n : Nat) (ev := Evidence.yes) :=
  Security.Reach.pair {} (cover (single n) cut claim early debtor.entry) early.suits cut cut ev

theorem originalComparison :
    previousBook 9 = {debtor with settled := [paid 9]} ∧
    previousBook 10 = {debtor with settled := [paid 10]} ∧
    status debtor.entry cut cut = .ended ∧ valid (previousBook 9) = true ∧
    (atClose (previousBook 9)).openAmount = 1 ∧
    Order.ready {yes with claims := [previousBook 9,next 4]} = false ∧
    Order.ready {yes with claims := [previousBook 10,next 4]} = true ∧
    oldPair 9 = some (1,1) ∧ oldPair 10 = some (0,0) ∧ oldPair 10 .unknown = none ∧
    readAt (single 10) cut {early with noSpecial := .unknown} =
      some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl


theorem sameZero :
    Security.Reach.pair {} (cover nine cut claim early debtor.entry) [] cut cut .yes =
      oldPair 10 ∧ oldPair 10 = some (0,0) ∧
    readAt nine cut (file []) = some ⟨⟨9,1,none⟩,1,.liquidation 0⟩ ∧
    readAt (single 10) cut early = some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Windup.Duty.Cases
