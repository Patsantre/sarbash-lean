import Dogma.DefencePartDecision
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Trials
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

def cv : Cover :=
  ⟨{bank with totalPaymentLimit:=some 60},loan 7 100,⟨⟨1,0⟩,none,none⟩,.yes,.yes,.literal,[]⟩
def filed : Filing := ⟨⟨22,11,⟨2,0⟩,⟨1,2,100,7,.money 1,60⟩⟩,none⟩
def actual : Joint := ⟨⟨0,0⟩,[],⟨26,11,⟨5,0⟩,⟨7,2,1,.money 1,60⟩⟩,⟨8,1⟩,.yes,.yes⟩
def ask (n : Nat) : Item Bond := ⟨28,11,⟨8,0⟩,{loan 7 n with creditor:=2}⟩
def link : Reference := ⟨loan 7 100,100,2,22⟩
def second : Defect := ⟨102,⟨1,2⟩⟩
def first : Defect := ⟨101,⟨1,1⟩⟩
def hist (knewAt : Moment := ⟨1,2⟩) : History :=
  ⟨⟨⟨⟨loan 7 100,2,60,⟨1,0⟩,.security false,true⟩,22,⟨2,0⟩,60,none⟩,
      ⟨5,0⟩,[],[],[first,second],[],[],[],false⟩,
    fun _ => ⟨link,⟨1,0⟩,some knewAt,none⟩,fun _ => link,fun _ => none,fun _ => none⟩
def told (h : History) (t : Moment) :=
  {h with raw:={h.raw with told:=[⟨0,2,22,102,t⟩]},statement:=fun _ => some (link,second)}
def addressed (h : History) := {h with raw:={h.raw with letters:=[⟨24,11,⟨3,0⟩,⟨2,0,22⟩⟩]}}
def later := told hist ⟨7,0⟩
def one : Item Delivery := ⟨27,11,⟨6,0⟩,⟨7,0,2,.money 1,1⟩⟩
def evidence (ps : List (Item Delivery) := []) : Dossier := ⟨link,second,.yes,.yes,ps⟩
def each := View.byDefect .each
def check (n : Nat) (h := later) (p := evidence) (cut := Cut.collection) :=
  decidePart cv actual h filed .claim each (ask n) second p cut
def given (n : Nat) (answer := Outcome.mayRaise) (m := 0) : Option Answer :=
  some ⟨(ask 60).what,m,60-m,n,answer⟩

theorem amount :
    decideCase cv actual later filed .claim each (ask 59) second .collection = none ∧
    decideCase cv actual later filed .claim each (ask 60) second .collection = some .mayRaise ∧
    check 59 = given 59 ∧ check 60 = given 60 ∧ check 1 = given 1 ∧
    check 61 = none ∧ check 0 = none ∧
    check 59 later evidence .payment = given 59 ∧
    check 59 later evidence .origin = given 59 := by
  repeat' first | apply And.intro | rfl

theorem afterPayment :
    check 59 later (evidence [one]) = given 59 .mayRaise 1 ∧
    check 60 later (evidence [one]) = none ∧
    check 58 later (evidence [one,one]) = none ∧
    check 59 later (evidence [{one with uid:=26}]) = none ∧
    check 59 later (evidence [{one with uid:=28}]) = none ∧
    check 59 later (evidence [{one with time:=⟨8,0⟩}]) = none ∧
    check 59 later (evidence [{one with time:=⟨8,1⟩}]) = given 59 ∧
    check 59 later (evidence [{one with what:={one.what with recipient:=1}}]) = none ∧
    check 59 later (evidence [{one with what:={one.what with forKey:=8}}]) = none := by
  repeat' first | apply And.intro | rfl

theorem notices :
    check 59 (addressed later) = given 59 .lost ∧
    check 59 (addressed (told hist ⟨4,0⟩)) = given 59 ∧
    check 59 (addressed (told (hist ⟨6,0⟩) ⟨7,0⟩)) = given 59 ∧
    check 59 later {evidence with issue:=first} = none ∧
    check 59 later {evidence with ref:={link with call:=23}} = none ∧
    check 59 later {evidence with complete:=.unknown} = none ∧
    check 59 later {evidence with whole:=.no} = none ∧
    decidePart cv actual later filed .claim each
      {ask 59 with what:={(ask 59).what with creditor:=1}} second evidence .collection = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.AfterPayment.Fraction.Trials
