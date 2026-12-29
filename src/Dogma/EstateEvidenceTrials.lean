import Dogma.EstateTrials
import Dogma.EstatePlan
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
namespace Dogma.Personal.Transfer.Inheritance.File.Tests
open Inheritance.Trial

def payment (k n : Nat) (day : Moment) : Item Delivery :=
  ⟨k,11,day,⟨7,4,2,.money 1,n⟩⟩
def first := payment 10 15 ⟨2,2⟩
def secondPay := payment 11 25 ⟨3,1⟩
def base : Data :=
  ⟨⟨9,0,⟨1,2⟩⟩,Mortal.Tests.common,⟨9,0,4,⟨1,3⟩,⟨1,4⟩,true,40,0⟩,⟨4,0⟩,[first,secondPay]⟩
def lost (e : Data) := inspect (book 50) e
def assent (a : Mortal.Assent) := lost {base with accepted:=a}
def payments (ps : List (Item Delivery)) := lost {base with paid:=ps}
def afterPayment :=
  {base with death:={base.death with happened:=⟨2,2⟩}
             accepted:={base.accepted with date:=⟨2,3⟩,known:=⟨3,0⟩}
             paid:=[payment 12 40 ⟨3,1⟩]}

theorem checked :
    lost base=some (4,2,true,false,50,0,50,0,10) ∧
    payments []=some (4,2,true,false,50,0,50,40,50) ∧
    payments [first]=some (4,2,true,false,50,0,50,25,35) ∧
    pool (book 50) base ⟨4,0⟩=some (balance (book 50) base) ∧
    lost afterPayment=some (4,2,false,true,50,0,50,0,10) ∧
    pool (book 50) afterPayment ⟨4,0⟩=none ∧
    lost {base with death:={base.death with happened:=(book 50).cut}}=none ∧
    lost {base with death:={base.death with estate:=17}}=none ∧
    assent {base.accepted with known:=⟨4,1⟩}=none ∧
    assent {base.accepted with heir:=5}=none ∧
    assent {base.accepted with date:=base.death.happened}=none ∧
    assent {base.accepted with consumed:=1}=none := by
  repeat' first | apply And.intro | rfl

theorem money :
    payments [first,first]=none ∧
    payments [first,{secondPay with uid:=first.uid}]=none ∧
    payments [first,{secondPay with uid:=5}]=none ∧
    payments [first,{secondPay with time:=⟨3,3⟩}]=none ∧
    payments [first,{secondPay with deal:=12}]=none ∧
    payments [first,{secondPay with what:={secondPay.what with forKey:=70}}]=none ∧
    payments [first,{secondPay with what:={secondPay.what with recipient:=1}}]=none ∧
    payments [first,{secondPay with what:={secondPay.what with giver:=3}}]=none ∧
    payments [secondPay,first]=none ∧
    payments [first,payment 11 26 ⟨3,1⟩]=none := by
  repeat' first | apply And.intro | rfl

def options (v : Rank.FreeRule) (n : Nat) :=
  let xs := if n=0 then [] else [payment 10 n ⟨3,1⟩]
  (report (book 30) {base with paid:=xs} v).map Prod.snd

theorem division :
    options .analogy 0=some [⟨20,20⟩] ∧
    options .proportional 0=some [⟨16,24⟩] ∧
    (options .openChoice 0).map List.length=some 11 ∧
    options .analogy 21=some [] ∧ options .proportional 21=some [⟨16,24⟩] ∧
    options .openChoice 30=some [⟨10,30⟩] ∧ options .openChoice 31=none := by
  repeat' first | apply And.intro | rfl

def shift (t : Moment) :=
  let x := book 50
  let f := x.payment
  exposure {x with payment:={f with primary:={f.primary with terms:={f.primary.terms with due:=t}}}}
theorem due :
    shift ⟨2,0⟩=some 50 ∧ shift ⟨2,1⟩=none ∧ shift ⟨3,0⟩=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Inheritance.File.Tests
