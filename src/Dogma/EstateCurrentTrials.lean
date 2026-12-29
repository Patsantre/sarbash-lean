import Dogma.EstateSeparate
import Dogma.EstateTwoMoments
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Personal.Transfer.Inheritance.File.Tests
open Collateral Mortal.Pool

open Inheritance.Trial
def changed (k : Cession.Kind) :=
  let b := book 50
  let p := b.payment
  {b with payment:={p with primary:={p.primary with char:=k}}}

def answer (k e) :=
  (pool (changed k) e ⟨4,0⟩).map fun z => (z.inherited,z.back,z.unpaid)

def straight (k e) (n : Nat) :=
  let xs := if n=0 then [] else
    [{payment 12 n ⟨3,1⟩ with what:={first.what with recipient:=1,units:=n}}]
  primary (original (changed k) e) e.accepted (changed k).cut e.known xs

def nowDue (who n) :=
  (successive (book 50) (priorHolder who n)).map fun a =>
    (a.beforeDeath.debtor,a.afterAcceptance.debtor,a.afterAcceptance.creditor,
     a.paid,a.outstanding,a.collectible)

theorem sameFile :
    answer .ordinary base=some (50,40,10) ∧
    answer .maintenance base=none ∧ answer .bodily base=none ∧
    answer .otherInseparable base=none ∧
    answer .ordinary (tied true false)=none ∧
    answer .ordinary tiedByDebtor=none ∧ answer .ordinary afterPayment=none ∧
    pool (book 50) base ⟨3,1⟩=none ∧
    amount (changed .maintenance) base=40 := by
  repeat' first | apply And.intro | rfl

theorem creditorAlone :
    straight .ordinary base 0=some (50,40,0) ∧
    straight .ordinary (tied true false) 0=some (50,40,0) ∧
    straight .ordinary (tied true false) 25=some (25,15,0) ∧
    straight .ordinary (tied true false) 41=some (9,0,1) ∧
    straight .ordinary tiedByDebtor 0=none := by
  repeat' first | apply And.intro | rfl

theorem leftBeforeDeath :
    nowDue 1 0=some (0,1,2,0,50,40) ∧
    nowDue 1 25=some (0,1,2,25,25,15) ∧
    nowDue 1 40=some (0,1,2,40,10,0) ∧
    nowDue 1 41=none ∧ nowDue 2 0=none ∧
    nowDue 4 15=some (0,4,2,15,35,25) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Inheritance.File.Tests
