import Dogma.WrongPay
import Dogma.Presence



set_option autoImplicit false
namespace Dogma.Recipient.Relay
open Redress.WrongPay

theorem equivalent (f x t ys zs v)
    (out : flow f x t (fun _ => true) ys = flow f x t (fun _ => true) zs)
    (net : flow f x t (arrives f) ys = flow f x t (arrives f) zs)
    (ordered : Trace.ordered (x::ys) = Trace.ordered (x::zs)) :
    routed v f x ys t = routed v f x zs t := by
  simp only [routed,out,net,ordered]

theorem terminal (f x y t) (h : Attained f y) (e : Spent f x y t) :
    flow f x t (arrives f) [y] = y.what.units := by
  simp [flow,(arrives_iff ..).mpr h,(sent_iff ..).mpr e]

theorem failed (f x y t) (h : ¬ Attained f y) :
    flow f x t (arrives f) [y] = 0 := by
  simp [flow,arrives_iff,h]

def sentTo (who n p : Nat) (d := 4) : Item Delivery :=
  ⟨72+p,3,⟨d,p⟩,⟨71,99,who,.money 1,n⟩⟩

def story (power : Capacity) (ys : List (Item Delivery)) : Story :=
  {confirmed with receiver:=agency 98 power, later:=ys}

def r (power : Capacity) (p d : Nat) :=
  report (story power [sentTo 98 100 p d]) ⟨8,9⟩

theorem arrival :
    r .valid 2 4 = (some 0,none) ∧
    report (story .none [sentTo 20 100 2]) ⟨8,9⟩ = (some 0,none) ∧
    r .none 2 4 = (some 100,some 9) ∧
    r .forged 2 4 = (some 100,some 9) ∧
    r (.revoked false false true) 2 4 = (some 100,some 9) ∧
    r .valid 1 6 = (some 0,some 9) ∧
    r .valid 1 4 = (none,none) := by
  repeat' first | apply And.intro | rfl

def term := Capacity.period ⟨4,2⟩ ⟨4,4⟩

theorem timing :
    r term 2 4 = (some 0,none) ∧
    r term 3 4 = (some 0,none) ∧
    r term 4 4 = (some 100,some 9) ∧
    r (.period ⟨3,0⟩ ⟨4,2⟩) 2 4 = (some 100,some 9) ∧
    r (.period ⟨4,3⟩ ⟨8,0⟩) 2 4 = (some 100,some 9) ∧
    atSource .author (agency 98 term) (paid 98) = false ∧
    atSource .author (agency 98 term) {paid 98 with time:=⟨4,2⟩} = true ∧
    Deposit.current debt ⟨4,2⟩ ⟨⟨98,20,7,3,term⟩,⟨3,0⟩,none⟩ = true ∧
    Deposit.current debt ⟨4,4⟩ ⟨⟨98,20,7,3,term⟩,⟨3,0⟩,none⟩ = false := by decide

def splitPay := [sentTo 98 30 2,sentTo 20 70 3]
def credited (f : File) (ys : List (Item Delivery)) (p := 9) :=
  routed .author f (paid 99) ys ⟨4,p⟩

theorem splitAmount :
    credited (agency 98 term) splitPay 1 = some ⟨0,100,0⟩ ∧
    credited (agency 98 term) splitPay 2 = some ⟨30,70,0⟩ ∧
    credited (agency 98 term) splitPay 3 = some ⟨100,0,0⟩ ∧
    credited (agency 98 .forged) splitPay = some ⟨70,30,0⟩ ∧
    credited (agency 99 .valid) splitPay = some ⟨100,0,0⟩ ∧
    credited (agency 98 .valid) [sentTo 98 31 2,sentTo 20 70 3] = none ∧
    credited (agency 98 .forged) [sentTo 98 31 2,sentTo 20 70 3] = none := by decide

def givenTo (m : Mandate) (e : Item Delivery := sentTo 98 100 2) :=
  credited ⟨debt,[m],[],true⟩ [e]
def power : Mandate := ⟨98,20,7,3,.valid⟩

theorem links :
    givenTo power = some ⟨100,0,0⟩ ∧
    givenTo {power with which:=71} = some ⟨0,100,0⟩ ∧
    givenTo {power with byWhom:=21} = some ⟨0,100,0⟩ ∧
    givenTo {power with deal:=4} = some ⟨0,100,0⟩ ∧
    givenTo {power with who:=97} = some ⟨0,100,0⟩ ∧
    givenTo power ⟨74,3,⟨4,2⟩,⟨7,99,98,.money 1,100⟩⟩ = some ⟨0,100,0⟩ ∧
    givenTo power ⟨74,3,⟨4,2⟩,⟨71,97,98,.money 1,100⟩⟩ = some ⟨0,100,0⟩ ∧
    givenTo power ⟨74,3,⟨4,2⟩,⟨71,99,98,.money 2,100⟩⟩ = some ⟨0,100,0⟩ := by decide
end Dogma.Recipient.Relay
