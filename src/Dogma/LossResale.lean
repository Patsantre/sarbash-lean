import Dogma.LossRight
import Dogma.EventKeys
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Injury.Resale
open Redress
open Redress.Fault.Trials (day)
open Chattel.Trials (a f req breach)
open Forfeit.Court.Total (split)


def external (n paid : Nat) := min n paid + (n-paid)
theorem same (n paid) : external n paid=n := by unfold external; omega
theorem opposite (n x internal : Nat) :
    let s := split .common .offset internal (external n x) 0 0
    s.more=n-internal ∧ s.total=max n internal := by
  simp [same,split,Forfeit.Court.Total.Sum.total]
  omega

def next : Bond := ⟨16,15,6,.agreement,6,9,.doAct,.thing 81,1⟩
def covered (b : Bond) :=
  b.basis == .agreement && b.source==a.debt.key &&
    b.deal != a.debt.deal && b.key != a.debt.key && b.key != 17 && b.key != 43 &&
    b.conduct == Mode.doAct && b.units == 1 && b.object==a.debt.object &&
    b.debtor==a.debt.creditor && b.creditor != a.debt.debtor && b.creditor != b.debtor

theorem covered_iff (b : Bond) :
    covered b = true ↔ b.basis=.agreement ∧ b.source=a.debt.key ∧ b.deal ≠ a.debt.deal ∧ b.key ≠ a.debt.key ∧ b.key ≠ 17 ∧ b.key ≠ 43 ∧
    b.conduct = .doAct ∧ b.units = 1 ∧ b.object = a.debt.object ∧
    b.debtor = a.debt.creditor ∧ b.creditor ≠ a.debt.debtor ∧ b.creditor ≠ b.debtor := by
  simp [covered,and_assoc]
def posting (byWhom toWhom : Person) (paid : Nat) : Item Delivery :=
  ⟨57,15,⟨10,3⟩,⟨17,byWhom,toWhom,.money 1,paid⟩⟩

def fee (b : Bond) (stop : Moment) (amount : Nat) :=
  let t := {Forfeit.Trials.rent b with chosen:=⟨.contract,⟨amount,0,none⟩⟩}
  let c : Delay.Calendar := ⟨b,⟨8,2⟩,[(⟨0,1⟩,stop)],[]⟩
  let today := Forfeit.daily c {Fault.Trials.file false Fault.Trials.no Fault.Trials.no 10 with
    wrongful:=⟨day 9,.yes⟩} (day 9)
  let h : Forfeit.History := ⟨t,9,day 10,.business,.text,fun _ => today⟩
  Forfeit.bill h (fun _ => today.late) 1

def clause (intent : Bool) : Cap.Clause :=
  ⟨4,6,2,6,0,day 6,false,false,intent,false⟩
def restrict (x : Option Cap.Clause) (n : Nat) :=
  match x with
  | none => n
  | some c => Cap.due .author ⟨breach,1,2,n,0,false,false⟩ none c (day 11)

def delivered : Item Delivery := ⟨41,4,⟨10,2⟩,⟨6,2,6,.thing 81,1⟩⟩
def original := balance a.debt (day 11) [delivered]
def standing (b : Bond) (n : Nat) (xs : List (Item Delivery)) :=
  let pay : Bond := ⟨17,b.deal,b.key,.derived b.key,b.debtor,b.creditor,.doAct,.money 1,n⟩
  balance pay (day 11) (xs.filter fun e => (day 9).through e.time)

def laterLoss (b : Bond) (n : Nat) (conn : Bool) (xs : List (Item Delivery)) :=
  let settled := standing b n xs
  Loss.mk 43 4 6 6 2 (day 9) conn 1 (settled.credited+settled.openAmount)
theorem exposure (b n conn xs) : (laterLoss b n conn xs).units=n := by
  simp [laterLoss,standing,balance,settle]
  omega

theorem realized (b n conn xs) :
    (laterLoss b n conn xs).id=43 ∧ (laterLoss b n conn xs).units=n ∧
    (standing b n xs).credited+(standing b n xs).openAmount=n :=
  ⟨rfl,exposure ..,exposure b n conn xs⟩

def hearing (b : Bond) (conn : Bool) (paid : List (Item Delivery)) (inner : Nat)
    (x : Option Cap.Clause) : Option (Nat × Nat × Nat) := do
  if !(covered b && Trace.ordered paid && EventKeys.disjoint [delivered] paid) then none else
    let _ ← Chattel.order .direct .impossible f [a] a .debtor (req a)
    let q ← fee b delivered.time 5
    let l := laterLoss b (q/10000) conn paid
    let extra := Chattel.compensate .delivery (original.openAmount==0) .independent a breach (day 11) l true
    let net := restrict x ((extra.map Bond.units).getD 0)
    let s := split .common .offset inner net 0 0
    return (original.openAmount,s.more,s.total)

def ban : Other := ⟨true,false,true,false,2⟩
theorem applications :
    more .quotation ban 7=some 5 ∧ more .explanation ban 7=none ∧
    more .quotation {ban with authorisedTerms:=true} 7=none ∧
    more .explanation {ban with used:=false,overlaps:=0} 7=some 7 ∧
    fee next (day 9) 5=some 0 ∧ fee next delivered.time 5=some 50000 ∧
    hearing next true [] 0 none=some (0,5,5) ∧
    hearing next true [posting 6 9 2] 2 none=some (0,3,5) ∧
    hearing next true [posting 6 9 5] 2 none=some (0,3,5) ∧
    hearing next true [posting 6 9 7] 2 none=some (0,3,5) ∧
    hearing next true [] 0 (some (clause false))=some (0,0,0) ∧
    hearing next true [] 0 (some (clause true))=some (0,5,5) ∧
    hearing next false [] 0 none=some (0,0,0) ∧
    hearing {next with conduct:=.abstain} true [] 0 none=none ∧
    hearing {next with basis:=.statute} true [] 0 none=none ∧
    hearing {next with source:=8} true [] 0 none=none ∧
    hearing {next with units:=2} true [] 0 none=none ∧
    hearing {next with key:=17} true [] 0 none=none ∧
    hearing {next with key:=43} true [] 0 none=none ∧
    hearing next true [{posting 6 9 2 with uid:=41}] 2 none=none ∧
    hearing {next with debtor:=3} true [] 0 none=none ∧
    hearing {next with object:=.thing 82} true [] 0 none=none ∧
    hearing next true [posting 6 9 2,posting 6 9 2] 0 none=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Resale
