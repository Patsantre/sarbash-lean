import Dogma.Astreinte
set_option autoImplicit false
namespace Dogma.Redress.Nature
open Trials
def judicial (s : Suit) (asked : Bool) : Judgment :=
  ⟨s,22,date,true,if asked then some ⟨22,7,3,⟨7,1⟩⟩ else none,.creditor 3,
    true,true,true,3,3,9,true,1⟩
def view (x : Nat) := if x=0 then reading else literal
def day (t m a : Nat) :=
  let j := judicial repair (a==1)
  let p := view m
  [(alive repair ⟨t,0⟩).toNat,(ordered p j).toNat,charge p .principles j t]

def account (fee : Nat) := min 15 fee - 4
def balance (senior expense paid additional : Nat) :=
  let left := expense-paid
  (left,min left additional,senior+left)

theorem contained (s n p a) :
    let (k,m,q) := balance s n p a
    m≤k ∧ m≤a ∧ q+min n p=s+n ∧ (q=s+k+m ↔ m=0) := by
  simp [balance]; omega

def receipts (m fee paid : Nat) :=
  let (rest,sub,total) := balance 8 (account fee) paid 4
  [charge (view m) .principles (judicial repair true) 14,account fee,rest,sub,total]

def fair := {judicial caseN true with periodRate:=10,advantage:=10}
def arrive : Moment := ⟨10,1⟩
def amount : Item Delivery := ⟨10,4,arrive,⟨22,2,3,.money 1,7⟩⟩
def lateTask : Incident := ⟨labor,⟨7,1⟩,.missing⟩
def resale := {Cases.loss with atTime:=⟨9,2⟩}

theorem actor :
    authorized reading .principles fair=true ∧ authorized reading .exceeds fair=false ∧
    authorized reading .exceeds {fair with periodRate:=11}=true ∧
    authorized reading .principles {fair with fair:=false}=false ∧
    authorized reading .principles {fair with proportionate:=false}=false ∧
    authorized reading .principles {fair with excludesProfit:=false}=false ∧
    authorized reading .principles {fair with orderInKind:=false}=false ∧
    authorized reading .principles {fair with beneficiary:=.treasury}=false ∧
    authorized reading .principles {fair with motion:=some ⟨22,7,2,⟨7,1⟩⟩}=false ∧
    authorized reading .principles {fair with motion:=some ⟨21,7,3,⟨7,1⟩⟩}=false ∧
    authorized reading .principles {fair with motion:=some ⟨22,7,3,⟨8,1⟩⟩}=false ∧
    authorized reading .principles {fair with motion:=none}=false := by
  repeat' first | apply And.intro | rfl

theorem costs :
    charge reading .principles fair 10=10 ∧ charge reading .principles {fair with granted:=false} 10=0 ∧
    collect reading .principles fair ⟨10,0⟩ [amount]=some 10 ∧
    collect reading .principles fair arrive [amount]=some 3 ∧
    collect reading .principles fair arrive [{amount with what:={amount.what with recipient:=0}}]=some 10 ∧
    collect reading .principles fair arrive [amount,amount]=none ∧
    ordinary .separate 10 lateTask arrive resale true [amount]=some 7 ∧
    ordinary .separate 10 lateTask arrive resale false [amount]=none ∧
    ordinary .excludes 10 lateTask arrive resale true [amount]=none ∧
    day 10 0 1=[1,0,0] ∧ day 10 1 0=[1,1,0] ∧ day 10 1 1=[1,1,3] ∧
    day 12 1 1=[0,1,9] ∧ day 14 1 1=[0,1,9] ∧
    receipts 0 18 6=[0,11,5,4,13] ∧ receipts 1 18 6=[9,11,5,4,13] := by
  repeat' first | apply And.intro | rfl


def courtBook (p : Policy) (c : Criterion) (j : Judgment) (i : Incident) (x : Loss)
    (t : Moment) (liable : Bool) (es : List (Item Delivery)) : Option (Nat × Option Nat) := do
  if j.suit.obligation=i.debt ∧ j.number≠x.id ∧ i.debt.key≠x.id ∧
    (i.kind=.missing → j.suit.due.through i.event=true) ∧ i.event.through t=true ∧
    alive j.suit i.event=true ∧ j.date.through t=true then
    let n ← collect p c j t es
    return (n,demand i t x liable es)
  else none
theorem court_iff (p c j i x t liable es n d) : courtBook p c j i x t liable es=some (n,d) ↔
    j.suit.obligation=i.debt ∧ j.number≠x.id ∧ i.debt.key≠x.id ∧
    (i.kind=.missing → j.suit.due.through i.event=true) ∧ i.event.through t=true ∧
    alive j.suit i.event=true ∧ j.date.through t=true ∧
    collect p c j t es=some n ∧ demand i t x liable es=d := by
  cases h : collect p c j t es <;>
    simp [courtBook,h,and_assoc]
theorem disjoint (p c j i x t a es n d) (h : courtBook p c j i x t a es=some (n,d))
    (e : Item Delivery) :
    ¬(Qualifies (penaltyObligation p c j t.day) e ∧ Qualifies (newDuty i x) e) := by
  have different := ((court_iff ..).mp h).2.1
  exact fun ⟨s,u⟩ => different (s.2.1.symm.trans u.2.1)

theorem directions :
    let trial := fun x e => courtBook reading .principles fair lateTask x arrive true [e]
    trial resale amount=some (3,some 7) ∧
    trial resale {amount with what:={amount.what with forKey:=8}}=some (10,some 0) ∧
    trial {resale with id:=22} amount=none ∧ trial {resale with id:=7} amount=none ∧
    courtBook reading .principles fair lateTask resale arrive false [amount]=some (3,none) ∧
    courtBook reading .principles fair lateTask resale arrive true [amount,amount]=none := by
  repeat' first | apply And.intro | rfl

theorem timing (p c j i x t l es n d) (h : courtBook p c j i x t l es=some (n,d))
    (missing : i.kind=.missing) :
    j.suit.due.through i.event=true ∧ i.event.through t=true ∧
    alive j.suit i.event=true ∧ j.date.through t=true := by
  obtain ⟨_,_,_,a,b,c',e,_,_⟩ := (court_iff ..).mp h
  exact ⟨a missing,b,c',e⟩

theorem dueBoundary :
    let trial := fun atTime => courtBook reading .principles fair {lateTask with event:=atTime}
      resale arrive true [amount]
    trial ⟨0,0⟩=none ∧ trial ⟨7,0⟩=none ∧ trial ⟨7,1⟩=some (3,some 7) ∧
    trial ⟨10,2⟩=none ∧
    courtBook reading .principles fair lateTask resale ⟨7,2⟩ true []=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature
