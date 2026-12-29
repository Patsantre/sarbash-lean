import Dogma.ForfeitLawTrials
set_option autoImplicit false
set_option maxRecDepth 10000
namespace Dogma.Forfeit
structure Entry where
  days : Nat
  assessed : Nat
  deriving DecidableEq, Repr

def consistent (h : History) (cases : List Choice) (xs : List Entry) :=
  cases.any fun w => xs.all fun x => bill h w x.days==some x.assessed

theorem joint (h ws xs) : consistent h ws xs=true ↔
    ∃ w ∈ ws, ∀ x ∈ xs, Matches h w x.days ∧
      due h.title.chosen.tariff (totals h w x.days)=x.assessed := by
  simp [consistent,List.any_eq_true,List.all_eq_true,bill_iff,due]



def debt (a : Title) (k value : Nat) :=
  let b := a.obligation
  Bond.mk k b.deal b.key (.derived b.key) b.debtor b.creditor .doAct a.countervalue value

def settlement (h : History) (w : Choice) (n k : Nat) (cut : Moment) (xs : List (Item Delivery)) :=
  do
  let val ← bill h w n
  if k != h.title.obligation.key && val % 10000 == 0 &&
      h.observe.through cut && Trace.ordered xs then
    some (balance (debt h.title k (val/10000)) cut (xs.filter fun e => h.observe.earlier e.time))
  else none

theorem paid (h w n k cut xs a) :
    settlement h w n k cut xs=some a ↔
    ∃ val, bill h w n=some val ∧ k≠h.title.obligation.key ∧ val%10000=0 ∧
      h.observe.through cut=true ∧ Trace.Admissible xs ∧
      balance (debt h.title k (val/10000)) cut (xs.filter fun e => h.observe.earlier e.time)=a := by
  simp [settlement,bind,Option.bind_eq_some,Trace.ordered_iff,and_assoc]

namespace Trials
def gap : History :=
  let b := money 290
  let f := fileWithoutInfo
  ⟨rent b,1,⟨4,0⟩,.business,.text,fun d =>
    ⟨{f with breach:=⟨b,⟨d,0⟩,.missing⟩,wrongful:=⟨⟨d,0⟩,.yes⟩},290,true⟩⟩
where
  fileWithoutInfo : Redress.Fault.File :=
    {Redress.Fault.Trials.file false Redress.Fault.Trials.missing Redress.Fault.Trials.missing 6 with
     wrongful:=⟨⟨1,0⟩,.yes⟩}
def menu : List Choice := [noneYet,fun d => d==1,fun d => d==2,allDays]
def first : Entry := ⟨1,29000⟩
def second : Entry := ⟨2,0⟩

theorem disagreement :
    consistent gap menu [first]=true ∧ consistent gap menu [second]=true ∧
    consistent gap menu [first,second]=false ∧
    consistent gap menu [first,⟨2,29000⟩]=true ∧
    consistent gap menu [⟨1,15000⟩]=false ∧
    settlement gap allDays 1 8 ⟨5,0⟩ []=none := by
  repeat' first | apply And.intro | rfl

def remittance (k p d : Nat) : Item Delivery := ⟨27,4,⟨d,0⟩,⟨k,2,p,.money 1,12⟩⟩
def left (xs) := settlement (fixed 3 true true false false) allDays 3 8 ⟨5,0⟩ xs

theorem cash :
    left []=some ⟨0,30,0⟩ ∧ left [remittance 8 3 4]=some ⟨12,18,0⟩ ∧
    left [remittance 7 3 4]=some ⟨0,30,0⟩ ∧ left [remittance 8 2 4]=some ⟨0,30,0⟩ ∧
    left [remittance 8 3 6]=some ⟨0,30,0⟩ ∧ left [remittance 8 3 2]=some ⟨0,30,0⟩ ∧
    left [remittance 8 3 4,remittance 8 3 4]=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Forfeit
