import Dogma.CessionExpense
set_option autoImplicit false
namespace Dogma.Cession.Cost.Trials
open Cession.Trials Cession.Mail.Trials
def sample : Facts := ⟨bare,event (deal true true 40),true,[],true,1,false,false⟩
def fee (id day a o : Nat) (necessary := true) (caused := true) :=
  Item.mk id 17 (Moment.mk day 1) (Entry.fee m 2 1 a o necessary caused)
def advance (id day p n : Nat) :=
  Item.mk id 17 (Moment.mk day 2) (Entry.paid m ⟨m.id,p,2,.money 1,n⟩)
def start (a b : Nat) := [advance 40 3 3 a,advance 41 4 6 b]
def record (actual a b : Nat) := start a b ++ [fee 42 6 80 20,fee 43 7 actual 40]
def forecast : Forecast := ⟨m,1,2,true,true⟩
def query (v : Reading) (f : Facts) (xs : List (Item Entry)) :=
  review v .item f endDay xs
def org := {sample with citizen:=false}
def consent := {sample with votes:=[⟨m,2,m.date,false⟩]}
def spending := [fee 5 7 2 0]

theorem boundary :
    query .paragraph sample spending = some ⟨2,0,2,0,m,1⟩ ∧
    query .paragraph {sample with acceptedExpense:=true} spending = some ⟨2,0,2,0,m,1⟩ ∧
    query .paragraph org spending = none ∧ query .proposal org spending = some ⟨2,0,2,0,m,1⟩ ∧
    query .paragraph consent spending = none ∧ query .proposal consent spending = none ∧
    source .paragraph {sample with special:=true} endDay = .special ∧
    query .paragraph {sample with approved:=false} spending = none ∧
    query .paragraph {sample with event:=event (.inheritance 6 true)} spending = none ∧
    query .paragraph sample [fee 5 7 2 0 false] = some ⟨0,0,0,0,m,1⟩ ∧
    query .paragraph sample [fee 5 7 2 0 true false] = some ⟨0,0,0,0,m,1⟩ ∧
    query .proposal sample [fee 5 7 2 0 false] = some ⟨2,0,2,0,m,1⟩ := by
  repeat' first | apply And.intro | rfl

theorem timing :
    before .proposal sample cut forecast = true ∧ before .paragraph sample cut forecast = false ∧
    before .proposal sample cut {forecast with significant:=false} = false ∧
    actualAndGoal .proposal .item org cut spending forecast =
      some (⟨0,0,0,0,m,1⟩,⟨2,0,2,0,m,1⟩) ∧
    actualAndGoal .proposal .item org cut (start 1 0 ++ spending) forecast =
      some (⟨0,0,0,1,m,1⟩,⟨2,1,1,0,m,1⟩) ∧
    actualAndGoal .proposal .item org endDay (start 1 1 ++ spending) forecast =
      some (⟨2,2,0,0,m,1⟩,⟨2,2,0,0,m,1⟩) ∧
    actualAndGoal .paragraph .item sample cut spending forecast =
      some (⟨0,0,0,0,m,1⟩,⟨0,0,0,0,m,1⟩) := by
  repeat' first | apply And.intro | rfl

theorem control :
    query .paragraph sample (record 10 10 5) = some ⟨60,15,45,0,m,1⟩ ∧
    review .paragraph .net sample endDay (record 10 10 5) = some ⟨30,15,15,0,m,1⟩ ∧
    query .paragraph sample (record 45 40 30) = some ⟨65,65,0,5,m,1⟩ ∧
    query .paragraph sample (spending ++ [advance 6 8 9 2]) = some ⟨2,0,2,0,m,1⟩ ∧
    query .paragraph sample (spending ++ [advance 5 8 3 2]) = none ∧
    query .paragraph sample (spending ++ [advance 6 8 3 1,advance 8 9 6 1]) = some ⟨2,2,0,0,m,1⟩ ∧
    demand (pay m 1 2 1 0) 2 3 1 1 = true ∧ demand (pay m 1 2 1 0) 2 6 1 1 = true ∧
    demand (pay m 1 2 1 0) 2 5 1 1 = false ∧ demand (pay m 1 2 1 1) 2 6 1 1 = false := by
  repeat' first | apply And.intro | rfl

def bank (commission : Nat) (proof : Bool) :=
  let xs := [fee 1 7 commission 0]
  let box := inbox [sentByNew] .writing (if proof then [contract] else [])
  ((change sample.r sample.event endDay true).map (fun s => (s.acquired.b.units,s.prior.b.units)),
    Mail.wait box endDay m,(query .paragraph sample xs).map Balance.openSum)
theorem independence :
    bank 2 false = (some (40,60),true,some 2) ∧
    bank 2 true = (some (40,60),false,some 2) ∧
    bank 1 true = (some (40,60),false,some 1) ∧
    bank 0 true = (some (40,60),false,some 0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Cost.Trials
