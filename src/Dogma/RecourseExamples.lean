import Dogma.PairBurden
set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Trials
open Passive Pair
def charge (principal interest : Nat) : Debt :=
  ⟨{trio with face:=principal+interest},{agreed:=true}⟩
def loan := charge 1000 200
def paid := [wire 1 10 20 1000,wire 2 10 20 200]
def issue : Moment := ⟨2,3⟩
def payback := paid ++ [wire 4 11 10 100,wire 5 12 10 350,wire 6 11 10 300,wire 7 11 10 200]
def exposure (p : Person) (t : Nat) :=
  account loan 10 p issue ⟨2,t⟩ payback .yes .ordinary

def contract (u : Pact) (t := issue) : Terms := .set ⟨7,17,t,10,true,u⟩
def terms := contract (.price [(10,600),(11,300),(12,300)])
def basket : Duties := [(11,.give 7),(12,.work 9)]
def actNow (u : Terms) := calculate loan 10 issue paid .yes u

theorem numbers :
    actNow .ordinary = some (.costs [(11,400),(12,400)]) ∧
    calculate loan 10 issue [wire 1 10 20 1200] .yes .ordinary = actNow .ordinary ∧
    actNow terms = some (.costs [(11,300),(12,300)]) ∧ actNow .unknown = some .termsUnknown ∧
    actNow (contract (.price [(10,600),(11,300),(12,301)])) = none ∧
    actNow (contract (.personal basket)) = some (.duties basket) ∧
    actNow (contract (.personal [(11,.give 7),(12,.serve 8)]) ⟨1,2⟩) =
      some (.duties [(11,.give 7),(12,.serve 8)]) ∧
    actNow (contract (.personal basket) ⟨2,4⟩) = actNow .ordinary ∧
    actNow (contract (.personal [(11,.work 9),(11,.give 7)])) = none ∧
    calculate Passive.Trials.flat 10 issue [wire 1 10 20 100] .yes
      (contract (.personal [(11,.loan 50 44)])) = some (.duties [(11,.loan 50 44)]) ∧
    calculate loan 10 issue paid .unknown .ordinary = some .missing ∧
    calculate loan 11 issue paid .yes .ordinary = some .outsideSingle ∧
    calculate loan 10 ⟨2,1⟩ paid .yes .ordinary = some .outsideSingle := by decide

def next := contract (.price [(10,600),(12,290),(11,310)]) ⟨2,5⟩

theorem changed :
    actNow next = some (.costs [(11,400),(12,400)]) ∧
    calculate loan 10 ⟨2,5⟩ paid .yes next = some (.costs [(11,310),(12,290)]) ∧
    calculate loan 10 ⟨2,5⟩ paid .yes next =
      actNow (contract (.price [(10,600),(11,310),(12,290)])) ∧
    actNow (contract (.price [(10,600),(11,310),(11,290)])) = none ∧
    actNow (contract (.price [(10,600),(11,310),(12,290),(13,0)])) = none ∧
    actNow (contract (.personal basket.reverse)) = some (.duties basket) ∧
    actNow (.set ⟨7,18,⟨2,5⟩,10,true,.personal basket⟩) = none ∧
    calculate loan 10 issue paid .no .ordinary = some .otherExpense ∧
    calculate loan 10 issue paid .conflict .ordinary = some .conflictingExpense ∧
    account loan 10 11 issue ⟨2,4⟩ payback .yes next = some ⟨100,300,0⟩ ∧
    account loan 10 11 issue ⟨2,5⟩ payback .yes next = none ∧
    account loan 10 11 ⟨2,5⟩ ⟨2,6⟩ paid .yes next = some ⟨0,310,0⟩ := by decide

theorem against_each :
    exposure 10 7 = none ∧ exposure 11 3 = some ⟨0,400,0⟩ ∧
    exposure 11 4 = some ⟨100,300,0⟩ ∧ exposure 12 4 = some ⟨0,400,0⟩ ∧
    exposure 12 5 = some ⟨350,50,0⟩ ∧ exposure 11 6 = some ⟨400,0,0⟩ ∧
    exposure 11 7 = some ⟨400,0,200⟩ ∧ exposure 12 7 = some ⟨350,50,0⟩ ∧
    account loan 10 11 ⟨2,5⟩ ⟨2,7⟩ payback .yes .ordinary = none ∧
    account loan 10 11 issue ⟨2,9⟩ (payback ++ [{wire 8 11 10 50 with uid:=4}]) .yes .ordinary = none ∧
    report loan ⟨2,9⟩ payback = report loan issue paid := by decide

def purchase (n : Nat) := report Passive.Trials.flat issue [wire 1 10 20 n]
def repeated : Debt := ⟨{Passive.Public.pair.file with face:=2},{enterprise:=true}⟩
def smaller := [wire 3 3 1 1,wire 4 3 1 1]
theorem isolated :
    purchase 40 = some ⟨60,[(10,40)],0⟩ ∧ purchase 100 = some ⟨0,[(10,100)],0⟩ ∧
    amount house .payers none 11 = some 50 ∧
    calculate repeated 3 ⟨2,4⟩ smaller .yes .ordinary = some (.costs [(2,1)]) ∧
    calculate repeated 3 ⟨2,4⟩ [wire 3 3 1 2] .yes .ordinary = some (.costs [(2,1)]) ∧
    calculate repeated 3 ⟨2,3⟩ smaller .yes .ordinary = some .outsideSingle ∧
    account repeated 3 2 ⟨2,4⟩ ⟨2,6⟩ (smaller ++ [wire 5 2 3 1,wire 6 2 3 1]) .yes .ordinary =
      some ⟨1,0,1⟩ := by decide

open Obligations.PluralObligation in
theorem legacy :
    let parts := Obligations.PluralObligation.Division.equal 3 400
    let loss : Recourse.Recovery parts 0 := .loss 2 (by decide) 400 (by decide)
    let odd : Recourse.Recovery parts 0 := .loss 2 (by decide) 1 (by decide)
    loss.gross 1 = some 600 ∧ loss.gross 2 = some 0 ∧ loss.gross 0 = some 0 ∧
    odd.gross 1 = none ∧
    survive (Loss.table 400) 10 (Loss.endOf 0) = some [(11,600)] := by decide

end Dogma.Plural.ShareBack.Trials
