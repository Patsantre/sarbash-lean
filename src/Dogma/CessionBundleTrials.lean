import Dogma.CessionPortion
set_option autoImplicit false
namespace Dogma.Cession.Bundle.Trials
open Cession.Trials
def loan := claim 100
def accrued : Satellite := {term:={key:=13},deal:=17,primaryKey:=7,holder:=3,kind:=.penalty,since:=⟨4,1⟩,amount:=some 4}
def credit := {accrued with term:={key:=11},kind:=.creditInterest,amount:=some 5}
def guarantee := {accrued with term:={key:=12},kind:=.guaranty,amount:=none}
def later := {accrued with term:={key:=14},since:=⟨5,2⟩}
def otherLoan := {accrued with term:={key:=15},primaryKey:=97}
def expired := {accrued with term:={key:=16},ended:=some ⟨5,0⟩}
def side := {accrued with term:={key:=17},holder:=5}
def stock := [credit,guarantee,accrued,later,otherLoan,expired,side]
def allocation (v : Reading) (xs : List Satellite) (n := 100) :=
  (takeAll {loan with terms:={loan.terms with due:=⟨3,1⟩}} (event (deal true true n)) cut true v xs).map fun y =>
    (y.1.b.creditor,y.1.b.units,y.2.map fun a => (a.term.key,a.holder,a.amount))
theorem all :
    allocation .together stock = some (6,100,[(11,6,some 5),(12,6,none),(13,6,some 4)]) ∧
    allocation .enumerate stock = some (6,100,[]) ∧
    allocation .together [] = some (6,100,[]) ∧
    allocation .together [accrued,accrued] = none ∧
    allocation .together stock 40 = none ∧
    allocation .enumerate [{accrued with term:={key:=13,named:=true}}] = some (6,100,[(13,6,some 4)]) ∧
    allocation .together [{accrued with term:={key:=13,contract:=some .retain}}] = some (6,100,[]) ∧
    allocation .together [{accrued with term:={key:=13,law:=some .convey,contract:=some .retain}}] =
      some (6,100,[(13,6,some 4)]) := by
  repeat' first | apply And.intro | rfl

def calendar : Calendar := ⟨7,.delaying (some ⟨16,2⟩),none⟩
def stale := {loan with terms:={loan.terms with due:=⟨2,1⟩}}
def limitation : Calendar := ⟨7,.unconditional,some ⟨4,0⟩⟩
def observe (n : Nat) (t : Moment) (c := calendar) :=
  (change loan (event (deal true true n)) t true).bind (fun s => status s.acquired c t)
theorem clock :
    (change stale (event (deal true true 100)) cut true).bind (fun s => status s.acquired limitation cut) = some ⟨true,true,true⟩ ∧
    observe 100 ⟨4,3⟩ = none ∧ observe 100 ⟨10,1⟩ = some ⟨false,false,false⟩ ∧
    observe 40 ⟨16,2⟩ = some ⟨false,true,false⟩ ∧
    observe 40 ⟨20,1⟩ = some ⟨true,true,false⟩ ∧
    observe 40 ⟨20,1⟩ {calendar with part:=.ending (some ⟨16,2⟩)} = some ⟨true,false,false⟩ ∧
    observe 40 ⟨20,1⟩ {calendar with key:=9} = none := by decide

theorem numbers :
    moneyBurden 100 40 1 0 = (40,60,101) ∧ moneyBurden 100 40 1 1 = (40,60,100) ∧
    amount ⟨1,3⟩ 10 = none ∧ amount ⟨1,3⟩ 12 = some 4 ∧ amount ⟨0,3⟩ 12 = some 0 ∧
    amount ⟨4,3⟩ 12 = none ∧ amount ⟨0,0⟩ 12 = none ∧
    satisfy .exact 20 30 = none ∧ satisfy .available 20 30 = some 20 ∧
    portioned 1 0 80 1 1 = some [1,6,20,0,80] ∧
    portioned 1 0 20 1 1 = some [0,3,80,0,20] ∧
    portioned 0 1 20 1 0 = some [2,0,0,0,20] := by decide

theorem splitDelivery :
    qualifies .voteAlone false true true true = false ∧
    qualifies .agreesToSplit false true true true = true ∧
    qualifies .agreesToSplit false false false true = false ∧
    oneThird 0 1 1 1 = some [1,4,8] ∧ oneThird 0 0 1 1 = some [1,0,12] ∧
    oneThird 0 1 2 0 = some [3,0,0] ∧ oneThird 0 1 1 0 = some [4,0,0] ∧
    oneThird 0 2 0 0 = some [2,0,0] := by decide

theorem agreement (hard divisible approved : Bool) :
    qualifies .voteAlone false divisible hard approved =
      Votes.partialOK Ban.Trials.goods {divisible:=divisible,burden:=hard} := by
  cases hard <;> cases divisible <;> cases approved <;> rfl
def referencesOf (v : Reading) (xs : List Satellite) (complete := true) :=
  (checked complete loan (event (deal true true 100)) cut true v xs).map fun a =>
    (a.1.terms.interestTerms,a.1.terms.security,a.2.map (·.term.key))

def kept := {guarantee with term:={key:=12,contract:=some .retain}}
def keepInterest := {credit with term:={key:=11,law:=some .retain}}

theorem coherentList :
    referencesOf .together stock=some (some 11,some 12,[11,12,13]) ∧
    referencesOf .together [credit,kept]=some (some 11,none,[11]) ∧
    referencesOf .together [keepInterest,guarantee]=some (none,some 12,[12]) ∧
    referencesOf .enumerate stock=some (none,none,[]) ∧
    referencesOf .together [credit,guarantee,{accrued with term:={key:=7}}]=none ∧
    referencesOf .together [credit]=none ∧
    referencesOf .together [credit,{guarantee with kind:=.penalty}]=none ∧
    referencesOf .together [credit,guarantee] false=none ∧
    referencesOf .together [credit,{kept with term:={kept.term with valid:=false}}]=
      some (some 11,some 12,[11,12]) := by
  repeat' first | apply And.intro | rfl

theorem together (law pact : Bool) :
    let g := {guarantee with term:={key:=12,law:=if law then some .retain else none, contract:=if pact then some .retain else none}}
    (referencesOf .together [credit,g]).map (fun x => x.2.1)=
      some (Replacement.related {lawKeepsSecurity:=law,agreementKeepsSecurity:=pact} loan.terms) := by
  cases law <;> cases pact <;> rfl



def overrideForBurden (yes : Bool) (divisible hard : Bool) : Votes.Facts :=
  {divisible:=divisible,burden:=hard,specialPart:=if yes && divisible then some true else none}

theorem agreedDivision (hard divisible yes : Bool) :
    qualifies .agreesToSplit false divisible hard yes =
      Votes.partialOK Ban.Trials.goods (overrideForBurden yes divisible hard) := by
  cases hard <;> cases divisible <;> cases yes <;> rfl

theorem specificOverride :
    Votes.partialOK Ban.Trials.goods {divisible:=false,specialPart:=some true}=true ∧
    qualifies .agreesToSplit false false true true=false ∧
    Votes.partialOK Ban.Trials.goods (overrideForBurden true false true)=false ∧
    Votes.partialOK Ban.Trials.goods {divisible:=true,specialPart:=some false}=false := by decide
end Dogma.Cession.Bundle.Trials
