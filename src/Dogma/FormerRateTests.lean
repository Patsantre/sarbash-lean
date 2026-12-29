import Dogma.FormerRateBridge

set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Tests

def ids : Chain.Parties := ⟨37,96,6,1,4⟩
def date : Obligations.Surety.Deadline.Date := ⟨2,1,3,by decide⟩
def first : Edition := ⟨71,1,⟨100,0,date.serial⟩⟩
def loan : Loan := ⟨ids,first,9,9,150,{},.final⟩
def middle : Update := ⟨ids,⟨72,3,⟨80,25,date.serial⟩⟩,false,true,none⟩
def last : Update := ⟨ids,⟨73,6,⟨80,30,date.serial⟩⟩,false,false,none⟩

def letter (x : Update) (e : Evidence) (received fromDay : Nat) : Letter :=
  ⟨ids,⟨x.version.key,received,fromDay⟩,x.version.price,e⟩
def sign (x : Update) (e : Evidence) (received fromDay : Nat) :=
  {x with letter := some (letter x e received fromDay)}

def kept : Answer := ⟨⟨middle.version,first,10000,.retained⟩,10000⟩
def accepted : Answer := ⟨⟨middle.version,middle.version,10000,.specific⟩,10000⟩
def neither : Answer := ⟨⟨last.version,first,10000,.retained⟩,10000⟩
def once : Answer := ⟨⟨last.version,middle.version,10000,.retained⟩,10000⟩



theorem three :
    assess {loan with cut := 2} [middle,last] = [⟨⟨first,first,10000,.opening⟩,10000⟩] ∧
    assess {loan with cut := 3} [middle,last] = [kept] ∧
    assess {loan with cut := 5} [middle,last] = [kept] ∧
    assess {loan with cut := 6} [middle,last] = [neither] ∧
    assess loan [sign middle .yes 3 3,last] = [once] ∧
    assess loan [{middle with otherHarm := false},last] = [once] ∧
    assess loan [middle,sign last .yes 6 6] =
      [⟨⟨last.version,last.version,10400,.specific⟩,10400⟩] := by
  repeat' first | apply And.intro | rfl

theorem other :
    first.price.total = 10000 ∧ middle.version.price.total = 10000 ∧
    (first.price.principal,first.price.percent) = (100,0) ∧
    (middle.version.price.principal,middle.version.price.percent) = (80,25) ∧
    assess loan [middle] = [kept] ∧
    assess loan [{middle with otherHarm := false}] =
      [⟨⟨middle.version,middle.version,10000,.within⟩,10000⟩] ∧
    assess loan [sign middle .yes 3 3] = [accepted] ∧
    assess loan [sign middle .no 3 3] = [kept] := by
  repeat' first | apply And.intro | rfl


theorem missing :
    let maybe := sign middle .unknown 3 3
    assess loan [maybe] = [kept,accepted] ∧
    ask loan [maybe] (fun a => a.position.reason == .retained) = .unknown ∧
    assess loan [maybe,last] = [neither,once] ∧
    ask loan [maybe,last] (fun a => a.position.basis.price.percent == 0) = .unknown ∧
    ask loan [maybe,last] (fun a => a.payable == 10000) = .yes ∧
    ask loan [maybe,last] (fun a => a.position.basis == last.version) = .no ∧
    assess loan [sign middle .conflict 3 3] = [] ∧
    ask loan [sign middle .conflict 3 3] (fun _ => true) = .conflict := by
  repeat' first | apply And.intro | rfl



theorem certainty :
    let maybe := sign middle .unknown 4 3
    certain {loan with known := 3} [maybe,last] = some neither ∧
    certain {loan with known := 4} [maybe,last] = none ∧
    certain loan [sign middle .no 4 3,last] = some neither ∧
    certain loan [sign middle .yes 4 3,last] = some once ∧
    certain loan [sign middle .conflict 4 3,last] = none ∧
    certain loan [maybe, sign last .yes 6 6] =
      some ⟨⟨last.version,last.version,10400,.specific⟩,10400⟩ := by
  repeat' first | apply And.intro | rfl

theorem timing :
    assess {loan with known := 3} [sign middle .yes 4 3,last] = [neither] ∧
    assess {loan with known := 4} [sign middle .yes 4 3,last] = [once] ∧
    assess {loan with cut := 4} [sign middle .yes 3 5,last] = [kept] ∧
    assess {loan with cut := 5} [sign middle .yes 3 5,last] = [accepted] ∧
    assess loan [sign middle .yes 7 3,last] = [once] ∧
    assess {loan with view := .beforeNext} [sign middle .yes 7 3,last] = [neither] ∧
    assess {loan with view := .beforeNext} [sign middle .yes 3 6,last] = [neither] ∧
    assess {loan with view := .beforeNext} [sign middle .yes 5 5,last] = [once] := by
  repeat' first | apply And.intro | rfl

theorem individual :
    assess {loan with cap := 90} [] = [⟨⟨first,first,10000,.opening⟩,9000⟩] ∧
    assess {loan with cap := 90} [middle,last] = [{neither with payable := 9000}] ∧
    assess {loan with cap := 90} [sign middle .unknown 3 3,last] =
      [{neither with payable := 9000},{once with payable := 9000}] ∧
    assess {loan with cap := 100} [middle,last] = [neither] ∧
    assess {loan with cap := 0} [middle,last] = [{neither with payable := 0}] ∧
    assess {loan with cap := 90} [sign middle .yes 3 3,last] = [{once with payable := 9000}] ∧
    assess {loan with cap := 90} [middle,sign last .yes 6 6] =
      [⟨⟨last.version,last.version,10400,.specific⟩,9000⟩] ∧
    assess {loan with advance := ⟨true,some 104,none⟩} [middle] = [kept] ∧
    assess {loan with advance := ⟨true,some 103,none⟩} [middle,last] = [neither] ∧
    assess {loan with advance := ⟨true,some 104,none⟩} [middle,last] =
      [⟨⟨last.version,last.version,10400,.within⟩,10400⟩] := by
  repeat' first | apply And.intro | rfl



theorem forged :
    let w := letter middle .yes 3 3
    let fake := {middle with letter := some {w with exact := first.price}}
    Chain.run .whole loan.file [fake.erase true] = some (first.price.terms,first.price.terms) ∧
    assess loan [fake] = [] ∧
    assess loan [{middle with letter := some {w with link := {ids with surety := 6}}}] = [] ∧
    assess loan [{middle with letter := some {w with link := {ids with security := 97}}}] = [] ∧
    assess loan [{middle with letter := some {w with item := ⟨73,3,3⟩}}] = [] ∧
    assess loan [{middle with link := {ids with loan := 38}}] = [] ∧
    assess loan [last,middle] = [] ∧
    assess loan [middle,{last with version := {last.version with key := 72}}] = [] ∧
    assess loan [{middle with version := {middle.version with key := 71}}] = [] := by
  repeat' first | apply And.intro | rfl


theorem rebound :
    let down := {middle with version := ⟨72,3,⟨90,0,368⟩⟩}
    let up := {last with version := ⟨73,6,⟨95,0,368⟩⟩}
    assess loan [down] = [⟨⟨down.version,first,9000,.retained⟩,9000⟩] ∧
    assess loan [down,up] = [⟨⟨up.version,first,9000,.retained⟩,9000⟩] ∧
    assess loan [down,sign up .yes 6 6] = [⟨⟨up.version,up.version,9500,.specific⟩,9500⟩] := by
  repeat' first | apply And.intro | rfl


theorem fractional :
    let a : Edition := ⟨71,1,⟨1,0,12⟩⟩
    let b : Edition := ⟨72,3,⟨1,1,12⟩⟩
    a.price.total = 100 ∧ b.price.total = 101 ∧
    a.price.total / 100 = b.price.total / 100 ∧
    assess {loan with first := a} [⟨ids,b,false,false,none⟩] =
      [⟨⟨b,a,100,.retained⟩,100⟩] := by
  repeat' first | apply And.intro | rfl



open Obligations.Surety.Change (Conditions Amendment reading)

def original (harm : Bool) :=
  let c : Amendment := {
    effectiveOn := 3
    revised := middle.version.price.conditions date
    otherDisadvantageEstablished := harm }
  reading (first.price.conditions date) (some c) 9 9

def legacyTotal (a : Conditions) := a.principal + a.principal*a.annualBps/10000

def oldFile : Chain.File := ⟨ids,1,⟨legacyTotal (first.price.conditions date),date.serial⟩,{},9,9⟩
def oldEdit (e : Option Evidence) : Chain.Edit :=
  let p : Terms := ⟨legacyTotal (middle.version.price.conditions date),date.serial⟩
  ⟨ids,⟨72,3,p,false,true⟩,match e with
    | none => []
    | some y => [⟨ids,⟨72,3,3⟩,p,y⟩]⟩

theorem B1269_base :
    date.serial = 368 ∧
    (original true).debtor.principal = 80 ∧ (original true).debtor.annualBps = 2500 ∧
    (original true).surety.principal = 100 ∧ (original true).surety.annualBps = 0 ∧
    legacyTotal (original true).debtor = 100 ∧ legacyTotal (original true).surety = 100 ∧
    Chain.run .whole oldFile [oldEdit none] = some (⟨100,368⟩,⟨100,368⟩) ∧
    Chain.run .whole oldFile [oldEdit (some .yes)] = Chain.run .whole oldFile [oldEdit none] ∧
    Chain.run .whole oldFile [oldEdit (some .unknown)] = none ∧
    assess loan [middle] = [kept] ∧
    kept.position.debt.price.conditions date = (original true).debtor ∧
    kept.position.basis.price.conditions date = (original true).surety := by
  repeat' first | apply And.intro | rfl



theorem alternative :
    (original false).surety.annualBps = 0 ∧
    ask loan [{middle with otherHarm := false}]
      (fun a => a.position.basis.price.percent == 25) = .yes ∧
    Chain.growth (start loan).erase (middle.erase false) = true ∧
    (Chain.contrast (start loan).erase (middle.erase false)).2 = none ∧
    ask loan [middle] (fun a => a.payable == 10000) = .yes := by
  repeat' first | apply And.intro | rfl



theorem no_decoder :
    ¬ ∃ decode : Chain.State → Price, ∀ a ∈ assess loan [sign middle .unknown 3 3],
        decode a.position.erase = a.position.basis.price := by
  rintro ⟨decode,h⟩
  have l := h kept (List.mem_cons_self ..)
  have r := h accepted (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have q : first.price = middle.version.price := l.symm.trans r
  exact (by decide : first.price ≠ middle.version.price) q

def termsOf (f : Loan) (xs : List Update) :=
  (assess f xs).map fun a => (a.position.debt.price.total, a.position.debt.price.due,
    a.payable, a.position.basis.price.due)

theorem B1262b_pair_B1269_harm :
    let f := {loan with first := ⟨71,1,⟨100,0,5⟩⟩}
    let x := fun b d r h => Update.mk ids ⟨72,3,⟨b,0,d⟩⟩ r h none
    termsOf f [] = [(10000,5,10000,5)] ∧
    termsOf f [x 130 5 false false] = [(13000,5,10000,5)] ∧
    termsOf f [x 130 5 false false, ⟨ids,⟨73,4,⟨129,0,5⟩⟩,false,false,none⟩] =
      [(12900,5,10000,5)] ∧
    termsOf f [x 101 5 false false] = [(10100,5,10000,5)] ∧
    termsOf f [x 100 6 true false] = [(10000,6,10000,5)] ∧
    termsOf f [x 100 6 false true] = [(10000,6,10000,5)] ∧
    termsOf f [x 100 6 false false] = [(10000,6,10000,6)] ∧
    termsOf f [x 99 6 true false] = [(9900,6,9900,5)] ∧
    termsOf f [sign (x 101 5 false false) .yes 3 3] = [(10100,5,10100,5)] ∧
    termsOf f [sign (x 101 5 false false) .unknown 3 3] =
      [(10100,5,10000,5),(10100,5,10100,5)] := by
  repeat' first | apply And.intro | rfl


theorem M1837 :
    let f := {loan with first := ⟨71,2,⟨100,5,12⟩⟩}
    let up : Update := ⟨ids,⟨72,4,⟨100,10,12⟩⟩,false,false,none⟩
    let again : Update := ⟨ids,⟨73,6,⟨100,9,12⟩⟩,false,false,none⟩
    let zero := {f with first := ⟨71,2,⟨100,0,12⟩⟩}
    let later : Update := ⟨ids,⟨72,4,⟨100,0,24⟩⟩,true,false,none⟩
    termsOf {f with cut := 5} [up,again] = [(11000,12,10500,12)] ∧
    termsOf f [up,again] = [(10900,12,10500,12)] ∧
    termsOf f [sign up .yes 5 4,again] = [(10900,12,10900,12)] ∧
    termsOf f [sign up .yes 7 7,again] = [(10900,12,10900,12)] ∧
    termsOf {f with view := .beforeNext} [sign up .yes 7 7,again] = [(10900,12,10500,12)] ∧
    termsOf {f with advance := unbounded} [up] = [(11000,12,10500,12)] ∧
    termsOf zero [later] = [(10000,24,10000,12)] ∧
    termsOf zero [{later with timeRisk := false}] = [(10000,24,10000,24)] ∧
    termsOf {zero with advance := Chain.bounds 2 none (some 21)} [later] =
      [(10000,24,10000,12)] ∧
    termsOf {zero with advance := Chain.bounds 2 none (some 22)} [later] =
      [(10000,24,10000,24)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Amend.FormerRate.Tests
