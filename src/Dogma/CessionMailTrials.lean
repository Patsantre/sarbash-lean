import Dogma.CessionConservation
set_option autoImplicit false
namespace Dogma.Cession.Mail.Trials
open Cession.Trials
def bare : Right := {claim 100 with terms:=⟨⟨20,1⟩,none,none⟩}
def tenth := {m with date:=⟨10,1⟩}
theorem onlyLoan :
    Bundle.takeAll bare ⟨tenth,deal true true,some tenth.date⟩ tenth.date true .together [] =
      some ((splitAt bare tenth 100).acquired,[]) ∧
    (change bare ⟨tenth,deal true true 40,some tenth.date⟩ tenth.date true).map
      (fun s => (s.prior.b.units,s.acquired.b.units,s.acquired.terms.due)) =
        some (60,40,⟨20,1⟩) := by decide

def u : Move := ⟨12,17,7,2,6,7,⟨6,1⟩⟩
def v : Move := ⟨13,17,7,2,7,8,⟨7,1⟩⟩
def changeOf (a : Move) (n := 100) : Item Action :=
  ⟨a.id,a.deal,a.date,.pass a (.agreement ⟨a.old,a.next,true,true,n⟩) true⟩
def history := [changeOf m,changeOf u,changeOf v]
def payAt (id person amount day pos : Nat) : Item Action :=
  ⟨id,17,⟨day,pos⟩,.pay ⟨7,2,person,.money 1,amount⟩⟩
def letter (a : Move) (sender : Person) (day pos : Nat) (written := true) : Letter :=
  ⟨a,sender,2,a.next,true,written,a.date,some ⟨day,pos⟩⟩
def x := letter m 3 9 1
def y := letter u 6 8 1
def latest (pos : Nat) := letter v 7 10 pos
def endDay : Moment := ⟨12,4⟩
def inbox (xs : List Letter) (w := Reading.writing) (ps : List Paper := []) : Box := ⟨w,xs,ps⟩
def runAt (b : Box) (xs : List (Item Action)) (t := endDay) :=
  (review bare b t xs).map fun z =>
    (z.current.b.creditor,target b t z.first z.history,z.current.b.units,z.toHolder,z.toOthers,z.ineffective)

def actual (xs : List Letter) (who := 7) :=
  runAt (inbox xs) (history ++ [payAt 30 who 40 10 2])

theorem chain :
    actual [y,x] = some (8,7,60,0,40,0) ∧
    actual [x,y] = some (8,7,60,0,40,0) ∧
    actual [y,x] 6 = some (8,7,100,0,0,40) ∧
    actual [y,x] 8 = some (8,7,60,40,0,0) ∧
    actual [y,x,latest 1] = some (8,8,100,0,0,40) ∧
    actual [y,x,latest 2] = none ∧
    actual [y,x,latest 3] = some (8,8,60,0,40,0) ∧
    (gaps (inbox [y]) endDay [m,u,v]).map (·.id) = [11] := by
  repeat' first | apply And.intro | rfl

def firstPaid (xs : List Letter) (w := Reading.writing) :=
  runAt (inbox xs w) [changeOf m,payAt 30 3 100 9 2]
def oral := letter m 3 8 1 false

theorem old :
    firstPaid [] = some (6,3,0,0,100,0) ∧
    firstPaid [x] = some (6,6,100,0,0,100) ∧
    firstPaid [letter m 3 9 3] = some (6,6,0,0,100,0) ∧
    firstPaid [oral] = some (6,3,0,0,100,0) ∧
    firstPaid [oral] .oralAlso = some (6,6,100,0,0,100) ∧
    firstPaid [{x with reached:=none}] = some (6,3,0,0,100,0) ∧
    firstPaid [{x with addressed:=5}] = some (6,3,0,0,100,0) ∧
    firstPaid [{x with fromParty:=7}] = some (6,3,0,0,100,0) ∧
    firstPaid [{x with names:=8}] = some (6,3,0,0,100,0) := by
  repeat' first | apply And.intro | rfl

def sentByNew := letter m 6 9 1
def contract : Paper := ⟨m,2,6,.contract,true,⟨10,2⟩⟩
def delay (ps : List Paper) (pos := 2) :=
  wait (inbox [sentByNew] .writing ps) ⟨10,pos⟩ m

theorem documents :
    firstPaid [sentByNew] = some (6,6,100,0,0,100) ∧
    delay [] = true ∧ delay [contract] 1 = true ∧ delay [contract] 2 = false ∧
    delay [{contract with about:=u}] = true ∧ delay [{contract with toParty:=8}] = true ∧
    delay [{contract with offered:=.confirmation}] = true ∧
    delay [{contract with offered:=.confirmation,signer:=3}] = false ∧
    wait (inbox [x]) endDay m = false ∧ wait (inbox [sentByNew,x]) endDay m = false := by
  repeat' first | apply And.intro | rfl

theorem controls :
    runAt (inbox []) [changeOf m,changeOf {u with old:=3}] = none ∧
    runAt (inbox []) [changeOf m,changeOf {u with id:=11}] = none ∧
    runAt (inbox []) [changeOf m,changeOf {u with date:=m.date}] = none ∧
    runAt (inbox []) [changeOf m,changeOf {u with key:=8}] = none ∧
    runAt (inbox []) [changeOf m,payAt 31 3 40 7 2,payAt 31 6 60 8 1] = none ∧
    runAt (inbox []) [changeOf m,payAt 31 3 40 7 2,payAt 32 6 100 8 1] =
      some (6,3,0,60,40,40) ∧
    runAt (inbox []) [payAt 30 3 20 4 2,changeOf m,changeOf u,payAt 31 7 30 9 0] =
      some (7,3,50,50,0,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Trials
