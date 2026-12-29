import Dogma.SurvivingLossReview
import Dogma.LateAfterTests

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Dogma.Accepted.SurvivingLoss.Tests
open Redress After.Tests

def first : Request := ⟨delayed,evidence .yes,appeal harm⟩
def atPos (n : Nat) : Moment := ⟨5,n⟩



def source52 := {Quality.goods.claim with key := 52, deal := 99, source := 41}
def event52 : Incident := ⟨source52,⟨4,9⟩,.missing⟩
def secondFile : File :=
  {delayed with
    order := ⟨source52,event52.event,Quality.goods.atPlace⟩
    goods := ⟨⟨42,99,atPos 1,⟨52,10,20,.thing 12,50⟩⟩,7,true⟩
    decision := ⟨43,99,atPos 10,⟨20,52,42,.yes⟩⟩}
def second : Request :=
  ⟨secondFile,{evidence .yes with breach := event52},
    ⟨event52,After.period secondFile,{harm with id := 29,deal := 99,obligation := 52},atPos 10⟩⟩
def claim29 : Bond := ⟨29,99,52,.derived 52,10,20,.doAct,.money 1,7⟩



def another := {first with record := appeal {harm with id := 23,atTime := atPos 5}}
def claim23 := {protectedClaim with key := 23}

def own : Wire := ⟨71,3,atPos 5,⟨.damages,6,10,20,7,3⟩⟩
def away : Wire := ⟨72,99,atPos 7,⟨.damages,52,10,20,7,7⟩⟩
def adjacent : Wire := ⟨73,3,atPos 8,⟨.damages,6,10,20,7,2⟩⟩
def fee : Wire := ⟨74,3,atPos 9,⟨.penalty,6,10,20,7,7⟩⟩
def rest : Wire := ⟨75,3,atPos 12,⟨.damages,6,10,20,7,4⟩⟩
def over : Wire := ⟨76,3,atPos 13,⟨.damages,6,10,20,7,1⟩⟩
def journal := [own,away,adjacent,fee,rest,over]
def terms : Terms :=
  ⟨fun k => if k = 72 then ⟨29,1⟩ else if k = 73 then ⟨23,1⟩ else ⟨19,1⟩,none⟩

def full (b : Bond) (paid left excess : Nat) (other := 0) : Answer :=
  (.ended,.culpable,some (b,some ⟨⟨paid,left+other,excess⟩,other,left⟩))

def inspect (q : Request) (xs : List Wire) (pos : Nat) (m := terms) :=
  evaluate (q.withRows xs) (atPos pos) m



def early := {away with time := atPos 5}
def before := {delayed with awards := [early]}

theorem oldAndNew :
    After.review delayed t (evidence .yes) (appeal harm) =
      some (.ended,.culpable,some protectedClaim) ∧
    entered before t = true ∧ entries before t = [] ∧
    After.review before t (evidence .yes) (appeal harm) = none ∧
    inspect first [early] 6 = some (full protectedClaim 0 7 0) ∧
    inspect first [] 6 = some (full protectedClaim 0 7 0) ∧
    (inspect first [] 6).map forget = After.review delayed t (evidence .yes) (appeal harm) := by
  repeat' first | apply And.intro | rfl

theorem twoDebts :
    joint (first.withRows journal) (second.withRows journal) (atPos 10) terms =
      some (full protectedClaim 3 4 0,full claim29 7 0 0) ∧
    rows (first.withRows journal) (atPos 10) terms = [own] ∧
    rows (second.withRows journal) (atPos 10) terms = [away] ∧
    inspect first journal 6 = some (full protectedClaim 3 4 0) ∧
    inspect second journal 9 = none ∧
    inspect first journal 12 = some (full protectedClaim 7 0 0) ∧
    inspect first journal 13 = some (full protectedClaim 7 0 1) := by
  repeat' first | apply And.intro | rfl


def redirected : Terms := {terms with mark := fun k => if k = 73 then ⟨19,1⟩ else terms.mark k}

theorem twoGrounds :
    joint (first.withRows journal) (another.withRows journal) (atPos 10) terms =
      some (full protectedClaim 3 4 0,full claim23 2 5 0) ∧
    joint (first.withRows journal) (another.withRows journal) (atPos 10) redirected =
      some (full protectedClaim 5 2 0,full claim23 0 7 0) ∧
    inspect second journal 10 redirected = inspect second journal 10 terms ∧
    inspect first [fee] 10 = some (full protectedClaim 0 7 0) ∧
    inspect first [{fee with what := {fee.what with name := .damages}}] 10 =
      some (full protectedClaim 7 0 0) := by
  repeat' first | apply And.intro | rfl

def pact : Item Agreement := ⟨80,3,atPos 11,⟨6,19,10,20⟩⟩
def endedBy (c : Item Agreement) := {terms with stop := some c}
theorem independentEnd :
    inspect first journal 10 (endedBy pact) = some (full protectedClaim 3 4 0) ∧
    inspect first journal 11 (endedBy pact) = some (full protectedClaim 3 0 0 4) ∧
    inspect first journal 13 (endedBy pact) = some (full protectedClaim 3 0 0 4) ∧
    inspect another journal 13 (endedBy pact) = some (full claim23 2 5 0) ∧
    inspect first journal 11 (endedBy {pact with what := {pact.what with claim := 23}}) =
      some (full protectedClaim 3 4 0) ∧
    inspect first journal 13 (endedBy {pact with time := atPos 14}) =
      some (full protectedClaim 7 0 1) ∧
    inspect first journal 14 (endedBy {pact with time := atPos 14}) =
      some (full protectedClaim 7 0 1) ∧
    inspect {first with file := {delayed with otherGround := true}} journal 10 = none := by
  repeat' first | apply And.intro | rfl



def payable (n : Nat) (m : Terms) : Option (Option Bond) := do
  let (_,_,some (b,some p)) ← inspect first journal n m | none
  return current b p

theorem remaining :
    payable 5 terms = none ∧
    payable 10 terms = some (some {protectedClaim with units := 4}) ∧
    payable 10 redirected = some (some {protectedClaim with units := 2}) ∧
    payable 11 (endedBy pact) = some none ∧
    payable 12 terms = some none ∧ payable 13 terms = some none := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    inspect {first with fault := evidence .unknown} journal 10 = some (.ended,.pending,none) ∧
    inspect {first with fault := evidence .no} journal 10 = some (.ended,.lawful,none) ∧
    inspect {first with fault := proofAt last (some last)} journal 10 =
      some (.ended,.inconsistent,none) ∧
    inspect {first with record := appeal {harm with linked := false}} journal 10 =
      some (.ended,.culpable,none) ∧
    inspect {first with record := appeal {harm with id := 6}} journal 10 =
      some (.ended,.culpable,none) ∧
    inspect {first with file := {delayed with decision := receipt .unknown}} journal 10 = none ∧
    inspect {first with file := {delayed with decision := receipt .no}} journal 10 = none ∧
    inspect first journal 5 = none := by
  repeat' first | apply And.intro | rfl

def alone (e : Wire) := inspect first [e] 10
def untouched := some (full protectedClaim 0 7 0)
def disputed : Option Answer := some (.ended,.culpable,some (protectedClaim,none))

theorem actual :
    alone own = some (full protectedClaim 3 4 0) ∧
    alone {own with deal := 99} = untouched ∧
    alone {own with what := {own.what with debt := 52}} = untouched ∧
    alone {own with what := {own.what with payer := 9}} = untouched ∧
    alone {own with what := {own.what with recipient := 9}} = untouched ∧
    alone {own with what := {own.what with paid := 0}} = untouched ∧
    alone {own with time := atPos 4} = untouched ∧
    alone {own with time := atPos 11} = untouched ∧
    inspect first [own] 10 {terms with mark := fun _ => ⟨19,2⟩} = untouched ∧
    alone {own with what := {own.what with fullAmount := 8}} = disputed ∧
    inspect first journal 11 (endedBy {pact with uid := 71}) = disputed := by
  repeat' first | apply And.intro | rfl




theorem idLimit :
    inspect first [own,away] 10 = some (full protectedClaim 3 4 0) ∧
    inspect first [own,{away with uid := 71}] 10 = none ∧
    inspect first [own,{away with time := own.time}] 10 = none ∧
    alone {own with uid := 8} = none ∧
    alone {own with uid := 73} = untouched ∧
    alone adjacent = untouched ∧
    alone {adjacent with uid := 71} = some (full protectedClaim 2 5 0) ∧
    inspect first [own,{own with time := atPos 7}] 10 = none ∧
    inspect first [own,{own with uid := 77,time := atPos 7}] 10 =
      some (full protectedClaim 6 1 0) ∧
    joint first first t terms = none ∧
    joint (first.withRows [own]) (second.withRows [away]) (atPos 10) terms = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Accepted.SurvivingLoss.Tests
