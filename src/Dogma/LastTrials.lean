import Dogma.LastWords
set_option autoImplicit false
namespace Dogma.Destination.Last.Trials

def law := {usual with third:={plain with statute:=.yes}}
def agreement := {usual with third:={plain with contract:=.yes}}
def unclear := {usual with third:={plain with statute:=.unknown}}
def result (v d) := amounts (post v {} (paid 100) together (named 7) d)
theorem three :
    result .connected law=toA ∧ result .exceptionOnly law=(0,0,0,100,some .law) ∧
    result .separate law=(50,50,0,0,none) ∧
    result .exceptionOnly agreement=(0,0,0,100,some .agreement) ∧
    result .separate agreement=(50,50,0,0,none) ∧
    result .exceptionOnly unclear=(0,0,0,100,some .needExceptionFacts) ∧
    result .separate unclear=(50,50,0,0,none) ∧
    result .exceptionOnly {usual with second:={plain with statute:=.yes}}=(50,50,0,0,none) ∧
    result .separate {usual with second:={plain with statute:=.conflict}}=(0,0,0,100,some .contradiction) ∧
    amounts (post .separate {} (paid 100) pair (named 7) law)=toA ∧
    amounts (post .separate {} (paid 100) [debt 7 100 1 (some 55),debt 8 100 2 (some 55)]
      (named 7) law)=toA := by
  repeat' first | apply And.intro | rfl

def group (x : Option Nat) := tiedBirth ++ [debt 9 100 12 x]
def conditions : Rule := {calendar:=true,subgroup:=true,birthTie:=false}
def first (x : Option Nat) (r := conditions) := amounts (cautious r (paid 90) (group x) .absent usual)
theorem lateTerm :
    amounts (best (group none) conditions usual 90)=(0,0,0,90,some .equalWithoutTerm) ∧
    amounts (best (group (some 12)) conditions usual 90)=(30,60,0,0,none) ∧
    first none=(0,0,0,90,some .equalWithoutTerm) ∧
    first (some 12)=(0,0,0,90,some .equalWithoutTerm) ∧
    first (some 12) {conditions with birthTie:=true}=(30,60,0,0,none) ∧
    first none {conditions with birthTie:=true}=(30,60,0,0,none) ∧
    first (some 12) {conditions with calendar:=false}=(0,0,0,90,some .differentClocks) ∧
    first (some 12) {conditions with birthTie:=true,subgroup:=false}=(0,0,0,90,some .partialTie) := by
  repeat' first | apply And.intro | rfl



def second (d : Departures) :=
  match start extended (paid 140) pair (named 7) d with
  | .pending reason _ => (0,0,0,140,some reason)
  | .recorded a xs q =>
    let ns := unpaid pair xs
    let sel := repeatException extended (paid q) ns d
    amounts (prepend a xs (run extended d 1 (paid q) ns sel))
theorem oneLeft :
    amounts (report extended (paid 140) pair (named 7) law)=(100,40,0,0,none) ∧
    second law=(100,0,0,40,some .law) ∧
    second {usual with second:={plain with contract:=.yes}}=(100,0,0,40,some .agreement) ∧
    second unclear=(100,0,0,40,some .needExceptionFacts) ∧
    second usual=(100,40,0,0,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Destination.Last.Trials
