import Dogma.PurposeTwo
import Dogma.WrittenIntentTests
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 12000
namespace Dogma.Bilateral.Intent.Ties.Examples
open Intent.Tests (article cash unrelated)
open Written.Trials (old first list testimony x y accept)

def work := {article with key:=66,object:=.service 99}
def returnFee := {cash with key:=67,units:=7}
def allFour : Frame := ⟨21,10,20,[article,cash,work,returnFee]⟩
def row (a b : Bond) (status : Evidence) : Note := ⟨allFour,a,b,status⟩



def compare (t : Evidence) : Pack :=
  ⟨allFour,.yes,[row article cash .yes,row work returnFee .yes,
    row article work .no,row article returnFee .no,row cash returnFee .no,row cash work t]⟩

theorem twoGroups :
    possible (compare .no) .each = [true] ∧
    possible (compare .no) .whole = [false] ∧
    possible (compare .unknown) .each = [true] ∧
    possible (compare .unknown) .whole = [false,true] ∧
    possible (compare .yes) .whole = [true] ∧
    possible (compare .conflict) .whole = [] := by
  repeat' first | apply And.intro | rfl

def absent := {compare .yes with notes := (compare .yes).notes.take 5}
def fresh := {allFour with edition:=22}
def another (q : Note) := {absent with notes := q::absent.notes}

theorem notSilent :
    possible absent .whole = [false,true] ∧
    possible (another (row work cash .yes)) .whole = [true] ∧
    possible (another ⟨fresh,work,cash,.yes⟩) .whole = [] ∧
    possible (another (row {work with object:=.service 98} cash .yes)) .whole = [] ∧
    possible (another (row cash article .yes)) .whole = [] ∧
    possible {absent with complete:=.unknown} .whole = [] := by
  repeat' first | apply And.intro | rfl

theorem transfersOnly :
    movements old = movements unrelated ∧
    Written.purchase old list first (testimony first) = true ∧
    Written.gifts unrelated [x,y] (accept x) (accept y) = true ∧
    possible (doublet old 21) .whole = [true] ∧
    possible (doublet unrelated 21) .whole = [false] ∧
    possible (doublet {old with tied:=.unknown} 21) .whole = [false,true] := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.Intent.Ties.Examples
