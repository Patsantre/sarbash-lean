import Dogma.AstreinteCurrency
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Currency.Tests
open Nature.Trials (reading)
open Choice.Tests (file)
def awardIn (k : Key) : Record :=
  empty {file with «case»:={file.case with unit:=k},gain:={file.gain with unit:=k}} 11
def pay (k : Key) : Item Delivery := ⟨34,4,⟨10,1⟩,⟨22,2,3,.money k,7⟩⟩
def pair (r : Record) (ys : Cash) :=
  let t := Moment.mk 12 0
  ((statement reading .principles r t ys).map Account.openAmount,
    collect reading .principles (direct r) t ys)
def both (n : Nat) := (some n,some n)
def wrong (g c k : Nat) : Item Delivery := {pay 2 with what:=⟨k,g,c,.money 2,7⟩}

theorem currency :
    pair (awardIn 2) [pay 2]=both 26 ∧
    pair (awardIn 2) [pay 1]=both 33 ∧
    pair (awardIn 1) [pay 1]=both 26 ∧
    pair (awardIn 1) [pay 2]=both 33 ∧
    pair (awardIn 2) [wrong 2 8 22]=both 33 ∧
    pair (awardIn 2) [wrong 8 3 22]=both 33 ∧
    pair (awardIn 2) [wrong 2 3 7]=both 33 ∧
    pair (awardIn 2) [{pay 2 with deal:=5}]=both 33 ∧
    pair (awardIn 2) [pay 2,{pay 2 with uid:=35,time:=⟨11,1⟩}]=both 19 := by
  repeat' first | apply And.intro | rfl

theorem oneWay :
    pair {awardIn 2 with effective:=none} []=(some 0,some 33) ∧
    pair (awardIn 2) [{pay 2 with time:=⟨9,4⟩}]=(none,some 33) ∧
    pair (awardIn 2) [{pay 2 with what:=⟨22,2,3,.money 2,12⟩}]=(none,some 21) ∧
    pair (awardIn 2) [{pay 2 with uid:=22}]=(none,some 26) ∧
    pair (awardIn 2) [{pay 2 with time:=⟨12,1⟩}]=both 33 := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Nature.Choice.Act.Currency.Tests
