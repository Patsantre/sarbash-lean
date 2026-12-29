import Dogma.GoodsAtOnceAccount
import Dogma.GoodsAtOnceTests
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 18000
namespace Dogma.Plural.GoodsAtOnce.Papers.Extra
open GoodsAtOnce.Tests (a b tie da db result12)
def other : Document := {db with number:=704}
def newLetter : Document := {da with number:=db.number}
def oneId : Document := {db with transfer:={db.transfer with uid:=a.uid}}

theorem reversed :
    submit tie [da,db]=some result12 ∧ submit tie [db,da]=none ∧
    attach tie [db,da]=some result12 ∧ attach tie [da,db]=some result12 ∧
    attach tie [other,da,db]=some result12 ∧
    attach tie [other,db]=none ∧ attach tie [db,da,oneId]=none ∧
    attach tie [db,newLetter]=none ∧
    attach tie [da,{db with identified:=.unknown}]=none ∧
    attach (withRows tie [a,a,b]) [da,db]=none ∧
    submit (withRows tie []) [db,da]=some result12 := by
  repeat' first | apply And.intro | rfl

theorem everyCopy (n : Nat) (sep : n≠da.number) :
    attach tie [db,da,{db with number:=n}]=some result12 := by
  have h : Verified [db,da,{db with number:=n}] := by
    simp [Verified,db,da,a,b,RecourseGoods.Tests.receipt] at sep ⊢
    exact ⟨Ne.symm sep,sep⟩
  exact (duplicate (ds:=[db,da]) (d:=db) (u:={db with number:=n}) h
    (List.mem_cons_self ..) rfl tie).trans reversed.2.2.1

end Dogma.Plural.GoodsAtOnce.Papers.Extra
