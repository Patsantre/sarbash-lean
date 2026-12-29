import Dogma.CessionElection
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Alternative.Transfer.Trials

def f : File :=
  ⟨bake,⟨12,17,17,10,20,30,⟨8,2⟩⟩,⟨20,30,true,true,1⟩,⟨⟨9,1⟩,none,none⟩,true⟩
def change := oral 2 30 10 (cookies 8) 8 4
def early := act7 1
def fresh := oral 1 10 30 (cookies 7) 8 3
def deliver (item : Nat) : Event :=
  ⟨3,17,⟨8,6⟩,⟨17,10,cookies item,.conduct ⟨17,10,30,.thing item,1⟩⟩⟩
def product (i : Nat) := some (Answer.afterTransfer (.claim (owes (next f) (cookies i))))
def evaluate (xs : List Event) (k := f) := review {} k cut xs

theorem differentHistories :
    result {} (next f) cut [early,change]=some (.claim (owes (next f) (cookies 8))) ∧
    evaluate [early,change]=product 7 ∧
    evaluate [change]=product 8 ∧
    evaluate [fresh,change]=product 7 ∧
    evaluate [early,change,deliver 7]=some (.afterTransfer .discharged) ∧
    evaluate [early,change,deliver 8]=product 7 ∧
    evaluate [change,deliver 7]=product 8 ∧
    evaluate [change,deliver 8]=some (.afterTransfer .discharged) ∧
    evaluate [early,change,hand 3 7 8 6]=some .separateInquiry ∧
    evaluate [hand 1 7 8 1,change]=some .satisfiedBefore ∧
    evaluate [packet 3,change]=some .separateInquiry ∧
    evaluate [packet 4,change]=none ∧
    review {} f ⟨8,3⟩ []=some (.afterTransfer (.selectOne 10)) ∧
    review {} f ⟨8,4⟩ []=some (.afterTransfer (.selectOne 30)) := by
  repeat' first | apply And.intro | rfl

theorem identity :
    evaluate [early,change] {f with move:={f.move with deal:=18}}=none ∧
    evaluate [early,change] {f with move:={f.move with key:=18}}=none ∧
    evaluate [early,change] {f with agreement:={f.agreement with willTake:=false}}=none ∧
    evaluate [early,change] {f with agreement:={f.agreement with quantity:=2}}=none ∧
    evaluate [early,change] {f with permitted:=false}=none ∧
    evaluate [early,{change with uid:=early.uid}]=none ∧
    evaluate [early,{change with uid:=12}]=none ∧
    evaluate [change,early]=none ∧
    evaluate [act7 2,change]=some .orderOpen ∧
    evaluate [{act7 2 with deal:=18},change]=product 8 ∧
    evaluate [{early with deal:=18},change]=product 8 := by
  repeat' first | apply And.intro | rfl
end Dogma.Alternative.Transfer.Trials
