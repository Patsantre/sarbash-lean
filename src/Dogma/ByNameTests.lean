import Dogma.ByNameLimit
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Dogma.Personal.Team.OpenTranches.Named.Trial
open Book Book.Account
def h : Act.Terms := ⟨⟨92,51,19,.agreement,4,5,.doAct,.money 8,100⟩,[6,7],32⟩
def split : Form := ⟨h,[⟨6,40⟩,⟨7,59⟩],true,.silent⟩
def reversed := {split with parts:=split.parts.reverse}
def whole := unlimited h
def account := {split with limited:=false}
def backward := {reversed with limited:=false}
def sign (v : Form) (i : Person) : Sign := ⟨10+i,51,⟨1,i⟩,(i,v)⟩
def terms (v : Form) := [sign v 5,sign v 6,sign v 7]
def cash (slot n : Nat) (giver := 4) (t : Moment := ⟨3,1⟩) : Line :=
  ⟨201,51,t,⟨slot,⟨92,giver,5,.money 8,n⟩,true⟩⟩
def record (v : Form) (xs : List Line := []) : File :=
  {v:=v,signs:=terms v,start:=⟨4,0⟩,stop:=⟨4,3⟩,lines:=xs}
def authority : Opening := ⟨⟨1,0⟩,fun k => if k=201 then .yes else .unknown⟩
def collection (c : File) :=
  [[4],[6],[7],[6,7],[4,6],[4,7],[4,6,7]].map (run authority c)
def expect (d a b joint : Nat) :=
  [some d,some a,some b,some joint,some d,some d,some d]
theorem order :
    OpenTranches.run (record reversed) [7]=none ∧
    OpenTranches.run (record backward) [7]=none ∧
    collection (record split)=expect 100 40 59 99 ∧
    collection (record reversed)=expect 100 40 59 99 ∧
    collection (record account)=expect 100 100 100 100 ∧
    collection (record backward)=expect 100 100 100 100 ∧
    run authority {record split with signs:=terms reversed} [7]=none ∧
    run authority {record backward with signs:=terms account} [6]=none := by
  repeat' first | apply And.intro | rfl
theorem earlier :
    OpenTranches.run (record split [cash 6 40]) [7]=none ∧
    collection (record split [cash 6 40])=expect 60 0 59 59 ∧
    collection (record reversed [cash 6 40])=expect 60 0 59 59 ∧
    collection (record reversed [cash 7 40])=expect 60 40 19 59 ∧
    collection (record whole [cash 4 40])=expect 60 60 60 60 ∧
    collection (record split [cash 6 40 4 ⟨4,1⟩])=expect 60 0 59 59 ∧
    collection (record split [cash 6 40 6 ⟨4,1⟩])=expect 60 0 59 59 := by
  repeat' first | apply And.intro | rfl

def amount (e : Line) := run authority (record split [e]) [7]
theorem guard :
    amount (cash 6 40 4 ⟨0,9⟩)=none ∧ amount (cash 6 40 4 ⟨1,0⟩)=none ∧
    amount (cash 6 40 4 ⟨4,0⟩)=none ∧ amount (cash 6 40 6)=none ∧
    amount (cash 6 40 7 ⟨4,1⟩)=none ∧ amount (cash 6 41)=none ∧
    amount {cash 6 40 with uid:=202}=none ∧
    amount {cash 6 40 with what:=⟨6,⟨92,4,6,.money 8,40⟩,true⟩}=none ∧
    amount {cash 6 40 with what:=⟨6,⟨93,4,5,.money 8,40⟩,true⟩}=none ∧
    run authority (record {split with parts:=[⟨6,40⟩,⟨6,59⟩]}) [6]=none ∧
    run authority (record {split with parts:=[⟨6,40⟩,⟨8,59⟩]}) [6]=none ∧
    run authority (record {split with parts:=[⟨6,40⟩,⟨7,61⟩]}) [6]=none := by
  repeat' first | apply And.intro | rfl
def second := {cash 7 58 7 ⟨4,1⟩ with uid:=202}
def lastPiece (who : Nat) := {cash who 1 4 ⟨4,2⟩ with uid:=203}
def after (k : Nat) := record reversed [cash 6 40,second,lastPiece k]
theorem endGame :
    collection (after 4)=expect 1 0 1 1 ∧ collection (after 7)=expect 1 0 0 0 ∧
    run authority (after 6) [4]=none ∧
    run authority (record split [cash 6 40,{second with uid:=201}]) [4]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.OpenTranches.Named.Trial
