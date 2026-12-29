import Dogma.ChattelFiler
import Dogma.ChattelLinkedTests
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Dogma.Redress.Chattel.PersonOrder.Linked.ByPerson.Tests
open Trial (desk claim line)
def prior := claim 6 61 2 5 3
def rival := claim 7 71 4 6 2
def third := claim 8 81 3 5 0
def late (p n : Nat) := claim p 82 6 7 n
def records (p n : Nat) := [prior,rival,third,late p n]
def times : List Scene :=
  [(82,⟨6,0⟩)::(81,⟨3,0⟩)::line 2 6,(82,⟨7,0⟩)::(81,⟨5,0⟩)::line 5 4]
def run (a : Scope) (xs : List Claim) (js:=times) (k:=ProofState.impossible) :=
  enter a .breached .mature k desk xs js true

theorem three :
    pool (records 6 1) times=[prior,rival] ∧
    circle .persons (records 6 1) times=[prior,rival,late 6 1] ∧
    filedFirst (circle .persons (records 6 1) times)=[late 6 1] ∧
    run .rights (records 6 1)=some (7,.suit) ∧
    run .persons (records 6 1)=some (6,.suit) ∧
    run .everyone (records 6 1)=some (8,.suit) ∧
    run .persons (records 6 1).reverse (times.reverse.map List.reverse)=some (6,.suit) := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    run .persons (records 9 1)=some (7,.suit) ∧
    run .persons (records 6 2)=none ∧
    run .persons (records 6 1) times .pending=none ∧
    run .persons (records 6 1) (times.take 1) .pending=some (6,.creation) ∧
    run .persons (records 6 1) (times.drop 1)=some (7,.creation) ∧
    run .persons [prior,rival,third,{late 6 1 with defaulted:=false}] times=none ∧
    run .persons [prior,rival,third,{late 6 1 with defaulted:=false}]
      (times.map (fun s => s.drop 1))=some (7,.suit) ∧
    run .persons [prior,rival,third,{late 6 1 with thing:=15}]
      (times.map (fun s => s.drop 1))=some (7,.suit) ∧
    run .persons [prior,rival,third,{late 6 1 with filed:=some ⟨10,1⟩}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Chattel.PersonOrder.Linked.ByPerson.Tests
