import Dogma.AllPayers
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Plural.Passive.Collection.Tests
open Trials (act firm moneyIn addressed sent post)
def million : Debt := {firm with file:={trio with face:=1000000}}
def groups : List (List Person) := [[10],[11],[12],[10,11],[12,10],[11,12],[10,11,12]]
def orders : List (List Person) :=
  [[10,11,12],[10,12,11],[11,10,12],[11,12,10],[12,10,11],[12,11,10]]
def cut : Moment := ⟨2,8⟩
def tries : List Person → Bool
  | [a,b,c] => history million cut
      [addressed 1 [a] 1000000,addressed 2 [b] 1000000,addressed 3 [c] 1000000] ==
        some [(1,true),(2,true),(3,true)]
  | _ => false

def part := [moneyIn 1 10 400000]
def can (n : Nat) (before : List Step) (g : List Person) :=
  ask million cut before 20 g n==some true

theorem freedom :
    groups.all (can 1000000 [])=true ∧ orders.all tries=true ∧
    groups.all (can 600000 part)=true ∧ groups.any (can 600001 part)=false ∧
    divideAt million cut [] [(10,1),(11,1),(12,999998)]=some true ∧
    divideAt million cut [] [(10,1),(11,1),(12,999999)]=some false ∧
    divideAt million cut part [(11,1),(12,599999)]=some true ∧
    divideAt million cut part [(11,1),(12,600000)]=some false ∧
    groups.all (can 1 (part++[moneyIn 2 11 599999]))=true ∧
    groups.any (can 1 (part++[moneyIn 2 11 600000]))=false := by decide

def shifted := sent++[act 4 (.paid 11 10 (.money 1) 600)]
theorem actual :
    get firm cut shifted=some ⟨600,[(10,400)],0⟩ ∧
    get firm cut shifted=get firm cut sent ∧
    ask firm cut shifted 20 [10,12] 600=some true ∧
    ask firm cut shifted 10 [10,12] 600=some false ∧
    ask firm ⟨2,4⟩ post 20 [10] 600=some true ∧
    ask firm ⟨2,5⟩ post 20 [10] 600=some false ∧
    get firm cut (sent++[moneyIn 5 11 700])=some ⟨0,[(11,600),(10,400)],100⟩ ∧
    get firm cut (sent++[moneyIn 3 11 600])=none := by decide

def vehicle (n : Nat) : Debt := ⟨{house with object:=.thing 9,face:=n},{indivisible:=true}⟩
def goods (n : Nat) := act 2 (.paid 11 20 (.thing 9) n)
def right (n : Nat) (ps : List Step) (k : Nat) :=
  ask (vehicle n) cut ps 20 [10] k

theorem thing :
    request (vehicle 1) cut [] [10] 1=none ∧
    right 1 [] 1=some true ∧ right 1 [moneyIn 2 11 1] 1=some true ∧
    right 1 [goods 1] 1=some false ∧
    right 100 [] 100=some true ∧ right 100 [] 40=some false ∧
    right 100 [goods 40] 60=none ∧ right 100 [goods 100] 100=some false ∧
    right 100 [goods 101] 100=none := by decide
end Dogma.Plural.Passive.Collection.Tests
