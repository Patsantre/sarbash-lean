import Dogma.EstateDistribution
import Dogma.PromiseTitleTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
namespace Dogma.Personal.Transfer.Heirs.Tests
open Promise.Window (names owed)
open Single.Tests (atStart atEnd cash rates)

def x := owed {old with debt:=loan 7 50}
def c := {names with catalogue:=[x.principal]}
def row (u i n : Nat) : Row := ⟨⟨9,0,u,⟨1,3⟩,⟨1,4⟩,true,n,0⟩,[⟨i,n⟩]⟩
def file (n m : Nat) : File :=
  ⟨⟨9,0,⟨1,2⟩⟩,⟨⟨false,false⟩,⟨false,false⟩⟩,[row 4 11 n,row 5 12 m],.yes,n+m⟩
def f := file 15 25
def ask (g : File) := (openCase c x atStart g).map Promise.Suit.qty
def run (n : Nat) (xs : List Share) (g:=f) :=
  (payment c x rates atStart atEnd (cash n) g).map fun p =>
    (p.2.held,p.2.successor.units,estate g,division p.2 g xs)

theorem notLimited :
    ask (file 0 0)=some 50 ∧ ask f=some 50 ∧ ask (file 15 45)=some 50 ∧
    run 50 [⟨0,15⟩,⟨0,25⟩]=some (0,50,40,true) ∧
    run 50 [⟨0,15⟩,⟨0,35⟩]=some (0,50,40,false) ∧
    run 50 [⟨0,15⟩,⟨0,35⟩] (file 15 45)=some (0,50,60,true) := by
  repeat' first | apply And.intro | rfl

theorem twoClaims :
    run 20 [⟨15,0⟩,⟨5,20⟩]=some (30,20,40,true) ∧
    run 20 [⟨5,10⟩,⟨25,0⟩]=some (30,20,40,true) ∧
    run 20 [⟨15,0⟩,⟨15,20⟩]=some (30,20,40,false) ∧
    run 20 [⟨15,1⟩,⟨5,19⟩]=some (30,20,40,false) ∧
    run 20 [⟨0,15⟩,⟨0,6⟩]=some (30,20,40,false) ∧
    run 20 [⟨15,0⟩]=some (30,20,40,false) := by
  repeat' first | apply And.intro | rfl

def spent : Row := {row 4 11 15 with grant:={(row 4 11 15).grant with consumed:=6}}
theorem checkRows :
    ask {f with rows:=[row 4 11 15,row 4 12 25]}=none ∧
    ask {f with rows:=[row 4 11 15,row 5 11 25]}=none ∧
    ask {f with rows:=[row 1 11 15,row 5 12 25]}=none ∧
    ask {f with rows:=[row 2 11 15,row 5 12 25]}=none ∧
    ask {f with verifiedTotal:=41}=none ∧ ask {f with complete:=.unknown}=none ∧
    ask {f with event:={f.event with happened:=c.signed}}=none ∧
    run 50 [⟨0,10⟩,⟨0,24⟩] {f with rows:=[spent,row 5 12 25]}=some (0,50,34,false) ∧
    run 50 [⟨0,9⟩,⟨0,25⟩] {f with rows:=[spent,row 5 12 25]}=some (0,50,34,true) := by
  repeat' first | apply And.intro | rfl
def three := {f with rows:=[spent,row 5 12 25,row 6 13 16],verifiedTotal:=56}
theorem initial :
    run 27 [⟨0,9⟩,⟨23,2⟩,⟨0,16⟩] three=some (23,27,50,true) ∧
    run 27 [⟨1,9⟩,⟨22,2⟩,⟨0,16⟩] three=some (23,27,50,false) ∧
    run 49 [⟨0,15⟩,⟨1,24⟩]=some (1,49,40,true) ∧
    payment {c with spent:=1} x rates atStart atEnd (cash 49) f=none ∧
    openCase c {x with due:=49} atStart f=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Heirs.Tests
