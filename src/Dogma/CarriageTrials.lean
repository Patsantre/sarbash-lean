import Dogma.Carriage
set_option autoImplicit false
namespace Dogma.Venue.Carriage

def terms : Terms := ⟨(carrier none).claim,⟨2,1⟩,.individual 11,.company 21,{}⟩
def leg (id pos who site : Nat) : Item Leg :=
  ⟨id,17,⟨3,pos⟩,⟨7,10,.thing 7,20,who,site⟩⟩
def a := leg 1 1 51 32
def b := leg 2 2 52 40
def c := leg 3 3 53 41
def route := [a,b,c]
def test (x : Item Leg) := locate .quote .all terms true [x,b,c]
def wrong := {a with what:={a.what with destination:=19}}

theorem destinations :
    point terms true route = some a ∧ test a = [32] ∧
    test wrong = [] ∧ test {a with deal:=18} = [] ∧
    test {a with what:={a.what with debtor:=9}} = [] ∧
    test {a with what:={a.what with debt:=77}} = [] ∧
    test {a with what:={a.what with object:=.thing 8}} = [] ∧
    test {a with time:=⟨2,0⟩} = [] ∧
    test {a with time:=b.time} = [] ∧ test {a with uid:=b.uid} = [] ∧
    locate .quote .all terms true [b,a,c] = [] ∧
    locate .quote .all terms false [b,c] = [] ∧
    locate .quote .all terms true [] = [] ∧
    locate .quote .all {terms with pointers:={written:={Standard.nowhere with contract:=some 55}}}
      false [wrong,b,c] = [55] ∧
    place delivered = [7] ∧ place (goods true [store 1] true) = [31] := by decide

end Dogma.Venue.Carriage
