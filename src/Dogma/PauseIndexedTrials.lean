import Dogma.PauseIndexed
import Dogma.GuaranteeMaturityTests
set_option autoImplicit false
set_option maxHeartbeats 9400000
set_option maxRecDepth 23000
namespace Dogma.Guarantee.Pause.Indexed.Trial
def both := {Call.prescribed with required:=Call.prescribed.required ++ Call.prescribed.required}
def one := {Call.file with main:={Call.sheet with annexes:=[Call.act]},requested:=73}
def two := {one with main:={one.main with annexes:=[Call.act,Call.act]}}
def mark (k : Nat) := {Review.old with slot:=k}
def x : Maturity.File := {Maturity.Trial.x with
  copy:=Maturity.Trial.sent both 13,request:=two,stamps:=[mark 0,mark 1],duration:=2,paid:=[]}
def y := {x with copy:=Maturity.Trial.sent both 20}
def pay (f : Maturity.File) (v : Effect) (p : Nat) := answer f .actual v ⟨14,p⟩
def z := {y with paid:=[Ledger.money 71 14 1 8 72,Ledger.money 72 14 2 8 1]}
theorem twoCopies :
    Maturity.answer y .actual .submitted ⟨14,0⟩=none ∧
    answer x .actual .submitted ⟨13,9⟩=some (73,.wait) ∧
    pay x .submitted 0=some (73,.pay 73) ∧ pay x .extinguished 0=some (73,.ceased) ∧
    pay y .extinguished 0=some (73,.pay 73) ∧
    pay z .submitted 0=some (73,.pay 73) ∧ pay z .submitted 1=some (1,.pay 1) ∧
    pay z .submitted 2=some (0,.paid) ∧
    pay {z with stamps:=[mark 1,mark 0]} .submitted 1=some (1,.pay 1) := by
  repeat' first | apply And.intro | rfl

def single := {y with copy:=Maturity.Trial.sent Call.prescribed 20,request:=one,stamps:=[mark 1]}
def blocked (s : Review.Appearance) := pay {y with stamps:=[mark 0,s]} .submitted 0
theorem missing :
    blocked (mark 0)=none ∧ blocked (mark 2)=none ∧
    blocked {(mark 1) with demand:=9}=none ∧ blocked {(mark 1) with contents:=false}=none ∧
    Maturity.answer single .actual .submitted ⟨14,0⟩=some (73,.pay 73) ∧
    pay single .submitted 0=none ∧
    pay {single with stamps:=[mark 0]} .submitted 0=some (73,.pay 73) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Indexed.Trial
