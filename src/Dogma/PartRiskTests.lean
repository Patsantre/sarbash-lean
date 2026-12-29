import Dogma.PartRisk
set_option autoImplicit false
namespace Dogma.Instalments.Risk.Tests
def free : Policy := ⟨true,false,false,[],.citation,.ordinary⟩
def message : Item Denial := ⟨8,3,⟨2,2⟩,⟨4,20,10⟩⟩
def act := {free with provisions:=[⟨.act,7,some 2,some 50⟩]}
def resultOf (p : Policy) (took : Bool) (xs : List (Item Denial)) (asOf := Moment.mk 2 3) :=
  check p price.debt ⟨offer 50 2,7,took⟩ asOf xs

theorem ordinary :
    resultOf free false []=some ⟨false,true,false,false,100⟩ ∧
    resultOf free false [message]=some ⟨false,true,true,true,100⟩ ∧
    resultOf free true []=some ⟨false,true,false,false,50⟩ ∧
    resultOf {free with inconvenience:=true} false [message]=some ⟨false,false,true,true,100⟩ ∧
    resultOf {free with inconvenience:=true} true []=some ⟨false,false,false,false,50⟩ ∧
    resultOf {free with threshold:=.strengthen} false [message]=some ⟨true,true,true,false,100⟩ ∧
    resultOf act false [message]=some ⟨true,false,true,false,100⟩ ∧
    resultOf {act with sources:=.paragraph} false [message]=some ⟨false,true,true,true,100⟩ := by decide

theorem details :
    resultOf free false [{message with what:=⟨5,20,10⟩}]=resultOf free false [] ∧
    resultOf free false [{message with what:=⟨4,21,10⟩}]=resultOf free false [] ∧
    resultOf free false [{message with deal:=1}]=resultOf free false [] ∧
    resultOf free false [message] ⟨2,1⟩=resultOf free false [] ∧
    resultOf free false [message,message]=none ∧
    resultOf free true [message]=resultOf free true [] ∧
    resultOf free false [] ⟨2,0⟩=none := by decide
def self (p : Policy) (received : Bool) :=
  let x := offer 50 2
  check p {price.debt with creditor:=10}
    ⟨{x with what:={x.what with recipient:=10}},7,received⟩ ⟨2,3⟩
    [{message with what:=⟨4,10,10⟩}]

theorem admissibility :
    self free false=none ∧ self free true=none ∧ self act false=none ∧
    resultOf free false [{message with uid:=4}]=none ∧
    resultOf free false [{message with uid:=4}] ⟨2,1⟩=resultOf free false [] ∧
    resultOf free false [message]=some ⟨false,true,true,true,100⟩ := by decide
end Dogma.Instalments.Risk.Tests
