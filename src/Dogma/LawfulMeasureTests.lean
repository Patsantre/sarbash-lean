import Dogma.LawfulMeasure

set_option autoImplicit false
namespace Dogma.Redress.ExchangeFile.Recovery.Examples
open Exchange Exchange.Trials

def atPos (p : Nat) : Moment := ⟨2,p⟩
def first : Incident := ⟨goods 4,atPos 0,.missing⟩
def file (w := Evidence.yes) : Fault.File :=
  ⟨⟨false,false,none,.unrelated,.general⟩,first,⟨atPos 1,w⟩,some (atPos 1,.simple),
    ⟨⟨atPos 1,.no⟩,⟨atPos 1,.yes⟩⟩,[],none⟩
def x : Loss := ⟨55,7,7,1,0,atPos 0,true,1,10⟩
def letter (v : Remedy) := chosen v
def against (v : Remedy) : Reverse :=
  ⟨letter v,price 40,⟨56,7,8,0,1,atPos 2,true,1,8⟩⟩
def claim10 := newDuty first x
def three := sent claim10 3 12 (atPos 3)
def four := sent claim10 4 13 (atPos 4)
def pay (xs : List (Item Delivery)) := {ordinary with xs:=xs}
def paid := pay [three,four]

def caseAt (u v t) (a := paid) :=
  bothWays u a (file .yes) x (letter v) (against v) (atPos t)
def other (q : Reverse) (a := paid) (v := Remedy.suspend) :=
  classify a (letter v) (atPos 6) false q

theorem amounts :
    caseAt .both .suspend 1=none ∧
    caseAt .both .suspend 2=some ((claim10,⟨0,10,0⟩,true),none) ∧
    caseAt .both .suspend 3=some ((claim10,⟨3,7,0⟩,true),none) ∧
    caseAt .both .suspend 4=some ((claim10,⟨7,3,0⟩,true),none) ∧
    caseAt .refusal .suspend 4=some ((claim10,⟨7,3,0⟩,false),none) ∧
    caseAt .refusal .abandon 4=some ((claim10,⟨7,3,0⟩,true),none) ∧
    caseAt .both .abandon 4=some ((claim10,⟨7,3,0⟩,true),none) ∧
    caseAt .both .abandon 4 (pay [three,three])=none ∧
    caseAt .both .abandon 4 (pay [three,{four with uid:=9}])=none ∧
    caseAt .both .abandon 4 (pay [three,{four with what:={four.what with recipient:=0}}])=none ∧
    caseAt .both .abandon 4 (pay [three,{four with what:={four.what with forKey:=56}}])=
      some ((claim10,⟨3,7,0⟩,true),none) := by
  repeat' first | apply And.intro | rfl

theorem denial :
    (other (against .suspend)).isSome=true ∧
    other (against .abandon)=none ∧
    other {against .suspend with subject:={price 40 with source:=72}}=none ∧
    other {against .suspend with loss:={(against .suspend).loss with victim:=2}}=none ∧
    other {against .suspend with loss:={(against .suspend).loss with atTime:=atPos 0}}=none ∧
    other (against .abandon) limited .abandon=none ∧
    other (against .suspend) limited .suspend≠none ∧
    other (against .suspend) (pay [sent (goods 4) 4 11 due])=none ∧
    (classify project (letter .abandon) (atPos 3) (apparent accident) (against .abandon)).isSome=true ∧
    classify project (letter .abandon) (atPos 3)
      (apparent {accident with knownToCustomer:=false}) (against .abandon)=none := by decide

theorem liability :
    status paid (file .unknown) x (atPos 4)=some .pending ∧
    status paid (file .no) x (atPos 4)=some .lawful ∧
    status paid (file .yes) x (atPos 4)=some .culpable ∧
    compensation paid (file .yes) x (atPos 4)=some (claim10,⟨7,3,0⟩) ∧
    compensation paid (file .yes) {x with linked:=false} (atPos 4)=none ∧
    compensation paid (file .yes) {x with victim:=3} (atPos 4)=none ∧
    compensation paid (file .unknown) x (atPos 4)=none ∧
    compensation paid (file .no) x (atPos 4)=none ∧
    status paid {file .yes with breach:={first with event:=due}} x (atPos 4)=none ∧
    compensation paid {file .yes with close:=some due} x (atPos 4)=none ∧
    compensation (pay [sent (goods 4) 4 5 due]) (file .yes) x (atPos 4)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.ExchangeFile.Recovery.Examples
