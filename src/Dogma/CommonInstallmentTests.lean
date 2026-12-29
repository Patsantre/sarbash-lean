import Dogma.CommonInstallment
import Dogma.CommonPaper
set_option autoImplicit false
namespace Dogma.CommonFrame.Installment.Trial
open Paper (pair)
def bond (g : Ground) : Bond := ⟨9,14,11,g,2,6,.doAct,.money 1,100⟩
def ask : Demand := ⟨6,2,.doAct,.money 1,100⟩
def pay (t : Moment) (place n : Nat) (received := true) : Quality.Event :=
  ⟨⟨81,14,t,⟨9,2,6,.money 1,n⟩⟩,place,received⟩
def places : List Standard.Rule := [⟨.law,3⟩]
def sample (g : Ground) (e : Quality.Event) (c := Moment.mk 8 3) :=
  Installment.read (pair (bond g)) ask .together places ⟨⟨7,0⟩,⟨8,1⟩⟩ c e
def first := pay ⟨8,1⟩ 3 25
def last := pay ⟨8,2⟩ 3 100

theorem part (g) :
    offer (pair (bond g)) ask .together places ⟨7,8⟩ first=false ∧
    sample g first=some ⟨⟨8,1⟩,3,true,.yes,true,25,75⟩ ∧
    sample g first ⟨8,0⟩=none ∧
    sample g {first with received:=false}=some ⟨⟨8,1⟩,3,true,.yes,false,25,100⟩ ∧
    sample g {first with place:=4}=some ⟨⟨8,1⟩,4,true,.no,true,25,75⟩ ∧
    offer (pair (bond g)) ask .together places ⟨7,8⟩ last=true ∧
    sample g last=some ⟨⟨8,2⟩,3,false,.yes,true,100,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem other (g) :
    sample g {first with act:={first.act with deal:=15}}=none ∧
    sample g {first with act:={first.act with what:={first.act.what with giver:=1}}}=none ∧
    sample g {first with act:={first.act with what:={first.act.what with recipient:=7}}}=none ∧
    sample g {first with act:={first.act with what:={first.act.what with forKey:=8}}}=none ∧
    sample g (pay ⟨8,1⟩ 3 101)=none ∧ sample g (pay ⟨8,1⟩ 3 0)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.CommonFrame.Installment.Trial
