import Dogma.CivilActionReadings
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action
open Timing Timing.Civil

namespace Trials
def cash : Bond := ⟨41,77,5,.agreement,10,20,.doAct,.money 8,100⟩
def goods : Bond := ⟨42,77,5,.agreement,20,10,.doAct,.thing 7,17⟩
def pact (xs : List (Item Delivery)) (u : UnitOfTime) (n : Nat) (k := 100) : Agreement :=
  let x : Exchange := ⟨goods,⟨cash,[⟨.term,1⟩],⟨80,0⟩,xs,[],true,true⟩,
    [],none,5,true,true,false,false,.ordinary⟩
  ⟨x,true,k,n,u⟩
def pay (minute : Nat) (amount := 100) (id := 1) (day := 1) : Item Delivery :=
  ⟨id,77,⟨day,minute⟩,⟨41,10,20,.money 8,amount⟩⟩
def cal (y m d : Nat) : Day := ⟨12*y+(m-1),d⟩
def jan30 := cal 2016 1 30
def cut : Moment := ⟨2,0⟩
def morning := pay 600
def evening := pay 1380
def due (e : Item Delivery) (r : Result) := some (some (Outcome.mk e r))

def forty := pay 600 40
def eleven := pay 660 60 2
def full := pay 1380 100 3
def earlier := [forty,eleven,full]
def price200 (xs : List (Item Delivery)) (u := UnitOfTime.hours) (n := 2) :=
  let a := pact xs u n
  let adv := {a.relation.advance with claim:={cash with units:=200}}
  {a with relation:={a.relation with advance:=adv}}
def atOne := due full (.clock ⟨2,60⟩ (cal 2016 2 1))
def atThirteen := due eleven (.clock ⟨1,780⟩ (cal 2016 1 31))
def run (xs : List (Item Delivery)) := compute (price200 xs) cut jan30 .last
def texts := [Clause.aggregate,.exactOne,.atLeastOne]

theorem dates :
    run earlier .aggregate=atThirteen ∧ run earlier .exactOne=atOne ∧
    run earlier .atLeastOne=atOne ∧ run [full] .aggregate=atOne ∧
    run [full] .exactOne=atOne ∧ run [forty,eleven] .exactOne=some none ∧
    run [forty,eleven] .aggregate=atThirteen ∧
    common (price200 earlier) cut jan30 .last texts=none ∧
    common (price200 [full]) cut jan30 .last texts=atOne ∧
    common (price200 []) cut jan30 .last texts=some none ∧
    common (price200 [full]) cut jan30 .last []=none := by
  repeat' first | apply And.intro | rfl

theorem inequality :
    run [pay 600 101] .atLeastOne=
        due (pay 600 101) (.clock ⟨1,720⟩ (cal 2016 1 31)) ∧
    run [pay 600 101] .exactOne=some none ∧
    run [pay 600 201] .atLeastOne=none ∧
    run [forty,pay 600 60 2] .exactOne=none ∧
    run [forty,pay 601 100 1] .exactOne=none ∧
    run [{full with what:={full.what with recipient:=21}}] .exactOne=some none ∧
    run [{full with deal:=78}] .exactOne=some none ∧
    compute {price200 [full] with complete:=false} cut jan30 .last .exactOne=none := by
  repeat' first | apply And.intro | rfl

theorem firstPayment :
    run [morning,full] .exactOne=due morning (.clock ⟨1,720⟩ (cal 2016 1 31)) ∧
    compute (price200 earlier .months 1) cut jan30 .last .exactOne=
      due full (.interval ⟨2,30⟩ (cal 2016 2 29)) ∧
    compute (price200 earlier .months 1) cut jan30 .unresolved .exactOne=
      due full (.absentNumber (12*2016+1) 31) ∧
    common (price200 earlier .months 1) cut jan30 .last texts=none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.ExchangeTime.Linked.CivilTerm.Action
