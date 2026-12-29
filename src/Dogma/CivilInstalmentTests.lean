import Dogma.CivilInstalmentOrder
import Dogma.CivilActionTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Instalment.Cases
open Timing Timing.Civil
open Action.Trials (pay price200 cash forty eleven jan30 cal full)
def deposit := pay 900 100 4
def contract (xs : List (Item Delivery)) :=
  let a := price200 xs
  let f := {a.relation.advance with claim:={cash with units:=300}}
  {a with relation:={a.relation with advance:=f}}
def time : Moment := ⟨2,10⟩
def withParts := [forty,eleven,deposit,full]
def two := [deposit,full]
def read (xs : List (Item Delivery)) (t := time) (before := 1) :=
  date (contract xs) t jan30 .last before
def night := Action.Trials.due full (.clock ⟨2,60⟩ (cal 2016 2 1))
def afternoon := Action.Trials.due deposit (.clock ⟨1,1020⟩ (cal 2016 1 31))

theorem twice :
    read two = night ∧ read withParts = night ∧
    read two time 0 = afternoon ∧ read withParts time 0 = afternoon ∧
    read two ⟨1,1379⟩ = some none ∧ read withParts ⟨1,1380⟩ = night ∧
    read withParts time 2 = some none ∧
    compute (contract withParts) time jan30 .last .aggregate =
      Action.Trials.due eleven (.clock ⟨1,780⟩ (cal 2016 1 31)) ∧
    compute {contract withParts with threshold:=200} time jan30 .last .aggregate = afternoon ∧
    compute {contract two with threshold:=200} time jan30 .last .aggregate = night := by
  repeat' first | apply And.intro | rfl

theorem audit :
    read [{deposit with what:={deposit.what with forKey:=42}},full] = some none ∧
    read [{deposit with what:={deposit.what with recipient:=5}},full] = some none ∧
    read [{deposit with deal:=78},full] = some none ∧
    read [{deposit with uid:=full.uid},full] = none ∧
    read [{deposit with time:=full.time},full] = none ∧
    read [full,deposit] = none ∧ read (forty::withParts) = none ∧
    read (withParts ++ [pay 1400 1 5]) = none ∧
    read (withParts ++ [pay 1400 1 5]) full.time = night := by
  repeat' first | apply And.intro | rfl
end Dogma.ExchangeTime.Linked.CivilTerm.Action.Instalment.Cases
