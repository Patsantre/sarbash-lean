import Dogma.CivilRanked
import Dogma.CivilInstalmentTests
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 7800000
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Ranked.Tests
open Timing Timing.Civil
open Action.Trials (pay jan30 due cal full forty eleven)
open Action.Instalment.Cases (contract deposit time afternoon night two)
def last (n : Nat) := pay 1380 n 3
def paid (n : Nat) := contract [deposit,last n]
def plus := Action.Trials.due (last 101) (.clock ⟨2,60⟩ (cal 2016 2 1))
def second (xs : History) := date (contract xs) time jan30 .last .minimum 1

theorem minimum :
    date (paid 101) time jan30 .last .minimum 1 = plus ∧
    date (paid 101) time jan30 .last .minimum 0 = afternoon ∧
    date (paid 101) time jan30 .last .exact 1 = some none ∧
    date (paid 101) ⟨1,1379⟩ jan30 .last .minimum 1 = some none ∧
    date (paid 101) ⟨1,1380⟩ jan30 .last .minimum 1 = plus ∧
    date (paid 100) time jan30 .last .minimum 1 = night ∧
    date (paid 99) time jan30 .last .minimum 1 = some none ∧
    date (paid 99) time jan30 .last .minimum 2 = some none ∧
    second [forty,eleven,deposit,full] = night ∧
    second [forty,eleven,deposit] = some none ∧
    second [deposit,{full with what:={full.what with recipient:=7}}] = some none ∧
    second [deposit,{full with what:={full.what with forKey:=8}}] = some none ∧
    second [deposit,{full with uid:=deposit.uid}] = none ∧
    second [deposit,{full with time:=deposit.time}] = none ∧
    second [deposit,last 201] = none := by
  repeat' first | apply And.intro | rfl

def texts := [(Size.minimum,1),(Size.exact,1)]
def days := {contract two with unit:=.days}
theorem readings :
    common (paid 99) time jan30 .last texts = .one none ∧
    common (paid 100) time jan30 .last texts =
      .one (some ⟨full,.clock ⟨2,60⟩ (cal 2016 2 1)⟩) ∧
    common (paid 101) time jan30 .last texts = .differs ∧
    common (paid 101) time jan30 .last [] = .empty ∧
    common (paid 201) time jan30 .last texts = .missing ∧
    finish jan30 .last deposit.time days.count days.unit =
      finish jan30 .last full.time days.count days.unit ∧
    common days time jan30 .last [(.minimum,0),(.minimum,1)] = .differs := by
  repeat' first | apply And.intro | rfl
end Dogma.ExchangeTime.Linked.CivilTerm.Action.Ranked.Tests
