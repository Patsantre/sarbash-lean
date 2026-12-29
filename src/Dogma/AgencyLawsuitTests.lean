import Dogma.AgencySuit
import Dogma.AgencyRepair
import Dogma.RepairActionTests
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Redress.Nature.Remainder.Routed.Examples
open Tests Trials Agency.Ledger

def first (giver:=2) : Pay := ⟨18,4,⟨3,2⟩,⟨7,giver,68,.thing 1,4⟩⟩
def more : Pay := ⟨19,4,⟨4,2⟩,⟨18,68,3,.thing 1,4⟩⟩
def route (p:=2) : Leg := ⟨first p,[more]⟩
def f (c : Recipient.Capacity) : Recipient.File := ⟨lot,[⟨68,3,7,4,c⟩],[],false⟩
def decideAt (n : Nat) (t:=2) (c:=Recipient.Capacity.none) (xs:=[route]) (b:=lot) :=
  hear .author reading file ⟨4,t⟩ ⟨b,{lot.answer with quantity:=n}⟩ (f c) xs

theorem exact :
    decideAt 10 1=some true ∧ decideAt 6 1=some false ∧
    decideAt 10=some false ∧ decideAt 6=some true ∧ decideAt 5=some false ∧
    decideAt 6 1 .valid=some true ∧ decideAt 6 2 .valid=some true ∧
    decideAt 6 1 (.revoked false false true)=some true ∧
    decideAt 10 1 .forged=some true ∧ decideAt 6 2 .forged [route 72]=some true ∧
    decideAt 6 2 .none [route] {lot with deal:=5}=none ∧
    decideAt 6 2 .none [route,route]=none ∧
    decideAt 6 2 .none [route 3]=none ∧
    decideAt 6 2 .none [⟨first,[{more with what:={more.what with giver:=69}}]⟩]=none ∧
    decideAt 1 3 .none [route,⟨given 3 6,[]⟩]=some false := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Remainder.Routed.Examples

namespace Dogma.Redress.Replacement.Repair.Postings.Examples
open Tests Actual Agency.Ledger

def a (w:=2) : Pay := ⟨18,4,⟨5,0⟩,⟨7,w,67,.work 1,1⟩⟩
def b (t:=Moment.mk 5 1) : Pay := ⟨19,4,t,⟨18,67,3,.work 1,1⟩⟩
def f (power:=Recipient.Capacity.none) : Recipient.File :=
  ⟨c.q.debt,[⟨67,3,7,4,power⟩],[],false⟩
def sample (ys : List Pay) (power:=Recipient.Capacity.none) (w:=2) (id:=20) :=
  let r := {c with history:=a w::ys}
  let xs : List Leg := [⟨a w,ys⟩]
  (right .author (f power) xs norm r hire g hire.start,
   award .author (f power) xs norm r hire g {e with uid:=id} (u 0))
def res (v : Bool) := (some v,some v)
theorem real :
    sample []=res true ∧ sample [b]=res false ∧ sample [b] .none 44=res false ∧
    sample [] .valid=res false ∧ sample [] (.revoked false false true)=res false ∧
    sample [] .forged=res true ∧ sample [b (time 3)]=res true ∧
    sample [b (time 2)]=res false ∧ sample [] .none 2 18=(some true,none) ∧
    sample [b (time 3)] .none 2 19=(some true,none) ∧
    sample [{b with uid:=18}]=(none,none) ∧
    sample [{b with what:={b.what with forKey:=7}}]=(none,none) ∧
    sample [{b with what:={b.what with recipient:=4}}]=res true := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Replacement.Repair.Postings.Examples
