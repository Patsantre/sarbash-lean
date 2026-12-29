import Dogma.AccidentScope
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Gain.Accident.Entries.Tests
open One.GainReturn.Movement
open Author

def at5 (i : Nat) : Moment := ⟨5,i⟩
def transfer : Item Delivery := ⟨202,12,at5 5,⟨51,10,20,.money 2,7⟩⟩
def order : Item Intention := ⟨201,12,at5 4,⟨202,51,10,20,7,2⟩⟩
def actual : Pair := ⟨⟨transfer,10,2,7,0⟩,⟨transfer,20,2,4,11⟩⟩
def bank : File :=
  ⟨.paidBy ⟨order,actual⟩,at5 5,⟨202,12,at5 5,201,some 51,10,20,.money 2⟩,
    ⟨at5 5,.yes,[]⟩,.yes,[]⟩
def original : Bond := ⟨202,12,202,.enrichment,20,10,.doAct,.money 2,7⟩
def payment (id i n : Nat) : Item Delivery := ⟨id,12,at5 i,⟨202,20,10,.money 2,n⟩⟩
def returns (r a : Nat) : Return :=
  {accepted:=[payment r 6 2],offer:=payment a 7 4}
def checked (r a) := inspect bank (returns r a)

theorem collision201 :
    title bank=some original ∧
    resume bank (returns 201 204)=some (.reply (.examined original ⟨2,5,0⟩ true)) ∧
    checked 201 204=some (.clash original) ∧ checked 202 204=some (.clash original) ∧
    checked 203 201=some (.clash original) ∧ checked 203 202=some (.clash original) ∧
    checked 203 203=some (.clash original) ∧
    checked 203 204=some (.posted original (.reply (.examined original ⟨2,5,0⟩ true))) ∧
    inspect bank {returns 203 204 with accepted:=[]}=
      some (.posted original (.reply (.examined original ⟨0,7,0⟩ true))) ∧
    inspect bank {returns 203 204 with accepted:=[payment 203 6 2,payment 203 7 3]}=
      some (.clash original) := by
  repeat' first | apply And.intro | rfl

def lot (k : Material) : Stock := ⟨10,20,13,k,71⟩
def mixAt (k : Material) : Mix :=
  ⟨⟨101,12,at5 4,⟨lot k,⟨8,4⟩⟩⟩,⟨102,12,at5 5,⟨lot k,origin k⟩⟩,
   ⟨103,12,at5 6,⟨lot k,⟨5,7⟩⟩⟩,102,.yes⟩
def other : Bond := ⟨85,91,84,.agreement,10,20,.doAct,.money 2,1⟩
def pile (k : Material) (b := other) : File :=
  ⟨.mixed (mixAt k),at5 6,⟨103,12,at5 6,102,none,10,20,.thing 71⟩,
    ⟨at5 6,.yes,[b]⟩,.yes,[]⟩
def owing : Bond := ⟨103,12,103,.enrichment,20,10,.doAct,.thing 71,3⟩
def logs := pile .timber
def z : Shift := ⟨103,12,at5 6,102,none,.flood,10,20,.thing 71,3⟩
def rival (d : Data) := decideFor .sameAsset {logs with checks:=[⟨citation z,d⟩]}
def owedLogs : Bond := ⟨51,12,50,.agreement,10,20,.doAct,.thing 71,3⟩
def instrument : Origin.TransactionEvent.Record :=
  .meetingOf Origin.both [⟨1,none,.create owedLogs⟩] none (.create owedLogs)

theorem twoReadings :
    title logs=none ∧ decideFor .allRights logs=none ∧ decideFor .sameAsset logs=some owing ∧
    decideFor .sameAsset (pile .animals)=some owing ∧
    decideFor .sameAsset (pile .timber {other with object:=.thing 71})=none ∧
    decideFor .sameAsset (pile .timber {other with object:=.thing 72})=some owing ∧
    decideFor .sameAsset {logs with debts:={logs.debts with complete:=.unknown}}=none ∧
    decideFor .sameAsset {logs with complete:=.unknown}=none ∧
    rival (.otherLaw .unknown)=none ∧ rival (.otherLaw .yes)=none ∧
    rival (.instrument instrument)=none ∧ rival (.otherLaw .no)=some owing ∧
    decideFor .sameAsset {bank with debts:={bank.debts with rights:=[owedLogs]}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Gain.Accident.Entries.Tests
