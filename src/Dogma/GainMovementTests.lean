import Dogma.GainMovementAnswer
import Dogma.GainReturnTests
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.One.GainReturn.Movement.Tests
open GainReturn.Tests (contribute)
def payment : Item Delivery := ⟨4,7,⟨5,1⟩,⟨55,10,20,.money 1,17⟩⟩
def debit : Posting := ⟨payment,10,1,29,12⟩
def credit : Posting := ⟨payment,20,1,3,20⟩
def wire : Pair := ⟨debit,credit⟩
def blank : Inventory := ⟨payment.time,.yes,[]⟩
def repayments : Return := {accepted:=[contribute 8 5],offer:=contribute 9 11 10 3}
def held : Bond := ⟨55,7,1,.agreement,10,20,.doAct,.money 1,17⟩
def read (j:=blank) (p:=wire) (x:=repayments) := investigate p j x
def value := Decision.reply (.examined (returned wire 17) ⟨5,12,0⟩ true)

theorem source :
    read=value ∧ read {blank with rights:=[held]}=.differentCase ∧
    read {blank with rights:=[{held with debtor:=11}]}=value ∧
    read {blank with complete:=.no}=.reply .missingBasis ∧
    read {blank with complete:=.unknown}=.reply .missingBasis ∧
    read {blank with complete:=.conflict}=.conflictingEvidence ∧
    read {blank with date:=⟨5,2⟩}=.reply .missingBasis ∧
    assessed wire (some 5) repayments=some (.examined (returned wire 12) ⟨5,7,0⟩ false) ∧
    assessed wire (some 17) repayments=some .noExcess ∧
    assessed wire none repayments=some .missingBasis := by
  repeat' first | apply And.intro | rfl

theorem matched :
    read blank ⟨{debit with holder:=12},credit⟩=.entriesDisagree ∧
    read blank ⟨{debit with now:=13},credit⟩=.entriesDisagree ∧
    read blank ⟨debit,{credit with currency:=2}⟩=.entriesDisagree ∧
    read blank ⟨debit,{credit with wire:={payment with uid:=5}}⟩=.entriesDisagree ∧
    read blank ⟨debit,{credit with wire:={payment with time:=⟨5,2⟩}}⟩=.entriesDisagree ∧
    read blank ⟨debit,{credit with now:=21}⟩=.entriesDisagree ∧
    read blank wire {repayments with accepted:=[contribute 8 5 21]}=.reply .badPayment ∧
    read blank wire {repayments with accepted:=[contribute 4 5]}=.reply .badPayment ∧
    read blank wire {repayments with offer:=contribute 9 12 10 3}=
      .reply (.examined (returned wire 17) ⟨5,12,0⟩ false) := by
  repeat' first | apply And.intro | rfl
end Dogma.One.GainReturn.Movement.Tests
