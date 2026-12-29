import Dogma.GuaranteeRemedy
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Guarantee.Main.Cases

def caseOf (n : Nat) : Course :=
  ⟨bank,⟨builder,.works,.unjustifiedCall⟩,order,⟨8,5,⟨2,1⟩,bill⟩,Ledger.money 11 2 2 8 100,
   ⟨12,5,⟨2,3⟩,⟨11,2,3,.money 1,n,true⟩⟩,⟨2,4⟩⟩
def full := caseOf 100
def action : Motion := ⟨7,11,2,1,12,.damages⟩
def terms : Rule := ⟨.works,.unjustifiedCall,.damages,60⟩
def fee : Funding := ⟨2,12,3,0,true⟩
def probe (x := full) (n := 30) (f := fee) (a := action) (r := terms) :=
  possible x a (some r) (some f) n

theorem net :
    probe full 0=some ⟨0,0,100,3⟩ ∧ probe full 60=some ⟨0,60,40,3⟩ ∧
    probe full 61=none ∧ probe full 100 fee action {terms with available:=100}=some ⟨0,100,0,3⟩ ∧
    probe full 60 {fee with otherwise:=2}=some ⟨0,60,40,1⟩ ∧
    probe full 60 {fee with otherwise:=4}=some ⟨0,60,40,0⟩ ∧
    probe full 60 {fee with causal:=false}=some ⟨0,60,40,0⟩ ∧
    probe (caseOf 40) 30=some ⟨60,30,10,3⟩ ∧ probe (caseOf 40) 41=none ∧
    probe (caseOf 101) 0=none ∧ probe (caseOf 0) 0=none ∧
    possible full action none (some fee) 0=none ∧
    possible full action (some terms) none 0=none ∧
    probe full 0 fee action {terms with available:=0}=some ⟨0,0,100,3⟩ := by
  repeat' first | apply And.intro | rfl

def sale := {full with base:={full.base with kind:=.sale}}
def change := {terms with kind:=.sale, relief:=.restitution, available:=100}

theorem law :
    probe sale 20=none ∧ probe full 20 fee action change=none ∧
    probe sale 20 fee action change=none ∧
    probe sale 85 fee {action with relief:=.restitution} change=some ⟨0,85,15,3⟩ ∧
    probe full 20 fee {action with contract:=8}=none ∧
    probe full 20 fee {action with claimant:=1,respondent:=2}=none ∧
    probe full 20 fee {action with forRefund:=13}=none ∧
    probe full 20 fee action {terms with breach:=.lateDelivery}=none ∧
    probe full 20 {fee with refund:=11}=none ∧ probe full 20 {fee with principal:=1}=none ∧
    probe {full with base:={full.base with breach:=.lateDelivery}}=none := by
  repeat' first | apply And.intro | rfl

theorem movement :
    probe {full with claim:={full.claim with uid:=7}}=none ∧
    probe {full with claim:={full.claim with time:=⟨2,2⟩}}=none ∧
    probe {full with payment:={full.payment with deal:=7}}=none ∧
    probe {full with payment:={full.payment with what:={full.payment.what with received:=false}}}=none ∧
    probe {full with payment:={full.payment with what:={full.payment.what with beneficiary:=4}}}=none ∧
    probe {full with payment:={full.payment with what:={full.payment.what with guarantor:=4}}}=none ∧
    probe {full with back:={full.back with what:={full.back.what with fromParty:=1}}}=none ∧
    probe {full with back:={full.back with what:={full.back.what with payment:=8}}}=none ∧
    probe {full with back:={full.back with time:=⟨2,2⟩}}=none ∧
    probe {full with back:={full.back with what:={full.back.what with received:=false}}}=none ∧
    probe {full with cut:=⟨2,2⟩}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Main.Cases
