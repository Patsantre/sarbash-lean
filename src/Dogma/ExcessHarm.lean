import Dogma.InitiativeDefect

set_option autoImplicit false
namespace Dogma.Defects
open Actor



def physicalEvidence (c : Case) (z : Damage) :=
  c.delivered && c.defect && !Foreign.money c.frame.principal.object &&
    !claimObject c.frame.principal.object && c.frame.principal.direct c.frame.asDebtor &&
    c.frame.proposal.time.through c.asOf && z.causedByMixing &&
    z.event == c.frame.proposal.uid && z.victim == c.frame.principal.creditor && decide (0 < z.lost)

theorem physical_iff (c : Case) (z : Damage) :
    physicalEvidence c z = true ↔
    c.delivered = true ∧ c.defect = true ∧
    (¬∃ k, c.frame.principal.object = .money k) ∧
    (¬∃ k, c.frame.principal.object = .right k) ∧
    Qualifies c.frame.principal c.frame.asDebtor ∧
    c.frame.proposal.time.through c.asOf = true ∧ z.causedByMixing = true ∧
    z.event = c.frame.proposal.uid ∧ z.victim = c.frame.principal.creditor ∧ 0 < z.lost := by
  simp [physicalEvidence,← Foreign.money_iff,← claim_iff,direct_iff,and_assoc]


theorem loss_scope (c : Case) (z : Damage) :
    loss c z = true ↔ physicalEvidence c z = true ∧
      c.frame.proposal.what.units ≤ c.frame.principal.units := by
  rw [link_iff,physical_iff]
  simp only [Bad,Same,and_assoc,and_left_comm,and_comm]

theorem abstain_excess (c : Case) (v : Reading) (a : Bool)
    (h : c.frame.principal.units < c.frame.proposal.what.units) :
    report v c a = none := by
  cases e : report v c a with
  | none => rfl
  | some y =>
    have m := (initiative_iff ..).mp e
    exact False.elim (Nat.not_le_of_gt h m.2.2.2.2.1.2)

def batch (n : Nat) : Case := {supply with frame:=forDebtor (.thing 6) 30 6 n}
def spoilage : Damage := ⟨8,20,61,15,true⟩

theorem damaged_stock :
    physicalEvidence (batch 99) spoilage = true ∧
    physicalEvidence (batch 100) spoilage = true ∧
    physicalEvidence (batch 101) spoilage = true ∧
    report .context (batch 99) true = some (some 30,some 10) ∧
    report .context (batch 100) true = some (some 30,some 10) ∧
    report .context (batch 101) true = none ∧
    physicalEvidence (batch 101) {spoilage with causedByMixing:=false} = false ∧
    physicalEvidence (batch 101) {spoilage with victim:=21} = false ∧
    physicalEvidence (batch 101) {spoilage with event:=9} = false ∧
    physicalEvidence {batch 101 with delivered:=false} spoilage = false ∧
    physicalEvidence {batch 101 with defect:=false} spoilage = false ∧
    physicalEvidence (batch 0) spoilage = false := by decide
end Dogma.Defects
