import Dogma.BankPurportAmount



set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Dogma.Guarantee.BankPurport.Tests
open Issuance Issuance.Sole Issuance.Sole.Accessory
open Issuance.Sole.Example (stamped writing proceed)

def g80 : Intake.Dispatch :=
  ⟨⟨5,⟨1,2,3⟩,11,.money 1,.fixed 80,⟨2,0⟩,14,10⟩,
    bankDoc.presentation,Sent.send .dispatched 2,.prohibited,none⟩
def cut : Moment := ⟨8,1⟩
def facts (d : Intake.Dispatch) : Facts :=
  ⟨stamped d,d,[writing (stamped d)],.yes,cut,.yes,.unknown,[]⟩
def quiet := facts g80
def debt : Bond := {builder with debtor := 1, creditor := 2, units := 120}
def loan : Loan := ⟨debt,⟨5,11,1,3,⟨1,2⟩,2,2,7⟩,⟨5,1⟩,[]⟩
def pay (n : Nat) : Item Delivery := ⟨33,7,⟨6,1⟩,⟨11,1,2,.money 1,n⟩⟩
def paid (n : Nat) : Loan := {loan with cash := [pay n]}
def witness (m : Mark) : Finding := ⟨quiet.paper,3,⟨2,1⟩,m⟩
def record (m : Mark) : Facts := addFinding quiet m



theorem old_switch (p : Bool) :
    fileWith quiet p = {proceed g80 cut with purpose := p} ∧
    applyRule (doc (proceed g80 cut)) true p .unknown = some p ∧
    (doc (proceed g80 cut)).review = .ok (.suretyRules (doc (proceed g80 cut))) ∧
    (result (asSale quiet loan p) = some (80,80) ↔ p = true) ∧
    (result (asSale quiet (paid 41) p) = some (80,79) ↔ p = true) := by
  cases p
  · exact ⟨rfl,rfl,rfl,iff_of_false (by change (none : Option (Nat × Nat)) ≠ some (80,80); decide) (by decide),
      iff_of_false (by change (none : Option (Nat × Nat)) ≠ some (80,79); decide) (by decide)⟩
  · exact ⟨rfl,rfl,rfl,iff_of_true rfl rfl,iff_of_true rfl rfl⟩

theorem silence :
    infer .presume quiet = .presumed ∧ infer .requireEvidence quiet = .unresolved ∧
    qualify .presume quiet = some true ∧ qualify .requireEvidence quiet = none ∧
    evaluate .presume quiet (paid 41) = result (asSale quiet (paid 41) true) ∧
    evaluate .requireEvidence quiet (paid 41) = none ∧
    infer .presume (record .forFee) = .presumed ∧
    infer .requireEvidence (record .forFee) = .unresolved := by
  repeat' first | apply And.intro | rfl

theorem explicit (r : Reading) :
    infer r (record .undertake) = .confirmed ∧
    evaluate r (record .undertake) (paid 41) = some (80,79) ∧
    infer r (record .noIntent) = .rebutted ∧
    qualify r (record .noIntent) = some false ∧
    evaluate r (record .noIntent) (paid 41) = result (asSale quiet (paid 41) false) ∧
    evaluate r (record .noIntent) (paid 41) = none ∧
    infer r (record .informationOnly) = .rebutted ∧
    evaluate r {record .informationOnly with creditor := .yes} (paid 41) = none ∧
    infer r (record .independentOnly) = .confirmed ∧
    qualify r (record .independentOnly) = none ∧
    evaluate r (record .independentOnly) (paid 41) = none := by
  repeat' first | apply And.intro | rfl

def disputed : Facts := {quiet with findings := [witness .undertake, witness .informationOnly]}
def unrelated : Facts := {quiet with findings := [
  {witness .noIntent with about := 1},
  {witness .informationOnly with event := ⟨2,0⟩},
  {witness .noIntent with paper := ⟨Intake.original g80,none⟩}]}

theorem contrary :
    infer .presume disputed = .disputed ∧ qualify .presume disputed = none ∧
    evaluate .presume disputed (paid 41) = none ∧
    infer .presume {disputed with findings := disputed.findings.reverse} = .disputed ∧
    infer .presume unrelated = .presumed ∧
    evaluate .presume unrelated (paid 41) = some (80,79) := by
  repeat' first | apply And.intro | rfl



theorem counterexample :
    ∃ a b : Facts, InScope a ∧ InScope b ∧ fileWith a true = fileWith b true ∧
      a.creditor = .yes ∧ infer .presume a = .presumed ∧ infer .presume b = .rebutted ∧
      evaluate .presume a (paid 41) = some (80,79) ∧ evaluate .presume b (paid 41) = none := by
  exact ⟨{quiet with creditor := .yes}, {record .noIntent with creditor := .yes},
    (scope_iff _).mp rfl,(scope_iff _).mp rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem creditor :
    qualify .presume {quiet with creditor := .yes} = some true ∧
    qualify .presume {quiet with creditor := .no} = some false ∧
    qualify .presume {quiet with creditor := .conflict} = none ∧
    nominalAt .presume {quiet with creditor := .no} = none ∧
    nominalAt .presume {quiet with creditor := .conflict} = none ∧
    evaluate .presume {quiet with creditor := .yes} (paid 41) = some (80,79) ∧
    evaluate .presume {quiet with creditor := .no} (paid 41) = none ∧
    evaluate .presume {quiet with creditor := .conflict} (paid 41) = none ∧
    qualify .requireEvidence {quiet with creditor := .yes} = none := by
  repeat' first | apply And.intro | rfl

def missing : Facts :=
  let q : Certificate.Paper := ⟨omit quiet.paper.text .sum, none⟩
  {quiet with paper := q, methods := [writing q]}
def bankCase : Facts :=
  let q : Certificate.Paper := ⟨Intake.original g80, none⟩
  {quiet with paper := q, methods := [writing q]}

theorem prerequisites :
    infer .presume {quiet with free := .unknown} = .outside ∧
    infer .presume {quiet with free := .conflict} = .outside ∧
    infer .presume {record .undertake with free := .no} = .outside ∧
    applyRule quiet.paper.text false true .yes = some false ∧
    qualify .presume {quiet with free := .no, creditor := .yes} = none ∧
    infer .presume {quiet with methods := []} = .outside ∧
    infer .presume {quiet with methods := [writing bankCase.paper]} = .outside ∧
    infer .presume (facts {g80 with step := Sent.send .prepared 2}) = .outside ∧
    infer .presume {quiet with asOf := ⟨2,0⟩} = .outside ∧
    infer .presume {quiet with asOf := ⟨2,1⟩} = .presumed ∧
    missing.paper.text.review = .ok (.suretyRules missing.paper.text) ∧
    applyRule missing.paper.text true true .unknown = none ∧
    infer .presume missing = .outside ∧ evaluate .presume missing loan = none ∧
    infer .presume bankCase = .outside ∧ nominalAt .presume bankCase = none ∧
    qualify .presume {quiet with asOf := ⟨11,1⟩} = some true ∧
    nominalAt .presume {quiet with asOf := ⟨11,1⟩} = none := by
  repeat' first | apply And.intro | rfl

theorem any_payment (v : Nat) :
    evaluate .presume quiet (paid v) = some (80, min 80 (120 - v)) := by
  have prior : evaluate .presume quiet loan = some (80,80) := rfl
  obtain ⟨j,f,_⟩ := (evaluate_iff ..).mp prior
  have cash : volume debt cut [pay v] = v := by
    by_cases h : 0 < v
    · have d : debt.direct (pay v) = true := by
        change (true && decide (0 < v)) = true
        simp [h]
      rw [volume, if_pos ⟨rfl,d⟩]
      rfl
    · have z : v = 0 := by omega
      rw [z]
      rfl
  exact (evaluate_iff ..).mpr ⟨j,f,(linked_iff _ _ true).mp rfl,v,
    (received_iff ..).mp cash,rfl⟩

theorem boundary :
    evaluate .presume quiet loan = some (80,80) ∧
    evaluate .presume quiet (paid 40) = some (80,80) ∧
    evaluate .presume quiet (paid 41) = some (80,79) ∧
    evaluate .presume quiet (paid 120) = some (80,0) ∧
    evaluate .presume quiet {loan with cash := [
      {pay 41 with what := {(pay 41).what with recipient := 4}}]} = some (80,80) ∧
    evaluate .presume quiet {loan with due := ⟨8,2⟩} = none ∧
    evaluate .presume quiet {loan with main := {debt with creditor := 4}} = none ∧
    evaluate .presume quiet {loan with cash := [pay 41,pay 41]} = none := by
  repeat' first | apply And.intro | rfl

namespace Bank
open Obligations.IndependentGuarantee
open Obligations.Security (Installments)
open Obligations.RecipientPayment (AmountOnDay)



def readLoan (ps : List AmountOnDay) := do
  let l : Installments Key Person :=
    ⟨debt.key,debt.debtor,debt.creditor,1,120,[⟨6,120⟩],rfl,ps⟩
  let .independent g ← bankCase.paper.text.review | throw Issue.differentInstrument
  withLoan g l .binding 1 (Intake.proof [g80.step]) ⟨15,5,2,3,.money 1,14,80,7⟩ 8

theorem unchanged (ps : List AmountOnDay) :
    (readLoan ps).map (fun z => z.2.2) = .ok (some ⟨3,2,.perform ⟨.money 1,80⟩⟩) := rfl

theorem comparison :
    readLoan [] = .ok (.contract,some ⟨1,2,.perform ⟨.money 1,120⟩⟩,
      some ⟨3,2,.perform ⟨.money 1,80⟩⟩) ∧
    readLoan [⟨(pay 41).time.day,(pay 41).what.units⟩] =
      .ok (.contract,some ⟨1,2,.perform ⟨.money 1,79⟩⟩,some ⟨3,2,.perform ⟨.money 1,80⟩⟩) ∧
    evaluate .presume quiet {paid 41 with due := ⟨6,0⟩} = some (80,79) ∧
    Intake.inspect quiet.paper.text (history (fileWith quiet true)) cut = .otherRegime ∧
    Intake.inspect bankCase.paper.text (history (fileWith quiet true)) cut = .nominal 80 := by
  repeat' first | apply And.intro | rfl
end Bank

end Dogma.Guarantee.BankPurport.Tests
