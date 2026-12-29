import Dogma.BankPurportFormAmount
import Dogma.BankPurportTests



set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Dogma.Guarantee.BankPurport.Form.Trial
open Obligations.IndependentGuarantee
open BankPurport.Tests (quiet g80 cut debt loan paid pay)
open Issuance.Sole.Example (writing)



def via (m : Medium) : Facts :=
  let p : Certificate.Paper := {quiet.paper with text :=
    {quiet.paper.text with writing := {quiet.paper.text.writing with medium := m}}}
  {quiet with paper := p, methods := [writing p]}

def wire := via .electronic
def bill := paid 41

theorem replay :
    via .paper = quiet ∧ certificate wire = .accepted ∧
    Intake.left wire.sent cut = true ∧
    wire.paper.text.review = .ok (.suretyRules wire.paper.text) ∧
    Issuance.accepted (Issuance.substitute wire.paper.text) = true ∧
    Issuance.applyRule wire.paper.text true true .unknown = some true ∧
    face wire = some 80 ∧ BankPurport.scope wire = false ∧
    BankPurport.infer .presume wire = .outside ∧ BankPurport.qualify .presume wire = none ∧
    BankPurport.evaluate .presume wire bill = none ∧
    BankPurport.evaluate .presume quiet bill = some (80,79) ∧
    evaluate .electronic .presume wire bill = some (80,79) := by
  repeat' first | apply And.intro | rfl

theorem both (r : Reading) (l : Loan) :
    review .paper r quiet l = review .electronic r wire l := by
  refine same_answer r l ((issued_iff ..).mp rfl) ((issued_iff ..).mp rfl)
    rfl rfl rfl rfl ?_
  intro z
  simp only [← seen_iff]
  exact Iff.rfl

theorem common (m : Medium) (h : m ≠ .oral) :
    Issued m (via m) ∧ bill.main.units = 120 ∧
    Received bill.main (via m).asOf bill.cash 41 ∧ Linked (via m) bill ∧ Priced (via m) 80 ∧
    review m .presume (via m) bill =
      ⟨true,.accepted,true,true,.yes,.presumed,false,.unknown,some true,some true,some (80,79)⟩ ∧
    review m .requireEvidence (via m) bill =
      ⟨true,.accepted,true,true,.yes,.unresolved,false,.unknown,some true,none,none⟩ := by
  cases m with
  | oral => contradiction
  | paper | electronic =>
    exact ⟨(issued_iff ..).mp rfl,rfl,(received_iff ..).mp rfl,
      (linked_iff _ _ true).mp rfl,⟨by decide,rfl⟩,rfl,rfl⟩


theorem one_interest (m : Medium) (h : m ≠ .oral) (i : Evidence) :
    let y := {via m with creditor := i}
    y.paper.text.review = .ok (.suretyRules y.paper.text) ∧
    infer m .presume y = .presumed ∧ face y = some 80 ∧ qualify m .presume y = Issuance.interest i ∧
    evaluate m .presume y bill =
      (if i = .yes ∨ i = .unknown then some (80,79) else none) := by
  have ans := (common m h).2.2.2.2.2.1
  have ok := congrArg Answer.exposure ans
  have goal := congrArg Answer.purpose ans
  have z := change_interest (m := m) (r := .presume) (x := via m) (l := bill)
    (n := 80) (k := 79) ok i
  exact ⟨z.1,z.2.1.trans goal,z.2.2.1,z.2.2.2.1,by cases i <;> exact z.2.2.2.2⟩



def opposed (m : Medium) (pos : Nat) : Facts :=
  let x := addFinding (addFinding (via m) .undertake) .undertake
  {x with findings := x.findings ++ [⟨x.paper,3,⟨2,pos⟩,.informationOnly⟩]}

theorem one_tick (m : Medium) (h : m ≠ .oral) (r : Reading) :
    infer m r (opposed m 0) = .confirmed ∧
    evaluate m r (opposed m 0) bill = some (80,79) ∧
    issued m (opposed m 1) = true ∧ infer m r (opposed m 1) = .disputed ∧
    qualify m r (opposed m 1) = none ∧ evaluate m r (opposed m 1) bill = none ∧
    evaluate m r (opposed m 2) bill = some (80,79) := by
  cases m with
  | oral => contradiction
  | paper | electronic => repeat' first | apply And.intro | rfl

theorem limits (r : Reading) :
    let x := addFinding wire .undertake
    evaluate .electronic r x (paid 40) = some (80,80) ∧
    evaluate .electronic r x bill = some (80,79) ∧
    evaluate .electronic r x (paid 42) = some (80,78) ∧
    evaluate .electronic r x (paid 120) = some (80,0) ∧
    evaluate .electronic r x {loan with cash :=
      [{pay 41 with what := {(pay 41).what with recipient := 3}}]} = some (80,80) ∧
    evaluate .electronic r x {bill with due := ⟨8,2⟩} = none ∧
    evaluate .electronic r x {bill with main := {debt with creditor := 4}} = none := by
  repeat' first | apply And.intro | rfl

def explicitWire := addFinding wire .undertake



def borrowed := {explicitWire with methods := quiet.methods}

theorem wrong_form (r : Reading) :
    evaluate .electronic r explicitWire bill = some (80,79) ∧
    seen borrowed .undertake = true ∧ refers borrowed = true ∧
    certificate borrowed = .noMethod ∧ qualify .electronic r borrowed = none ∧
    evaluate .electronic r borrowed bill = none ∧
    certificate explicitWire = .accepted ∧
    matchesIssue .paper explicitWire = false ∧
    evaluate .paper r explicitWire bill = none ∧
    evaluate .electronic r (addFinding quiet .undertake) bill = none ∧
    certificate (via .oral) = .oral ∧
    evaluate .oral r (addFinding (via .oral) .undertake) bill = none := by
  repeat' first | apply And.intro | rfl



def changed : Facts :=
  let p : Certificate.Paper := {wire.paper with text := {wire.paper.text with quantity := some (.fixed 81)}}
  addFinding {wire with paper := p, methods := [writing p]} .undertake

theorem substitution (r : Reading) :
    certificate changed = .accepted ∧ face changed = some 81 ∧
    seen changed .undertake = true ∧ Intake.left changed.sent changed.asOf = true ∧
    matchesIssue .electronic changed = false ∧ qualify .electronic r changed = none ∧
    evaluate .electronic r changed bill = none ∧
    evaluate .electronic r {explicitWire with sent := {g80 with step := Sent.send .prepared 2}} bill = none ∧
    evaluate .electronic r {explicitWire with asOf := ⟨2,0⟩} bill = none := by
  repeat' first | apply And.intro | rfl



def withText (t : Document Key Person) : Facts :=
  let p : Certificate.Paper := {wire.paper with text := t}
  addFinding {wire with paper := p, methods := [writing p]} .undertake

theorem bad_data (r : Reading) :
    let t := wire.paper.text
    let anon := withText {t with writing := {t.writing with authenticatedIssuer := none}}
    let faint := withText {t with writing := {t.writing with reliableTerms := false}}
    let bank := withText {t with issuerKind := .bank}
    certificate anon = .unconfirmed ∧ certificate faint = .unreadable ∧
    evaluate .electronic r anon bill = none ∧ evaluate .electronic r faint bill = none ∧
    matchesIssue .electronic bank = true ∧ refers bank = false ∧
    qualify .electronic r bank = none ∧ evaluate .electronic r bank bill = none := by
  repeat' first | apply And.intro | rfl



def against (p : Certificate.Paper) : Facts :=
  {explicitWire with findings := ⟨p,3,⟨2,1⟩,.noIntent⟩ :: explicitWire.findings}

theorem foreign_finding (r : Reading) :
    seen (against quiet.paper) .noIntent = false ∧
    evaluate .electronic r (against quiet.paper) bill = some (80,79) ∧
    seen (against wire.paper) .noIntent = true ∧
    infer .electronic r (against wire.paper) = .disputed ∧
    evaluate .electronic r (against wire.paper) bill = none := by
  repeat' first | apply And.intro | rfl

theorem conflict_sources (r : Reading) :
    let badForm := {explicitWire with inventory := .conflict}
    let badWill := {explicitWire with free := .conflict}
    let badInterest := {explicitWire with creditor := .conflict}
    certificate badForm = .contradictory ∧ issued .electronic badForm = false ∧
    certificate badWill = .accepted ∧ issued .electronic badWill = true ∧
    infer .electronic r badWill = .outside ∧
    infer .electronic r badInterest = .confirmed ∧ qualify .electronic r badInterest = none ∧
    evaluate .electronic r badForm bill = none ∧ evaluate .electronic r badWill bill = none ∧
    evaluate .electronic r badInterest bill = none ∧
    qualify .electronic r {explicitWire with free := .no} = none ∧
    qualify .electronic r {explicitWire with free := .unknown} = none := by
  repeat' first | apply And.intro | rfl



theorem counterexample (r : Reading) :
    ∃ x : Facts, InScope .electronic x ∧ x.creditor = .yes ∧ ¬ Supports x ∧ ¬ Rebuts x ∧
      evaluate .electronic .presume x bill = some (80,79) ∧
      let y := addFinding x .informationOnly
      InScope .electronic y ∧ y.paper.text.review = .ok (.suretyRules y.paper.text) ∧
      infer .electronic r y = .rebutted ∧ qualify .electronic r y = some false ∧
      evaluate .electronic r y bill = none := by
  refine ⟨{wire with creditor := .yes}, (scope_iff ..).mp rfl,rfl,?_,?_,rfl,
    (scope_iff ..).mp rfl,rfl,rfl,rfl,rfl⟩ <;> simp [Supports,Rebuts,Seen,wire,via,quiet,BankPurport.Tests.facts]

theorem reservation (r : Reading) :
    let y := addFinding wire .independentOnly
    infer .electronic r y = .confirmed ∧ qualify .electronic r y = none ∧
    evaluate .electronic r y bill = none ∧
    infer .electronic .requireEvidence (addFinding wire .forFee) = .unresolved ∧
    reconstructed .separate wire.paper.text ⟨true,true,true,false⟩ = false ∧
    reconstructed .separate wire.paper.text ⟨true,true,true,true⟩ = true := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.BankPurport.Form.Trial
