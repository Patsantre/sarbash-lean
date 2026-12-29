import Dogma.Entitlement
import IntegratedBoundary
import IntegratedFlow
import IntegratedTests



set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Dogma.Pilot
open Life Life.Ledger Mixed Revision Revision.Integrated
open Revision.Integrated.Tests Revision.Comparison
open Dogma.Repeat

def dossier (told knows : Option Bool) (ground : Option Bool := some true) : Request :=
  let s := personal none
  {s with base := {s.base with
    awareness := fun _ => some ⟨4,4,⟨told,knows⟩⟩
    facts := {s.base.facts with grounds := fun _ => some ⟨4,4,{refund := ground}⟩}}}

def quiet : Supplement := ⟨3,4,.absent,.absent,.yes,false⟩
def mailed : Supplement := {quiet with dispatch := .made ⟨3,4⟩ .yes}
def delivered : Supplement := {mailed with delivery := .made ⟨4,2⟩ .yes}
def ignorant := dossier (some false) (some false)
def knows := dossier (some false) (some true)
def letter : Reading := ⟨.delivery,.literal⟩
def context : Reading := ⟨.delivery,.unaware⟩
def cause : Reading := ⟨.delivery,.causal⟩

def preview (s : Request) (extra : Supplement) (r : Reading) :=
  ((inspect s strict extra r).toOption.bind Except.toOption)

def check (s : Request) (extra : Supplement) (r : Reading) :=
  (preview s extra r).map fun v => Dogma.Evidence.conclude v.possible Rights.regress

theorem M1798 :
    (preview ignorant quiet context).map Observation.possible = some [⟨true,true⟩] ∧
    check ignorant quiet letter = some .yes ∧
    check knows quiet letter = some .yes ∧
    check knows quiet context = some .no ∧
    check (dossier (some false) none) quiet context = some .unknown ∧
    check (dossier (some false) none (some false)) quiet letter = some .no ∧
    check (dossier (some false) (some false) none) quiet letter = some .unknown ∧
    check (dossier (some true) (some false)) delivered letter = some .no ∧
    check ignorant delivered letter = some .conflict ∧
    check ignorant mailed letter = some .yes ∧
    check ignorant mailed ⟨.dispatch,.literal⟩ = some .no ∧
    check ignorant {quiet with avertible := .no} context = some .yes ∧
    check ignorant {quiet with avertible := .no} cause = some .no ∧
    check ignorant {quiet with avertible := .unknown} cause = some .unknown := by
  repeat' first | apply And.intro | rfl

def throughThree : Request :=
  let b := ignorant.base.story
  {ignorant with base := {ignorant.base with story :=
    {b with raw := {b.raw with asOf := 3}, through := some 3}}}

theorem duty_without_repeat :
    (Integrated.evaluate throughThree strict).toOption.map (fun z => (duty z 3, duty z 4)) =
      some (some ⟨⟨3,7,3,3,.paid 2 1 2 1⟩,2,4⟩, none) ∧
    (inspect throughThree strict quiet context).toOption = some (.error .notRepeat) ∧
    (inspect ignorant strict {quiet with discharge := 4} context).toOption =
      some (.error .noDischarge) := by
  repeat' first | apply And.intro | rfl



theorem loss_of_causation :
    ¬ ∃ answer : Request → Option Dogma.Evidence,
      ∀ s x, answer s = check s {quiet with avertible := x} cause := by
  rintro ⟨a,h⟩
  have h1 : a ignorant = some .yes := h ignorant .yes
  have h2 : a ignorant = some .no := h ignorant .no
  cases h1.symm.trans h2

def two (received : Nat) : Request :=
  request (pair "B1239d" 2 received (some (file 2)) (pos := 6))

def stated (s : Request) (denial : Bool) :=
  (preview s {quiet with noDemand := denial} context).map fun v => v.episode.act

theorem nonfiling :
    stated ignorant false = some .unknown ∧ stated ignorant true = some .no ∧
    stated (two 0) false = some .yes ∧ stated (two 0) true = some .conflict := by
  repeat' first | apply And.intro | rfl

def series (received : Nat) :=
  (preview (two received) quiet context).map fun v =>
    (v.episode.claim.limit, v.actual.paid, v.dueToSurety, v.state.dueToDebtor,
     [v.state.atFiling, v.state.atReceipt, v.first, v.proportional, v.full])

def attempt (m : Nat) (n : Nat) : Request :=
  {two m with payouts := [{back with order := 7, amount := n}]}

theorem M1810 :
    series 0 = some (2,0,some 2,none,[.accrued 2 1 2,.pending,.pending,.pending,.pending]) ∧
    series 1 = some (2,1,some 1,none,[.accrued 2 1 2,.partialReceipt 1 2,.accrued 2 1 2,
      .accrued 2 1 1,.pending]) ∧
    series 2 = some (2,2,some 0,some 2,[.accrued 2 1 2,.accrued 2 1 2,.accrued 2 1 2,
      .accrued 2 1 2,.accrued 2 1 2]) ∧
    run (attempt 0 1) = .error (.history (.payment ⟨6,4,.noReceipt⟩)) ∧
    run (attempt 1 1) = .error (.history (.payment ⟨6,4,.incomplete 2 1⟩)) ∧
    (Integrated.evaluate (attempt 2 1) strict).toOption.map
      (fun z => (z.query 4).balance.dueToDebtor) = some (some 1) ∧
    (Integrated.evaluate (attempt 2 2) strict).toOption.map
      (fun z => (z.query 4).balance.dueToDebtor) = some (some 0) ∧
    run (attempt 2 3) = .error (.history (.payment ⟨6,4,.aboveLimit 2⟩)) := by
  repeat' first | apply And.intro | rfl


def readEffect (n : Nat) (r : FilingReview.Reading) :=
  (Integrated.evaluate (two n) strict).toOption.map fun z =>
    (z.query 4).regress.effect .checkBalance r

def signature (r : FilingReview.Reading) := (readEffect 0 r, readEffect 1 r)

theorem distinguish (a b : FilingReview.Reading) :
    signature a = signature b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem convergence (a b : FilingReview.Reading) :
    readEffect 2 a = readEffect 2 b := by
  cases a <;> cases b <;> rfl



theorem need_two (v : FilingReview.Report) (c : Claim) (t : E.Enforcement)
    (h : v.regress.finding = .title c t)
    (full : v.fullFiling .checkBalance c.limit = true) :
    ∃ a b, a ≠ b ∧ v.effect .checkBalance a = v.effect .checkBalance b := by
  by_cases z : v.received = 0
  · exact ⟨.firstReceipt,.proportional,by decide,by simp [FilingReview.Report.effect,h,z]⟩
  · exact ⟨.firstReceipt,.filing1239,by decide,by simp [FilingReview.Report.effect,h,z,full]⟩

end Dogma.Pilot
