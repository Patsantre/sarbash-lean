import Dogma.GuaranteeIssuance
import Dogma.GuaranteeDuration



set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 16000
namespace Dogma.Guarantee.Issuance.Sole
open Obligations.IndependentGuarantee
open Certificate (Attestation Paper Verified)
structure File where
  paper : Paper
  step : Intake.Dispatch
  methods : List Attestation
  known : Evidence
  day : Moment
  will : Bool
  purpose : Bool
  interest : Evidence

def doc (x : File) := x.paper.text
def setUp (x : File) :=
  Certificate.examine x.paper x.step.text.parties.guarantor x.methods x.known==.accepted &&
    x.paper.earliest==x.step.since &&
    substitute (doc x)==Intake.original x.step &&
    !Intake.Duration.backwards (doc x) && Intake.left x.step x.day

def Authentic (x : File) :=
  Verified x.paper x.step.text.parties.guarantor x.methods x.known ∧
  x.paper.earliest=x.step.since ∧ substitute (doc x)=Intake.original x.step ∧
  Intake.Duration.backwards (doc x)=false ∧ Intake.Left x.step x.day

theorem setup_iff (x) : setUp x=true ↔ Authentic x := by
  simp [setUp,Authentic,Certificate.verified_iff,Intake.left_iff,and_assoc]

def history (x : File) := Intake.chronology x.step silent x.day



def nominal (x : File) : Option Nat :=
  if setUp x && applyRule (doc x) x.will x.purpose x.interest==some true then
    match Intake.inspect (substitute (doc x)) (history x) x.day with
    | .nominal n => if n>0 then some n else none
    | _ => none
  else none

def Possible (x : File) (n : Nat) :=
  Authentic x ∧ (doc x).issuerKind=.other ∧ Complete (doc x) ∧
  x.will=true ∧ x.purpose=true ∧ (x.interest=.yes ∨ x.interest=.unknown) ∧ 0<n ∧
  ∃ z, (substitute (doc x)).review=.ok (.independent z) ∧
    ∃ w, (history x).windowAt z (.atMoment ⟨x.day.day,x.day.pos⟩)=.ok (some w) ∧
      w.first≤x.day.day ∧ x.day.day≤w.last ∧ z.issued≤x.day.day ∧
      Settlement.Calculates (history x).observed x.day.day z.quantity n

theorem eligible (x n) : nominal x=some n ↔ Possible x n := by
  have a (v : Intake.Result) :
      (match v with
      | .nominal k => if k>0 then some k else none
      | _ => none)=some n ↔ 0<n ∧ v=.nominal n := by
    cases v <;> simp
    rintro rfl; rfl
  simp only [nominal,Possible,←Intake.documented]
  split
  · rename_i h
    have g := (Bool.and_eq_true ..).mp h
    rw [a]
    have j := (issued_iff ..).mp (eq_of_beq g.2)
    simp [(setup_iff ..).mp g.1,j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2]
  · rename_i h
    exact iff_of_false (by simp) (fun ⟨v,i,j,k,l,p,_⟩ => h
      ((Bool.and_eq_true ..).mpr ⟨(setup_iff ..).mpr v,(beq_iff_eq ..).mpr ((issued_iff ..).mpr ⟨i,j,k,l,p⟩)⟩))

theorem refers (x n) (h : nominal x=some n) :
    (doc x).review=.ok (.suretyRules (doc x)) := by
  have w := ((eligible ..).mp h).2.1
  exact direct _ w

theorem excludes (x n) (h : nominal x=some n) (a z : Nat)
    (d : (doc x).issueDate=some a)
    (u : ∃ r, (doc x).validity=some ⟨r,.dated z⟩) : a≤z := by
  have w := ((eligible ..).mp h).1.2.2.2.1
  obtain ⟨r,k⟩ := u
  simpa [Intake.Duration.backwards,d,k] using w
end Dogma.Guarantee.Issuance.Sole
