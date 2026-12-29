import Dogma.GuaranteeFiling


set_option autoImplicit false
namespace Dogma.Guarantee.Call
open Obligations.IndependentGuarantee Presentation
abbrev Time := Obligations.Surety.Moment

def By (p : Rule) (last : Nat) (t : Time) :=
  t.day < last ∨ (t.day=last ∧ ∀ n, p.lastOrdinal=some n → t.withinDay ≤ n)
theorem by_iff (p : Rule) (last t) : p.withinDeadline last t=true ↔ By p last t := by
  cases h : p.lastOrdinal <;> simp [By,Policy.withinDeadline,h,Option.all]

def chosen (p : Rule) (sent got : Time) := if p.deadline=.receipt then got else sent
def assess (p : Rule) (last : Nat) (sent got : Time) :=
  match (Times.mk sent (.atTime got)).filed p.deadline with
  | .atTime t => p.atFiling last t (.atTime got)
  | _ => Assessment.notSent

theorem date_iff (p last s t u v) :
    assess p last s t = .complete u v ↔
    By p last (chosen p s t) ∧ chosen p s t=u ∧ t=v := by
  rw [← by_iff]
  cases a : p.deadline <;> simp [assess,chosen,a,Times.filed,Policy.atFiling,and_assoc] <;>
    split <;> simp_all

def book (p : Rule) (last : Nat) (f : Request) (seen : Nat) := do
  let g := Match.doc .prohibited
  let g := {g with presentation:=p,validity:={g.validity with expiry:=.dated last}}
  let c : Case Key Person := {sentOn:=some 2}
  let w := Commencement.When.endOfDay seen
  let r ← (f.inspect p w).mapError Issue.presentation
  g.assessPresentation c f r w

def arrive (d i : Nat) := {file with main:={sheet with delivery:=.received ⟨d,i⟩}}
def receive : Rule := {deadline:=.receipt}
def stop : Rule := {receive with lastOrdinal:=some 2}
theorem before_after :
    book {} 10 file 11=.ok (.complete ⟨9,1⟩ ⟨11,1⟩) ∧
    book receive 10 file 11=.ok .outsidePeriod ∧
    book {} 10 file 9=.ok (.inTransit (some ⟨9,1⟩)) ∧
    book receive 10 file 9=.ok (.inTransit none) ∧
    book stop 10 (arrive 10 1) 11=.ok (.complete ⟨10,1⟩ ⟨10,1⟩) ∧
    book stop 10 (arrive 10 2) 11=.ok (.complete ⟨10,2⟩ ⟨10,2⟩) ∧
    book stop 10 (arrive 10 3) 11=.ok .outsidePeriod ∧
    book receive 10 (arrive 10 3) 11=.ok (.complete ⟨10,3⟩ ⟨10,3⟩) ∧
    book {} 10 {file with main:={sheet with fromParty:=7}} 11=.ok (.defective .wrongParties) ∧
    book {} 10 {file with main:={sheet with toParty:=7}} 11=.ok (.defective .wrongParties) ∧
    book {} 10 {file with main:={sheet with guarantee:=9}} 11=.ok (.defective .differentInstrument) := by
  repeat' first | apply And.intro | rfl

def priorDate (s pos b r : Nat) :=
  let p : Rule := {deadline:=if r=1 then .receipt else .dispatch,lastOrdinal:=if b=1 then some 2 else none}
  let t : Time := ⟨s,pos⟩
  let u := chosen p t ⟨16,4⟩
  let amt := match assess p 15 t ⟨16,4⟩ with | .complete .. => 400 | _ => 0
  [u.day,(p.withinDeadline 15 u).toNat,amt]
end Dogma.Guarantee.Call
