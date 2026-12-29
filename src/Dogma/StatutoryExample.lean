import Dogma.StatutoryDebtTests



set_option autoImplicit false
namespace Dogma.ByLaw.Sole
open Obligations.StatutoryDebt
open Assumption.Defence (Time)
abbrev File := Case Key Person Nat
structure Record where
  input : File
  heir : Person
  value : Option Nat
  accepted : Time
  cut : Time
  seen : Time

def Qualified (x : Record) :=
  let c := x.input
  c.ground=.inheritance (.decided true c.ref.occurred) (.decided true c.ref.occurred)
    (.decided true x.accepted) [⟨x.heir,.decided true x.accepted,x.value⟩] ∧ c.consent=.ordinary ∧
  (c.ref.debt=c.debt.claim.id ∧ c.ref.contract=c.debt.contract ∧
    c.ref.predecessor=c.debt.claim.debtor ∧ c.ref.creditor=c.debt.claim.creditor) ∧
  (c.ref.creditor≠c.ref.predecessor ∧ x.heir≠c.ref.creditor ∧ x.heir≠c.ref.predecessor) ∧
  (x.cut.before c.debt.time=false ∧ x.seen.before x.cut=false ∧
    c.ref.occurred.before c.debt.time=false ∧
    (!c.debt.includeOpening && c.ref.occurred==c.debt.time)=false ∧
    c.establishedThrough.before x.seen=false ∧ c.debt.through.before x.cut=false) ∧
  (x.accepted.before c.ref.occurred=false ∧ x.seen.before x.accepted=false ∧
    x.seen.before c.ref.occurred=false)

def observe (x : Record) (votes : List (Assent Key Person)) :=
  {x.input with assents:=votes}.atTime x.cut x.seen
def later (x : Record) : Obligations.StatutoryDebt.Outcome Person := ⟨.passed,[⟨x.heir,.estate x.value⟩],some x.input.ref.occurred⟩
def former (x : Record) : Obligations.StatutoryDebt.Outcome Person :=
  ⟨.original,[⟨x.input.ref.predecessor,.unlimited⟩],none⟩

theorem status (x vs) (ok : Qualified x) :
    (observe x vs=.ok (later x) ↔ x.cut.before x.input.ref.occurred=false) ∧
    (observe x vs=.ok (former x) ↔ x.cut.before x.input.ref.occurred=true) := by
  obtain ⟨h,g,s,d,t,p⟩ := ok
  unfold observe
  rw [Case.ordinaryIgnoresAssents x.input g vs,
    Case.singleHeir x.input x.heir x.value x.accepted x.cut x.seen h g s d t p]
  cases x.cut.before x.input.ref.occurred <;> simp [later,former]

theorem unique (x vs a) (ok : Qualified x) (h : observe x vs=.ok a) :
    a=later x ∨ a=former x := by
  cases u : x.cut.before x.input.ref.occurred with
  | false => exact .inl (Except.ok.inj (h.symm.trans ((status x vs ok).1.mpr u)))
  | true => exact .inr (Except.ok.inj (h.symm.trans ((status x vs ok).2.mpr u)))

namespace Example
open ByLaw.Tests (day test record yes no estate)
def inherited :=
  record (.inheritance (.decided true (day 2)) (.decided true (day 2)) yes [⟨7,yes,some 70⟩])
def x : Record := ⟨inherited,7,some 70,day 3,day 2,day 6⟩

theorem instanceOK : Qualified x := by
  repeat' first | apply And.intro | rfl | decide

theorem dates :
    observe x []=.ok (later x) ∧
    observe {x with cut:=⟨1,9⟩} []=.ok (former x) ∧
    observe {x with seen:=day 2} []=.error .evidence ∧
    test (record (.inheritance yes no yes [⟨7,yes,some 70⟩]))=.ok (.personalDutyEnded,[],some (day 2)) ∧
    estate 6 70 20 10=some [90,50,40,1] ∧
    test (record (.reorganization .conversion yes .unresolved))=.ok (.sameEntity,[6],none) ∧
    test (record (.reorganization .merger yes (.single 7)))=.ok (.passed,[7],some (day 2)) ∧
    test (record (.reorganization .division yes .unresolved))=.error .identifySuccessor := by
  repeat' first | apply And.intro | rfl
end Example
end Dogma.ByLaw.Sole
