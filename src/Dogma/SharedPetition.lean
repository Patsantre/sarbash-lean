import Dogma.Lenity
import Dogma.MixedBasis





set_option autoImplicit false
namespace Dogma.Forfeit.SharedPetition
open Redress


open Shared.Division.Basis (Reading)

structure File where
  history : History
  choice : Choice
  count : Nat
  docket : Key
  fine : Key
  incident : Incident
  noted : Moment
  acts : Shared.Facts

  creditorDegree : Option Fault.Degree := none

def row (x : File) := x.history.day x.incident.event.day
def debtorResult (x : File) :=
  Fault.resolve x.history.view x.history.strength (row x).file x.history.observe

def atRisk (x : File) :=
  Fault.standard x.history.view (row x).file.facts (row x).file.breach.event == Fault.Standard.risk

def charged (v : Reading) (x : File) :=
  Fault.liable (debtorResult x) == Evidence.yes &&
    (v == Reading.presumption || atRisk x || debtorResult x == Fault.Result.culpable)

def Attributed (v : Reading) (x : File) :=
  Fault.liable (debtorResult x) = .yes ∧
    (v = .presumption ∨ atRisk x = true ∨ debtorResult x = .culpable)

theorem charged_iff (v x) : charged v x = true ↔ Attributed v x := by
  simp [charged,Attributed,or_assoc]



def credit (x : File) :=
  x.acts.blame.meet (if x.creditorDegree.isSome then .yes else .unknown)

def mixed (x : File) :=
  Evidence.conclude (credit x).options (Shared.joint x.acts)

theorem variants (x b) : (mixed x).allows b = true ↔
    ∃ c, (credit x).allows c = true ∧
      (x.acts.debtorCaused && x.acts.creditorCaused && c) = b := by
  simp only [mixed,Evidence.conclude_iff,Evidence.option_iff,Shared.joint]

def Contribution (x : File) :=
  x.acts.debtorCaused = true ∧ x.acts.creditorCaused = true ∧
    (x.acts.blame = .yes ∨ (x.acts.blame = .unknown ∧ ∃ g, x.creditorDegree = some g))

theorem credit_iff (x) : credit x = .yes ↔
    x.acts.blame = .yes ∨ (x.acts.blame = .unknown ∧ ∃ g, x.creditorDegree = some g) := by
  cases h : x.creditorDegree <;> cases k : x.acts.blame <;> simp [credit,h,k,Evidence.meet]

theorem mixed_iff (x) : mixed x = .yes ↔ Contribution x := by
  unfold Contribution
  rw [← credit_iff]
  unfold mixed Shared.joint
  cases credit x <;> cases x.acts.debtorCaused <;> cases x.acts.creditorCaused <;> decide



def accrued (x : File) := bill x.history x.choice x.count

def inScope (v : Reading) (x : File) :=
  let i := x.incident
  let h := x.history
  let d := i.event.day
  (row x).file.breach == i && (Shared.Division.violation i).suitable &&
    i.debt.debtor != i.debt.creditor && x.fine != i.debt.key &&
    i.event.through x.noted && x.noted.through h.observe &&
    decide (h.start ≤ d ∧ d < h.start + x.count) && x.choice d &&
    applies h.title (row x) h.observe && charged v x &&

    decide (0 < h.title.chosen.tariff.scaledAt (row x).base) &&
    (accrued x).any (fun a => decide (0 < a))

def Scope (v : Reading) (x : File) :=
  let i := x.incident
  let h := x.history
  let d := i.event.day
  (row x).file.breach = i ∧
    ((i.debt.conduct = .doAct ∧ (i.kind = .missing ∨ i.kind = .defective)) ∨
      (i.debt.conduct = .abstain ∧ i.kind = .forbidden)) ∧
    i.debt.debtor ≠ i.debt.creditor ∧ x.fine ≠ i.debt.key ∧
    i.event.through x.noted = true ∧ x.noted.through h.observe = true ∧
    h.start ≤ d ∧ d < h.start + x.count ∧ x.choice d = true ∧
    Covered h.title (row x) h.observe ∧ Attributed v x ∧
    0 < h.title.chosen.tariff.scaledAt (row x).base ∧
    Matches h x.choice x.count ∧ 0 < due h.title.chosen.tariff (totals h x.choice x.count)

theorem accrual_iff (x) :
    (accrued x).any (fun a => decide (0 < a)) = true ↔
      Matches x.history x.choice x.count ∧
      0 < due x.history.title.chosen.tariff (totals x.history x.choice x.count) := by
  unfold accrued bill
  cases k : good x.history x.choice x.count <;> simp [← good_iff,k,Option.any]

theorem scope_iff (v x) : inScope v x = true ↔ Scope v x := by
  simp [Scope,inScope,Injury.Selection.suitable_iff,Shared.Division.violation,
    applies_iff,charged_iff,accrual_iff,and_assoc]




def mayAsk404 (v : Reading) (x : File) (applicant : Person) :=
  applicant == x.incident.debt.debtor && inScope v x && mixed x == .yes

theorem mayAsk404_iff (v x p) : mayAsk404 v x p = true ↔
    p = x.incident.debt.debtor ∧ Scope v x ∧ Contribution x := by
  simp [mayAsk404,scope_iff,mixed_iff,and_assoc]



theorem differentBills (v x y) (sx : Scope v x) (sy : Scope v y)
    (same : Contribution x ↔ Contribution y) :
    mayAsk404 v x x.incident.debt.debtor = true ↔
      mayAsk404 v y y.incident.debt.debtor = true := by
  simp [mayAsk404_iff,sx,sy,same]

theorem creditorExcluded (v x) :
    mayAsk404 v x x.incident.debt.creditor = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨eq,s,_⟩ := (mayAsk404_iff ..).mp h
  exact s.2.2.1 eq.symm



def matter (x : File) (amount : Nat) : Court.Matter :=
  let f := (row x).file.facts
  let b := x.incident.debt
  ⟨x.docket,x.fine,b.debtor,b.creditor,x.history.title.chosen.origin,
    f.businessPerson,f.inBusiness,amount⟩

def compare (v : Reading) (x : File) (p : Person)
    (r : Court.Reading) (a : Nat) (e : Court.Proofs) :=
  (mayAsk404 v x p, Court.power r (matter x a) e)

theorem independent (v x p r a e r' a' e') :
    (compare v x p r a e).1 = (compare v x p r' a' e').1 := rfl



theorem proportionate_iff (v x p r a e)
    (same : Court.sameMatter (matter x a) e = true)
    (fair : Fault.visible e.obvious e.heard = .no) :
    compare v x p r a e = (true,false) ↔
      p = x.incident.debt.debtor ∧ Scope v x ∧ Contribution x := by
  have h : Court.power r (matter x a) e = false := by
    simp [Court.power,same,fair]
  simp [compare,h,mayAsk404_iff]

theorem noRateCut (r x a e n) (fair : Fault.visible e.obvious e.heard = .no) :
    Court.accepted r .preserve (matter x a) e n = true ↔ n = a := by
  rw [Court.result]
  simp [Court.Can,fair,matter]

end Dogma.Forfeit.SharedPetition
