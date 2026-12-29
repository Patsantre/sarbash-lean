import Dogma.AlertInformation



set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement
open Transfer.Collateral (Case titleOf)

inductive View where | byDefect (r : Consequence) | byRequest
  deriving DecidableEq, Repr
structure Pact where
  principal : Bond
  undertaking : Key
  debtor : Person
  surety : Person
  agreed : Moment
  effective : Evidence
  exceptFor : List Key
  retain : Bool
  deriving DecidableEq, Repr

def addresses (b : Case) (f : File) (p : Pact) :=
  p.principal==b.payment.primary.b && p.undertaking==b.payment.i.id &&
  p.debtor==b.payment.i.debtor && p.surety==b.payment.i.surety &&
  p.agreed.earlier f.p.called && p.effective==.yes

def accepted (b : Case) (f : File) (p : Option Pact) :=
  !f.agreement && p.all (addresses b f) && EventKeys.distinct (f.issues.map Defect.id) &&
    EventKeys.distinct (f.proof.map Paper.id)

def governing (f : File) (p : Option Pact) :=
  match p with
  | none => f
  | some x => {f with agreement:=x.retain,issues:=f.issues.filter fun d => decide (d.id∉x.exceptFor)}

def needs (w : Basis) (f : File) := f.issues.filter (due w f)
def pending (w : Basis) (f : File) :=
  (needs w f).filter (fun d => !(returned f d.available d.id f.told))

theorem agreement (b f p) :
    addresses b f p=true ↔ p.principal=b.payment.primary.b ∧ p.undertaking=b.payment.i.id ∧
      p.debtor=b.payment.i.debtor ∧ p.surety=b.payment.i.surety ∧
      p.agreed.earlier f.p.called=true ∧ p.effective=.yes := by
  simp [addresses,and_assoc]

theorem obliged (w f p d) :
    d∈needs w (governing f (some p)) ↔
      due w f d=true ∧ d.id∉p.exceptFor := by
  simp [governing,needs,due,List.mem_filter,and_assoc,and_left_comm,and_comm]

def excludedBy (w : Basis) (v : View) (f : File) (d : Defect) :=
  match v with
  | .byDefect r => lost .objection w r f d true
  | .byRequest => Demand.excludes w f d

def sheets (w : Basis) (v : View) (f : File) :=
  f.proof.filter fun g => match v with
  | .byRequest => Demand.owes w f g
  | .byDefect _ => (needs w f).any fun d => needed .objection f d g

structure Report where
  mustTell : List Defect
  notTold : List Defect
  mustSend : List Paper
  notSent : List Paper
  lostIssues : List Defect
  deriving DecidableEq, Repr

def report (w : Basis) (v : View) (f : File) : Report :=
  let papers := sheets w v f
  ⟨needs w f,pending w f,papers,papers.filter (fun p => !(returned f p.available p.id f.sent)),
    f.issues.filter (excludedBy w v f)⟩

def offer (b : Case) (f : File) (p : Option Pact) (w : Basis) (v : View) (q : Bond) :=
  let x := governing f p
  (titleOf b).bind fun z =>
    if accepted b f p && distinctFile x b.payment && matchesDebt (atPayment x) b.payment z q then
      some (report w v (atPayment x))
    else none

theorem issued (b f p w v q a) :
    offer b f p w v q=some a ↔
      accepted b f p=true ∧ distinctFile (governing f p) b.payment=true ∧
      (∃ z, titleOf b=some z ∧ matchesDebt (atPayment (governing f p)) b.payment z q=true) ∧
      report w v (atPayment (governing f p))=a := by
  cases h : titleOf b <;> simp [offer,h,Option.bind,and_assoc]

theorem survive (w v f) (h : f.agreement=true) : (report w v f).lostIssues=[] := by
  have empty (ds : List Defect) : ds.filter (excludedBy w v f)=[] := by
    induction ds with
    | nil => rfl
    | cons d ds ih => cases v <;> simp [List.filter,excludedBy,Demand.excludes,lost,h,ih]
  exact empty f.issues

theorem evidence (w v f g) :
    g∈(report w v f).notSent ↔ returned f g.available g.id f.sent=false ∧
      ((v=.byRequest ∧ Demand.owes w f g=true) ∨
       ((∃ r, v=.byDefect r) ∧ g∈f.proof ∧
         ∃ d∈needs w f, needed .objection f d g=true)) := by
  cases v with
  | byDefect r => simp [report,sheets,List.mem_filter,List.any_eq_true,and_assoc,and_left_comm,and_comm]
  | byRequest =>
    simp [report,sheets,List.mem_filter]
    have j (h : Demand.owes w f g=true) := ((Demand.owes_iff ..).mp h).2.1
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨j h.2,h.2⟩,h.1⟩⟩
end Dogma.Personal.Alert.Arrangement
