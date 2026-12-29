import Dogma.TreasuryPresumed




set_option autoImplicit false
namespace Dogma.Edict.Treasury.Public
open Revival
open Redress.Delay (openAt)

structure Case where
  g : Order
  contract : Bond
  due : Moment
  ways : List Way
  motives : List Trigger
  shipped : List (Item Shipment)
  position : Nat
  victim : Person
  defendant : Person
  kind : Head
  loss : Redress.Loss
  deriving Repr, DecidableEq

def fromClaim (a : Claim) : Case :=
  ⟨orderOf a,a.caseFile.debt,a.caseFile.due,a.caseFile.ways,a.caseFile.motives,
    a.shippedGoods,a.index,a.claimant,a.respondent,a.head,a.cost⟩

def Case.incident (a : Case) : Redress.Incident :=
  let g := a.g
  ⟨⟨g.id,g.target.deal,g.target.key,.derived g.target.key,g.fromWho.treasury,
    a.victim,.doAct,g.target.object,g.scope.hi-g.scope.lo⟩,g.starts,.forbidden⟩

theorem bridge (a : Claim) :
    (fromClaim a).incident = event a ∧
    Redress.newDuty (fromClaim a).incident (fromClaim a).loss = Record.named a := ⟨rfl,rfl⟩

inductive Extent where | applicant | parties
  deriving Repr, DecidableEq

inductive Path where
  | referral
  | decision (scope : Extent) (court : Record.Decision) (filing : Record.Petition)
  deriving Repr, DecidableEq

def hearing (a : Case) (t : Moment) (v : Extent) (d : Record.Decision) (p : Record.Petition) :=
  effective a.g t d && d.lifting.result==.invalidity && a.g.challenged &&
    p.act==a.g && p.court==d.authority && Record.separateCourt a.g p.court &&
    a.g.issued.through p.filed && p.filed.earlier d.lifting.since &&
    party a.g p.applicant && (v==.parties || a.victim==p.applicant)

def Heard (a : Case) (t : Moment) (v : Extent) (d : Record.Decision) (p : Record.Petition) :=
  Effective a.g t d ∧ d.lifting.result=.invalidity ∧ a.g.challenged=true ∧
  p.act=a.g ∧ p.court=d.authority ∧ Record.separateCourt a.g p.court=true ∧
  a.g.issued.through p.filed=true ∧ p.filed.earlier d.lifting.since=true ∧
  (p.applicant=a.g.target.debtor ∨ p.applicant=a.g.target.creditor) ∧
  (v=.parties ∨ a.victim=p.applicant)

theorem hearing_iff (a t v d p) : hearing a t v d p=true ↔ Heard a t v d p := by
  simp [hearing,Heard,effect,party,and_assoc]

theorem which (a t d p) : hearing a t .applicant d p=true ↔
    hearing a t .parties d p=true ∧ p.applicant=a.victim := by
  simp only [hearing_iff,Heard,or_true,true_or,false_or,and_true,and_assoc,
    eq_comm (a:=p.applicant) (b:=a.victim)]
  <;> simp

def Case.rows (a : Case) (t : Moment) := Trace.snapshot a.shipped a.contract.deal t

def beforeRemoval (a : Case) (t : Moment) :=
  [Effect.mk a.g.scope (ongoing .inForce .debtor a.contract a.g a.ways a.motives t)]



def ceased (a : Case) :=
  let g := a.g
  let es := a.rows g.starts
  ongoing .inForce .debtor a.contract g a.ways a.motives g.starts == .ceased &&
    acceptable a.contract a.due (beforeRemoval a) es &&
    g.scope.covers a.position && openAt (calendar a.contract a.due es) a.position g.starts

def Ended (a : Case) :=
  let g := a.g
  let es := a.rows g.starts
  PublicBar .inForce a.contract g a.ways g.starts ∧
    (¬∃ u ∈ a.motives, Responsible .debtor g u) ∧
    acceptable a.contract a.due (beforeRemoval a) es=true ∧
    g.scope.covers a.position=true ∧ openAt (calendar a.contract a.due es) a.position g.starts=true

theorem end_iff (a) : ceased a=true ↔ Ended a := by
  simp [ceased,Ended,external,and_assoc]

def path (a : Case) (t : Moment) : Path → Bool
  | .referral => ceased a
  | .decision v d p => hearing a t v d p

def Ground (a : Case) (t : Moment) : Path → Prop
  | .referral => Ended a
  | .decision v d p => Heard a t v d p

theorem path_iff (a t r) : path a t r=true ↔ Ground a t r := by
  cases r <;> simp [path,Ground,end_iff,hearing_iff]

end Dogma.Edict.Treasury.Public
