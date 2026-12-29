import Dogma.InsurerRecipient
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee
open Liability
open Dogma.One.Injury.Title

def elsewhere (i : Dossier) (ns : List Finding) (t : Moment) (x : Tranche) :=
  let b := i.contract
  let e := x.receipt
  let a := e.what
  x.event==i.event.uid && e.deal==b.deal && a.forKey==b.key && a.giver==b.debtor &&
  a.recipient != b.debtor && a.recipient != b.creditor && a.object==b.object &&
  decide (0<a.units) && i.event.time.through e.time && e.time.through x.known &&
  exclusion b.creditor ns t x

def Outside (i : Dossier) (ns : List Finding) (t : Moment) (x : Tranche) :=
  let b := i.contract
  let e := x.receipt
  let a := e.what
  x.event=i.event.uid ∧ e.deal=b.deal ∧ a.forKey=b.key ∧ a.giver=b.debtor ∧
  a.recipient≠b.debtor ∧ a.recipient≠b.creditor ∧ a.object=b.object ∧
  0<a.units ∧ i.event.time.through e.time=true ∧ e.time.through x.known=true ∧
  Excluded b.creditor ns t x

theorem elsewhere_iff (i ns t x) : elsewhere i ns t x=true ↔ Outside i ns t x := by
  simp only [elsewhere,Outside,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,exclusion_iff,and_assoc]

def side (i : Dossier) (u : Moment) :=
  others i.contract.creditor (seen i.disbursements u)

def unresolved (i : Dossier) (ns : List Finding) (u t : Moment) :=
  (side i u).filter fun x => !elsewhere i ns t x

theorem unresolved_iff (i ns u t x) :
    x∈unresolved i ns u t ↔ x∈i.disbursements ∧ x.receipt.time.through u=true ∧
      x.receipt.what.recipient≠i.contract.creditor ∧ ¬Outside i ns t x := by
  simp only [unresolved,side,List.mem_filter,others_iff,seen_iff,Bool.not_eq_true',
    ←Bool.not_eq_true,elsewhere_iff,and_assoc]

def review (i : Dossier) (ns : List Finding) (u t : Moment) :=
  let xs := seen i.disbursements u
  chronological (times xs) && Many.distinct (codes xs) && (side i u).all (elsewhere i ns t)

def Audited (i : Dossier) (ns : List Finding) (u t : Moment) :=
  let xs := seen i.disbursements u
  Ordered (times xs) ∧ Many.Distinct (codes xs) ∧ ∀ x∈side i u, Outside i ns t x

theorem audited_iff (i ns u t) : review i ns u t=true ↔ Audited i ns u t := by
  simp only [review,Audited,chronological_iff,Many.distinct_iff,Bool.and_eq_true,
    List.all_eq_true,elsewhere_iff,and_assoc]

def direct (i : Dossier) := keep i.contract.creditor i.disbursements

def calculated (i : Dossier) (s : Certificate) (ns : List Finding) (u t : Moment) :=
  if review i ns u t then
    match (Damage.report i s u).answer with
    | .allocation b _ => answers (Damage.documents i s) (exposure i b) (direct i) u t
    | _ => []
  else []

structure Decision where
  damage : Damage.Report
  before : List Result
  directWires : List Tranche
  otherWires : List Tranche
  notExplained : List Tranche
  audit : Bool
  answers : List Result

def inspect (i : Dossier) (s : Certificate) (ns : List Finding) (u t : Moment) : Decision :=
  ⟨Damage.report i s u,fromDamage i s u t,seen (direct i) u,side i u,
    unresolved i ns u t,review i ns u t,calculated i s ns u t⟩

theorem preserve (i s ns u t) :
    (inspect i s ns u t).damage=Damage.report i s u ∧
    (inspect i s ns u t).before=fromDamage i s u t ∧
    (inspect i s ns u t).damage.payments=(seen i.disbursements u).map Tranche.receipt ∧
    given (inspect i s ns u t).directWires + given (inspect i s ns u t).otherWires=
        given (seen i.disbursements u) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [inspect,direct,side,seen_keep,sums]

def Verified (i : Dossier) (s : Certificate) (ns : List Finding) (u t : Moment)
    (r : Result) (b : Bond) :=
  Audited i ns u t ∧ Priced i u b ∧ i.interest.legal=.ordinary ∧
    Allowed (Damage.documents i s) (exposure i b) (direct i) u t r

theorem answers_iff (i s ns u t r) :
    r∈(inspect i s ns u t).answers ↔ ∃ b, Verified i s ns u t r b := by
  change r∈calculated i s ns u t ↔ _
  constructor
  · unfold calculated
    split
    · next ok =>
      split
      · next b _ e =>
        obtain ⟨p,a,_⟩ := (Damage.joined ..).mp e
        exact fun m => ⟨b,(audited_iff ..).mp ok,p,a,(Batch.answers_iff ..).mp m⟩
      · simp
    · simp
  · rintro ⟨b,k,p,a,q⟩
    have h := (Damage.joined i s u b _).mpr ⟨p,a,rfl⟩
    rw [calculated,if_pos ((audited_iff ..).mpr k),h]
    exact (Batch.answers_iff ..).mpr q

theorem stop {i s ns u t x} (m : x∈(inspect i s ns u t).notExplained) :
    (inspect i s ns u t).answers=[] := by
  have f := List.mem_filter.mp (show x∈unresolved i ns u t from m)
  have bad : ¬Audited i ns u t := by
    intro k
    have e := (elsewhere_iff ..).mpr (k.2.2 x f.1)
    have ne := f.2
    simp [e] at ne
  simp [inspect,calculated,audited_iff,bad]

end Dogma.Cession.Policy.Insurance.Batch.Payee
