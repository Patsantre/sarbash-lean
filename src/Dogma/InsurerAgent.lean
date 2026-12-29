import Dogma.InsurerFunds
import Dogma.AgencyAddress



set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee.Agent
open Liability
open Dogma.One.Injury.Title

def finding (p : Person) (ns : List Finding) (t : Moment) (x : Tranche) :=
  match visible ns t x with
  | [n] =>
    n.loss==x.event && n.wire==x.receipt && n.beneficiary==p &&
    x.receipt.time.through n.issued && n.agency==Evidence.yes
  | _ => false

def Positive (p : Person) (ns : List Finding) (t : Moment) (x : Tranche) :=
  ∃ n, visible ns t x=[n] ∧ n.loss=x.event ∧ n.wire=x.receipt ∧ n.beneficiary=p ∧
    x.receipt.time.through n.issued=true ∧ n.agency=.yes

theorem finding_iff (p ns t x) : finding p ns t x=true ↔ Positive p ns t x := by
  unfold finding Positive
  cases visible ns t x with
  | nil => simp
  | cons n ns => cases ns <;> simp [and_assoc]

def project (f : Recipient.File) (x : Tranche) :=
  {x with receipt:=Agency.asCreditor f.bond x.receipt}

def byAgent (i : Dossier) (f : Recipient.File) (ns : List Finding) (t : Moment)
    (x : Tranche) :=
  x.event==i.event.uid && i.event.time.through x.receipt.time && x.receipt.time.through x.known &&
  finding i.contract.creditor ns t x && Agency.address f x.receipt &&
    f.bond.direct (project f x).receipt

def ThroughAgent (i : Dossier) (f : Recipient.File) (ns : List Finding) (t : Moment)
    (x : Tranche) :=
  x.event=i.event.uid ∧ i.event.time.through x.receipt.time=true ∧
    x.receipt.time.through x.known=true ∧ Positive i.contract.creditor ns t x ∧
    Agency.Addressed f x.receipt ∧ Qualifies f.bond (project f x).receipt

theorem byAgent_iff (i f ns t x) : byAgent i f ns t x=true ↔ ThroughAgent i f ns t x := by
  simp only [byAgent,ThroughAgent,Bool.and_eq_true,beq_iff_eq,
    finding_iff,Agency.address_iff,Dogma.direct_iff,and_assoc]

def line (i : Dossier) (f : Recipient.File) (ns : List Finding) (t : Moment)
    (x : Tranche) :=
  if Recipient.arrives f x.receipt then byAgent i f ns t x
  else elsewhere i ns t x

def Leg (i : Dossier) (f : Recipient.File) (ns : List Finding) (t : Moment) (x : Tranche) :=
  (Recipient.Attained f x.receipt ∧ ThroughAgent i f ns t x) ∨
    (¬ Recipient.Attained f x.receipt ∧ Outside i ns t x)

theorem line_iff (i f ns t x) : line i f ns t x=true ↔ Leg i f ns t x := by
  cases h : Recipient.arrives f x.receipt <;>
    simp [line,Leg,←Recipient.arrives_iff,h,byAgent_iff,elsewhere_iff]

def audit (i : Dossier) (f : Recipient.File) (ns : List Finding) (u t : Moment) :=
  let xs := seen i.disbursements u
  f.bond==i.contract && f.transfers.isEmpty && chronological (times xs) &&
    Many.distinct (codes xs) && (side i u).all (line i f ns t)

def Checked (i : Dossier) (f : Recipient.File) (ns : List Finding) (u t : Moment) :=
  let xs := seen i.disbursements u
  f.bond=i.contract ∧ f.transfers=[] ∧ Ordered (times xs) ∧
    Many.Distinct (codes xs) ∧ ∀ x∈side i u, Leg i f ns t x

theorem audit_iff (i f ns u t) : audit i f ns u t=true ↔ Checked i f ns u t := by
  have nil (ys : List Recipient.Substitution) : ys.isEmpty=true ↔ ys=[] := by
    cases ys <;> simp [List.isEmpty]
  simp only [audit,Checked,chronological_iff,Many.distinct_iff,Bool.and_eq_true,
    beq_iff_eq,nil,List.all_eq_true,line_iff,and_assoc]

def accepted (f : Recipient.File) (xs : List Tranche) :=
  xs.filter (fun x => Recipient.arrives f x.receipt)
def denied (f : Recipient.File) (xs : List Tranche) :=
  xs.filter (fun x => !Recipient.arrives f x.receipt)
def feed (f : Recipient.File) (xs : List Tranche) :=
  (accepted f xs).map (project f)

theorem feed_iff (f xs y) : y ∈ feed f xs ↔
    ∃ x ∈ xs, Recipient.Attained f x.receipt ∧ project f x=y := by
  simp only [feed,accepted,List.mem_map,List.mem_filter,Recipient.arrives_iff,and_assoc]

theorem projects (f x) :
    (project f x).uid=x.uid ∧ (project f x).known=x.known ∧ (project f x).event=x.event ∧
    (project f x).receipt.uid=x.receipt.uid ∧ (project f x).receipt.deal=x.receipt.deal ∧
    (project f x).receipt.time=x.receipt.time ∧
    (project f x).receipt.what.forKey=x.receipt.what.forKey ∧
    (project f x).receipt.what.giver=x.receipt.what.giver ∧
    (project f x).receipt.what.object=x.receipt.what.object ∧
    (project f x).receipt.what.units=x.receipt.what.units ∧
    (project f x).receipt.what.recipient=f.bond.creditor := by
  repeat' first | apply And.intro | rfl

theorem sums (f xs) : given (feed f xs)+given (denied f xs)=given xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold feed at *
    unfold accepted denied at *
    cases h : Recipient.arrives f x.receipt <;>
      simp [List.filter,h,given,project,Agency.asCreditor] at ih ⊢ <;> omega

theorem see (f xs u) : seen (feed f xs) u=feed f (seen xs u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold feed at *
    unfold accepted seen at *
    cases h : Recipient.arrives f x.receipt <;> cases v : x.receipt.time.through u <;>
      simp [List.filter,h,v,ih,show (project f x).receipt.time=x.receipt.time from rfl]

end Dogma.Cession.Policy.Insurance.Batch.Payee.Agent
