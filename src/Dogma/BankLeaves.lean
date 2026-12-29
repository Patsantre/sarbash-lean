import Dogma.GuaranteeReliance




set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Dogma.Guarantee.BankLeaves
open Certificate (Paper Attestation)
open Obligations.IndependentGuarantee.Commencement (Entry)

def uniqueCopy : List Paper → Option Paper
  | [] => none
  | d::ds => if ds.all (·==d) then some d else none

theorem unique_iff (xs : List Paper) (d : Paper) :
    uniqueCopy xs=some d ↔ d ∈ xs ∧ ∀ a ∈ xs, a=d := by
  cases xs with
  | nil => simp [uniqueCopy]
  | cons x xs =>
    constructor
    · simp only [uniqueCopy]
      split
      · next h =>
        rintro h'
        obtain rfl := Option.some.inj h'
        simp only [List.all_eq_true,beq_iff_eq] at h
        exact ⟨.head _,fun a m => (List.mem_cons.mp m).elim id (h a)⟩
      · simp
    · rintro ⟨_,u⟩
      have e := u x (.head _)
      subst d
      have ok : xs.all (· == x)=true :=
        List.all_eq_true.mpr fun a k => (beq_iff_eq ..).mpr (u a (.tail _ k))
      simp [uniqueCopy,ok]

theorem witnessIrrelevant (xs ys : List Paper) (m : ∀ a, a∈xs ↔ a∈ys) :
    uniqueCopy xs=uniqueCopy ys := by
  have z (d : Paper) : uniqueCopy xs=some d ↔ uniqueCopy ys=some d := by
    simp only [unique_iff,m]
  cases a : uniqueCopy xs with
  | some d => exact ((z d).mp a).symm
  | none =>
    cases b : uniqueCopy ys with
    | some d => rw [(z d).mpr b] at a; contradiction
    | none => rfl

theorem conflict {xs : List Paper} {d a : Paper} (m : d∈xs) (n : a∈xs) (e : d≠a) :
    uniqueCopy xs=none := by
  cases g : uniqueCopy xs with
  | none => rfl
  | some b =>
    have p := ((unique_iff ..).mp g).2
    exact (e ((p d m).trans (p a n).symm)).elim

inductive Reading where
  | parties | appointed | handToAnother
  deriving DecidableEq, Repr




structure Act where
  created : Moment
  step : Entry Key Person
  toWhom : List Person
  copies : List Paper
  proof : List Attestation
  closed : Evidence
  inventory : Evidence

namespace Act
def persons (x : Act) : Reading → List Person
  | .parties => []
  | .appointed => x.toWhom
  | .handToAnother =>
    if x.step.action=.handedOver then x.step.recipient::x.toWhom else x.toWhom

def directed (x : Act) (s : Reading) (d : Paper) :=
  d.text.beneficiary=some x.step.recipient ∨ d.text.principal=some x.step.recipient ∨
  x.step.recipient ∈ x.persons s

theorem handed (x : Act) (d : Paper) (h : x.step.action=.handedOver) :
    x.directed .handToAnother d := Or.inr (Or.inr (by simp [persons,h]))

theorem posted (x : Act) (d : Paper) (h : x.step.action=.dispatched) :
    x.directed .handToAnother d ↔ x.directed .appointed d := by
  simp [directed,persons,h]

def delivery (x : Act) (s : Reading) (t : Moment) (d : Paper) :=
  x.closed=.yes ∧ x.step.verified=true ∧ d.text.id=x.step.document ∧
  d.text.issueDate=some x.created.day ∧ x.step.sender≠x.step.recipient ∧
  x.directed s d ∧ (x.step.action=.dispatched ∨ x.step.action=.handedOver) ∧
  x.created.through (Review.point x.step.atTime)=true ∧ (Review.point x.step.atTime).through t=true

instance (x : Act) (s : Reading) (t : Moment) (d : Paper) :
    Decidable (x.delivery s t d) := by unfold delivery directed; infer_instance

def left (x : Act) (s : Reading) (t : Moment) : Option Paper := do
  let d ← uniqueCopy x.copies
  if x.delivery s t d ∧ Issuance.attested d x.step.sender x.proof x.inventory=true ∧
       Intake.Duration.backwards d.text=false then some d else none

def Origin (x : Act) (s : Reading) (t : Moment) (d : Paper) :=
  (d ∈ x.copies ∧ ∀ a ∈ x.copies, a=d) ∧ x.delivery s t d ∧
  Certificate.Verified d x.step.sender x.proof x.inventory ∧
  (d.text.issuerKind=.bank ∨ d.text.issuerKind=.otherCreditInstitution ∨
     d.text.issuerKind=.commercialOrganization) ∧
  Issuance.Complete d.text ∧ Intake.Duration.backwards d.text=false

theorem left_iff (x : Act) (s : Reading) (t : Moment) (d : Paper) :
    x.left s t=some d ↔ x.Origin s t d := by
  erw [left,Option.bind_eq_some]
  constructor
  · rintro ⟨b,h,w⟩
    split at w
    · next ok =>
      obtain rfl := Option.some.inj w
      obtain ⟨p,q,r⟩ := (Issuance.content ..).mp ok.2.1
      exact ⟨(unique_iff ..).mp h,ok.1,p,q,r,ok.2.2⟩
    · contradiction
  · rintro ⟨m,g,a,b,c,k⟩
    exact ⟨d,(unique_iff ..).mpr m,if_pos ⟨g,(Issuance.content ..).mpr ⟨a,b,c⟩,k⟩⟩

theorem immutable {x : Act} {r s : Reading} {t u : Moment} {a b : Paper}
    (h : x.left r t=some a) (g : x.left s u=some b) : a=b :=
  ((left_iff ..).mp g).1.2 _ ((left_iff ..).mp h).1.1

theorem contrary {x : Act} {a b : Paper} (m : a ∈ x.copies) (n : b ∈ x.copies)
    (e : a≠b) (s t) : x.left s t=none := by simp [left,conflict m n e]

end Act
end Dogma.Guarantee.BankLeaves
