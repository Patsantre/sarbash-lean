import Dogma.InsuranceClock
set_option autoImplicit false
namespace Dogma.Cession.Policy.Insurance
open Liability

def proper (d : File) (f : Claim) (xs : List Tranche) (t : Moment) :=
  f.incident.through t && tied d f && Trace.ordered (xs.map Tranche.receipt) &&
    Many.distinct (codes xs) && decide (given xs ≤ f.duty.units) &&
    xs.all (fun x => linked f x && x.receipt.time.through t)

def Proper (d : File) (f : Claim) (xs : List Tranche) (t : Moment) :=
  f.incident.through t=true ∧ Tied d f ∧ Trace.Admissible (xs.map Tranche.receipt) ∧
    Many.Distinct (codes xs) ∧ given xs ≤ f.duty.units ∧
    ∀ x∈xs, Liability.Received f x ∧ x.receipt.time.through t=true

theorem proper_iff (d f xs t) : proper d f xs t=true ↔ Proper d f xs t := by
  simp [proper,Proper,tied_iff,Trace.ordered_iff,Many.distinct_iff,
    List.all_eq_true,linked_iff,and_assoc]

inductive State where
  | different | denied | unproved | conflict | eligible
  deriving Repr, DecidableEq

def inspect (d : File) (f : Claim) (xs : List Tranche) (t : Moment) : State :=
  if !proper d f xs t then .different
  else match d.cert.insurance with
    | .unknown => .unproved
    | .no => .denied
    | .conflict => .conflict
    | .yes =>
      if d.proof.responsible == .conflict || f.applicable == .conflict
      then .conflict else .eligible

def Basis (d : File) (f : Claim) (xs : List Tranche) (t : Moment) :=
  Proper d f xs t ∧ d.cert.insurance=.yes ∧ d.proof.responsible≠.conflict ∧
    f.applicable≠.conflict

theorem eligible_iff (d f xs t) :
    inspect d f xs t=.eligible ↔ Basis d f xs t := by
  cases p : proper d f xs t <;> cases c : d.cert.insurance <;>
    simp [inspect,Basis,←proper_iff,p,c,not_or]

structure Pair where
  covered : Bool
  responsible : Bool
  conditional : List Row
  confirmed : List Row
  deriving Repr, DecidableEq

def compute (f : Claim) (xs : List Tranche) (t : Moment) (a b : Bool) : Pair :=
  ⟨a,b,ledger f (a && b) f.right.b.units xs,ledger f (a && b) f.right.b.units (known t xs)⟩

def pairs (d : File) (f : Claim) (xs : List Tranche) (t : Moment) :=
  if inspect d f xs t=.eligible then
    f.applicable.options.bind fun a => d.proof.responsible.options.map (compute f xs t a)
  else []

structure Review where
  duty : Bond
  receipts : List (Item Delivery)
  datedPrefix : List (Item Delivery)
  state : State
  accounts : List Pair
  deriving Repr, DecidableEq

def review (d : File) (f : Claim) (feed : List Tranche) (t : Moment) : Review :=
  let xs := seen feed t
  ⟨f.duty,xs.map Tranche.receipt,(known t xs).map Tranche.receipt,
    inspect d f xs t,pairs d f xs t⟩

theorem later (d f feed t added) (h : ∀ x∈added, x.receipt.time.through t=false) :
    review d f (feed++added) t=review d f feed t := by
  simp only [review,before_future t feed added h]

theorem belongs (d f xs t p) :
    p∈pairs d f xs t ↔ Basis d f xs t ∧
      f.applicable.allows p.covered=true ∧ d.proof.responsible.allows p.responsible=true ∧
      compute f xs t p.covered p.responsible=p := by
  unfold pairs
  split
  · next z =>
    have g := (eligible_iff ..).mp z
    constructor
    · intro h
      obtain ⟨a,m,n⟩ := Dogma.Joint.collect.mp h
      obtain ⟨b,j,rfl⟩ := List.mem_map.mp n
      exact ⟨g,(Evidence.option_iff ..).mp m,(Evidence.option_iff ..).mp j,rfl⟩
    · rintro ⟨_,m,n,e⟩
      exact Dogma.Joint.collect.mpr ⟨_,(Evidence.option_iff ..).mpr m,
        List.mem_map.mpr ⟨_,(Evidence.option_iff ..).mpr n,e⟩⟩
  · next z => simp [mt (eligible_iff ..).mpr z]

theorem possible (d f xs t) :
    (∃ p, p∈pairs d f xs t) ↔ Basis d f xs t := by
  constructor
  · rintro ⟨p,e⟩; exact ((belongs ..).mp e).1
  · intro h
    obtain ⟨a,w⟩ := witness _ h.2.2.2
    obtain ⟨b,k⟩ := witness _ h.2.2.1
    exact ⟨compute f xs t a b,(belongs ..).mpr ⟨h,w,k,rfl⟩⟩

end Dogma.Cession.Policy.Insurance
