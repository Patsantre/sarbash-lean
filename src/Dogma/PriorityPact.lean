import Dogma.AmountTerms




set_option autoImplicit false
namespace Dogma.Amount.Pact
open Components

inductive Kind where | costs | fee | body
  deriving Repr, DecidableEq

def position (s : Sequence) (k : Kind) :=
  let labels := fromRank ⟨s,.last⟩ ⟨1,2,3,4⟩
  match k with
  | .costs => labels.costs
  | .fee => labels.charge
  | .body => labels.capital

structure Term where
  loan : Bond
  signedBy : Person
  acceptedBy : Person
  precedes : List (Kind × Kind)
  deriving Repr, DecidableEq

inductive Data where
  | silent | uncertain | actual (doc : Item Term)
  deriving Repr, DecidableEq

def respectsTerm (b : Bond) (e : Item Delivery) (s : Sequence) : Data → Bool
  | .silent => s==.ordinary
  | .uncertain => true
  | .actual x => x.deal==b.deal && x.what.loan==b && x.what.signedBy==b.debtor &&
      x.what.acceptedBy==b.creditor && x.uid != e.uid && x.time.earlier e.time &&
      x.what.precedes.all (fun k => decide (position s k.1 < position s k.2))

def Compatible (b : Bond) (e : Item Delivery) (s : Sequence) : Data → Prop
  | .silent => s=.ordinary
  | .uncertain => True
  | .actual x => x.deal=b.deal ∧ x.what.loan=b ∧ x.what.signedBy=b.debtor ∧
      x.what.acceptedBy=b.creditor ∧ x.uid≠e.uid ∧ x.time.earlier e.time=true ∧
      ∀ k ∈ x.what.precedes, position s k.1 < position s k.2

theorem compatible_iff (b e s d) : respectsTerm b e s d=true ↔ Compatible b e s d := by
  cases d <;> simp [respectsTerm,Compatible,List.all_eq_true,and_assoc]

def all : List Sequence :=
  [.ordinary,.costsCapital,.chargeFirst,.chargeCapital,.capitalFirst,.capitalCharge]

theorem complete (s : Sequence) : s ∈ all := by cases s <;> decide

def validEntry (b : Bond) (a : Debt) (e : Item Delivery) :=
  b.direct e && Foreign.money b.object && b.debtor != b.creditor &&
  a.parts.total==b.units && decide (e.what.units<b.units)

def casesAt (b : Bond) (a : Debt) (e : Item Delivery) (d : Data) :=
  if validEntry b a e then
    (all.filter fun s => respectsTerm b e s d).map fun s =>
      (s,remains ⟨s,.last⟩ a.parts e.what.units)
  else []

def Fits (b : Bond) (a : Debt) (e : Item Delivery) :=
  Qualifies b e ∧ (∃ k, b.object=.money k) ∧ b.debtor≠b.creditor ∧
  a.parts.total=b.units ∧ e.what.units<b.units

theorem validEntry_iff (b a e) : validEntry b a e=true ↔ Fits b a e := by
  simp [validEntry,Fits,direct_iff,Foreign.money_iff,and_assoc]

theorem exactly (b a e d s z) :
    (s,z) ∈ casesAt b a e d ↔ Fits b a e ∧ Compatible b e s d ∧
      ∃ y, Applied ⟨s,.last⟩ a.parts e.what.units y ∧ rest a.parts y=z := by
  have law (r : Sequence) :
      (∃ y, Applied ⟨r,.last⟩ a.parts e.what.units y ∧ rest a.parts y=z) ↔
      remains ⟨r,.last⟩ a.parts e.what.units=z := by
    simp only [← apply_iff,remains]
    exact ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩
  by_cases h : Fits b a e <;>
    simp [casesAt,validEntry_iff,h,List.mem_map,List.mem_filter,complete,compatible_iff,law]
  constructor
  · rintro ⟨r,u,rfl,v⟩
    exact ⟨u,v⟩
  · rintro ⟨u,v⟩
    exact ⟨_,u,rfl,v⟩

theorem finalSlot (s : Sequence) (a : Parts) (n : Nat) :
    (applyPayment ⟨s,.last⟩ a n).late=min (n-(a.costs+a.charge+a.capital)) a.late := by
  cases s <;> simp only [applyPayment,toRank,fromRank,arrange,slot,restore,inverse,distribute] <;> omega

theorem lastOnly (b a e d s z) (h : (s,z) ∈ casesAt b a e d) :
    z.late = a.parts.late - (e.what.units-(a.collection+a.use+a.body)) := by
  obtain ⟨_,_,y,f,rfl⟩ := (exactly ..).mp h
  rw [← (apply_iff ..).mpr f]
  simp only [rest,finalSlot,Debt.parts]
  omega

end Dogma.Amount.Pact
