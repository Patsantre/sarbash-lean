import Dogma.BackingForms
set_option autoImplicit false
namespace Dogma.Backing.Assent
open Obligations.Security

structure Offer where
  debt : Bond
  giver : Person
  description : String
  terms : Key
  limit : Nat
  deriving DecidableEq, Repr

abbrev Word := Item (Person × Offer)

def spoke (a : Offer) (xs : List Word) (t : Moment) (p : Person) :=
  xs.any fun x => x.deal == a.debt.deal && x.time.through t && x.what == (p,a)

def Said (a : Offer) (xs : List Word) (t : Moment) (p : Person) :=
  ∃ x ∈ xs, x.deal=a.debt.deal ∧ x.time.through t=true ∧ x.what=(p,a)

theorem spoke_iff (a xs t p) : spoke a xs t p = true ↔ Said a xs t p := by
  simp [Said,spoke,List.any_eq_true,and_assoc]



def terms (a : Offer) (xs : List Word) (t : Moment) (clear : Bool) : Source :=
  ⟨false,spoke a xs t a.debt.creditor,spoke a xs t a.giver,clear⟩

def namedBy (a : Offer) := Method.other .agreement a.description

def decision (a : Offer) (xs : List Word) (t : Moment) (clear : Evidence) :=
  if Trace.ordered (xs.filter fun x => x.time.through t) && a.giver != a.debt.creditor &&
     a.debt.debtor != a.debt.creditor then
    some (Evidence.conclude clear.options (fun k => authorized (terms a xs t k) (namedBy a)))
  else none

theorem possible (a xs t clear b) :
    (∃ e, decision a xs t clear=some e ∧ e.allows b=true) ↔
    Trace.Admissible (xs.filter fun x => x.time.through t) ∧
    a.giver≠a.debt.creditor ∧ a.debt.debtor≠a.debt.creditor ∧
    ∃ k, clear.allows k=true ∧
      ((Said a xs t a.debt.creditor ∧ Said a xs t a.giver ∧ k=true) ↔ b=true) := by
  have ok (k : Bool) :
      authorized (terms a xs t k) (namedBy a)=b ↔
      ((Said a xs t a.debt.creditor ∧ Said a xs t a.giver ∧ k=true) ↔ b=true) := by
    have eq (x y : Bool) : x=y ↔ (x=true ↔ y=true) := by cases x <;> cases y <;> decide
    rw [eq]
    simp [authorized,terms,namedBy,agreed,spoke_iff,and_assoc]
  unfold decision
  split
  · rename_i h
    simp only [Bool.and_eq_true,bne_iff_ne,Trace.ordered_iff] at h
    simp [h.1.1,h.1.2,h.2,Evidence.conclude_iff,Evidence.option_iff,ok]
  · rename_i h
    simp only [Bool.and_eq_true,bne_iff_ne,Trace.ordered_iff] at h
    exact iff_of_false (by simp) (fun z => h ⟨⟨z.1,z.2.1⟩,z.2.2.1⟩)

def offer : Offer := ⟨Forms.advance,30,"individually agreed",71,40⟩
def words (p := 30) (a := offer) (deal := 17) : List Word :=
  [⟨1,17,⟨2,0⟩,(20,offer)⟩,⟨2,deal,⟨2,1⟩,(p,a)⟩]

theorem twoWills :
    decision offer (words 30) ⟨2,0⟩ .yes=some .no ∧
    decision offer (words 30) ⟨2,1⟩ .yes=some .yes ∧
    decision offer (words 30) ⟨2,1⟩ .no=some .no ∧
    decision offer (words 30) ⟨2,1⟩ .unknown=some .unknown ∧
    decision offer (words 10) ⟨2,1⟩ .yes=some .no ∧
    decision offer (words 30 {offer with limit:=50}) ⟨2,1⟩ .yes=some .no ∧
    decision offer (words 30 {offer with terms:=72}) ⟨2,1⟩ .yes=some .no ∧
    decision offer (words 30 offer 18) ⟨2,1⟩ .yes=some .no ∧
    authorized Forms.noPact (.other .law offer.description)=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Backing.Assent
