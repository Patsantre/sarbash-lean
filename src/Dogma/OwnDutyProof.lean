import Dogma.OwnDuty
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance.OwnDuty
open Promise Routes Routes.Choice Secondary Secondary.Means

variable {b : Collateral.Case} {a : FileData} {t : Moment}
  {v : Reading} {e : Evidence} {xs : Rows}

theorem notEmpty (h : inspect b a t v e=.ok xs) : xs≠[] := by
  obtain ⟨_,k,p,_⟩ := (inspect_iff ..).mp h
  unfold base written at p
  dsimp only at p
  split at p
  · injection p with eq
    subst xs
    cases e <;> first | contradiction | intro absurd; contradiction
  · contradiction

theorem entry (h : inspect b a t v e=.ok xs) (s n) :
    (s,n) ∈ xs ↔ contract b.payment.i.formation=true ∧
      (∃ w, e.allows w=true ∧ (s=.statute ∧ w=true ∨
        s=.pact ∧ w=false ∧ b.payment.i.route=.subsidiary ∨
        s=.regular ∧ w=false ∧ b.payment.i.route=.solidary)) ∧
      dueNow s v (cover b a) (packet b a t)=n :=
  agreement _ _ _ _ xs s n ((inspect_iff ..).mp h).2.2.1

theorem regular (h : inspect b a t v e=.ok xs) (n : Option Nat) :
    (Source.regular,n) ∈ xs ↔ e.allows false=true ∧ b.payment.i.route=.solidary ∧
       (suit b a t).map Suit.qty=n := by
  have ag := ((inspect_iff ..).mp h).2.2.2
  have ctr : contract b.payment.i.formation=true := by
    cases xs with
    | nil => exact (notEmpty h rfl).elim
    | cons x _ => exact ((entry h x.1 x.2).mp (by simp)).1
  have k (m) : (Source.regular,m) ∈ xs ↔ e.allows false=true ∧
      b.payment.i.route=.solidary ∧ dueNow .regular v (cover b a) (packet b a t)=m := by
    rw [entry h]
    simp [ctr,and_assoc]
    constructor
    · rintro ⟨⟨_,u,rfl,r⟩,z⟩
      exact ⟨u,r,z⟩
    · rintro ⟨u,r,z⟩
      exact ⟨⟨false,u,rfl,r⟩,z⟩
  constructor
  · intro u
    obtain ⟨y,r,_⟩ := (k ..).mp u
    exact ⟨y,r,(ag n u).symm⟩
  · rintro ⟨y,r,rfl⟩
    have u := (k _).mpr ⟨y,r,rfl⟩
    rwa [ag _ u] at u

theorem amount_iff (h : inspect b a t v e=.ok xs) (n : Nat) :
    (Source.regular,some n) ∈ xs ↔ e.allows false=true ∧ Conditions b a t ∧
      0<cap b ∧ n=cap b := by
  rw [regular h,Option.map_eq_some']
  have key := ((inspect_iff ..).mp h).1
  constructor
  · rintro ⟨u,_,r,w,z⟩
    obtain ⟨_,k,g,rfl⟩ := (suit_iff ..).mp w
    exact ⟨u,k,g,z.symm⟩
  · rintro ⟨u,k,g,rfl⟩
    have mode : b.payment.i.route=.solidary := k.2.2.2.2.2.2.2.2.2.1
    exact ⟨u,mode,_,(suit_iff ..).mpr ⟨key,k,g,rfl⟩,rfl⟩

theorem identified (h : inspect b a t v e=.ok xs) (n : Nat)
    (r : (Source.regular,some n) ∈ xs) :
    ∃ z, suit b a t=some z ∧ z.qty=n ∧ z.instrument≠z.principal ∧
      z.p=b.payment.i.surety ∧ z.k=b.payment.i.creditor ∧ z.asset=.money a.currency ∧
      ∃ u, a.defaultAt=some u ∧ a.born.through u=true ∧
        b.payment.primary.terms.due.through u=true ∧ u.through t=true := by
  obtain ⟨_,_,w⟩ := (regular h ..).mp r
  obtain ⟨z,k,m⟩ := Option.map_eq_some'.mp w
  obtain ⟨key,_,_,rfl⟩ := (suit_iff ..).mp k
  have own' := k
  simp [suit,separate,key] at own'
  exact ⟨_,k,m,key,rfl,rfl,rfl,timely _ _ _ _ own'⟩

end Dogma.Personal.Transfer.Inheritance.OwnDuty
