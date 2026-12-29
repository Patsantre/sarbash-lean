import Dogma.OffsetHearing
set_option autoImplicit false
namespace Dogma.Offset.Pact



structure Terms where
  id : Key
  a : Key
  b : Key
  active : Nat
  passive : Nat
  agreed : Moment
  deriving DecidableEq, Repr

structure File where
  assets : Assets
  terms : Terms

  signatures : List (Person × Terms × Assets)
  validClaims : Bool
  blocked : Bool
  unilateralBan : Bool
  deriving DecidableEq, Repr
structure Result where
  active : Nat
  passive : Nat
  deriving DecidableEq, Repr

def applies (f : File) (t : Moment) :=
  let a := f.assets.active.b
  let b := f.assets.passive.b
  let p := f.terms
  f.validClaims && !f.blocked &&
    a.key==p.a && b.key==p.b && (a.deal,a.key) != (b.deal,b.key) && a.creditor != b.creditor &&
    reciprocal a b && p.agreed.through t &&
    decide ((a.creditor,p,f.assets) ∈ f.signatures) && decide ((b.creditor,p,f.assets) ∈ f.signatures) &&
    decide (0 < p.active ∧ p.active ≤ a.units ∧ 0 < p.passive ∧ p.passive ≤ b.units)

def Agreed (f : File) (t : Moment) :=
  let a := f.assets.active.b
  let b := f.assets.passive.b
  let p := f.terms
  f.validClaims=true ∧ f.blocked=false ∧
    a.key=p.a ∧ b.key=p.b ∧ (a.deal,a.key) ≠ (b.deal,b.key) ∧ a.creditor ≠ b.creditor ∧
    a.debtor=b.creditor ∧ a.creditor=b.debtor ∧ p.agreed.through t=true ∧
    (a.creditor,p,f.assets) ∈ f.signatures ∧ (b.creditor,p,f.assets) ∈ f.signatures ∧
    0 < p.active ∧ p.active ≤ a.units ∧ 0 < p.passive ∧ p.passive ≤ b.units

theorem applies_iff (f : File) (t : Moment) : applies f t=true ↔ Agreed f t := by
  simp [applies,Agreed,reciprocal,Bool.and_eq_true,and_assoc]

def settlement (f : File) (t : Moment) : Option Result :=
  if applies f t then some ⟨f.assets.active.b.units-f.terms.active,f.assets.passive.b.units-f.terms.passive⟩
  else none

theorem settles (f : File) (t : Moment) (r : Result) :
    settlement f t=some r ↔ Agreed f t ∧
      r.active + f.terms.active = f.assets.active.b.units ∧
      r.passive + f.terms.passive = f.assets.passive.b.units := by
  constructor
  · unfold settlement
    split
    · next h =>
      rintro k
      cases Option.some.inj k
      have g := (applies_iff _ _).mp h
      refine ⟨g,?_⟩
      simp only [Agreed] at g
      dsimp only
      omega
    · simp
  · rintro ⟨w,g,h⟩
    rw [settlement,if_pos ((applies_iff _ _).mpr w)]
    cases r
    simp only [Option.some.injEq,Result.mk.injEq] at *
    omega

theorem signedFor (f t r) (h : settlement f t=some r) :
    (f.assets.active.b.creditor,f.terms,f.assets) ∈ f.signatures ∧
    (f.assets.passive.b.creditor,f.terms,f.assets) ∈ f.signatures := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,s,u,_⟩,_⟩ := (settles ..).mp h
  exact ⟨s,u⟩

theorem fixedPair (f t r x y) (h : settlement f t=some r)
    (only : f.signatures=[(x,f.terms,y),(f.assets.passive.b.creditor,f.terms,y)]) :
    f.assets=y := by
  have a := (signedFor _ _ _ h).1
  rw [only] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
  exact a.elim (fun v => v.2.2) (fun v => v.2.2)

theorem separate (f : File) (t : Moment) (b : Bool) :
    settlement {f with unilateralBan:=b} t=settlement f t := rfl

theorem two_payments (a b x : Nat) (left : x ≤ a) (right : x ≤ b) :
    (a-x)+x=a ∧ (b-x)+x=b ∧ (a-x)+b=(b-x)+a := by omega
end Dogma.Offset.Pact
