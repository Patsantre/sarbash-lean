import Dogma.PapersBound
import Dogma.ForfeitWriting
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Comparison




def bargain (f : Fund) (id : Key) (give take : Bool) : Cession.Event :=
  ⟨{f.move with id:=id},.agreement ⟨f.move.old,f.move.next,give,take,f.paid.attributed⟩,
    some f.move.date⟩

def version (f : Fund) (id : Key) :=
  Cession.splitAt f.primary {f.move with id:=id} f.paid.attributed

theorem voluntary (f t z) (h : result f t=some z) (id : Key) (give take allow : Bool) :
    Cession.change f.primary (bargain f id give take) t allow=some (version f id) ↔
    give=true ∧ take=true ∧ allow=true := by
  obtain ⟨⟨_,_,_,_,_,_,through,same,positive,ordinary,_,paid,_,cap,_⟩,_⟩ := (title ..).mp h
  have portion := paid.2.2.2.2.2.2.2.1
  rw [Cession.change_iff]
  constructor
  · rintro ⟨_,_,_,_,_,⟨_,_,a,b⟩,_,g,_⟩
    exact ⟨a,b,g⟩
  · rintro ⟨a,b,g⟩
    have self : f.move.date.through f.move.date=true := by simp [Moment.through]
    refine ⟨⟨f.move.date,rfl,self,through⟩,through,same,positive,ordinary,
      ⟨rfl,rfl,a,b⟩,?_,g,?_⟩
    · exact Nat.lt_min.mpr ⟨positive,portion⟩
    · simp only [bargain,Cession.count,Nat.min_eq_right cap]
      exact ⟨rfl,rfl,rfl,rfl⟩

def effect (s : Cession.Share) : Result :=
  ⟨s.prior.b.units,s.acquired.b,s.acquired.terms,s.atDate⟩

theorem equivalent (f t z) (h : result f t=some z) (id : Key) :
    (Cession.change f.primary (bargain f id true true) t true).map effect=some z := by
  rw [(voluntary _ _ _ h id true true true).mpr ⟨rfl,rfl,rfl⟩]
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,g,_,_,cap,_⟩,rfl⟩ := (title ..).mp h
  simp [effect,version,Cession.splitAt,made,basis,Cession.count,Nat.min_eq_right cap,g.2.1]

theorem differentGround (f t z id) (h : result f t=some z) (other : id≠f.i.id) :
    (bargain f id true true).cause≠basis f ∧ (version f id).source≠f.paid.basis ∧
    Cession.change f.primary (bargain f id false true) t true=none := by
  obtain ⟨⟨_,_,_,k,_,_,_,_,_,_,_,p,_⟩,_⟩ := (title ..).mp h
  refine ⟨?_,?_,?_⟩
  · intro e; cases e
  · change id≠f.paid.basis
    rw [p.1,←k];exact other
  · simp [Cession.change,Cession.dueTo,bargain,Cession.signed]

open Forfeit.Writing




structure Benefit where
  right : Bond
  tariff : Obligations.Penalty.Tariff
  deriving DecidableEq

def keep (f : Fund) (a : Offer) (proof : Evidence) (z : Result) :=
  if z.held=0 ∧ samePaper a=true ∧ rule .citation a f.primary.b .delay proof=.effective
  then some (Benefit.mk z.successor a.tariff) else none

def inherited (law : Exceptions.Reading) (f : Fund) (x : Volume.Claim)
    (p : Papers.Parts) (xs : List Exceptions.Clause) (t : Moment)
    (a : Offer) (proof : Evidence) :=
  (Papers.convey law f x p xs t).bind (keep f a proof)

theorem inherited_iff (law f x p xs t a proof u) :
    inherited law f x p xs t a proof=some u ↔
    (Papers.bound f x p=true ∧ Exceptions.retains law f.i .title xs=some true ∧ Law f t) ∧
    f.paid.attributed=f.primary.b.units ∧ samePaper a=true ∧
    Valid a f.primary.b .delay ∧ proof=.yes ∧ u=⟨(made f).successor,a.tariff⟩ := by
  simp only [inherited,Option.bind_eq_some,Papers.convey_iff]
  constructor
  · rintro ⟨_,⟨b,h,r,rfl⟩,k⟩
    have d := (extent _ _ _ ((title ..).mpr ⟨r,rfl⟩)).2.2.2.2.2.2.2.2
    unfold keep at k
    split at k
    · rename_i e
      obtain ⟨g,j⟩ := (effective ..).mp e.2.2
      cases k
      exact ⟨⟨b,h,r⟩,(d.mp e.1).symm,e.2.1,g,j,rfl⟩
    · cases k
  · rintro ⟨⟨b,h,r⟩,c,d,g,j,rfl⟩
    have e := (extent _ _ _ ((title ..).mpr ⟨r,rfl⟩)).2.2.2.2.2.2.2.2
    exact ⟨made f,⟨b,h,r,rfl⟩,if_pos ⟨e.mpr c.symm,d,(effective ..).mpr ⟨g,j⟩⟩⟩

theorem sameTerms (law f x p xs t a proof u)
    (ok : inherited law f x p xs t a proof=some u) (id : Key) :
    ((Cession.change f.primary (bargain f id true true) t true).map effect).bind
      (keep f a proof)=some u ∧ u.right.creditor=f.i.surety ∧
      ∀ n, u.tariff.scaledAt n=a.tariff.scaledAt n := by
  obtain ⟨z,h,j⟩ := Option.bind_eq_some.mp ok
  have r := (Papers.convey_iff ..).mp h
  have legal := (title ..).mpr r.2.2
  rw [equivalent _ _ _ legal]
  refine ⟨j,?_,?_⟩
  · rw [((inherited_iff ..).mp ok).2.2.2.2.2]; rfl
  · rw [((inherited_iff ..).mp ok).2.2.2.2.2]; intro; rfl

namespace Tests
def deal (rate : Nat) : Offer :=
  ⟨⟨0,true⟩,⟨1,true⟩,[(loan 7 100,.delay)],.signed,.signed,false,⟨0,rate,none⟩,true⟩
def price (a : Offer) (p := Evidence.yes) (n := 100) :=
  (inherited .literal (credit n) ⟨100,0,0,0,0⟩ ⟨n,0,0,0,0⟩ [] ⟨2,1⟩ a p).map
    fun u => (u.right.creditor,u.tariff.scaledAt 100)
theorem different :
    price (deal 100)=some (2,10000) ∧ price (deal 200)=some (2,20000) ∧
    price {deal 100 with creditor:=⟨2,true⟩}=none ∧ price (deal 100) .unknown=none ∧
    price {deal 100 with subject:=[(loan 8 100,.delay)]}=none ∧
    price {deal 100 with main:=.oral,form:=.oral}=none ∧
    price (deal 100) .yes 40=none ∧
    (Cession.change (credit 40).primary (bargain (credit 40) 200 true true) ⟨2,1⟩ true).map
      effect=result (credit 40) ⟨2,1⟩ ∧
    Cession.change (credit 40).primary (bargain (credit 40) 200 false true) ⟨2,1⟩ true=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Personal.Transfer.Comparison
