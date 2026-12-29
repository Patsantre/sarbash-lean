import Dogma.PledgeTender
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

theorem nominal_iff (i v t residual price b)
    (bound : residual≤i.file.payment.primary.b.units) :
    enough i v .face t residual price=true ↔
    release i b residual v .alsoLiability t=some .declinedOwn := by
  rw [enough_iff,ownLimit_iff,Denial.own_iff]
  constructor
  · rintro ⟨o,e,x,y,z,h,d,n,_,_,lt,g⟩
    change min residual (Inheritance.cap i.file)<residual at lt
    have a : Inheritance.cap i.file<residual := by omega
    have r : required i .face residual price o d=Inheritance.cap i.file :=
      by change min residual (Inheritance.cap i.file)=_; omega
    rw [r] at g
    exact ⟨a,rfl,o,e,x,y,z,h,Nat.lt_of_lt_of_le a bound,g,d,n⟩
  rintro ⟨a,_,o,e,x,y,z,h,_,g,d,n⟩
  have r : required i .face residual price o d=Inheritance.cap i.file :=
    by change min residual (Inheritance.cap i.file)=_; omega
  refine ⟨o,e,x,y,z,h,d,?_⟩
  simp only [Proper,r]
  exact ⟨n,h,Nat.le_refl _,a,g⟩

theorem sameTime (i v a t residual price)
    (early : ∀ o d, i.offer=some o → Identified i v o d t →
      occurred a i.facts.changed o.request.offered.time d.when_=false) :
    enough i v a t residual price=enough i v .face t residual price := by
  apply Bool.eq_iff_iff.mpr
  rw [enough_iff,enough_iff]
  have k : ∀ o d, i.offer=some o → Identified i v o d t →
      required i a residual price o d=required i .face residual price o d := by
    intro o d e h
    simp only [required,early o d e h]
    rfl
  constructor <;> rintro ⟨o,e,x,y,z,h,d,n,p,w,b,g⟩
  · rw [k o d e n] at p w b g
    exact ⟨o,e,x,y,z,h,d,n,p,w,b,g⟩
  · rw [←k o d e n] at p w b g
    exact ⟨o,e,x,y,z,h,d,n,p,w,b,g⟩

theorem withoutValue (i v a t residual)
    (late : ∀ o d, i.offer=some o → Identified i v o d t →
      occurred a i.facts.changed o.request.offered.time d.when_=true) :
    enough i v a t residual 0=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨o,d,q,f,_,n,p,_⟩ := observed _ _ _ _ _ _ e
  simp [n,required,late o d q f] at p

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
