import Dogma.PromiseTitle
import Dogma.StayCap



set_option autoImplicit false
namespace Dogma.Personal.Stop.Circuit
open Promise Transfer.Single
open Secondary.Means (Reading could access)

theorem equalStay (v r w p a t z) (h : atCut v r w p a t=some z)
    (bal : z.stay.debt≤z.stay.availableReverse) :
    z.stay.withheld=min a.bound z.stay.debt := by
  have g := (cappedStay _ _ _ _ _ _ _ h).2.2
  cases r <;> simp [access,bal] at g <;> (repeat' split at g) <;> omega

def rel (c : Cover) (x : DebtBalance) (a : Moment) : Secondary.Relation :=
  ⟨{x.principal with units:=x.due},c.guaranty.surety,amount (prepare c x a) x.due,
    a,.security false,true⟩

structure Trade where
  loans : Offset.Pair
  openAt : Moment
  cut : Moment
  terms : Replacement.Attributes
  first : Item Delivery
  second : Item Delivery
  third : Item Delivery
  deriving Repr, DecidableEq

def before (c : Cover) (x : DebtBalance) (m : Trade) :=
  atCut {} .uncovered .mayFile m.loans (rel c x m.openAt) m.openAt

def follow (c : Cover) (x : DebtBalance) (m : Trade) (z : Transfer.Result) (h : History) :=
  h.used==0 && (posted {} m.loans m.cut (byNotice m.loans)==0) &&
  m.loans.active.term==.on m.terms.due && m.loans.passive.b.units==x.due &&
  could (rel c x m.openAt) {} m.loans m.openAt && m.first.what.units==x.due &&
  decide (x.due ≤ (rel c x m.openAt).bound) &&
  Trace.ordered [m.first,m.second,m.third] && m.third.time.through m.cut &&
  m.loans.passive.b.direct m.second && z.successor.direct m.third &&
  decide (m.third.what.units ≤ m.second.what.units ∧ m.second.what.units ≤ m.first.what.units)

def run (c : Cover) (x : DebtBalance) (m : Trade) := do
  let h ← before c x m
  let y ← process c x m.terms m.openAt m.cut m.first
  if follow c x m y.2 h then some (h,y.2,missed m.first.what.units m.second.what.units m.third.what.units)
  else none

theorem steps (c x m h z u) : run c x m=some (h,z,u) ↔
    before c x m=some h ∧ (∃ b, process c x m.terms m.openAt m.cut m.first=some (b,z)) ∧
    follow c x m z h=true ∧ u=missed m.first.what.units m.second.what.units m.third.what.units := by
  have gate (k : Bool) (j l v) : (if k then some (j,l,v) else none)=some (h,z,u) ↔
      k=true ∧ j=h ∧ l=z ∧ u=v := by cases k <;> simp [eq_comm]
  simp only [run,bind,Option.bind_eq_some,gate]
  constructor
  · rintro ⟨j,a,⟨b,l⟩,o,f,rfl,rfl,rfl⟩;exact ⟨a,⟨b,o⟩,f,rfl⟩
  rintro ⟨a,⟨b,o⟩,f,rfl⟩;exact ⟨_,a,_,o,f,rfl,rfl,rfl⟩




theorem noOffset (c x m h z u) (k : run c x m=some (h,z,u)) (t : Moment)
    (prior : t.through m.cut=true) (who : By) :
    posted {} m.loans t who=0 := by
  have g := ((steps ..).mp k).2.2.1
  simp only [follow,Bool.and_eq_true,beq_iff_eq,and_assoc] at g
  have p := g.2.1
  apply Classical.byContradiction
  intro ne
  have n := Nat.pos_of_ne_zero ne
  have e := (oneSender _ _ _ _ n).mpr ⟨who,rfl⟩
  have r := remains _ _ _ _ _ n e prior
  exact ne (r.symm.trans p)

theorem restored (c x m h z u) (k : run c x m=some (h,z,u)) :
    h.used=0 ∧ h.stay.withheld=x.due ∧
    z.successor.units=x.due ∧ Qualifies m.loans.passive.b m.second ∧
    Qualifies z.successor m.third ∧ u.1+u.2.1=u.2.2 ∧
    (u.2.2=0 ↔ x.due=m.second.what.units ∧ m.second.what.units=m.third.what.units) := by
  obtain ⟨atStart,⟨b,o⟩,g,rfl⟩ := (steps ..).mp k
  simp only [follow,Bool.and_eq_true,beq_iff_eq,direct_iff,decide_eq_true_eq,and_assoc] at g
  obtain ⟨paid,_,_,u1,can,e,i,_,_,v,j,r,s⟩ := g
  obtain ⟨_,_,v1,f⟩ := (day_iff ..).mp atStart
  have eq : h.stay.debt=x.due ∧ h.stay.availableReverse=x.due := by
    rw [f,if_pos can]
    simp [paid,u1,v1,rel,sized,quote]
  have possible := equalStay _ _ _ _ _ _ _ atStart (by rw [eq.1,eq.2];exact Nat.le_refl _)
  rw [eq.1,Nat.min_eq_right i] at possible
  have q := proceeds _ _ _ _ _ _ _ _ o
  change x.due ≤ amount (prepare c x m.openAt) x.due at i
  rw [e,Nat.min_eq_right i] at q
  have path := circle _ _ _ s r
  exact ⟨paid,possible,q,v,j,path.1,by rw [←e];exact path.2⟩
end Dogma.Personal.Stop.Circuit
