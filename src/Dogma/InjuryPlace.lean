import Dogma.Chapter01
import Dogma.Origins
import Dogma.BankVenue


set_option autoImplicit false
namespace Dogma.One.Injury
open Priority
inductive Injury where
  | property (asset : Key)
  | personal (interest : Key)
  deriving Repr, DecidableEq
structure Site where
  interest : Injury
  holder : Person
  asOf : Moment
  deriving Repr, DecidableEq
structure Event where
  interest : Injury
  affected : Person
  actor : Person
  harm : Bool
  caused : Bool
  wrongful : Bool
  deriving Repr, DecidableEq

def positions (e : Item Event) (s : Site) :=
  let a := e.what
  if a.harm && a.caused && a.wrongful && a.actor != a.affected &&
    a.interest==s.interest && s.holder==a.affected && s.asOf==e.time
  then some (a.actor,s.holder) else none

theorem roles (e s d c) : positions e s=some (d,c) ↔
    e.what.harm=true ∧ e.what.caused=true ∧ e.what.wrongful=true ∧
    e.what.actor≠e.what.affected ∧ e.what.interest=s.interest ∧
    s.holder=e.what.affected ∧ s.asOf=e.time ∧ e.what.actor=d ∧ s.holder=c := by
  have ok (b : Bool) (u v : Person) : (if b then some (u,v) else none)=some (d,c) ↔
      b=true ∧ u=d ∧ v=c := by cases b <;> simp
  unfold positions
  dsimp only
  rw [ok]
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]

def asDamage (e : Item Event) (i n : Nat) : Item Gain.Damage :=
  ⟨e.uid,e.deal,e.time,⟨i,e.what.affected,e.what.actor,e.what.caused,e.what.wrongful,n⟩⟩
def route (e : Item Event) (s : Site) (i n : Nat) (q : Inquiry) (v : Venue.Case) :=
  let a := asDamage e i n
  if positions e s==some (e.what.actor,e.what.affected) &&
      e.what.interest==Injury.property i && e.time==v.born &&
      review ⟨.loss a,.place,q⟩==some (v.claim,.consider (.reached .obligation (.resolved ⟨316,0⟩)))
  then some (Venue.place v) else none

theorem openRule (e s i n q v xs) : route e s i n q v=some xs ↔
    positions e s=some (e.what.actor,e.what.affected) ∧
    e.what.interest=.property i ∧ e.time=v.born ∧
    Gain.Repair (asDamage e i n) v.claim ∧ Subsidiary .harm q ∧ Venue.place v=xs := by
  have h : review ⟨.loss (asDamage e i n),.place,q⟩ =
      some (v.claim,.consider (.reached .obligation (.resolved ⟨316,0⟩))) ↔
      Gain.Repair (asDamage e i n) v.claim ∧ Subsidiary .harm q := by
    exact (consult_iff ⟨.loss (asDamage e i n),.place,q⟩ v.claim).trans
      (and_congr (Gain.indemnity_iff ..) Iff.rfl)
  have k (b : Bool) : (if b then some (Venue.place v) else none)=some xs ↔
      b=true ∧ Venue.place v=xs := by cases b <;> simp
  simp only [route,k,Bool.and_eq_true,beq_iff_eq,h,and_assoc]

theorem joined (e s i n q v a) :
    (∃ xs,route e s i n q v=some xs ∧ a∈xs) ↔
    positions e s=some (e.what.actor,e.what.affected) ∧
    e.what.interest=.property i ∧ e.time=v.born ∧
    Gain.Repair (asDamage e i n) v.claim ∧ Subsidiary .harm q ∧
    Venue.Legal .quote .all false v a := by
  simp [openRule,Venue.place,Venue.answers_iff,and_assoc]

end Dogma.One.Injury
