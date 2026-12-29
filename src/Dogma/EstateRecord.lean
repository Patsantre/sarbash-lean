import Dogma.EstateDuty
import Dogma.MortalPool
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral

structure Data where
  death : Mortal.Death
  nature : Mortal.Profile
  accepted : Mortal.Assent
  known : Moment
  paid : List (Item Delivery)
  deriving Repr, DecidableEq




def original (b : Case) (e : Data) : Mortal.Case :=
  ⟨b.payment.primary.b,e.nature,.debtor,e.death,[]⟩

def inherited (b : Case) (e : Data) := {b.payment.primary.b with debtor:=e.accepted.heir}
def payable (b : Case) (e : Data) :=
  {inherited b e with creditor:=b.payment.i.surety,units:=b.payment.paid.attributed}

def amount (b : Case) (e : Data) := volume (payable b e) b.cut e.paid
def record (b : Case) (e : Data) : Record :=
  ⟨e.death,e.nature,Mortal.fund (original b e) e.accepted,amount b e⟩

def history (b : Case) (e : Data) :=
  Mortal.accepts e.death e.accepted b.cut e.known &&
  Trace.ordered (b.payment.paid.delivery::e.paid) &&
  e.paid.all fun p =>
    (payable b e).direct p && e.accepted.date.through p.time && p.time.through b.cut

def Proven (b : Case) (e : Data) :=
  Mortal.Accepted e.death e.accepted b.cut e.known ∧
  Trace.Admissible (b.payment.paid.delivery::e.paid) ∧
  ∀ p ∈ e.paid, Qualifies (payable b e) p ∧
    e.accepted.date.through p.time=true ∧ p.time.through b.cut=true

theorem history_iff (b e) : history b e=true ↔ Proven b e := by
  simp only [history,Proven,Bool.and_eq_true,Mortal.authorized,Trace.ordered_iff,
    List.all_eq_true,direct_iff,and_assoc]

def inspect (b : Case) (e : Data) :=
  if history b e then assess b (record b e) else none

theorem inspect_iff (b e y) :
    inspect b e=some y ↔
      Proven b e ∧ Ready b (record b e) ∧
      ∃ z, titleOf b=some z ∧
        y=(e.accepted.heir,z.successor.creditor,e.death.happened.through z.date,
          z.date.through e.death.happened,cap b,z.held,z.successor.units,
          Rank.possible (Mortal.fund (original b e) e.accepted) z.successor.units-amount b e,
          z.successor.units-amount b e) := by
  unfold inspect
  rw [←history_iff]
  split
  · rename_i h;simp only [h,true_and,Inheritance.inspect_iff]; rfl
  · rename_i h;simp [h]

theorem noSameCut (b : Case) (e : Data) (h : e.death.happened=b.cut) :
    inspect b e=none := by
  have bad : ¬history b e=true := by
    rw [history_iff]
    rintro ⟨⟨_,_,_,l,u,_⟩,_⟩
    rw [h,Moment.before_iff] at l
    rw [Moment.through_iff] at u
    omega
  exact if_neg bad

theorem evidence (b e y) (ok : inspect b e=some y) :
    e.accepted.estate=e.death.estate ∧ e.accepted.deceased=b.payment.primary.b.debtor ∧
      e.death.happened.earlier e.accepted.date=true ∧
      e.accepted.date.through b.cut=true ∧ e.accepted.known.through e.known=true ∧
      Received (payable b e) b.cut e.paid (amount b e) ∧
      ∀ p ∈ e.paid, p.uid≠b.payment.paid.delivery.uid ∧
        b.payment.move.date.earlier p.time=true ∧ e.accepted.date.through p.time=true ∧
        p.what.giver=e.accepted.heir ∧ p.what.recipient=b.payment.i.surety := by
  obtain ⟨⟨⟨i,j,_,a,c,_,_,s,_⟩,trace,r⟩,x,z,t,_⟩ := (inspect_iff ..).mp ok
  have d : b.payment.primary.b.debtor=e.death.who := ((ready_iff ..).mp x).2.1
  refine ⟨i,j.trans d.symm,a,c,s,(received_iff ..).mp rfl,?_⟩
  intro p u
  obtain ⟨qual,pt,_⟩ := r _ u
  have pay := ((Papers.convey_iff ..).mp t).2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,paid,_⟩ := pay
  cases trace with
  | cons _ _ _ sep =>
    obtain ⟨k,g⟩ := sep _ u
    rw [←paid.2.1,Moment.before_iff]
    obtain ⟨_,_,w,_⟩ := qual
    exact ⟨Ne.symm k,g,pt,w.1.symm,w.2.1.symm⟩

end Dogma.Personal.Transfer.Inheritance.File
