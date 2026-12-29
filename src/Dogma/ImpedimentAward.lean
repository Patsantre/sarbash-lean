import Dogma.ImpedimentPrice
set_option autoImplicit false
namespace Dogma.Impediment

inductive Against where | debtor | creditor
  deriving Repr, DecidableEq
def side (x : Risk) : Against → Bool
  | .debtor => x.debtor
  | .creditor => x.creditor

def incident (e : Loss) (v : Against) : Redress.Incident :=
  let b := e.b
  let u := match v with
    | .debtor => b
    | .creditor => {b with debtor:=b.creditor,creditor:=b.debtor}
  ⟨u,e.when,.missing⟩

def liable (a : Origin) (e : Loss) (t : Moment) (x : Risk) (v : Against) :=
  a.formed.through t && !blocked a.initial && later a e t && side x v

theorem reasons (a e t x v) :
    liable a e t x v=true ↔ Main a t ∧ Later a e t ∧ side x v=true := by
  simp [liable,Main,afterwards,and_assoc]

def damages (a : Origin) (e : Loss) (t : Moment) (x : Risk) (v : Against)
    (z : Redress.Loss) (payments : List (Item Delivery)) :=
  Redress.demand (incident e v) t z (liable a e t x v) payments

theorem exact (a e t x v z ps n) :
    damages a e t x v z ps=some n ↔
      ∃ b, (Redress.Interest (incident e v) t z ∧ (Main a t ∧ Later a e t ∧ side x v=true) ∧
      z.id≠(incident e v).debt.key ∧ Redress.newDuty (incident e v) z=b) ∧
      Trace.Admissible ps ∧ ∃ k, Received b t (ps.filter fun u => z.atTime.through u.time) k ∧
        b.units-k=n := by
  simp only [damages,Redress.demand_iff,Redress.cause,reasons]

theorem noHarm (a e t x v z ps) (h : z.units=0) :
    damages a e t x v z ps=none := by
  cases g : damages a e t x v z ps with
  | none => rfl
  | some n =>
    obtain ⟨_,⟨w,_⟩,_⟩ := (exact ..).mp g
    have k := w.2.2.2.2.2.2.2
    omega

theorem direction (a e t x v z ps n) (h : damages a e t x v z ps=some n) :
    side x v=true ∧ z.victim=(if v=.debtor then a.b.creditor else a.b.debtor) ∧
    z.responsibleFor=(if v=.debtor then a.b.debtor else a.b.creditor) := by
  obtain ⟨_,⟨w,⟨_,u,k⟩,_⟩,_⟩ := (exact ..).mp h
  refine ⟨k,?_⟩
  have y := w.2.2.2.2.1
  have q := w.2.2.2.2.2.1
  cases v <;> simp [incident,u.1] at y q ⊢ <;> exact ⟨y,q⟩




def uncovered (loss retained credited prior : Nat) :=
  loss-min retained credited-prior

theorem net (n retained same prior : Nat) (h : same≤retained) :
    uncovered n retained same prior+min n (same+prior)=n ∧
      (uncovered n retained same prior=0 ↔ n≤same+prior) := by
  simp only [uncovered];omega

theorem distinct (n kept prior : Nat) :
    uncovered n kept 0 prior=n-prior ∧ uncovered n kept kept prior=n-(kept+prior) := by
  simp only [uncovered];omega

end Dogma.Impediment
