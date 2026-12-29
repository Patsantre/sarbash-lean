import Dogma.PledgeAssess
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender



inductive On where
  | face | beforeOffer | throughOffer | beforeRefusal | throughRefusal
  deriving Repr, DecidableEq

def occurred (at_ : On) (loss proposal refusal : Moment) : Bool :=
  match at_ with
  | .face => false
  | .beforeOffer => loss.earlier proposal
  | .throughOffer => loss.through proposal
  | .beforeRefusal => loss.earlier refusal
  | .throughRefusal => loss.through refusal

def required (i : Input) (a : On) (residual price : Nat) (o : Offer) (d : Refusal.Denial) :=
  if occurred a i.facts.changed o.request.offered.time d.when_ then price
  else min residual (Inheritance.cap i.file)


def exactAmount (i : Input) (a : On) (residual price : Nat) (o : Offer)
    (t : Moment) (d : Refusal.Denial) :=
  let n := required i a residual price o d
  let b := i.file.payment.primary.b
  decide (0<n ∧ n≤Inheritance.cap i.file ∧ n<residual) &&
  Refusal.stops {b with units:=n} i.file.payment.i.surety o.request t [d]

def enough (i : Input) (v : Timing) (a : On) (t : Moment) (residual price : Nat) : Bool :=
  i.offer.any fun o =>
    let x := o.request.offered
    x.what.giver==i.file.payment.i.surety &&
    liveAt i.file i.facts.starts x.time &&
    (Inheritance.own i.file i.data x.time).isSome &&
    (duringTerm v i.file i.facts.starts o).denials.any (exactAmount i a residual price o t)

theorem hasTitle (i : Input) (t : Moment) :
    (Inheritance.own i.file i.data t).isSome=true ↔
      Inheritance.Conditions i.file i.data t ∧ 0<Inheritance.cap i.file := by
  rw [Option.isSome_iff_exists]
  simp only [Inheritance.own_iff]
  constructor
  · rintro ⟨_,f,p,_⟩;exact ⟨f,p⟩
  rintro ⟨f,p⟩;exact ⟨_,f,p,rfl⟩

def Proper (i : Input) (v : Timing) (a : On) (t : Moment) (residual price : Nat)
    (o : Offer) (d : Refusal.Denial) :=
  let n := required i a residual price o d
  Identified i v o d t ∧ 0<n ∧ n≤Inheritance.cap i.file ∧ n<residual ∧
    Refusal.good {i.file.payment.primary.b with units:=n}
      i.file.payment.i.surety o.request=true

theorem proper_iff (i v a t residual price o d) :
    d ∈ (duringTerm v i.file i.facts.starts o).denials ∧
    exactAmount i a residual price o t d=true ↔ Proper i v a t residual price o d := by
  simp only [Proper,Identified,exactAmount,Refusal.stops,List.any_cons,List.any_nil,
    Bool.or_false,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Denial.who]
  simp only [and_assoc,and_left_comm,and_comm]

theorem enough_iff (i v a t residual price) :
    enough i v a t residual price=true ↔ ∃ o, i.offer=some o ∧
      o.request.offered.what.giver=i.file.payment.i.surety ∧
      liveAt i.file i.facts.starts o.request.offered.time=true ∧
      Inheritance.Conditions i.file i.data o.request.offered.time ∧ 0<Inheritance.cap i.file ∧
      ∃ d, Proper i v a t residual price o d := by
  cases h : i.offer <;> simp only [enough,h,Option.any,Bool.and_eq_true,beq_iff_eq,
    hasTitle,List.any_eq_true,proper_iff,and_assoc] <;> simp

theorem observed (i v a t residual price) (h : enough i v a t residual price=true) :
    ∃ o d, i.offer=some o ∧ Identified i v o d t ∧
    o.request.offered.what.giver=i.file.payment.i.surety ∧
    o.request.offered.what.units=required i a residual price o d ∧
    0<o.request.offered.what.units ∧ o.request.offered.what.units≤Inheritance.cap i.file ∧
    o.request.offered.what.units<residual := by
  obtain ⟨o,e,p,_,_,_,d,den,l,b,u,s⟩ := (enough_iff ..).mp h
  simp only [Refusal.good,Bool.and_eq_true,beq_iff_eq] at s
  exact ⟨o,d,e,den,p,s.2,s.2.symm ▸ l,s.2.symm ▸ b,s.2.symm ▸ u⟩

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
