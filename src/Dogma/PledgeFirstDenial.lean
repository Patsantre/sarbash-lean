import Dogma.PledgeNoPrice
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

inductive Duration where
  | standing

  | firstReply

  | firstAddressed
  deriving Repr, DecidableEq

def earlierAnswer (i : Input) (v : Timing) (o : Offer) (t : Moment) (d : Refusal.Denial) :=
  (duringTerm v i.file i.facts.starts o).denials.any fun r =>
    r.proposal==o.request.offered.uid && r.byWhom==i.file.payment.primary.b.creditor &&
    o.request.offered.time.earlier r.when_ && r.when_.through t &&
    r.when_.earlier d.when_

theorem earlierAnswer_iff (i v o t d) :
    earlierAnswer i v o t d=true ↔ ∃ r, Identified i v o r t ∧ r.when_.earlier d.when_=true := by
  simp only [earlierAnswer,List.any_eq_true,who,Identified,Bool.and_eq_true,beq_iff_eq,and_assoc]

def filter (i : Input) (v : Timing) (t : Moment) (o : Offer) :=
  {o with denials:=o.denials.filter fun d => !earlierAnswer i v o t d}

def version (i : Input) (v : Timing) (t : Moment) : Duration → Input
  | .standing => i
  | .firstReply => {i with offer:=i.offer.map (filter i v t)}
  | .firstAddressed => {i with offer:=i.offer.map (filter i .allRefusals t)}

theorem first_iff (i v t o d) :
    Identified (version i v t .firstReply) v (filter i v t o) d t ↔
    Identified i v o d t ∧ ∀ r, Identified i v o r t → r.when_.earlier d.when_=false := by
  have same : counts (version i v t .firstReply) v (filter i v t o) d=counts i v o d := rfl
  have eq : ∀ b : Bool, (!b)=true ↔ ¬b=true := by intro b;cases b <;> simp
  simp only [Identified,same,show (filter i v t o).denials=
    o.denials.filter (fun d => !earlierAnswer i v o t d) from rfl,
    List.mem_filter,eq,earlierAnswer_iff,not_exists,not_and]
  constructor
  · rintro ⟨⟨h,a⟩,b⟩
    exact ⟨⟨h,b⟩,fun r g => Bool.eq_false_iff.mpr (a r g)⟩
  rintro ⟨⟨h,b⟩,a⟩
  exact ⟨⟨h,fun r g => Bool.eq_false_iff.mp (a r g)⟩,b⟩

theorem exception_iff (i v a t n p) :
    enough (version i v t .firstReply) v a t n p=true ↔
      ∃ o, i.offer=some o ∧ o.request.offered.what.giver=i.file.payment.i.surety ∧
      liveAt i.file i.facts.starts o.request.offered.time=true ∧
      Inheritance.Conditions i.file i.data o.request.offered.time ∧ 0<Inheritance.cap i.file ∧
      ∃ d, Proper i v a t n p o d ∧
        ∀ r, Identified i v o r t → r.when_.earlier d.when_=false := by
  rw [enough_iff]
  constructor
  · rintro ⟨y,hy,j,b,g,u,d,e,m⟩
    change i.offer.map (filter i v t)=some y at hy
    cases h : i.offer with
    | none => simp [h] at hy
    | some o =>
      simp [h] at hy
      subst y
      have r := (first_iff ..).mp e
      exact ⟨o,rfl,j,b,g,u,d,⟨r.1,m⟩,r.2⟩
  rintro ⟨o,h,j,b,g,u,d,⟨e,m⟩,r⟩
  exact ⟨filter i v t o,by simp [version,h],j,b,g,u,d,(first_iff ..).mpr ⟨e,r⟩,m⟩

def compareDuration (w : From) (l : Lost.Reading) (i : Input) (r : Route)
    (v : Timing) (a : On) (xs : Payments) (d : Duration) :=
  byOffer w l (version i v i.file.payment.move.date d) r v a xs

theorem currentPolicy (w l i r v a xs) :
    compareDuration w l i r v a xs .standing=byOffer w l i r v a xs := rfl

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
