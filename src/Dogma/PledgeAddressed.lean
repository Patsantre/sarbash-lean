import Dogma.PledgeFirstDenial
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense
namespace Tender

def Directed (i : Input) (o : Offer) (t : Moment) (d : Refusal.Denial) :=
  d ∈ o.denials ∧ d.proposal=o.request.offered.uid ∧
    d.byWhom=i.file.payment.primary.b.creditor ∧
    o.request.offered.time.earlier d.when_=true ∧ d.when_.through t=true

theorem directed_iff (i o t d) :
    Directed i o t d ↔ Identified i .allRefusals o d t := by
  simp [Directed,Identified,counts]

theorem addressed_iff (i v t o d) :
    Identified (version i v t .firstAddressed) v (filter i .allRefusals t o) d t ↔
    Identified i v o d t ∧ ∀ r, Directed i o t r → r.when_.earlier d.when_=false := by
  have eq : ∀ b : Bool, (!b)=true ↔ ¬b=true := by intro b;cases b <;> simp
  have mem : d ∈ (filter i .allRefusals t o).denials ↔
      d ∈ o.denials ∧ ¬∃ r, Directed i o t r ∧ r.when_.earlier d.when_=true := by
    simp only [filter,List.mem_filter,eq,earlierAnswer_iff,directed_iff]
  have same : counts (version i v t .firstAddressed) v (filter i .allRefusals t o) d=
      counts i v o d := rfl
  simp only [Identified,same,mem,not_exists,not_and]
  constructor
  · rintro ⟨⟨h,a⟩,b⟩
    exact ⟨⟨h,b⟩,fun r g => Bool.eq_false_iff.mpr (a r g)⟩
  rintro ⟨⟨h,b⟩,a⟩
  exact ⟨⟨h,fun r g => Bool.eq_false_iff.mp (a r g)⟩,b⟩

theorem firstDeny_iff (i v a t n p) :
    enough (version i v t .firstAddressed) v a t n p=true ↔
      ∃ o, i.offer=some o ∧ o.request.offered.what.giver=i.file.payment.i.surety ∧
      liveAt i.file i.facts.starts o.request.offered.time=true ∧
      Inheritance.Conditions i.file i.data o.request.offered.time ∧ 0<Inheritance.cap i.file ∧
      ∃ d, Proper i v a t n p o d ∧
        ∀ r, Directed i o t r → r.when_.earlier d.when_=false := by
  rw [enough_iff]
  constructor
  · rintro ⟨y,hy,j,b,g,u,d,e,m⟩
    change i.offer.map (filter i .allRefusals t)=some y at hy
    cases h : i.offer with
    | none => simp [h] at hy
    | some o =>
      simp [h] at hy
      subst y
      have r := (addressed_iff ..).mp e
      exact ⟨o,rfl,j,b,g,u,d,⟨r.1,m⟩,r.2⟩
  rintro ⟨o,h,j,b,g,u,d,⟨e,m⟩,r⟩
  exact ⟨filter i .allRefusals t o,by simp [version,h],j,b,g,u,d,
    (addressed_iff ..).mpr ⟨e,r⟩,m⟩

theorem noMore (i v a t n p)
    (h : enough (version i v t .firstAddressed) v a t n p=true) :
    enough (version i v t .firstReply) v a t n p=true ∧ enough i v a t n p=true := by
  obtain ⟨o,r,j,b,g,u,d,q,k⟩ := (firstDeny_iff ..).mp h
  refine ⟨(exception_iff ..).mpr ⟨o,r,j,b,g,u,d,q,?_⟩,(enough_iff ..).mpr ⟨o,r,j,b,g,u,d,q⟩⟩
  intro x y
  exact k x ⟨y.1,y.2.2⟩

end Tender
end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
