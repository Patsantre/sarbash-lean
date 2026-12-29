import Dogma.CeilingChoice
import Dogma.ForfeitLaw




set_option autoImplicit false
namespace Dogma.Redress.Cap.Terms
open Intent (File live views result)
open Forfeit (Trigger)
open Forfeit.Writing (Offer Reading Valid)
open Forfeit.Law (Statute Ruling observed enact within compare decideCase project)

theorem restricts (x r v risk b i n)
    (a : result x r b i n∈views x r v risk) :
    n<statutory x.entry x.statute ↔
      effective x.entry (Intent.adjusted x v i) x.cut=true ∧
      void400 r x.entry x.statute (Intent.adjusted x v i)=false ∧
      void401 x.entry (Intent.adjusted x v i)=false ∧
      (Intent.adjusted x v i).otherBar=false ∧
      x.terms.cap<statutory x.entry x.statute := by
  have j := ((Intent.views_iff ..).mp a).2.2.2
  have q := (Intent.amount _ _ _ _ _ j).2.2.2
  constructor
  · intro h
    obtain ⟨p,s,l,k,u⟩ := (reduced _ _ _ _ _ _ h).mp q
    exact ⟨p,s,l,k,by change (Intent.adjusted x v i).cap<_;rw [u];exact h⟩
  rintro ⟨p,s,l,k,u⟩
  have j := (reduced r x.entry x.statute (Intent.adjusted x v i) x.cut x.terms.cap u).mpr
    ⟨p,s,l,k,rfl⟩
  rw [←q,j];exact u



def binding (x : File) (s : Statute) (a : Offer) (l : Bool) (g : Trigger) :=
  let e := x.entry.incident
  observed l e.kind=some g ∧ s.subject=e.debt ∧ within s.cause g=true ∧
  Valid (project a e.debt g) e.debt g ∧ x.terms.signed.earlier e.event=true

def pairs (x : File) (r : Reach) (v : Intent.Severance) (risk : Intent.Unproved)
    (s : Statute) (a : Offer) (l : Bool) (w : Reading) :=
  let e := x.entry.incident
  match observed l e.kind with
  | none => []
  | some g =>
    if x.terms.signed.earlier e.event && enact s e.debt g &&
        Forfeit.Writing.rule w (project a e.debt g) e.debt g .yes==
          Forfeit.Writing.Decision.effective && s.higher != Evidence.conflict then
      (views x r v risk).bind fun h =>
        (decideCase w (some s) (some a) e.debt g .yes).map fun m => (h,m)
    else []

theorem linked (x r v risk s a l w b i n o) :
    (result x r b i n,o)∈pairs x r v risk s a l w ↔
    result x r b i n∈views x r v risk ∧ s.higher≠.conflict ∧
      ∃ g,binding x s a l g ∧
        o∈decideCase w (some s) (some a) x.entry.incident.debt g .yes := by
  cases h : observed l x.entry.incident.kind with
  | none => simp [pairs,h,binding]
  | some g =>
    simp only [pairs,h,binding,Dogma.Joint.collect]
    split
    · next ok =>
      simp only [Bool.and_eq_true,enact,beq_iff_eq,bne_iff_ne,Forfeit.Writing.effective] at ok
      rcases ok with ⟨⟨⟨p,⟨t,d⟩⟩,j,_⟩,k⟩
      rw [Dogma.Joint.collect]
      constructor
      · rintro ⟨y,my,a0⟩
        obtain ⟨z,mz,q⟩ := List.mem_map.mp a0
        cases q
        exact ⟨my,k,g,⟨rfl,t,d,j,p⟩,mz⟩
      rintro ⟨m,_,q,⟨u,_⟩,z⟩
      cases u
      exact ⟨_,m,List.mem_map.mpr ⟨o,z,rfl⟩⟩
    · next no =>
      simp [enact,Forfeit.Writing.effective] at no
      simp
      intro _ a1 a2 a3 a4 a5
      exact False.elim (a1 (no a5 a2 a3 a4))

theorem separate (x r v risk s a l w b i n o)
    (p : (result x r b i n,o)∈pairs x r v risk s a l w)
    (low : a.tariff.boundedBy s.minimum=true) :
    (live x).breach=x.entry.incident ∧ s.subject=x.entry.incident.debt ∧
    n=due r x.entry x.statute (Intent.adjusted x v i) x.cut ∧
    o=compare w s.minimum a.tariff false := by
  obtain ⟨y,_,g,⟨_,m,k,e,_⟩,q⟩ := (linked ..).mp p
  obtain ⟨same,_,_,u⟩ := Intent.amount _ _ _ _ _ ((Intent.views_iff ..).mp y).2.2.2
  refine ⟨same,m,u.symm,?_⟩
  rcases (Forfeit.Law.byAgreement _ _ _ _ _ _ m k e).mp q with d|d
  · exact d.2.symm
  simp [low] at d

theorem author (x r v risk s a l b i n o)
    (p : (result x r b i n,o)∈pairs x r v risk s a l .author)
    (low : a.tariff.boundedBy s.minimum=true) :
    o=Forfeit.Law.floor s.minimum := by
  rw [(separate _ _ _ _ _ _ _ _ _ _ _ _ p low).2.2.2]
  exact (Forfeit.Law.stayed ..).mpr (.inr low)

theorem citation (x r v risk s a l b i n o)
    (p : (result x r b i n,o)∈pairs x r v risk s a l .citation)
    (low : a.tariff.boundedBy s.minimum=true)
    (strictly : s.minimum.boundedBy a.tariff=false) :
    o=Ruling.reductionOpen := by
  rw [(separate _ _ _ _ _ _ _ _ _ _ _ _ p low).2.2.2]
  exact (Forfeit.Law.reduced ..).mpr ⟨rfl,low,strictly⟩

end Dogma.Redress.Cap.Terms
