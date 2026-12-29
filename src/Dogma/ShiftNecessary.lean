import Dogma.ShiftPreparations
set_option autoImplicit false
namespace Dogma.Injury.Preparation.Shift
open Production (Pact Asset Slot accessible use)
open Plant (Order Link record)

open Production.Supply (atDate resources difference occasion good visible)



def without (p : Order) (d : Pact) := {p with pact:=p.pact.filter (· != d)}

theorem retain (p : Order) (d) (unused : ¬Supports p d)
    (w) (part : w ∈ windows p.job p.switches)
    (a) (asset : a ∈ p.equipment) (ok : accessible w p.seen p.pact a=true) :
    accessible w p.seen (without p d).pact a=true := by
  simp only [accessible,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true] at ok ⊢
  obtain ⟨u,v⟩ := ok
  refine ⟨u,?_⟩
  rcases v with own|⟨b,m,bx⟩
  · exact .inl own
  have ne : b≠d := by
    intro e
    subst b
    apply unused
    refine ⟨m,w,part,a,asset,bx,?_⟩
    simp only [accessible,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true]
    exact ⟨u,.inr ⟨d,by simp,bx⟩⟩
  exact .inr ⟨b,List.mem_filter.mpr ⟨m,by simp [ne]⟩,bx⟩

theorem preserves (p : Order) (d i n) (mode : p.missing=.material i)
    (ok : atDate p=some n) (unused : ¬ Supports p d) :
    atDate (without p d)=some n := by
  obtain ⟨g,t,_,k,c,l,b⟩ := (occasion ..).mp ok
  apply (occasion ..).mpr
  refine ⟨?_,t,?_,k,?_,l,b⟩
  · simp only [good] at g
    exact g
  · simp [difference,without,mode]
  · have cover : Production.Plan.Covers p.seen p.pact p.equipment p.job p.switches := by
      simpa [resources,mode] using c
    have reduced : Production.Plan.Covers p.seen (without p d).pact p.equipment p.job p.switches := by
      apply (chain_iff ..).mpr
      intro w part
      obtain ⟨a,mem,ok'⟩ := (chain_iff ..).mp cover w part
      exact ⟨a,mem,retain p d unused w part a mem ok'⟩
    simpa [resources,without,mode] using reduced

theorem necessary (p : Order) (d i n) (mode : p.missing=.material i)
    (ok : atDate p=some n) (loss : atDate (without p d)≠some n) :
    Supports p d := by
  apply Classical.byContradiction
  intro h
  exact loss (preserves p d i n mode ok h)
end Dogma.Injury.Preparation.Shift
