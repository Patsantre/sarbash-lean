import Dogma.EdictSurvey


set_option autoImplicit false
namespace Dogma.Edict.Passage.Picture
open Redress.Delay (openAt)
def detail (b : Bond) (d : Moment) (s : Schedule) (xs : List Trip) (t : Moment) (i : Nat) :=
  if accept b d s xs && openAt (calendar b d (tape xs)) i t then read s b t i else none

theorem admissible (b d s xs t) : (∃ a, report b d s xs t=some a) ↔
    surveyed s=true ∧ accept b d s xs=true := by
  cases h : surveyed s <;> cases g : accept b d s xs <;> simp [report,h,g]

theorem each (b d s xs t i z r) : detail b d s xs t i=some (z,r) ↔
    (∃ a, report b d s xs t=some a) ∧ openAt (calendar b d (tape xs)) i t=true ∧
    Impediment.Surveys.examine (image s b t i)=z ∧ state s b t i=r := by
  rw [admissible]
  cases h : openAt (calendar b d (tape xs)) i t
  · simp [detail,h]
  have k : i<b.units := of_decide_eq_true ((Bool.and_eq_true ..).mp h).1
  cases u : accept b d s xs <;> cases y : surveyed s <;> simp [detail,h,k,read,u,y]

theorem counted (b d s xs t i a) (h : report b d s xs t=some a) (r : Result) :
    (∃ z, detail b d s xs t i=some (z,r)) ↔
    openAt (calendar b d (tape xs)) i t=true ∧ state s b t i=r := by
  simp only [each]
  exact ⟨fun ⟨_,_,o,_,w⟩ => ⟨o,w⟩, fun ⟨o,w⟩ => ⟨_,⟨_,h⟩,o,rfl,w⟩⟩

theorem exhausted (b d s xs t i p) (u : p ∈ xs)
    (l : p.send.what.part.covers i=true) (d0 : p.send.time.through t=true) :
    detail b d s xs t i=none := by
  have e : openAt (calendar b d (tape xs)) i t=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have q := (List.all_eq_true ..).mp ((Bool.and_eq_true ..).mp h).2
    have y := q (p.send.what.part,p.send.time)
      (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨p,u,rfl⟩,rfl⟩)
    simp [l,Moment.before_iff] at y
    rw [Moment.through_iff] at d0
    omega
  simp [detail,e]
end Dogma.Edict.Passage.Picture
