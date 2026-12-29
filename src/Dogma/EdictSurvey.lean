import Dogma.EdictPassage
import Dogma.ImpedimentSurveys



set_option autoImplicit false
namespace Dogma.Edict.Passage.Picture
open Impediment (Route Survey fits Meets means)
open Impediment.Surveys (examine)

def mark (s : Schedule) (b : Bond) (t : Moment) (i : Nat) (x : Way) : Route :=
  {x.action with legal:=decide (x ∈ available b t i s.acts s.paths)}

def image (s : Schedule) (b : Bond) (t : Moment) (i : Nat) : Survey :=
  ⟨b,t,false,(s.paths.filter (physical b)).map (mark s b t i),s.allPaths,false⟩

def read (s : Schedule) (b : Bond) (t : Moment) (i : Nat) :=
  if surveyed s && decide (i<b.units) then
    some (examine (image s b t i),state s b t i) else none

theorem fits_mark (s b t i x) (h : physical b x=true) :
    (Meets b false (mark s b t i x) ↔ x ∈ available b t i s.acts s.paths) ∧
    Meets b false {(mark s b t i x) with legal:=true} := by
  have u := (means ..).mp (Bool.and_eq_true _ _ |>.mp h).2
  simp only [Meets] at u
  obtain ⟨a,d,c,_,e,v,_⟩ := u
  simp [Meets,mark,a,d,c,e,v]

theorem existsPath (s b t i) :
    (∃ x ∈ (image s b t i).routes, Meets b false x) ↔
    ∃ x ∈ s.paths, physical b x=true ∧
      ∀ g ∈ s.acts, covers b t i g=true → bars g x=false := by
  simp only [image,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,⟨x,⟨_,p⟩,rfl⟩,h⟩
    exact ⟨x,(jointly ..).mp ((fits_mark _ _ _ _ _ p).1.mp h)⟩
  rintro ⟨x,q,p,u⟩
  exact ⟨_,⟨x,⟨q,p⟩,rfl⟩,(fits_mark _ _ _ _ _ p).1.mpr ((jointly ..).mpr ⟨q,p,u⟩)⟩

theorem physically (s b t i) :
    (∃ x ∈ (image s b t i).routes, Meets b false {x with legal:=true}) ↔
    ∃ x ∈ s.paths, physical b x=true := by
  simp only [image,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,⟨x,p,rfl⟩,_⟩
    exact ⟨x,p⟩
  rintro ⟨x,k,h⟩
  exact ⟨_,⟨x,⟨k,h⟩,rfl⟩,(fits_mark _ _ _ _ _ h).2⟩

theorem allowed (s b t i) (k : known s=true) :
    examine (image s b t i)=.possible ↔ state s b t i=.canShip := by
  rw [Impediment.Surveys.can,mayShip,legal_iff]
  exact (existsPath ..).trans (by simp [k])

theorem denial (s b t i) (k : known s=true) :
    examine (image s b t i)=.legalQuestion ↔ view s b t i=.restricted := by
  rw [Impediment.Surveys.forbidden]
  change (¬∃ x ∈ (image s b t i).routes, Meets b false x) ∧ s.allPaths=true ∧
    (∃ x ∈ (image s b t i).routes, Meets b false {x with legal:=true}) ↔ _
  rw [existsPath,physically]
  simp only [view,k,if_true,Edict.denial]
  simp only [not_exists,not_and,Bool.not_eq_false]
  constructor
  · rintro ⟨h,y⟩
    refine ⟨?_,y⟩
    intro x a p
    apply Classical.byContradiction
    intro z
    exact h x a p (fun g v u => Bool.eq_false_iff.mpr (fun w => z ⟨g,v,u,w⟩))
  rintro ⟨h,y⟩
  refine ⟨?_,y⟩
  intro x a p r
  obtain ⟨g,v,u,w⟩ := h x a p
  exact Bool.false_ne_true ((r g v u).symm.trans w)
end Dogma.Edict.Passage.Picture
