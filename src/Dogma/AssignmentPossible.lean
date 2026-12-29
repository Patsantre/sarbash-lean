import Dogma.AssignmentDocket
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession

theorem ask_iff (v c f t cut) :
    ask v c f t cut = .ok .yes ↔
      ∃ s z, book v c f (proposed f t 0 f.counter.b.units) t cut = .ok (some (s,z)) := by
  simp only [book_iff,Record,←assess_iff]
  cases h : assess v c f t cut with
  | error r => simp [ask,h,Except.map]
  | ok y =>
    simp only [ask,h,Except.map,Except.ok.injEq,candidate_iff]
    constructor
    · rintro ⟨d,z,hz⟩
      exact ⟨y,z,rfl,Or.inr (born d).1,d,hz⟩
    rintro ⟨s,z,rfl,_,d,hz⟩
    exact ⟨d,z,hz⟩

theorem reissue {v c f n t cut s z}
    (ok : book v c f n t cut = .ok (some (s,z))) (id q) (positive : 0<q) :
    ∃ y, book v c f (proposed f t id q) t cut = .ok (some (s,y)) := by
  obtain ⟨g,_,d,m,pos,_,l,r,_⟩ := (book_iff ..).mp ok
  have hq : ∃ y, close (start f s) q=some y := by
    simp only [close]
    split
    · omega
    exact ⟨_,rfl⟩
  have act := (born d).1
  obtain ⟨h,arr,date,verdict⟩ := d
  have avail := replacement _ _ _ _ h arr verdict id q positive
  obtain ⟨a,b,_,_,j,k,_⟩ := h
  have hs : Links f s (proposed f t id q) :=
    ⟨a,b,rfl,rfl,j,k,rfl,rfl,rfl,g.2.1⟩
  obtain ⟨y,hy⟩ := hq
  exact ⟨y,(book_iff ..).mpr
    ⟨g,Or.inr act,⟨hs,rfl,date,avail⟩,(consume_iff ..).mp hy⟩⟩

theorem possible (v c f t cut) :
    ask v c f t cut = .ok .yes ↔
      ∃ n s z, book v c f n t cut = .ok (some (s,z)) := by
  rw [ask_iff]
  constructor
  · rintro ⟨s,z,h⟩
    exact ⟨_,s,z,h⟩
  rintro ⟨n,s,z,h⟩
  obtain ⟨_,res,_,_,b,_⟩ := account h
  obtain ⟨y,g⟩ := reissue h 0 f.counter.b.units (by omega)
  exact ⟨s,y,g⟩

end Dogma.Offset.Triangle.ByAssignment.Current
