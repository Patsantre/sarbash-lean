import Dogma.CivilAction
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action
open Timing Timing.Civil



def readings (a t o v) (ks : List Clause) := ks.map fun k => (k,compute a t o v k)

theorem readings_iff (a t o v ks k z) :
    (k,z) ∈ readings a t o v ks ↔ k ∈ ks ∧ compute a t o v k=z := by
  simp [readings]
  exact ⟨fun ⟨_,m,e,h⟩ => e ▸ And.intro m h,fun ⟨m,h⟩ => ⟨k,m,rfl,h⟩⟩

def common (a : Agreement) (t : Moment) (o : Day) (v : ShortMonth) (ks : List Clause) : Option (Option Outcome) :=
  match ks with
  | [] => none
  | k::us => do
    let value ← compute a t o v k
    if us.all (fun u => compute a t o v u == some value) then some value else none

theorem common_iff (a t o v ks z) :
    common a t o v ks=some z ↔ (∃ k, k ∈ ks) ∧ ∀ k ∈ ks, compute a t o v k=some z := by
  cases ks with
  | nil => simp [common]
  | cons k us =>
    rw [and_iff_right (show ∃ w, w ∈ k::us from ⟨k,.head _⟩)]
    simp only [common,Option.bind_eq_bind,Option.bind_eq_some,List.forall_mem_cons]
    constructor
    · rintro ⟨w,g,s⟩
      split at s
      next h => cases s; exact ⟨g,by simpa [List.all_eq_true] using h⟩
      contradiction
    rintro ⟨g,h⟩
    refine ⟨z,g,?_⟩
    rw [if_pos (by simpa [List.all_eq_true] using h)]

theorem conflict {a t o v ks k l}
    (i : k ∈ ks) (j : l ∈ ks) (h : compute a t o v k ≠ compute a t o v l) :
    common a t o v ks=none := by
  cases e : common a t o v ks with
  | none => rfl
  | some z =>
    have u := ((common_iff ..).mp e).2
    exact (h ((u k i).trans (u l j).symm)).elim

theorem hours (a t o v k e r d) :
    compute a t o v k=some (some ⟨e,.clock r d⟩) ↔
    Ready a t o ∧ Starts a t k e ∧ a.unit=.hours ∧ e.time.pos<1440 ∧ r.pos<1440 ∧
      Hours.minute r=Hours.minute e.time+60*a.count ∧ d=walk o r.day := by
  rw [effective,clock_iff]

theorem interval (a t o v k e w d) :
    compute a t o v k=some (some ⟨e,.interval w d⟩) ↔
      Ready a t o ∧ Starts a t k e ∧
        ∃ n, Count v (walk o e.time.day) a.count n a.unit ∧ w.start=e.time.day+1 ∧
          w.last=e.time.day+n ∧ d=walk o w.last := by
  rw [effective]
  apply and_congr_right; intro ok
  have ad := (CivilTerm.admissible_iff ..).mpr ok.1
  exact and_congr_right fun _ => interval_iff _ _ _ _ _ _ _ ad.2 (positive _ _ _ ad)

theorem noDay (a t o v k e i n) :
    compute a t o v k=some (some ⟨e,.absentNumber i n⟩) ↔
    Ready a t o ∧ Starts a t k e ∧ (a.unit=.years ∨ a.unit=.months) ∧ v=.unresolved ∧
      i=endIndex (walk o e.time.day) a.count a.unit ∧
      n=(walk o e.time.day).number ∧ size i<n := by
  rw [effective,missing_iff]

end Dogma.ExchangeTime.Linked.CivilTerm.Action
