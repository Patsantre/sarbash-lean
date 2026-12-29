import Dogma.CivilExchange
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.ExchangeTime.Linked.CivilTerm
open Timing Timing.Civil

theorem earned {a t o v e r} (h : inspect a t o v=some (some ⟨e,r⟩)) :
    Qualifies (basis (journal a)) e ∧ e.time.through t=true ∧
    (∀ x ∈ tape (journal a) t, Advance.Reached (basis (journal a)) t (tape (journal a) t) x →
      e.time.through x.time=true) := by
  have g := ((effective ..).mp h).2.1
  exact ⟨g.2.2.1.1,g.2.2.1.2.1,g.2.2.2⟩

theorem lastValid {a t o v e w d} (h : inspect a t o v=some (some ⟨e,.interval w d⟩)) :
    w.start=e.time.day+1 ∧ w.start≤w.last ∧ Valid d ∧
    (∀ k, walk o k=d ↔ k=w.last) ∧
    (∀ p, Timing.phase ⟨.contract,.dependent a.unit,some w⟩ p=.now ↔
      e.time.day<p.day ∧ p.day≤w.last) := by
  obtain ⟨pass,_,n,g,first,last,rfl⟩ := (window_iff ..).mp h
  have ok := (admissible_iff ..).mpr pass
  have len := count_pos _ _ _ _ _ (walkValid _ ok.2 _) (positive _ _ _ ok) g
  refine ⟨first,by omega,walkValid _ ok.2 _,fun k => sameDay _ _ _,?_⟩
  intro p; simp [Timing.now_iff,first]; omega

theorem monthEnd {a t o v e w d} (h : inspect a t o v=some (some ⟨e,.interval w d⟩))
    (month : a.unit=.months ∨ a.unit=.years) :
    EndDate v (walk o e.time.day) (if a.unit=.years then 12*a.count else a.count) d := by
  obtain ⟨_,_,n,g,_,last,rfl⟩ := (window_iff ..).mp h
  rw [last,walk_add]
  rcases month with m|m <;> simp [m,Count] at g ⊢ <;> exact g

theorem hourEnd {a t o v e r d} (h : inspect a t o v=some (some ⟨e,.clock r d⟩)) :
    Valid d ∧ Hours.phase ⟨.contract,e.time,a.count⟩ r=.now ∧
    ∀ p, p.pos<1440 → Hours.minute r<Hours.minute p →
      Hours.phase ⟨.contract,e.time,a.count⟩ p≠.now := by
  obtain ⟨pass,_,_,u,x,step,rfl⟩ := (hour_exact ..).mp h
  have ok := (admissible_iff ..).mpr pass
  refine ⟨walkValid _ ok.2 _,?_⟩
  rw [←(hour_iff _ _ _).mpr ⟨x,step⟩]
  exact onHour _ _ u (positive _ _ _ ok)

theorem invalid_iff (a t o v) : inspect a t o v=none ↔ ¬ AnyTerm a t o := by
  rw [←admissible_iff]
  unfold inspect
  split <;> rename_i h <;> simp only [Bool.and_eq_true,usable_iff] at h
  · exact ⟨fun n => by contradiction,fun n => (n h).elim⟩
  exact ⟨fun _ => h,fun _ => rfl⟩

end Dogma.ExchangeTime.Linked.CivilTerm
