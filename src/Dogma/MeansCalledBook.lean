import Dogma.MeansCalledAnswer
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant.Called
open Offset

theorem intact (w : Calendar) (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult w v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows) :
    r.booked.principalLeft + (r.booked.cash+r.booked.net) = a.facts.principal.b.units ∧
    r.canOffset ≤ r.booked.principalLeft ∧ r.canOffset ≤ r.booked.oppositeLeft ∧
    r.canDebit ≤ r.booked.principalLeft ∧
    ∀ z, r.maySeek.allows z=true → z ≤ r.booked.principalLeft ∧
      z ≤ r.refusedOrLate ∧ z ≤ a.relation.bound := by
  obtain ⟨_,_,n,s,h,j,rfl⟩ := (found_iff _ _ _ _ _ ok _ _).mp l
  obtain ⟨u,d,e⟩ := numeric _ _ _ _ _ _ _ h j
  simp only [report,observed]
  have m := capped v.repeatRule v.law a.facts t s c.path
  have b := (Quota.left_iff v.quota a.facts s c.path
    (maxNet v.repeatRule v.law a.facts t s c.path) _).mp (Nat.le_refl _)
  refine ⟨e,Nat.le_trans b.1 m.1,Nat.le_trans b.1 m.2,stillCounts _ _ _ _ _ _ _ (Nat.le_refl _),?_⟩
  intro z q
  have w := notSpent _ _ _ _ _ _ _ _ u d q
  exact ⟨by omega,w.2⟩

theorem notTwice (w : Calendar) (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult w v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows)
    (h : Quota.applies v.quota a.facts c.path=true) :
    r.booked.net + r.canOffset ≤ a.facts.ban.scope.above := by
  obtain ⟨_,_,n,s,g,j,rfl⟩ := (found_iff _ _ _ _ _ ok _ _).mp l
  have k := (Quota.safeAccount _ _ _ _ _ _ j (amountBound g).2).2.2 h
  have m := (Quota.left_iff v.quota a.facts s c.path
    (maxNet v.repeatRule v.law a.facts t s c.path) _).mp (Nat.le_refl _)
  have b := m.2 h
  simp only [report,observed,Quota.availableNow]
  unfold Quota.still at b;omega


theorem obstruction (w v a t rows) (h : consult w v a t=some rows)
    (c r) (l : (c,.found r) ∈ rows)
    (enough : r.booked.principalLeft ≤ r.canOffset)
    (z : Nat) (s : r.maySeek.allows z=true) :
    z=0 ∧ r.canOffset=r.booked.principalLeft ∧
      r.canOffset + r.booked.cash + r.booked.net=a.facts.principal.b.units := by
  obtain ⟨money,p,_,_,_⟩ := intact _ _ _ _ _ h _ _ l
  have hit : min r.refusedOrLate r.booked.principalLeft ≤ max r.canOffset r.canDebit :=
    Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans enough (Nat.le_max_left ..))
  exact ⟨zeroOnly _ _ _ _ _ h _ _ l hit z s,by omega,by omega⟩



theorem separateTerm {a : Docket}
    (h : fixed a=false) (t : Moment) : Mature t a.facts.principal.term := by
  cases e : a.facts.principal.term <;> simp [fixed,Mature,e] at *

end Dogma.Secondary.Means.Instant.Called
