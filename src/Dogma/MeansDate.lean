import Dogma.MeansQuestion
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset

def withAnswer (a : Docket) (q : Option Answer) : Docket :=
  {a with history:={a.history with answer:=q}}

theorem beforeReply (a : Docket) (r : Answer) (t : Moment) (k : r.time.through t=false) :
    visibleHistory (withAnswer a (some r)).history t =
      visibleHistory (withAnswer a none).history t := by
  simp [visibleHistory,withAnswer,Option.filter,k]

theorem beforeReceipt (a : Docket) (r : Answer) (t u : Moment)
    (later : u.through t=false) :
    visibleHistory (withAnswer a (some {r with what:={r.what with received:=some u}})).history t =
      visibleHistory (withAnswer a (some {r with what:={r.what with received:=none}})).history t := by
  cases e : r.time.through t <;> simp [visibleHistory,withAnswer,Option.filter,later,e]

theorem sameDate (v : View) (a : Docket) (x y : Option Answer) (t : Moment)
    (same : visibleHistory (withAnswer a x).history t=visibleHistory (withAnswer a y).history t) :
    consult v (withAnswer a x) t = consult v (withAnswer a y) t := by
  have j : hear (withAnswer a x) t = hear (withAnswer a y) t := by
    unfold hear
    rw [same]
    rfl
  unfold consult
  rw [j]
  have g (q p w s xs) :
      Quota.play q p (withAnswer a x) w s xs=Quota.play q p (withAnswer a y) w s xs := by
    induction xs generalizing s with
    | nil => rfl
    | cons e es ih =>
      have h : Quota.post q p (withAnswer a x) w s e=Quota.post q p (withAnswer a y) w s e := rfl
      rw [Quota.play,Quota.play,h]
      simp only [ih]
  have i (c n) : opinion v (withAnswer a x) t n c=opinion v (withAnswer a y) t n c := by
    unfold opinion Quota.account
    simp only [g]
    rfl
  simp only [i]
  rfl

theorem noFuture (v : View) (a : Docket) (r : Answer) (t : Moment)
    (k : r.time.through t=false) (n : Nat) :
    ask v (withAnswer a (some r)) t n=ask v (withAnswer a none) t n := by
  unfold ask
  rw [sameDate v a _ _ t (beforeReply a r t k)]

theorem paperIDs (a : Docket) (t : Moment) (n : Nat)
    (h : HearingAt a t n) (e : Register.Event) (l : e ∈ Register.through a.entries t)
    (k p : Nat) (z : e.what=.delivery k p) :
    k ≠ a.history.request.uid ∧
    (∀ q, (visibleHistory a.history t).answer=some q → k≠q.uid) ∧
    ∀ f ∈ Register.through a.entries t, k≠f.uid := by
  obtain ⟨_,_,_,_,_,_,_,_,_,j,_⟩ := h
  have i := j e l
  simp only [distinct,Bool.and_eq_true] at i
  have g := i.1.1.2
  simp [actFresh,z,fresh,List.all_eq_true] at g
  obtain ⟨⟨w,b⟩,u⟩ := g
  refine ⟨Ne.symm w,?_,u⟩
  intro q m;rw [m] at b
  simp [Option.all] at b
  exact Ne.symm b

theorem nonempty (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows) :
    ∃ z, r.maySeek.allows z=true := by
  obtain ⟨_,_,n,s,h,j,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp l
  obtain ⟨u,d,_⟩ := numeric _ _ _ _ _ _ h j
  have x := (live _ _ (Register.used s a.facts.principal.b.key) 0 u (by simpa using d)).1
  simp only [report]
  exact ⟨_,(amounts_iff _ _ _ _ _ _ _ _ u d).mpr
    ⟨_,0,by simpa using x,by simp [admissible],rfl⟩⟩

theorem zeroOnly (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows)
    (enough : min r.refusedOrLate r.booked.principalLeft ≤ max r.canOffset r.canDebit)
    (z : Nat) : r.maySeek.allows z=true ↔ z=0 := by
  have g := barrier _ _ _ _ ok _ _ l enough
  obtain ⟨y,k⟩ := nonempty _ _ _ _ ok _ _ l
  rw [g y k] at k
  exact ⟨g z,fun e => e.symm ▸ k⟩

theorem notTwice (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows)
    (h : Quota.applies v.quota a.facts c.path=true) :
    r.booked.net + r.canOffset ≤ a.facts.ban.scope.above := by
  obtain ⟨_,_,n,s,g,j,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp l
  have k := (Quota.safeAccount _ _ _ _ _ _ j (eligible _ _ _ g).2).2.2 h
  have m := (Quota.left_iff v.quota a.facts s c.path
    (maxNet v.repeatRule v.law a.facts t s c.path) _).mp (Nat.le_refl _)
  have b := m.2 h
  simp only [report,observed,Quota.availableNow]
  unfold Quota.still at b;omega
end Dogma.Secondary.Means.Instant
