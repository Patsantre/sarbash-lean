import Dogma.PluralSchedule
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.External.Schedule
open Active

def Known (x : History) (ts : List Moment) (t : Moment) := t∈marks x ∨ t∈ts
def Covered (x : History) (ts : List Moment) (es : List Letter) :=
  ∀ e∈es,Known x ts e.time

theorem identity (x ts t) (h : t∈marks x) : Clock.encode (marks x) ts t=t :=
  Clock.fixed _ _ _ h

theorem atMark (x ts t u) (k : Known x ts t) (j : u∈marks x) :
    (Clock.encode (marks x) ts t).earlier u=t.earlier u ∧
    u.through (Clock.encode (marks x) ts t)=u.through t ∧
    (Clock.encode (marks x) ts t).through u=t.through u ∧
    (Clock.encode (marks x) ts t=u ↔ t=u) := by
  have p := Clock.order (marks x) ts t u k (.inl j)
  have w := Clock.order (marks x) ts u t (.inl j) k
  rw [identity _ _ _ j] at p w
  exact ⟨p.1,w.2.1,p.2⟩

theorem stillLate (x ts t d k) (q : Known x ts t) :
    late x.c.atDebt d k (Clock.encode (marks x) ts t)=late x.c.atDebt d k t := by
  rw [Bool.eq_iff_iff,late_iff,late_iff]
  apply and_congr
  · apply exists_congr;intro s
    apply and_congr_right; intro m
    rw [(atMark x ts _ _ q ((closed x).2.1 s m)).2.1,
        (atMark x ts _ _ q ((closed x).1.2.2.2.1 s m)).1]
  · apply not_congr
    apply exists_congr;intro u
    apply and_congr_right;intro e
    rw [(atMark x ts _ _ q ((closed x).1.2.2.1 u e)).2.1]

theorem atTime (s t) : Moment.earlier s (after t)=s.through t := by
  apply Bool.eq_iff_iff.mpr
  simp only [after,Moment.before_iff,Moment.through_iff]
  omega

theorem effective (x ts t d e) (h : t∈marks x) (k : Known x ts (e : Letter).time) :
    live x.c.atDebt d (after t) (change x ts e)=live x.c.atDebt d (after t) e := by
  simp only [live,change,atTime,stillLate x ts _ d _ k,
    (atMark x ts _ _ k (closed x).1.2.1).2.1,(atMark x ts _ _ k h).2.2.1]

theorem any {α β : Type} (xs : List α) (f : α → β) (g : β → Bool) (u : α → Bool)
    (a : ∀ e∈xs,g (f e)=u e) : (xs.map f).any g=xs.any u := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.any_cons,List.any_cons,a e (by simp)]
    rw [ih (fun y m => a y (List.mem_cons_of_mem _ m))]

theorem first (x ts t d v es) (h : t∈marks x) (a : Covered x ts es)
    (e) (m : e∈es) :
    selected v x.c.atDebt d (after t) (es.map (change x ts)) (change x ts e)=
      selected v x.c.atDebt d (after t) es e := by
  rw [selected,selected,effective x ts t d e h (a e m)]
  have g : (es.map (change x ts)).any (blocks x.c.atDebt d (after t) (change x ts e))=
      es.any (blocks x.c.atDebt d (after t) e) := by
    apply any
    intro w b
    simp only [blocks,effective x ts t d w h (a w b)]
    rw [show (change x ts w).time.earlier (change x ts e).time=w.time.earlier e.time
       from (Clock.order _ _ _ _ (a w b) (a e m)).1]
  rw [g]

theorem sameCandidates (x ts t d v es) (h : t∈marks x) (a : Covered x ts es) :
    candidates v x.c.atDebt d (after t) (es.map (change x ts))=
    candidates v x.c.atDebt d (after t) es := by
  let f := selected v x.c.atDebt d (after t) (es.map (change x ts))
  let g := selected v x.c.atDebt d (after t) es
  have u (ys : List Letter) (b : ∀ y∈ys,f (change x ts y)=g y) :
      (ys.map (change x ts)).filter f=(ys.filter g).map (change x ts) := by
    induction ys with
    | nil => rfl
    | cons z zs ih =>
      have c := ih (fun i k => b i (List.mem_cons_of_mem _ k))
      cases k : g z <;> simp [b z (by simp),k,c]
  have k := u es (first _ _ _ _ _ _ h a)
  unfold candidates
  rw [k,List.map_map]
  rfl

theorem address (x ts t d v es) (h : t∈marks x) (a : Covered x ts es) :
    target v x.c.atDebt d (after t) (es.map (change x ts))=
    target v x.c.atDebt d (after t) es := by
  have k := any es (change x ts) (live x.c.atDebt d (after t)) (live x.c.atDebt d (after t))
    (fun e m => effective x ts t d e h (a e m))
  simp only [target,free,k,sameCandidates x ts t d v es h a]

end Dogma.Plural.External.Schedule
