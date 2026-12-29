import Dogma.InboxFacts
import Dogma.ImmediateObstruction
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {z : Integrated.Report} {ys : List Rated} {b : Hearing} {k : Series.Version} {a : Series.Entry}

theorem projected (h : Accepted i s q z u ys b k) :
    inventory i q.discharge=.ok (k.course.map replay) := by
  obtain ⟨_,_,ev,_,_,_,d,_,_,tags,ids,f⟩ := sameBook h
  refine (inventory_iff ..).mpr ⟨z,u.duty,(Integrated.graph.mp ev).1,(Integrated.graph.mp ev).2,
    (duty_iff ..).mp d,?_⟩
  rw [← ids,← tags,List.map_map]
  have sameRows (l : List Series.Entry) (f g : Series.Entry → RegisterLine)
      (eq : ∀ a ∈ l, f a=g a) : l.map f=l.map g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map,eq a (.head _),ih (fun b m => eq b (.tail _ m))]
  apply sameRows
  intro a mem
  obtain ⟨_,c,_,p⟩ := f a mem
  have same : Series.origin a=c.source := (Pair.matchSource _ _ _ p).2.2.1
  simp only [Function.comp_apply,replay,same]
  have j := p.2
  rw [j]
  rfl


open ReturnToDebtor (View view claim moment cashOnly)
theorem exactClaim (h : Accepted i s q z u ys b k) (x : a ∈ k.course) (d c n r) :
    (view s q b a).event.decision=.due d c n r ↔ claim (view s q b a) q.plan.trigger d c n r := by
  change a.row.result=.due d c n r ↔ _
  rw [← (determined h x).2.2.2.1,Common.assess_iff,claim,moment]
  have m := cashOnly a.history (Hearing.rights s q b a)
  unfold Supported
  simp only [view,inspectLine,and_assoc] at *
  exact and_congr_right' (by
    repeat rw [←and_assoc] at *
    exact and_congr (and_congr (and_congr (and_congr (and_congr m Iff.rfl) Iff.rfl)
      Iff.rfl) Iff.rfl) Iff.rfl)




structure Result where
  letters : List Rated
  missed : Bool
  common : List Path
  items : List ReturnToDebtor.View
  deriving Repr, DecidableEq

def display (s : Packet) (q : Question) (ys : List Rated) (b : Hearing) (k : Series.Version) : Result :=
  ⟨ys,missed s b.letter q.plan.notice.trigger,Hearing.active s q b k,
    k.course.map (view s q b)⟩

def explain (s : Packet) (q : Question) (ls : List (List Rated × Hearing)) :=
  ls.bind fun p => (Hearing.accepts s q p.2).map (display s q p.1 p.2)



def review (i : Integrated.Request) (s : Packet) (q : Question) :=
  (inventory i q.discharge,(read i s q).map fun r =>
    (r.obligation, r.hearings.map (explain s q)))

theorem evidence (i s q) : (review i s q).1=inventory i q.discharge := rfl

theorem graph (i s q u t) :
    (∃ ts, (review i s q).2=.ok (u,.ok ts) ∧ t ∈ ts) ↔
      ∃ z ys b k, Accepted i s q z u ys b k ∧ display s q ys b k=t := by
  constructor
  · rintro ⟨ts,h,p⟩
    cases g : read i s q with
    | error => simp [review,g,Except.map] at h
    | ok r =>
      obtain ⟨z,u',rs⟩ := r
      cases rs with
      | error => simp [review,g,Except.map] at h
      | ok bs =>
        simp only [review,g,Except.map,Except.ok.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        unfold explain at p
        obtain ⟨⟨ys,b⟩,m,k'⟩ := Joint.collect.mp p
        obtain ⟨k,j,rfl⟩ := List.mem_map.mp k'
        exact ⟨z,ys,b,k,⟨bs,g,m,j⟩,rfl⟩
  · rintro ⟨z,ys,b,k,⟨bs,g,m,j⟩,rfl⟩
    refine ⟨explain s q bs,by simp [review,g,Except.map],?_⟩
    unfold explain
    exact Joint.collect.mpr ⟨(ys,b),m,List.mem_map.mpr ⟨k,j,rfl⟩⟩

variable {ts : List Result} {t : Result}

theorem legal (ok : (review i s q).2=.ok (u,.ok ts)) (m : t ∈ ts) :
    t.items≠[] ∧ Admissible s t.letters ∧
    (t.missed=true ↔ Breach s t.letters q.plan.notice.trigger) ∧
    ∃ z π, Integrated.evaluate i strict=.ok z ∧ PlanCheck.Compatible z.answer π ∧
      PlanCheck.Across i.input z.answer π ∧
      t.items.map (fun x => x.event.source)=Series.sources z u.duty := by
  obtain ⟨z,ys,b,k,h,rfl⟩ := (graph ..).mp ⟨_,ok,m⟩
  obtain ⟨π,_,e,p,w,_,_,_,ne,a,r,_⟩ := sameBook h
  obtain ⟨_,_,l,rfl,_⟩ := (accepted_iff ..).mp h
  refine ⟨?_,l,(missed_iff ..).trans (lapse _ _ _ l),z,π,e,p,w,?_⟩
  · cases e : k.course with
    | nil => exact False.elim (ne e)
    | cons => simp [display,e]
  · simp only [display,List.map_map]
    exact a.trans r

theorem common_iff (ok : (review i s q).2=.ok (u,.ok ts)) (m : t ∈ ts) (r) :
    r ∈ t.common ↔ ∀ x ∈ t.items, ReturnToDebtor.Choice.Open x r := by
  obtain ⟨z,ys,b,k,h,rfl⟩ := (graph ..).mp ⟨_,ok,m⟩
  change r ∈ Hearing.active s q b k ↔ ∀ x ∈ k.course.map (view s q b), ReturnToDebtor.Choice.Open x r
  rw [shared h]
  constructor
  · intro a x j
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp j
    exact a y l
  · intro a y j;exact a _ (List.mem_map.mpr ⟨y,j,rfl⟩)

theorem debtor_iff (ok : (review i s q).2=.ok (u,.ok ts)) (m : t ∈ ts)
    {x} (j : x ∈ t.items) (d c n r) :
    x.event.decision=.due d c n r ↔ claim x q.plan.trigger d c n r := by
  obtain ⟨z,ys,b,k,h,rfl⟩ := (graph ..).mp ⟨_,ok,m⟩
  obtain ⟨a,w,rfl⟩ := List.mem_map.mp j
  exact exactClaim h w d c n r

theorem dueExists (ok : (review i s q).2=.ok (u,.ok ts)) (origin d c n r) :
    (∃ t ∈ ts, ∃ x ∈ t.items, x.event.source=origin ∧ x.event.decision=.due d c n r) ↔
      ∃ z ys b k a, Accepted i s q z u ys b k ∧ a ∈ k.course ∧ Series.origin a=origin ∧
        claim (view s q b a) q.plan.trigger d c n r := by
  constructor
  · rintro ⟨t,p,x,m,j,e⟩
    obtain ⟨z,ys,b,k,h,rfl⟩ := (graph ..).mp ⟨_,ok,p⟩
    obtain ⟨a,w,rfl⟩ := List.mem_map.mp m
    exact ⟨z,ys,b,k,a,h,w,j,(exactClaim h w ..).mp e⟩
  · rintro ⟨z,ys,b,k,a,h,w,j,r⟩
    obtain ⟨rs,k₁,k₂⟩ := (graph i s q u (display s q ys b k)).mpr ⟨z,ys,b,k,h,rfl⟩
    have eq := Except.ok.inj (Prod.mk.inj (Except.ok.inj (k₁.symm.trans ok))).2
    subst rs
    exact ⟨_,k₂,_,List.mem_map.mpr ⟨a,w,rfl⟩,j,(exactClaim h w ..).mpr r⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox
