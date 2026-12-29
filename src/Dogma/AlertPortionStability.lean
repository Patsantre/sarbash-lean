import Dogma.AlertPortion



set_option autoImplicit false

namespace Dogma.Personal.Alert.Portion
open Arrangement Arrangement.Source
open Transfer Transfer.SuretyOutcome
open Papers.Listing.Bundle (unpaid)
open OriginalReceipt (Fits booked)

theorem oldReview (c a f w v y) :
    Surplus.review c a f w v = some y ↔ Fits c a ∧ review c a f w v = some y := by
  rw [Surplus.review_iff,review_iff,OriginalReceipt.old_iff]
  constructor
  · rintro ⟨s,⟨b,t⟩,l,u,k,e⟩
    exact ⟨b,s,t,l.trans (OriginalReceipt.amounts t).2.1,u,k,e⟩
  · rintro ⟨b,s,t,l,u,k,e⟩
    exact ⟨s,⟨b,t⟩,l.trans (OriginalReceipt.amounts t).2.1.symm,u,k,e⟩


theorem oldAnswer (c a f w v q d k) :
    Surplus.canRaise c a f w v q d = some k ↔
    Fits c a ∧ canRaise c a f w v q d = some k := by
  simp only [Surplus.canRaise,canRaise,bind,Option.bind_eq_some,oldReview,and_assoc,
    exists_and_left]

theorem oldNone (c a f w v q d) :
    Surplus.canRaise c a f w v q d = none ↔ ¬ Fits c a ∨ ¬ Scope c a f q d := by
  rw [← outside_iff]
  cases l : Surplus.canRaise c a f w v q d with
  | none =>
    simp only [true_iff]
    by_cases b : Fits c a
    · right
      cases h : canRaise c a f w v q d with
      | none => rfl
      | some k => rw [(oldAnswer ..).mpr ⟨b,h⟩] at l; contradiction
    exact .inl b
  | some k =>
    obtain ⟨b,h⟩ := (oldAnswer ..).mp l
    simp [h,b]



theorem originalAnswer (c a f w v q r) :
    reconsider c a f w v q = some r ↔ Fits c a ∧
      ∃ y, review c a f w v = some y ∧ Surplus.Apart a.previous f ∧
        y.initial.inclusive.extra = 0 ∧ q = y.title.successor ∧ r = Surplus.statement y := by
  simp only [Surplus.oldReview,oldReview,and_assoc,exists_and_left]

theorem rejected_iff (c a) :
    ¬ Fits c a ↔ ∃ m, c.i.totalPaymentLimit = some m ∧
      m < unpaid c a ∧ m < a.actual.what.units := by
  cases h : c.i.totalPaymentLimit <;> simp [Fits,OriginalReceipt.cap,h] <;> omega

def gross (a : Joint) (n : Nat) :=
  {a with actual := {a.actual with what := {a.actual.what with units := n}}}

theorem sameAmount_iff (c a n) :
    booked c (gross a n) = booked c a ↔ n = a.actual.what.units ∨
      min (unpaid c a) (OriginalReceipt.cap c (unpaid c a)) ≤ min n a.actual.what.units := by
  change min (min (unpaid c a) n) (OriginalReceipt.cap c (unpaid c a)) =
    min (min (unpaid c a) a.actual.what.units) (OriginalReceipt.cap c (unpaid c a)) ↔ _
  omega



theorem sameTransfer (c a n) (same : booked c (gross a n) = booked c a) :
    OriginalReceipt.transfer c (gross a n) = OriginalReceipt.transfer c a := by
  have le (b : Joint) : booked c b ≤ b.actual.what.units :=
    Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_right ..)
  have left : booked c a ≤ n := same ▸ le (gross a n)
  have right := le a
  have equivalent (z) :
      OriginalReceipt.transfer c (gross a n) = some z ↔
      OriginalReceipt.transfer c a = some z := by
    simp only [OriginalReceipt.convey_iff,Papers.convey_iff,OriginalReceipt.record,same]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
    change Law (OriginalReceipt.atAmount c (gross a n) (unpaid c a) (booked c a)).payment a.cut ↔ _
    simp only [Law,Cession.Paid,OriginalReceipt.atAmount,Papers.Listing.Bundle.account,
      fund,gross,Transfer.remaining,left,right]
  cases t : OriginalReceipt.transfer c a with
  | some z => exact (equivalent z).mpr t
  | none =>
    cases l : OriginalReceipt.transfer c (gross a n) with
    | none => rfl
    | some z => rw [(equivalent z).mp l] at t; contradiction

theorem stable (c a n f w v) (same : booked c (gross a n) = booked c a) :
    review c (gross a n) f w v = review c a f w v ∧
    (∀ q d, canRaise c (gross a n) f w v q d = canRaise c a f w v q d) ∧
    ∀ x r d, contest c (gross a n) f x w v r d = contest c a f x w v r d := by
  have eq : review c (gross a n) f w v = review c a f w v := by
    rw [review,review,sameTransfer c a n same]
    rfl
  have k (q d) : canRaise c (gross a n) f w v q d = canRaise c a f w v q d := by
    rw [canRaise,canRaise,eq]
  refine ⟨eq,k,?_⟩
  intro x r d
  rw [contest,contest,k]
  rfl



theorem atLimit (c : Cover) (a : Joint) (f w v q d n)
    (limit : c.i.totalPaymentLimit = some a.actual.what.units)
    (debt : a.actual.what.units < unpaid c a) (more : a.actual.what.units < n) :
    Surplus.canRaise c (gross a n) f w v q d = none ∧
    canRaise c (gross a n) f w v q d = Surplus.canRaise c a f w v q d := by
  have fits : Fits c a := by
    rw [Fits,OriginalReceipt.cap,limit]
    exact Nat.min_le_right ..
  have same : booked c (gross a n) = booked c a := by
    rw [sameAmount_iff]
    simp [OriginalReceipt.cap,limit]
    <;> omega
  refine ⟨(oldNone ..).mpr (.inl ((rejected_iff ..).mpr ⟨_,limit,debt,more⟩)),?_⟩
  rw [(stable c a n f w v same).2.1]
  cases t : canRaise c a f w v q d with
  | some k => exact ((oldAnswer ..).mpr ⟨fits,t⟩).symm
  | none => exact ((oldNone ..).mpr (.inr ((outside_iff ..).mp t))).symm



theorem newPrice (c : Cover) (a : Joint) (f : File) (w v) (q : Bond) (d n)
    (old : 0 < f.p.amount) (pos : 0 < n) :
    (inquire c a.birth a.previous a.complete (Surplus.resize f n)
      (filing c (Surplus.resize f n)) w v).map Surplus.communication =
    (inquire c a.birth a.previous a.complete f (filing c f) w v).map Surplus.communication ∧
    (q.units ≤ f.p.amount → q.units ≤ n →
      canRaise c a (Surplus.resize f n) w v q d = canRaise c a f w v q d) := by
  constructor
  · simp only [inquire,if_true]
    exact Surplus.sameDuty _ _ _ _ _ _ _ _ old pos
  intro l r
  have ok : Surplus.Facts c a.birth a.previous a.complete (Surplus.resize f n) ↔
      Surplus.Facts c a.birth a.previous a.complete f := by
    rw [← Surplus.admissible,← Surplus.admissible]
    simp only [Surplus.accepts,Surplus.resize,old,pos,true_and]
    <;> rfl
  have s : Scope c a (Surplus.resize f n) q d ↔ Scope c a f q d := by
    unfold Scope
    rw [ok]
    have t : q.units ≤ (Surplus.resize f n).p.amount := r
    simp only [l,t,true_and]
    rfl
  cases h : canRaise c a f w v q d with
  | none => exact (outside_iff ..).mpr (fun m => (outside_iff ..).mp h (s.mp m))
  | some k =>
    obtain ⟨scope,t⟩ := (canRaise_iff ..).mp h
    exact (canRaise_iff ..).mpr ⟨s.mpr scope,t⟩

open Secondary.Triangle (Money)

def past (ps : List Money) (t : Moment) := ps.filter (fun e => e.time.earlier t)

private theorem pastKeys (ks : List Key) (ps : List Money) (t : Moment)
    (h : EventKeys.Unique (ks ++ ps.map Item.uid)) :
    EventKeys.Unique (ks ++ (past ps t).map Item.uid) := by
  induction ks with
  | nil => exact Surplus.filterOnce _ h _
  | cons i ks ih =>
    cases h with
    | add fresh tail =>
      refine .add ?_ (ih tail)
      intro mem
      apply fresh
      change i ∈ ks ++ (past ps t).map Item.uid at mem
      change i ∈ ks ++ ps.map Item.uid
      rw [Dogma.Joint.append] at mem ⊢
      apply mem.imp_right
      intro p
      obtain ⟨e,m,id⟩ := List.mem_map.mp p
      exact List.mem_map.mpr ⟨e,(List.mem_filter.mp m).1,id⟩

private theorem earlierTrigger {c f w t} (u : Moment.through t f.stop = true)
    (h : Trigger c {f with stop := t} w) : Trigger c f w := by
  have lift (e k start) (p : Delivered c {f with stop := t} e k start) :
      Delivered c f e k start := by
    obtain ⟨a,b,d,i,l,r⟩ := p
    refine ⟨a,b,d,i,l,?_⟩
    change e.time.earlier t = true at r
    simp only [Moment.before_iff,Moment.through_iff] at u r ⊢
    omega
  rcases h with ⟨mode,e,m,p⟩ | ⟨k,s,suit,e,m,p⟩
  · exact Or.inl ⟨mode,e,m,lift _ _ _ p⟩
  · exact Or.inr ⟨k,s,suit,e,m,lift _ _ _ p⟩




theorem earlier {c birth ps ok f x w v b}
    (h : inquire c birth ps ok f x w v = some b) (t : Moment)
    (after : f.p.called.earlier t = true) (u : t.through f.stop = true) :
    ∃ y, inquire c birth (past ps t) ok {f with stop := t} x w v = some y ∧
      ∀ d, (d ∈ y.instruction.mustTell ↔
        Trigger c {f with stop := t} w ∧ Surplus.Available {f with stop := t} d) ∧
        (d ∈ y.instruction.mustTell → d ∈ b.instruction.mustTell) := by
  obtain ⟨p,a,rfl⟩ := (inquire_iff ..).mp h
  have cut : Surplus.Facts c birth (past ps t) ok {f with stop := t} := by
    refine ⟨a.names,a.complete,a.born,Trace.ordered_subset a.ordered _,?_,after,a.suit,
      a.positive,a.cover,pastKeys _ _ t a.events,a.issues,a.papers,a.standard⟩
    intro e m
    obtain ⟨mem,early⟩ := List.mem_filter.mp m
    exact ⟨(a.payments e mem).1,early,(a.payments e mem).2.2⟩
  have early := (Surplus.ask_iff c birth (past ps t) ok {f with stop := t} w v _).mpr ⟨cut,rfl⟩
  have late := (Surplus.ask_iff c birth ps ok f w v _).mpr ⟨a,rfl⟩
  refine ⟨_,(inquire_iff ..).mpr ⟨p,cut,rfl⟩,?_⟩
  intro d
  rw [Surplus.duty early,Surplus.duty late,trigger_iff cut,trigger_iff a]
  refine ⟨Iff.rfl,?_⟩
  rintro ⟨g,m,e⟩
  refine ⟨earlierTrigger u g,m,?_⟩
  change d.available.earlier t = true at e
  simp only [Moment.before_iff,Moment.through_iff] at u e ⊢
  omega

end Dogma.Personal.Alert.Portion
