import Dogma.InboxBasisChecks
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)




def Enough (s : Packet) (q : Question) : Prop :=
  full s=true ∨
  (s.scope q.plan.notice.trigger).expired=.yes ∧
    ((q.plan.notice.trigger=.delivery ∧ s.delivered.exhaustive=.yes ∧
      s.sent.exhaustive=.unknown ∧ s.sent.expired≠.conflict) ∨
     (q.plan.notice.trigger=.dispatch ∧ q.plan.notice.test=.literal ∧
      s.sent.exhaustive=.yes ∧ s.delivered.exhaustive=.unknown ∧ s.delivered.expired≠.conflict))

def enough (s : Packet) (q : Question) :=
  full s || ((s.scope q.plan.notice.trigger).expired==.yes &&
    match q.plan.notice.trigger with
    | .delivery => s.delivered.exhaustive==.yes && s.sent.exhaustive==.unknown &&
        s.sent.expired != .conflict
    | .dispatch => q.plan.notice.test==.literal && s.sent.exhaustive==.yes &&
        s.delivered.exhaustive==.unknown && s.delivered.expired != .conflict)

theorem enough_iff (s q) : enough s q=true ↔ Enough s q := by
  cases t : q.plan.notice.trigger <;> simp [Enough,enough,t,and_assoc]

theorem requiredScope (s q) (h : Enough s q) :
    (s.scope q.plan.notice.trigger).exhaustive=.yes ∧
    (q.plan.notice.test≠.literal → s.delivered.exhaustive=.yes) := by
  rcases h with a|⟨_,⟨v,d,_⟩|⟨v,l,d,_⟩⟩
  · simp only [full,Bool.and_eq_true,beq_iff_eq] at a
    cases q.plan.notice.trigger <;> exact ⟨by first | exact a.1 | exact a.2,fun _ => a.2⟩
  · rw [v];exact ⟨d,fun _ => d⟩
  · rw [v];exact ⟨d,fun k => False.elim (k l)⟩

theorem needsKnowledge (s q) (d : q.plan.notice.trigger=.dispatch)
    (l : q.plan.notice.test≠.literal) (h : s.delivered.exhaustive≠.yes) :
    enough s q=false := by
  simp [enough,d,bne_iff_ne,l,full,h]



structure Decision where
  breach : Bool
  together : List Path
  expenses : List ReturnToDebtor.View
  deriving Repr, DecidableEq

def keep (t : Result) : Decision := ⟨t.missed,t.common,t.items⟩

def choices (i : Integrated.Request) (s : Packet) (q : Question) :=
  (options s).bind fun ys =>
    let b := packetAt i s q ys
    (Hearing.accepts s q b).map (fun k => keep (display s q ys b k))

def readings (i : Integrated.Request) (s : Packet) (q : Question) : Except Fault (List Decision) :=
  if !enough s q then .error .partialRecord
  else if (options s).isEmpty then .error .clash
  else .ok (choices i s q)

def examine (i : Integrated.Request) (s : Packet) (q : Question) :=
  (review i s q,(read i s q).map fun r => (r.obligation,readings i s q))

def Case (i s q z u ys b k) :=
  Record i s q z u ∧ Enough s q ∧ Admissible s ys ∧ b=packetAt i s q ys ∧
    k ∈ Hearing.accepts s q b

theorem mapped (i s q t) :
    t ∈ choices i s q ↔ ∃ ys b k, Admissible s ys ∧ b=packetAt i s q ys ∧
      k ∈ Hearing.accepts s q b ∧ keep (display s q ys b k)=t := by
  unfold choices
  rw [Joint.collect]
  constructor
  · rintro ⟨ys,h,m⟩
    obtain ⟨k,a,d⟩ := List.mem_map.mp m
    exact ⟨ys,_,k,(options_iff ..).mp h,rfl,a,d⟩
  · rintro ⟨ys,b,k,g,rfl,d,rfl⟩
    exact ⟨ys,(options_iff ..).mpr g,List.mem_map.mpr ⟨_,d,rfl⟩⟩

theorem answers (i s q t) :
    (∃ ts, readings i s q=.ok ts ∧ t ∈ ts) ↔ Enough s q ∧ t ∈ choices i s q := by
  unfold readings
  cases k : enough s q with
  | false => simp [←enough_iff,k]
  | true =>
    have w := (enough_iff ..).mp k
    cases v : options s with
    | nil => simp [choices,v,List.isEmpty]
    | cons => simp [w,List.isEmpty]

theorem criterion (i s q u t) :
    (∃ ts, (examine i s q).2=.ok (u,.ok ts) ∧ t ∈ ts) ↔
      ∃ z ys b k, Case i s q z u ys b k ∧ keep (display s q ys b k)=t := by
  constructor
  · rintro ⟨ts,e,d⟩
    cases f : read i s q with
    | error => simp [examine,f,Except.map] at e
    | ok a =>
      obtain ⟨z,u',x⟩ := a
      simp only [examine,f,Except.map,Except.ok.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,g⟩ := e
      obtain ⟨h,m⟩ := (answers ..).mp ⟨_,g,d⟩
      obtain ⟨ys,b,k,p,l,r,a⟩ := (mapped ..).mp m
      exact ⟨z,ys,b,k,⟨((read_iff ..).mp f).1,h,p,l,r⟩,a⟩
  · rintro ⟨z,ys,b,k,⟨e,h,p,l,r⟩,a⟩
    have f := (read_iff ..).mpr (And.intro e (rfl : casesOf i s q=casesOf i s q))
    obtain ⟨ts,g,d⟩ := (answers i s q t).mpr ⟨h,(mapped ..).mpr ⟨ys,b,k,p,l,r,a⟩⟩
    exact ⟨ts,by simp [examine,f,Except.map,g],d⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
