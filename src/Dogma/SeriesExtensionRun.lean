import Dogma.SeriesExtensionTrack
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

abbrev Witness := List Page × List Page

structure Finding where
  path : Path
  allocation : Example
  histories : List Witness

inductive Problem where
  | earlier (e : Rejection)
  | entries
  | later (e : Rejection)
  | changedAllocation
  | noContinuation

def connected (i : Calendar.Input) (b : Batch) (u v : Record) :=
  u.schedules.bind fun a =>
    (v.schedules.filter (follows i u.way b a)).map fun c => (a,c)

theorem connected_iff (i b u v a c) :
    (a,c) ∈ connected i b u v ↔
    a ∈ u.schedules ∧ c ∈ v.schedules ∧ Continuation i u.way b a c := by
  simp only [connected,Joint.collect,List.mem_map,List.mem_filter,Prod.mk.injEq,follows_iff]
  constructor
  · rintro ⟨_,h,_,⟨k,rel⟩,rfl,rfl⟩
    exact ⟨h,k,rel⟩
  exact fun ⟨h,k,rel⟩ => ⟨_,h,_,⟨k,rel⟩,rfl,rfl⟩

def join (i : Calendar.Input) (b : Batch) (u v : Record) :=
  let ls := connected i b u v
  if u.allocation≠v.allocation then Except.error Problem.changedAllocation
  else if ls.isEmpty then .error .noContinuation
  else .ok (Finding.mk u.way u.allocation ls)

def attempt (q : Request) (b : Batch) : Except Problem Finding :=
  match committed q with
  | .error e => .error (.earlier e)
  | .ok u =>
    if acceptable q.atDays u.way b then
      match committed (appended q b) with
      | .error e => .error (.later e)
      | .ok v => join q.atDays b u v
    else .error .entries

theorem join_iff (i b u v z) :
    join i b u v=.ok z ↔ u.allocation=v.allocation ∧ connected i b u v≠[] ∧
      z=⟨u.way,u.allocation,connected i b u v⟩ := by
  unfold join
  by_cases e : u.allocation=v.allocation
  · cases connected i b u v <;> simp [e,List.isEmpty,eq_comm]
  simp [e]

theorem attempt_iff (q b z) :
    attempt q b=.ok z ↔
      ∃ u v, committed q=.ok u ∧ Fresh q.atDays u.way b ∧
        committed (appended q b)=.ok v ∧ u.allocation=v.allocation ∧
        connected q.atDays b u v≠[] ∧ z=⟨u.way,u.allocation,connected q.atDays b u v⟩ := by
  constructor
  · intro h
    unfold attempt at h
    split at h
    · contradiction
    rename_i u src
    split at h
    · rename_i fresh
      split at h
      · contradiction
      rename_i v dest
      exact ⟨u,v,src,(acceptable_iff ..).mp fresh,dest,(join_iff ..).mp h⟩
    contradiction
  rintro ⟨u,v,src,fresh,dest,t⟩
  simp only [attempt,src,(acceptable_iff ..).mpr fresh,if_true,dest]
  exact (join_iff ..).mpr t

theorem samePath (q b u v) (x : committed q=.ok u) (y : committed (appended q b)=.ok v) :
    u.way=v.way := by
  have p := ((committed_iff ..).mp x).1
  have r : q.uniform=some v.way := ((committed_iff ..).mp y).1
  exact Option.some.inj (p.symm.trans r)

theorem pair_iff (q b z) (ok : attempt q b=.ok z) (a c) :
    (a,c) ∈ z.histories ↔
      Feasible q a ∧ Respects q.atDays z.path a ∧
      Feasible (appended q b) c ∧ Respects (appended q b).atDays z.path c ∧
      Continuation q.atDays z.path b a c := by
  obtain ⟨u,v,x,_,y,_,_,rfl⟩ := (attempt_iff ..).mp ok
  change (a,c) ∈ connected q.atDays b u v ↔ _
  rw [connected_iff,path_iff _ _ x,path_iff _ _ y,←samePath _ _ _ _ x y]
  simp only [and_assoc]

theorem positive (q b z) (ok : attempt q b=.ok z) :
    q.uniform=some z.path ∧ z.path.pool=.excess ∧
    Fresh q.atDays z.path b ∧ ∃ a c, (a,c) ∈ z.histories := by
  obtain ⟨u,v,x,fresh,_,_,has,rfl⟩ := (attempt_iff ..).mp ok
  obtain ⟨a,k,_⟩ := (committed_iff ..).mp x
  refine ⟨a,k,fresh,?_⟩
  change ∃ p t, (p,t) ∈ connected q.atDays b u v
  cases h : connected q.atDays b u v with
  | nil => contradiction
  | cons w _ => exact ⟨w.1,w.2,List.mem_cons_self ..⟩
end Dogma.Repeat.Slice.Resolution.Next

namespace Dogma.Public
open Repeat.Slice.Resolution

def journalPlan (q : Repeat.Slice.Resolution.Request) := Next.committed q

def tryRepayment (q : Repeat.Slice.Resolution.Request) (b : Next.Batch) := Next.attempt q b
end Dogma.Public
