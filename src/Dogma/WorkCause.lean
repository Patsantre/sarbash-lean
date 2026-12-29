import Dogma.WorkPeriod
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace Dogma.Forfeit.Court.Work
open Redress
open Redress.Fault.Trials (day)

theorem separate (x n d) (h : d∈daysOf x n) :
    0<d ∧ d≤n ∧ d∈x.sharedDays ∧ x.promised.earlier (day d)=true ∧
      (deadline x).earlier (day d)=true ∧ (day d).earlier x.paid=true ∧
      Delay.lateDebt (calendar x true) 0 (day d)=true ∧
      ¬(obstructs x=true ∧ (start x).through (day d)=true ∧ (day d).earlier x.delivered=true) := by
  obtain ⟨a,b,c,p,k⟩ := (days_iff ..).mp h
  obtain ⟨_,s,u,t⟩ := (time ..).mp k
  refine ⟨b,a,c,p,s,u,k,?_⟩
  rintro ⟨j,v,r⟩
  have q := t rfl j v
  simp only [Moment.through_iff,Moment.before_iff] at r q
  omega

theorem portion (k x e n a r z) (p : hear k x e n a r=some z) :
    z.further≤room x n ∧ z.before=z.excluded+z.further+z.rate+z.result := by
  obtain ⟨_,_,_,_,_,_,_,b,h⟩ := (heard_iff ..).mp p
  have w := (conservation _ _ _ _ _ _ _ _ _ h).1
  obtain ⟨_,_,_,_,rfl⟩ := (Work.exact ..).mp h
  exact ⟨b,w⟩

theorem hasDay (k x e n a r z) (p : hear k x e n a r=some z) (f : 0<z.further) :
    ∃ d, 0<d ∧ d≤n ∧ d∈x.sharedDays ∧ x.promised.earlier (day d)=true ∧
      Delay.lateDebt (calendar x true) 0 (day d)=true := by
  have cap := (portion _ _ _ _ _ _ _ p).1
  cases h : daysOf x n with
  | nil => simp [room,rawRoom,h] at cap; omega
  | cons d ds =>
    have m : d∈daysOf x n := by rw [h];exact List.Mem.head _
    obtain ⟨u,v,c,b,w⟩ := (days_iff ..).mp m
    exact ⟨d,v,u,c,b,w⟩

theorem zero (x b n) : role x b n 0=.neither := by
  simp [role,Shared.power,Shared.required,Shared.joint,Shared.later]

namespace Trials
def beforeOnly := {job with promised:=day 2, delivered:=day 5, otherCause:=true}
def allDays := {beforeOnly with promised:=day 0,sharedDays:=[1,2,3,4]}
def total (ds : List Nat) := {job with otherCause:=true,sharedDays:=ds}

theorem dates :
    worked beforeOnly (report false) 19 19=none ∧
    worked beforeOnly (report false) 20 20=some ⟨40,20,0,0,20⟩ ∧
    daysOf {beforeOnly with sharedDays:=[1,2,3,4]} 4=[] ∧
    worked {beforeOnly with sharedDays:=[1,2,3,4]} (report false) 19 19=none ∧
    worked allDays (report false) 0 0=some ⟨40,40,0,0,0⟩ ∧
    worked allDays (report true) 0 0=some ⟨40,40,0,0,0⟩ ∧
    daysOf (total [3,3,2,1,0,7]) 4=[3] ∧ room (total [3,3]) 4=10 ∧
    worked (total [1,2]) (report false) 20 20=some ⟨40,20,0,0,20⟩ ∧
    worked (total [4]) (report false) 20 20=none ∧
    worked (total [4]) (report false) 10 10=some ⟨40,20,10,0,10⟩ ∧
    worked (total [4]) (report false) 9 9=none ∧
    worked (total [4,4]) (report false) 9 9=none ∧
    worked (total [3,4]) (report false) 9 9=some ⟨40,20,11,0,9⟩ ∧
    worked (total [4]) (report true) 15 9=some ⟨40,20,5,6,9⟩ := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Forfeit.Court.Work
