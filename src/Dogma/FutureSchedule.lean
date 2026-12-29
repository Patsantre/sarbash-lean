import Dogma.FutureBook
set_option autoImplicit false
namespace Dogma.Cession.Prospect.Archive
open Cession.Archive Obligations.ClaimTransfer

theorem times (x y : Moment) :
    Future.later (clock x) (clock y) = clock (maxTime x y) := by
  unfold Future.later maxTime
  rw [chronology]
  split <;> rfl

theorem compare (a : Agreement) (x : Sale) (r : Future.Right Key Person Object)
    (d : Future.Deal Key Person Object) (reg : Future.Register Key) (t : Moment)
    (s : a.special=.ordinary) (p : d.statute=none) (u : r.available = clock x.born)
    (k : d.agreed = clock a.agreed)
    (q : d.clock = match a.waitUntil.map clock with
      | none => .onAvailability | some b => .notBefore b) :
    d.scheduled r reg (clock t) = .ok ((whenAt a x x.born).map clock) := by
  rw [Future.Deal.scheduledByDate d r reg (clock t) _ p q,u,k]
  have f : maxTime x.born x.born = x.born := by simp [maxTime,Moment.earlier]
  cases h : a.waitUntil <;> simp [whenAt,gate,s,h,Option.getD,f,times]

open Prospect.Trials
def owner (delay : Bool) (t : Nat) :=
  let d : Future.Deal Key Person Object :=
    {id:=1,assignor:=3,assignee:=6,agreed:=⟨1,0⟩,description:={selection:=.each,category:=some 94},
     clock:=if delay then .notBefore ⟨12,0⟩ else .onAvailability}
  let assets := asset 7 3 100 10
  let h : Future.History Key Person Object := {register:={completeThrough:=⟨20,0⟩}}
  (d.atTime assets h ⟨t,0⟩ ⟨20,0⟩ {terms:={edition:=.book2016}}).bind (fun z => z.provenance)

theorem provenance :
    owner false 9 = .ok [] ∧
    owner false 11 = .ok [⟨3,⟨10,0⟩,100⟩,⟨6,⟨10,0⟩,100⟩] ∧
    owner true 11 = .ok [⟨3,⟨10,0⟩,100⟩] ∧
    owner true 12 = .ok [⟨3,⟨10,0⟩,100⟩,⟨6,⟨12,0⟩,100⟩] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Prospect.Archive
