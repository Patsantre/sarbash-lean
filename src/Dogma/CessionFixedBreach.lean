import Dogma.CessionConductTests
import Dogma.Refund


set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Dogma.Cession.Warranty.Additional
def uncertain (r : Term) (t s : Moment) (x : Return.Cost) :=
  Return.eligible r.move [reason r.source] t.day s.day x && x.incurred==r.due.day

def charge (r : Term) (t s : Moment) (xs : List Act) (complete : Bool) (paid total : Nat)
    (cs : List Return.Cost) : Return.Result :=
  match noticed r t s xs complete with
  | .yes =>
    if cs.any (uncertain r t s) then .assess
    else Return.claim r.move ⟨r.move,reason r.source,[],true,true⟩ .list .entire
      paid total total t.day s.day (found r t s xs complete) cs
  | .no => .outside
  | _ => .assess

theorem knownDay {r t s xs c p whole cs a b}
    (h : charge r t s xs c p whole cs=.due a b) :
    noticed r t s xs c=.yes ∧
    ∀ z∈cs, Return.eligible r.move [reason r.source] t.day s.day z=true →
      z.incurred≠r.due.day := by
  cases w : noticed r t s xs c <;> simp [charge,w] at h
  split at h
  · contradiction
  · rename_i ne
    refine ⟨rfl,?_⟩
    intro z mem k eq
    exact ne ⟨z,mem,by simp [uncertain,k,eq]⟩

namespace Tests
def run (t d : Nat) (xs : List Act := []) (c := true) :=
  let cost : Return.Cost := ⟨101,7,.furtherLaw 13,d,8,5,0,0,law.move⟩
  charge law ⟨t,2⟩ ⟨8,2⟩ xs c 80 100 [cost]

theorem stationary :
    run 7 7=.due 80 5 ∧ run 8 7=run 7 7 ∧ run 8 6=.assess ∧ run 8 5=.assess ∧
    run 8 7 [act]=.outside ∧ run 8 7 [] false=.assess ∧
    run 7 8=.due 80 0 ∧ run 8 8=.due 80 5 ∧
    run 8 7 [{act with done:=⟨6,2⟩}]=.due 80 5 := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Warranty.Additional
