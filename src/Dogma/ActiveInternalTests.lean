import Dogma.ActiveInternal
import Dogma.ActiveDivisionTests
set_option autoImplicit false
set_option maxHeartbeats 5100000
namespace Dogma.Plural.Active.Division
open ShareBack (others)

theorem once {r c xs full z} (m : ledger r=some z) (h : prepared r c xs full=true) :
    sum (((file r).group.holders.ids.filter (fun p => p != r.p)).map fun p =>
      (p,amounts p (wires r c xs)))=total (wires r c xs) := by
  apply allMoney
  · have k := ((ledger_iff ..).mp m).2.1.2.1
    have sub (f : Person → Bool) (ys : List Person) (d : Many.Distinct ys) :
        Many.Distinct (ys.filter f) := by
      induction d with
      | nil => exact .nil
      | @cons x xs i _ ih =>
        cases b : f x <;> simp [List.filter,b]
        · exact ih
        exact .cons (fun w => i (List.mem_filter.mp w).1) ih
    exact sub _ _ k
  intro x i
  obtain ⟨_,_,_,_,_,w,u⟩ := (entries ..).mp i
  have g := (((required ..).mp h).2.2.2.2.2 x i).2.1
  refine List.mem_filter.mpr ⟨w,(bne_iff_ne ..).mpr ?_⟩
  exact fun q => u (g.trans q.symm)

namespace Tests
open Trials

def five := collect 5 21 5
def to20 := wire 10 20 1 10 5 21
def to22 := wire 11 22 2 10 6 21
def read (p : Person) (xs := [to20,to22]) (c := day 10) (ev := Evidence.yes) :=
  remaining five c xs ev p

theorem noLoss :
    read 20=some ⟨3,1,⟨3,2,0⟩⟩ ∧ read 22=some ⟨3,2,⟨5,0,1⟩⟩ ∧
    read 20 [to20]=read 20 ∧ read 22 [to20]=some ⟨3,0,⟨0,5,0⟩⟩ ∧
    read 20 [to20,to22] ⟨10,4⟩=some ⟨3,0,⟨0,5,0⟩⟩ ∧
    read 22 [to20,to22] ⟨10,5⟩=some ⟨3,0,⟨0,5,0⟩⟩ ∧
    read 22 [to20,to22] ⟨10,6⟩=read 22 ∧
    read 21=none ∧ read 23=none ∧
    read 20 [to20,to22] ⟨10,3⟩=none ∧
    read 20 [to20,to22] (day 10) .unknown=none ∧
    read 20 [to20,{to22 with deal:=77}]=read 20 ∧
    read 22 [to20,{to22 with deal:=77}]=read 22 [] ∧
    read 22 [to20,{to22 with what:={to22.what with giver:=30}}]=read 22 [] ∧
    read 22 [to20,{to22 with what:={to22.what with giver:=20}}]=none ∧
    read 22 [to20,{to22 with what:={to22.what with object:=.money 2}}]=none := by
  repeat' first | apply And.intro | rfl

theorem control :
    read 20 [to20,to20]=none ∧ read 20 [to22,to20]=none ∧
    read 20 [{to20 with uid:=9}]=none ∧ read 20 [{to20 with time:=⟨10,4⟩}]=none ∧
    read 20 [{to20 with time:=⟨10,3⟩}]=none ∧ read 20 [to20,{to22 with uid:=10}]=none ∧
    read 20 [to20,{to22 with time:=⟨11,1⟩,uid:=10}]=read 20 [to20] ∧
    remaining agreed (day 10) [to20,to22] .yes 20=some ⟨1,1,⟨1,49,0⟩⟩ ∧
    remaining agreed (day 10) [to20,to22] .yes 22=some ⟨1,2,⟨2,128,0⟩⟩ ∧
    table agreed=some [(20,50),(22,130)] ∧ table receipt=none ∧
    table (collect 300 21 300)=some [(20,100),(22,100)] := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Plural.Active.Division
