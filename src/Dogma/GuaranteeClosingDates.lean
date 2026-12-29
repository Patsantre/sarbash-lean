import Dogma.GuaranteeClosingNoticeTests
import Dogma.GuaranteeClosingIndependent
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000
namespace Dogma.Guarantee.End.Accord.Closing
namespace Knowledge
theorem excludes {r d v f z} (h : assess r d v f=some z)
    (m : Post) (i : m ∈ d.letters) (g : m.guarantee=(text d.file.source).id)
    (s : m.sender=(text d.file.source).parties.guarantor)
    (k : m.aboutEnd=true) (u : Moment) (a : m.received=some u) : m.sent.through u=true := by
  obtain ⟨_,_,_,_,_,c,_⟩ := (assessment ..).mp h
  unfold coherent at c
  have p := (List.all_eq_true ..).mp c m i
  simpa [g,s,k,a,Option.all] using p

namespace Replay
open Knowledge.Trial (d y check)
def sent := {y with sent:=⟨14,2⟩,received:=none}
def reversed := {sent with received:=some ⟨14,1⟩}
def wrong := {d with letters:=[reversed]}
theorem future :
    check {d with letters:=[sent]} .dispatch=some .onTime ∧
    check wrong .dispatch=none ∧ check wrong .arrival=none ∧
    observe .term wrong=some (.duty ⟨14,1⟩) ∧
    check {d with letters:=[sent,{reversed with guarantee:=7}]} .dispatch=some .onTime ∧
    check {d with letters:=[{sent with received:=some ⟨14,3⟩}]} .arrival=some .onTime := by
  repeat' first | apply And.intro | rfl
end Replay
end Knowledge

namespace Replay
open Trial (check pay clause two close atCut)
open Accord.Trials (actual)
def u := Ledger.money 27 13 4 8 63
def v := Ledger.money 28 14 1 8 37
def empty := Ledger.money 29 15 1 77 0
def x := pay (clause two) [u,v,empty]
def stopped := some (true,100,([] : List Key))
theorem zeros :
    check x=stopped ∧ check (close x actual)=stopped ∧
    check (atCut x 21 0)=stopped ∧ check (atCut (close x actual) 21 0)=stopped ∧
    check (pay x [u,empty])=some (false,63,[]) ∧
    check (pay x [u,Ledger.money 28 14 1 8 36,empty])=some (false,99,[]) ∧
    check (close (pay x [u,Ledger.money 28 15 1 8 37]) actual)=some (true,63,[28]) ∧
    check (pay x [u,v,Ledger.money 29 15 1 77 1])=none := by
  repeat' first | apply And.intro | rfl
end Replay
end Dogma.Guarantee.End.Accord.Closing
