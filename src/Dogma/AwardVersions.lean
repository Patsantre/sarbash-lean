import Dogma.AwardChoicesTests
import Dogma.FineBurdenTests
set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 13000000
namespace Dogma.Injury.Selection.Awards.Versions
open Forfeit.Court.Bench.Record.Burden

theorem difference (v k f c n d m) (h : consider v k f c n d=some (n,some m))
    (s : n<c.original) :
    ∃ l, Established f c n d l ∧ l-n=m ∧
      ((provisional .offset c.original (some l)).2=some m ↔ l≤n) ∧
      (l-c.original<m ↔ n<l) := by
  obtain ⟨_,l,e,p⟩ := (additional ..).mp h
  refine ⟨l,e,p,?_,?_⟩
  · simp [provisional];omega
  · omega

theorem conflict (v lock) (t : Event) (s b x) (src : Source) (e a n) (j : src.applies=.conflict)
    (other : src.affected≠t.obligation.key) :
    plans lock t s b x (some src)=plans lock t s b x none ∧
      Ways.possible v lock t s b x (some src) e a n=[] := by
  constructor
  · simp [plans,allowed,types,other]
  · simp [Ways.possible,ready,knownSource,Option.all,j]

open Forfeit.Court.Bench.Record.Burden.Tests (withLoss million fee)
open Forfeit.Court.Bench.Record.Burden.Tests (see)
theorem reduced :
    provisional .offset 800000 (some 800000)=(800000,some 0) ∧
    withLoss {million with units:=800000}=some (800000,some 0) ∧
    see (some ({million with units:=800000},⟨6,0⟩)) fee 799999=some (799999,some 1) := by
  exact ⟨rfl,rfl,rfl⟩

open Trials (t term filing stated)
open Examples (file grant pay)
def stranger (u : Evidence) := {term .exclusive with affected:=8,applies:=u}
def joined := [file .penalty 1,file .damages 2,grant .damages 3 2 11,pay 4 8 (some 3)]
theorem elsewhere :
    Ways.Tests.see (stranger .yes) .damages 25=[.offset] ∧
    Ways.Tests.see (stranger .unknown) .damages 25=[.offset] ∧
    Ways.Tests.see (stranger .conflict) .damages 25=[] ∧
    plans .request t ⟨6,0⟩ [] (filing 9 .filed .damages) (some (stranger .conflict))=[.offset] ∧
    Ways.Tests.see stated .damages 29 joined .recovery=[.chooseLoss] ∧
    Ways.Tests.see stated .damages 30 joined .recovery=[] ∧
    Ways.Tests.see stated .damages 29 joined .request=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Selection.Awards.Versions
