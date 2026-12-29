import Dogma.AssignmentRecordPlan
import Dogma.AssignmentBoundTests
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 35000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Record.Probe
open Forms (statement day wire initial)
open Examples (missing receipt)
def due2 : Docket :=
  let r := {initial with terms:={initial.terms with due:=day 2}}
  {missing with f:={missing.f with price:={missing.f.price with initial:=r}}}
def confirmation : Register := ⟨initial.b,day 2,day 4,.yes⟩
def rem (x : Docket) (r : Option Register) (p := receipt) (n := statement 39) :=
  (select x p r n).map fun v =>
    (v.2.cash,v.1.prior.b.units,v.2.left,v.2.counter,v.2.net)

theorem due :
    (last missing, last due2)=(day 3,day 2) ∧
    receipt.wire.time=day 3 ∧ possibleBy due2 receipt=.unknown ∧
    available due2 receipt none=.unknown ∧
    available due2 receipt (some confirmation)=.yes ∧
    rem due2 none=none ∧ rem due2 (some confirmation)=some (10,30,21,11,39) ∧
    rem missing none=some (10,30,21,11,39) ∧
    rem due2 (some confirmation) receipt (statement 40)=some (10,30,20,10,40) := by
  repeat' first | apply And.intro | rfl

theorem notice :
    rem due2 (some {confirmation with title:={initial.b with deal:=99}})=none ∧
    rem due2 (some {confirmation with title:={initial.b with units:=99}})=none ∧
    rem due2 (some {confirmation with asOf:=day 3})=none ∧
    rem due2 (some {confirmation with known:=day 1})=none ∧
    rem due2 (some {confirmation with known:=day 20})=some (10,30,21,11,39) ∧
    rem due2 (some {confirmation with known:=⟨20,1⟩})=none ∧
    rem due2 (some {confirmation with subsisted:=.unknown})=none ∧
    rem due2 (some {confirmation with subsisted:=.conflict})=none ∧
    rem due2 (some confirmation) {receipt with allocated:=.unknown}=none ∧
    rem due2 (some confirmation) {receipt with wire:=wire 11}=none ∧
    rem (atBirth due2 (day 1)) (some confirmation)=none ∧
    rem due2 (some confirmation) receipt (statement 39 20)=none := by
  repeat' first | apply And.intro | rfl

theorem sameAct :
    ∃ (s : Cession.Share) (z : Bal), (s.prior.b.units,z.left,z.counter,z.net)=(30,21,11,39) ∧
      ∀ a, fits due2 a=true → act (atBirth due2 a) (statement 39)=.ok (.ok (.posted s z)) := by
  have h : rem due2 (some confirmation)=some (10,30,21,11,39) := by rfl
  obtain ⟨⟨s,z⟩,m,v⟩ := Option.map_eq_some'.mp h
  exact ⟨s,z,(Prod.mk.inj v).2,fun a t => (authorized ..).mpr (((plan ..).mp m).2 a t)⟩

end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Record.Probe
