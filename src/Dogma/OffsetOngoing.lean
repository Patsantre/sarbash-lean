import Dogma.OffsetDetailed
import Dogma.OffsetBanCourse
set_option autoImplicit false
namespace Dogma.Offset.Register.Audit.Ban

theorem previous (m r p v u xs t w x later ds)
    (le : Moment.through t w=true)
    (ok : (x,some (later,ds)) ∈ versions m r p v u xs w) :
    ∃ early bs, (x,some (early,bs)) ∈ versions m r p v u xs t ∧
      (∃ ls, later.lines=early.lines++ls) ∧ Extend.Preserves early.ledger later.ledger ∧
      (∃ rest, ds=bs++rest) ∧ (early.failure≠none → (later,ds)=(early,bs)) := by
  obtain ⟨a,b,latest⟩ := (versions_iff ..).mp ok
  obtain ⟨early,bs,h,c⟩ := Detail.details _ _ _ _ _ _ _ _ le latest
  exact ⟨early,bs,(versions_iff ..).mpr ⟨a,b,h⟩,c⟩

namespace CutTest
open Dogma.Offset.Register.Tests Extend.Tests

def view (events : List Event) (t : Moment) :=
  (versions bad source {} .recipient ⟨.no,.no,{},fun _ => .other⟩ events t).map fun a =>
    a.2.map fun b =>
      (b.1.ledger.offset 10,b.1.failure,b.2.map fun y => (y.1,y.2.map Detail.Report.decision))

theorem differentDays :
    view [x,q,z] ⟨2,1⟩=[some (3,none,[(41,some (.amount (.posted 3)))])] ∧
    view [x,q,z] ⟨3,1⟩=[some (3,some (42,.wrongTime 132),[(41,some (.amount (.posted 3))),(42,none)])] ∧
    view [x,q,z] ⟨4,1⟩=view [x,q,z] ⟨3,1⟩ ∧
    view [x,q,{z with uid:=42}] ⟨4,1⟩=[none] := by repeat' first | apply And.intro | rfl
end CutTest
end Dogma.Offset.Register.Audit.Ban
