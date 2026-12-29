import Dogma.PublicOffset
import Dogma.OffsetMandateTests



set_option autoImplicit false
namespace Dogma.Offset.Undated
open Foreign

def old (v : Foreign.Reading) (d : Pair) (t : Tender) :=
  t.frame.principal == d.passive.b &&
  t.frame.proposal.what.giver == d.active.b.creditor &&
  t.frame.proposal.time == d.notice.time && d.passive.term == .on t.due &&
  inFull t && documented d t && must v t

theorem retained (v d t u) (h : d.passive.term=Term.on u) :
    support v d t=(old v d t && t.frame.intact) := by
  rw [Bool.eq_iff_iff,support_iff]
  by_cases z : u=t.due
  · simp [Authorized,old,h,z,matches_iff,inFull,documented_iff,required_iff,and_assoc,and_left_comm,and_comm]
  simp [Authorized,old,h,z]

theorem independent {v d t} (a : support v d t=true)
    (absent : d.passive.term=.missing ∨ d.passive.term=.demand) :
    ∃ r, Cause v t r ∧ r≠.overdue := by
  obtain ⟨_,_,_,_,_,_,_,_,r,k,g⟩ := (support_iff ..).mp a
  refine ⟨r,k,?_⟩
  intro o
  have h := g o
  simp [h] at absent

def replace (d : Pair) (s : Term) := {d with passive:={d.passive with term:=s}}
def attempt (d : Pair) := Public.validate {} {Public.proper with pair:=d}
def alone (s : Term) :=
  let d := replace (request 60 60 (some ⟨10,1⟩) false) s
  {d with delegated:=some {grant false with due:=⟨6,0⟩}}

set_option maxRecDepth 20000
set_option maxHeartbeats 5400000
theorem checks :
    attempt (replace good .missing)=some ⟨40,0,0,60⟩ ∧
    attempt (replace good .demand)=some ⟨40,0,0,60⟩ ∧
    openClaims (replace ordinary .missing) {}=some ⟨40,0,0,60⟩ ∧
    openClaims (replace ordinary .demand) {}=some ⟨40,0,0,60⟩ ∧
    attempt (replace (bar .lifeHealth) .missing)=none ∧
    attempt (replace good (.on ⟨7,1⟩))=none ∧
    attempt (alone .missing)=none ∧ attempt (alone .demand)=none ∧
    attempt (alone (.on ⟨6,0⟩))=some ⟨40,0,0,60⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Undated
