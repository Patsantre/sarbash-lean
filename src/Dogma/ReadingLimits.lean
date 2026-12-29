import Dogma.PilotControls



set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
namespace Dogma.Repeat
open Revision Revision.Integrated Life Life.Ledger





inductive OnFiling where
  | disputed
  | absent
  | unproved
  | test (result : FilingReview.Effect)
  deriving Repr, DecidableEq

def OnFiling.read (o : Observation) : OnFiling :=
  match o.episode.act with
  | .conflict => .disputed
  | .no => .absent
  | .unknown => .unproved
  | .yes => .test o.state.atFiling

theorem precise_filing (o : Observation) (d k n : Nat) :
    OnFiling.read o = .test (.accrued d k n) ↔ o.episode.act = .yes ∧
      o.state.atFiling = .accrued d k n := by
  cases h : o.episode.act <;> simp [OnFiling.read,h]




structure Notification where
  immediately : Duty
  identityKnown : Evidence
  preventable : Evidence
  deriving Repr, DecidableEq

def owed (z : Report) (i : EventId) (who avoid : Evidence) :=
  (duty z i).map fun d => Notification.mk d who avoid

theorem owed_iff (z : Report) (i : EventId) (who avoid : Evidence) (d : Duty) :
    owed z i who avoid = some ⟨d,who,avoid⟩ ↔ Required z i d := by
  rw [← duty_iff]
  unfold owed
  cases duty z i <;> simp



theorem readdress_before_receipt (n : Nat) (hn : 0 < n) :
    let both : Rights := ⟨true,true⟩
    admissible n both (locked .demand (some .debtor) none) ⟨n,0⟩ = false ∧
    admissible n both (locked .firstPayment (some .debtor) none) ⟨n,0⟩ = true := by
  simp [admissible,locked,Nat.ne_of_gt hn]



def distributed (n : Nat) (p : Rights) (s : Receipts) : Bool :=
  decide (s.fromCreditor + s.fromDebtor ≤ n) &&
    (s.fromCreditor == 0 || p.refund) && (s.fromDebtor == 0 || p.regress)

theorem distributed_iff (n : Nat) (p : Rights) (s : Receipts) :
    distributed n p s = true ↔
    s.fromCreditor + s.fromDebtor ≤ n ∧
    (s.fromCreditor > 0 → p.refund = true) ∧ (s.fromDebtor > 0 → p.regress = true) := by
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> simp [distributed,and_assoc]

theorem split_difference :
    distributed 2 ⟨true,true⟩ ⟨1,1⟩ = true ∧
    admissible 2 ⟨true,true⟩ none ⟨1,1⟩ = false ∧
    distributed 2 ⟨true,true⟩ ⟨2,2⟩ = false := by decide




inductive Funding where | own | employee | assignedAsset | gift | unknown
  deriving Repr, DecidableEq

def costToDebtor (f : Funding) (paid : Nat) : Option Nat :=
  match f with
  | .own | .employee | .assignedAsset => some paid
  | .gift => some 0
  | .unknown => none

theorem loss_of_cost :
    ¬ ∃ cost : Nat → Option Nat, ∀ f n, cost n = costToDebtor f n := by
  rintro ⟨g,ok⟩
  have h : some 1 = (some 0 : Option Nat) := (ok .own 1).symm.trans (ok .gift 1)
  contradiction

end Dogma.Repeat

namespace Dogma.Pilot
open Revision Revision.Integrated Life Life.Ledger
open Revision.Integrated.Tests Revision.Comparison
open Dogma.Repeat

def act (q : Request) (denied : Bool) :=
  (preview q {quiet with noDemand := denied} context).map OnFiling.read

theorem filing_states :
    act ignorant false = some .unproved ∧ act ignorant true = some .absent ∧
    act (two 0) true = some .disputed ∧ act (two 0) false = some (.test (.accrued 2 1 2)) ∧
    act (request (pair "voluntary" 2 2 none none)) true = some .absent ∧
    (preview (request (pair "voluntary" 2 2 none none))
      {quiet with noDemand := true} context).map (fun o =>
        (o.agreed,o.actual.paid,o.state.atReceipt)) =
      some (some .repeatRegress,2,.accrued 2 1 2) := by
  repeat' first | apply And.intro | rfl

def otherPayer : Request :=
  let q := two 2
  let t := q.base.story
  let events := t.raw.events.map fun e =>
    if e.id == 5 then {e with fact := .paid 3 4 2 2} else e
  {q with base := {q.base with story := {t with raw := {t.raw with events := events}}}}

theorem actor_matters :
    run (two 2) = .ok 0 ∧
    run otherPayer = .error (.history (.primary (.recovery 5 .wrongPersons))) := by
  exact ⟨rfl,rfl⟩

def reverse : Request :=
  let t := oneDay [tick 3 (.paid 4 1 2 1),tick 4 (.paid 2 1 2 1)] []
  recorded ⟨t,early {refund := some true, surety := some true},{}⟩

theorem order_matters :
    (Integrated.evaluate reverse strict).toOption.map (fun z =>
      (z.answer.review 3 .repeatRegress,z.answer.review 4 .repeatRegress,
       z.answer.review 4 .refund)) =
      some (.gap .outsideScope,.gap .outsideScope,.alternative ⟨4,.refund,2,1,1,0⟩) := by rfl

end Dogma.Pilot
