import Dogma.PackageCompatibility
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio



def backing (v : Barrier) (c : Contract) (s : Side) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (n : Nat) : Bool :=
  let o := details c
  match s with
  | .seller => decide ((z.paid+n)*scale c ≤
      dueFor c (z.taken+additional v o o.lot xs t e))
  | .buyer => decide (dueFor c (z.taken+n) ≤
      (z.paid+additional v o o.cash xs t e)*scale c)

def eligible (v : Barrier) (c : Contract) (s : Side) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (n : Nat) :=
  exempt r || jointJudgment v (details c) s z t e n || backing v c s xs z t e n

def outcome (v : Barrier) (c : Contract) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (x : Claim) :=
  let o := details c
  let b := sued o x.side
  if !allowedClaim o x then Answer.wrongParty
  else if x.amount=0 ∨ b.units-volume b t xs<x.amount then .amount
  else if !readyFor v o r x.side xs z t e then .early
  else if eligible v c x.side r xs z t e x.amount then .pass else .insufficient


def court (v : Barrier) (c : Contract) (r : Rule) (xs : Entries)
    (t : Moment) (e : EvidenceAtTrial) (x : Claim) :=
  if !EventKeys.distinct (trialKeys xs e none t) || !coveredClaim (details c) xs t x then none
  else (read c xs t).map fun z => outcome v c r xs z t e x

def Backed (v : Barrier) (c : Contract) (s : Side) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (n : Nat) :=
  let o := details c
  match s with
  | .seller =>
    (z.paid+n)*scale c ≤ dueFor c (z.taken+additional v o o.lot xs t e)
  | .buyer =>
    (z.taken+n)*countBy c ≤ bought c (z.paid+additional v o o.cash xs t e)

theorem backed_iff (v c s xs z t e n) (a : Journal c xs t z) :
    backing v c s xs z t e n=true ↔ Backed v c s xs z t e n := by
  cases s <;> simp only [backing,Backed,decide_eq_true_eq]
  have f := inverse _ _ _ (z.paid+additional v (details c) (details c).cash xs t e)
    (z.taken+n) ((reverse_iff ..).mpr (allocated a))
  have h : c.conversion.back.back=c.conversion := by cases c.conversion <;> rfl
  rw [h] at f
  exact f.symm

def Allowed (v : Barrier) (c : Contract) (r : Rule) (xs : Entries)
    (z : Totals) (t : Moment) (e : EvidenceAtTrial) (x : Claim) :=
  let o := details c
  let b := sued o x.side
  b.deal=x.deal ∧ b.key=x.key ∧ b.creditor=x.fromPerson ∧ b.debtor=x.against ∧
  0<x.amount ∧ volume b t xs+x.amount≤b.units ∧ readyFor v o r x.side xs z t e=true ∧
    ((r.special=some true ∨ r.special=none ∧ r.agreed=some true) ∨
      PairedRelief v o x.side z t e x.amount ∨ Backed v c x.side xs z t e x.amount)

theorem outcome_iff (v c r xs z t e x) (a : Journal c xs t z) :
    outcome v c r xs z t e x=.pass ↔ Allowed v c r xs z t e x := by
  have k : (exempt r || jointJudgment v (details c) x.side z t e x.amount ||
      backing v c x.side xs z t e x.amount)=true ↔
      ((r.special=some true ∨ r.special=none ∧ r.agreed=some true) ∨
      PairedRelief v (details c) x.side z t e x.amount ∨ Backed v c x.side xs z t e x.amount) := by
    rw [Bool.or_eq_true,Bool.or_eq_true,exempt_iff,joint_iff,backed_iff _ _ _ _ _ _ _ _ a,or_assoc]
  have whereTo : allowedClaim (details c) x=true ↔
      (sued (details c) x.side).deal=x.deal ∧ (sued (details c) x.side).key=x.key ∧
      (sued (details c) x.side).creditor=x.fromPerson ∧
      (sued (details c) x.side).debtor=x.against := by
    simp [allowedClaim,and_assoc]
  change eligible v c x.side r xs z t e x.amount=true ↔ _ at k
  have tiff : Allowed v c r xs z t e x ↔
      allowedClaim (details c) x=true ∧ 0<x.amount ∧
      volume (sued (details c) x.side) t xs+x.amount≤(sued (details c) x.side).units ∧
      readyFor v (details c) r x.side xs z t e=true ∧
      eligible v c x.side r xs z t e x.amount=true := by
    simp only [Allowed,k,whereTo,and_assoc]
  rw [tiff]
  dsimp only [outcome]
  cases allowedClaim (details c) x <;> cases readyFor v (details c) r x.side xs z t e <;>
    cases eligible v c x.side r xs z t e x.amount <;> simp <;>
    repeat' first | split | simp | omega | contradiction

theorem court_iff (v c r xs t e x) :
    court v c r xs t e x=some .pass ↔
    EventKeys.Unique (trialKeys xs e none t) ∧ coveredClaim (details c) xs t x=true ∧
    ∃ z, Journal c xs t z ∧ Allowed v c r xs z t e x := by
  simp only [←EventKeys.distinct_iff,←read_iff]
  unfold court
  cases q : read c xs t with
  | none => simp
  | some z =>
    cases EventKeys.distinct (trialKeys xs e none t) <;> cases coveredClaim (details c) xs t x <;>
      simp [outcome_iff _ _ _ _ _ _ _ _ ((read_iff ..).mp q)]

end Dogma.Exchange.Batch.Package
