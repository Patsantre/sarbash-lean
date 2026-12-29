import Dogma.ReadingReserved
set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace Dogma.Repeat.Pathway.Cash.Replay
open Life Life.Ledger Mixed Revision Integrated Common

abbrev Receipt := FilingReview.Receipt
def appendOnly (i : Integrated.Request) (xs : List Receipt) :=
  let h := i.base.story
  let a := {h.raw with events:=h.raw.events++xs.map FilingReview.Receipt.event}
  let r := {h.rules with reimbursements:=h.rules.reimbursements++xs.map FilingReview.Receipt.mark}
  {i with base:={i.base with story:={h with raw:=a,rules:=r}}}

theorem preserves (i xs) :
    let j := appendOnly i xs
    j.input.story.raw.asOf=i.input.story.raw.asOf ∧
    j.input.story.through=i.input.story.through ∧
    j.input.story.raw.events=i.input.story.raw.events++xs.map FilingReview.Receipt.event ∧
    j.input.story.rules.reimbursements=i.input.story.rules.reimbursements++xs.map FilingReview.Receipt.mark ∧
    j.base.offers=i.base.offers ∧ j.documents=i.documents ∧ j.payouts=i.payouts ∧
    j.base.awareness=i.base.awareness ∧ j.base.offsets=i.base.offsets ∧ j.base.facts=i.base.facts :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def cashOnly (r : Step) :=
  match r.kind with
  | .pay _ => true
  | _ => false

inductive Failure where
  | notPayments
  | outsideDate
  | rejected (why : Integrated.Error)
  | differentEvents
  | differentReceipts

def replay (i : Integrated.Request) (rs : List Step) (xs : List Receipt) :
    Except Failure Integrated.Report :=
  if rs.isEmpty || !(rs.all cashOnly) then .error .notPayments
  else if !(xs.all fun x => decide (x.event.day≤i.input.story.raw.asOf)) then .error .outsideDate
  else match Integrated.evaluate (appendOnly i xs) strict with
    | .error e => .error (.rejected e)
    | .ok z =>
      if z.history != i.input.story.raw.events++xs.map FilingReview.Receipt.event then .error .differentEvents
      else if z.money != FilingReview.payments i.input++xs then .error .differentReceipts
      else .ok z

def Matches (i : Integrated.Request) (rs : List Step) (xs : List Receipt) (z : Integrated.Report) :=
  rs≠[] ∧ (∀ r ∈ rs, ∃ a, r.kind=.pay a) ∧
  (∀ x ∈ xs, x.event.day≤i.input.story.raw.asOf) ∧
  Integrated.Recorded (appendOnly i xs) z ∧ z.passes strict=true ∧
  z.history=i.input.story.raw.events++xs.map FilingReview.Receipt.event ∧
  z.money=FilingReview.payments i.input++xs

theorem allPaid (rs : List Step) :
    (rs.isEmpty || !(rs.all cashOnly))=false ↔ rs≠[] ∧ ∀ r ∈ rs, ∃ a, r.kind=.pay a := by
  have a (r : Step) : cashOnly r=true ↔ ∃ u, r.kind=.pay u := by
    cases h : r.kind <;> simp [cashOnly,h]
  cases rs <;> simp [List.isEmpty,List.all_eq_true,a]

theorem replay_iff (i rs xs z) : replay i rs xs=.ok z ↔ Matches i rs xs z := by
  have src : Integrated.Recorded (appendOnly i xs) z ∧ z.passes strict=true ↔
      Integrated.evaluate (appendOnly i xs) strict=.ok z := Integrated.graph.symm
  have pay := allPaid rs
  have cutoff : (xs.all fun x : Receipt => decide (x.event.day≤i.input.story.raw.asOf))=true ↔
      ∀ x ∈ xs, x.event.day≤i.input.story.raw.asOf := by simp [List.all_eq_true]
  simp only [Matches,←and_assoc]
  rw [pay.symm]
  simp only [and_assoc]
  rw [←@and_assoc (Integrated.Recorded _ _) _ _,src,←cutoff]
  cases a : rs.isEmpty || !(rs.all cashOnly) with
  | true => simp [replay,a]
  | false =>
    cases b : xs.all fun x => decide (x.event.day≤i.input.story.raw.asOf) with
    | false => simp [replay,a,b]
    | true =>
      cases c : Integrated.evaluate (appendOnly i xs) strict with
      | error e => simp [replay,a,b,c]
      | ok y =>
        simp only [replay,a,b,c]
        by_cases ev : y.history=i.input.story.raw.events++xs.map FilingReview.Receipt.event
        · by_cases mon : y.money=FilingReview.payments i.input++xs
          · simp [ev,mon]; exact fun h => h ▸ ⟨ev,mon⟩
          simp [ev,mon]; rintro rfl; simp [mon]
        simp [ev]; rintro rfl; simp [ev]

end Dogma.Repeat.Pathway.Cash.Replay
