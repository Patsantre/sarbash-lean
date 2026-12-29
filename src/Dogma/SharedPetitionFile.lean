import Dogma.SharedPetition




set_option autoImplicit false
namespace Dogma.Forfeit.SharedPetition
open Redress Shared.Division
open Shared.Division.Basis (Reading Answer rule)

theorem absence (v x p) (cleared : x.acts.blame = .no) :
    mayAsk404 v x p = false := by
  simp [← Bool.not_eq_true,mayAsk404_iff,Contribution,cleared]

theorem withoutDebtorFinding (x p) (ordinary : atRisk x = false)
    (unproved : debtorResult x ≠ .culpable) : mayAsk404 .finding x p = false := by
  simp [mayAsk404,inScope,charged,ordinary,unproved]

theorem ownCause (v x p) (h : mayAsk404 v x p = true) :
    status x.history.view x.history.strength x.history.title (row x) x.history.observe = .yes ∧
    x.acts.debtorCaused = true ∧ x.acts.creditorCaused = true ∧ credit x = .yes := by
  obtain ⟨_,s,a,b,c⟩ := (mayAsk404_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,covered,attr,_⟩ := s
  exact ⟨(right ..).mpr ⟨covered,attr.1⟩,a,b,(credit_iff ..).mpr c⟩



theorem form (v) (x : File) (p g h) :
    mayAsk404 v {x with creditorDegree := some g} p =
    mayAsk404 v {x with creditorDegree := some h} p := rfl

theorem reading_iff (v x) :
    Scope v x ↔ Scope .presumption x ∧
      (v = .presumption ∨ atRisk x = true ∨ debtorResult x = .culpable) := by
  simp only [← scope_iff,inScope,Bool.and_eq_true,charged_iff,Attributed]
  constructor
  · rintro ⟨⟨⟨start,⟨liability,basis⟩⟩,positive⟩,bill⟩
    exact ⟨⟨⟨⟨start,liability,.inl trivial⟩,positive⟩,bill⟩,basis⟩
  rintro ⟨⟨⟨⟨start,⟨liability,_⟩⟩,positive⟩,bill⟩,basis⟩
  exact ⟨⟨⟨start,liability,basis⟩,positive⟩,bill⟩

structure Damage where
  loss : Loss


  shown : Fault.Finding
  date : Moment
  growth : Evidence
  omission : Evidence

def hearing (x : File) (y : Damage) : Hearing :=
  ⟨(row x).file,y.loss,
    { breach := x.incident, loss := y.loss, date := y.date
      facts := {x.acts with blame := credit x}, growth := y.growth, omission := y.omission },
    x.history.observe⟩



def issues (r : Reading) (v : Shared.Policy) (x : File) (y : Damage) :=
  if x.history.view == Fault.View.business && x.history.strength == Fault.Strength.text &&
      x.noted.through y.date && y.loss.atTime.through y.shown.atTime &&
      Fault.visible y.shown y.date == Evidence.yes then rule r v (hearing x y) else []

def SameReview (x : File) (y : Damage) :=
  x.history.view = .business ∧ x.history.strength = .text ∧ x.noted.through y.date = true ∧
  y.loss.atTime.through y.shown.atTime = true ∧ Fault.visible y.shown y.date = .yes

theorem issues_iff (r v x y e q) :
    (e,Answer.fixed q) ∈ issues r v x y ↔
    SameReview x y ∧ Witness (hearing x y) e ∧
      powers v (byRisk (hearing x y)) (hearing x y).assessment.facts e = q ∧
      Basis.Eligible r (hearing x y) q := by
  simp only [issues,SameReview,Bool.and_eq_true,beq_iff_eq,and_assoc]
  split <;> simp_all [Basis.fixed,and_assoc]



def review (r : Reading) (v : Shared.Policy) (x : File) (p : Person) (y : Damage) :=
  (mayAsk404 r x p,issues r v x y)

theorem separate (r v x p y v' y') :
    (review r v x p y).1 = (review r v' x p y').1 := rfl

theorem lossRequired (r v x y e a) (h : (e,a) ∈ issues r v x y) :
    y.loss.atTime.through y.shown.atTime = true ∧ Fault.visible y.shown y.date = .yes ∧
    Interest x.incident x.history.observe y.loss ∧
      y.loss.id ≠ x.incident.debt.key ∧ y.loss.atTime.through y.date = true := by
  have both : SameReview x y ∧ Witness (hearing x y) e := by
    cases a with
    | fixed q =>
      obtain ⟨same,w,_⟩ := (issues_iff ..).mp h
      exact ⟨same,w⟩
    | openIssue =>
      unfold issues at h
      split at h
      · rename_i k
        simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at k
        exact ⟨k,((Basis.unanswered ..).mp h).1⟩
      · contradiction
  obtain ⟨⟨_,_,_,after,visible⟩,w⟩ := both
  obtain ⟨eq,_,time,_,_,_,_,i,fresh⟩ := w.1
  rw [← eq] at i fresh
  exact ⟨after,visible,i,fresh,time⟩

theorem jointPower (v k a e) :
    (powers v k a e).jointAct ≠ .neither ↔
    a.debtorCaused = true ∧ a.creditorCaused = true ∧ e.breach = true := by
  unfold powers
  cases h : Shared.joint a e.breach <;> simp [h] <;> try split
  all_goals simp [Shared.joint,and_assoc] at h ⊢ <;> simp_all




theorem withLoss_iff (r v x y)
    (scope : Scope .presumption x) (same : SameReview x y)
    (existsCase : ∃ e, Witness (hearing x y) e) :
    mayAsk404 r x x.incident.debt.debtor = true ↔
      ∀ e, Witness (hearing x y) e →
        ∃ q, (e,Answer.fixed q) ∈ issues r v x y ∧ q.jointAct ≠ .neither := by
  have risk : byRisk (hearing x y) = atRisk x := by
    simp [byRisk,atRisk,hearing,same.1]
  have res : Basis.result (hearing x y) = debtorResult x := by
    simp [Basis.result,debtorResult,hearing,same.1,same.2.1]
  rw [mayAsk404_iff,reading_iff]
  constructor
  · rintro ⟨_,⟨_,basis⟩,a,b,c⟩ e w
    have he : (credit x).allows e.breach = true := w.2.1
    rw [(credit_iff ..).mpr c] at he
    refine ⟨_,(issues_iff ..).mpr ⟨same,w,rfl,?_⟩,(jointPower ..).mpr ⟨a,b,he⟩⟩
    unfold Basis.Eligible
    rw [risk,res]
    exact basis.elim Or.inl (fun h => .inr (.inr h))
  intro all
  obtain ⟨e,w⟩ := existsCase
  obtain ⟨q,t,n⟩ := all e w
  obtain ⟨_,_,rfl,basis⟩ := (issues_iff ..).mp t
  obtain ⟨a,b,p⟩ := (jointPower ..).mp n
  unfold Basis.Eligible at basis
  rw [risk,res] at basis
  rw [risk] at n
  have yes : (credit x).allows e.breach = true := w.2.1
  rw [p] at yes
  have no : (credit x).allows false ≠ true := by
    intro bad
    obtain ⟨_,t',n'⟩ := all {e with breach := false} ⟨w.1,bad,w.2.2⟩
    obtain ⟨_,_,rfl,_⟩ := (issues_iff ..).mp t'
    exact Bool.false_ne_true ((jointPower ..).mp n').2.2
  have cert : credit x = .yes := by
    cases b : credit x <;> simp [b,Evidence.allows] at yes no ⊢
  exact ⟨rfl,⟨scope,basis.imp_right (fun h => h.resolve_left n)⟩,
    a,b,(credit_iff ..).mp cert⟩



def proposal (r : Reading) (x : File) (p : Person) (left : Nat) :=
  mayAsk404 r x p && (accrued x).any fun z =>
    z % 10000 == 0 && Shared.accepts .must (z / 10000) 0 left

theorem proposal_iff (r x p left) : proposal r x p left = true ↔
    p = x.incident.debt.debtor ∧ Scope r x ∧ Contribution x ∧
      ∃ b, accrued x = some (b * 10000) ∧ 0 < left ∧ left < b := by
  simp only [proposal,Bool.and_eq_true,mayAsk404_iff,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  cases accrued x with
  | none => simp [Option.any]
  | some z =>
    simp [Option.any,Shared.valid_iff,Shared.Valid]
    constructor
    · intro h
      exact ⟨z / 10000,by omega⟩
    · rintro ⟨b,h⟩
      omega

end Dogma.Forfeit.SharedPetition
