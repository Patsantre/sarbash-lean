import Dogma.FormArchive
import Obligations.AssignmentSettlement
set_option autoImplicit false
namespace Dogma.Cession.Bargains
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain


structure Voices where
  give : Option Nat
  take : Option Nat

def joint (v : Voices) : Option Nat := do
  return max (← v.give) (← v.take)

theorem assent (v : Voices) (n : Nat) :
    joint v = some n ↔ ∃ a b, v.give = some a ∧ v.take = some b ∧ max a b = n := by
  simp [joint,Option.bind_eq_some]

inductive Rule where
  | atAgreement | atPrice (paid : Option Nat) | byAct (act : Voices) | delayed (to : Nat)

def release (r : Rule) (a : Nat) : Option Nat := match r with
  | .atAgreement => some a
  | .atPrice t => t.map (max a)
  | .byAct u => (joint u).filter (a ≤ ·)
  | .delayed d => some (max a d)

def day (v : Voices) (r : Rule) (law : Option Rule) := (joint v).bind (release (law.getD r))

def Trigger (a d : Nat) : Rule → Prop
  | .atAgreement => a = d
  | .atPrice t => ∃ p, t = some p ∧ max a p = d
  | .byAct u => a ≤ d ∧ ∃ p q, u.give = some p ∧ u.take = some q ∧ max p q = d
  | .delayed t => max a t = d

theorem release_iff (r : Rule) (a d : Nat) :
    release r a = some d ↔ Trigger a d r := by
  cases r with
  | byAct u =>
    simp only [release,Trigger,← assent]
    cases joint u with
    | none => simp [Option.filter]
    | some x => by_cases e : a ≤ x <;> simp [Option.filter,e] <;> omega
  | atPrice t => cases t <;> simp [release,Trigger]
  | _ => simp [release,Trigger]

theorem passage (v : Voices) (r : Rule) (law : Option Rule) (d : Nat) :
    day v r law = some d ↔ ∃ a, (∃ p q, v.give = some p ∧ v.take = some q ∧ max p q = a) ∧
      Trigger a d (law.getD r) := by
  simp only [day,Option.bind_eq_some,assent,release_iff]

theorem ordinary (v : Voices) : day v .atAgreement none = joint v := by
  unfold day
  cases joint v <;> rfl

theorem supersedes (v : Voices) (r s : Rule) :
    day v r (some s) = day v s none := rfl

theorem statute (c : Contract Key Person Object) (f : Facts Key Person Object)
    (k i : Key) (time : Option (Future.Clock Key)) (p : Consideration Object)
    (a d t : Moment) (h : c.statute = some (i,time)) :
    c.release f k (Archive.clock a) (Archive.clock d) (Archive.clock t) p = .ok ⟨.statute,.onAvailability⟩ := by
  simp [Contract.release,h]
  rfl

theorem total (lot : AtOld) (classified : Nat) :
    lot.owed .all classified = lot.credited + lot.handedFromCredited + classified - lot.forwarded ∧
    lot.owed .retain classified = 0 := by
  simp [AtOld.owed,CollectionRule.share]

theorem limits (a b : AtOld) (x y : Nat) (r : CollectionRule)
    (u : x ≤ a.possibleAssigned) (v : y ≤ b.possibleAssigned)
    (rule : r=.all ∨ r=.fraction 1 2 (by decide) (by decide)) :
    a.owed r 0 + b.owed r 0 ≤ a.owed r x + b.owed r y ∧
    a.owed r x + b.owed r y ≤ a.owed r a.possibleAssigned + b.owed r b.possibleAssigned := by
  rcases rule with e|e <;> rw [e] <;> simp only [AtOld.owed,CollectionRule.share,Nat.mul_one] <;> omega

theorem no_cross (a b x y : Nat) :
    a+b-(x+y) ≤ (a-x)+(b-y) ∧ ((a+b-(x+y) = (a-x)+(b-y)) ↔
     (x ≤ a ∧ y ≤ b) ∨ (a ≤ x ∧ b ≤ y)) := by omega

theorem after (lot : AtOld) (x y : Nat) (a : x ≤ lot.credited) (b : y ≤ lot.misdirected) :
    (lot.handOver x y).credited + (lot.handOver x y).misdirected + (lot.handOver x y).forwarded =
    lot.credited + lot.misdirected + lot.forwarded := by
  simp only [AtOld.handOver,AtOld.forwarded]
  omega


abbrev Row := Entry Key (Posting Key Person Object)
abbrev Stamp := Obligations.Surety.Moment

def relevant (deal right : Key) (old next : Person) (cut seen : Stamp)
    (e : Attribution Key Person) (p : Row) :=
  e.deal==deal && e.right==right && e.collector==old && e.beneficiary==next &&
    p.right==right && e.receipt==p.id && !seen.before e.knownOn && !cut.before p.time

def dated (deal right : Key) (old next : Person) (cut seen : Stamp)
    (xs : List (Attribution Key Person)) (ps : List Row) :=
  !seen.before cut && xs.all (fun e => ps.all (fun p =>
    !(relevant deal right old next cut seen e p && e.knownOn.before p.time)))

theorem dated_iff (deal right old next cut seen xs ps) :
    dated deal right old next cut seen xs ps = true ↔
      seen.before cut=false ∧
      ∀ e ∈ xs, ∀ p ∈ ps, e.deal=deal → e.right=right → e.collector=old → e.beneficiary=next →
        p.right=right → e.receipt=p.id → seen.before e.knownOn=false → cut.before p.time=false →
          e.knownOn.before p.time=false := by
  have all (b c : Bool) : (!(b && c)) = true ↔ b=true → c=false := by cases b <;> cases c <;> decide
  have neg (b : Bool) : (!b)=true ↔ b=false := by cases b <;> decide
  simp only [dated,List.all_eq_true,Bool.and_eq_true,all,neg,relevant,beq_iff_eq,and_imp]

def rows (b : Book Key Person Object) (right : Key) : List Row :=
  ((b.upstream right).map File.payments).getD [] ++ b.history.payments

def histories (b : Book Key Person Object) (right : Key) (cut seen : Stamp) :=
  dated b.contract.id right b.contract.assignor b.contract.assignee cut seen b.evidence (rows b right)

def checkedRight (b : Book Key Person Object) (right : Key) (cut seen : Stamp) :
    Except Problem (Position Key Person Object) :=
  if histories b right cut seen then b.rightAt right cut seen else .error .chronology

theorem checked_iff (b right cut seen z) :
    checkedRight b right cut seen = .ok z ↔ histories b right cut seen = true ∧
      b.rightAt right cut seen = .ok z := by
  cases h : histories b right cut seen <;> simp [checkedRight,h]

theorem noAdvance (b right cut seen z) (h : checkedRight b right cut seen = .ok z)
    (e : Attribution Key Person) (p : Row) (a : e ∈ b.evidence) (v : p ∈ rows b right)
    (i : e.deal=b.contract.id) (d : e.right=right) (o : e.collector=b.contract.assignor)
    (n : e.beneficiary=b.contract.assignee) (r : p.right=right) (k : e.receipt=p.id)
    (s : seen.before e.knownOn=false) (c : cut.before p.time=false) :
    e.knownOn.before p.time=false :=
  ((dated_iff ..).mp ((checked_iff ..).mp h).1).2 e a p v i d o n r k s c

end Dogma.Cession.Bargains
