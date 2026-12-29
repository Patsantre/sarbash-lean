import Dogma.CessionConduct


set_option autoImplicit false
namespace Dogma.Cession.Warranty.Additional

inductive Rule where | statute (id : Key) | contract (id : Key)
  deriving Repr, DecidableEq
def reason : Rule → Concern
  | .statute k => .furtherLaw k
  | .contract k => .furtherPact k

structure Term where
  move : Move
  source : Rule
  document : Key
  due : Moment
  deriving Repr, DecidableEq
structure Act where
  term : Term
  sender : Person
  recipient : Person
  done : Moment
  known : Moment
  deriving Repr, DecidableEq

def matchesTerm (r : Term) (x : Act) (seen : Moment) :=
  x.term==r && x.sender==r.move.old && x.recipient==r.move.next &&
    r.move.date.through x.done && x.done.through r.due &&
    x.done.through x.known && x.known.through seen

def noticed (r : Term) (cut seen : Moment) (xs : List Act) (complete : Bool) : Evidence :=
  if !r.move.date.through r.due || !cut.through seen then .conflict
  else if !r.due.earlier cut then .unknown
  else if xs.any (fun x => matchesTerm r x seen) then .no
  else if complete then .yes else .unknown

theorem missed (r cut seen xs complete) :
    noticed r cut seen xs complete=.yes ↔
      r.move.date.through r.due=true ∧ cut.through seen=true ∧ r.due.earlier cut=true ∧
      complete=true ∧
      ∀ x∈xs, x.term=r → x.sender=r.move.old → x.recipient=r.move.next →
        r.move.date.through x.done=true → x.done.through r.due=true →
          x.done.through x.known=true → x.known.through seen=false := by
  have none : xs.any (fun x => matchesTerm r x seen)=false ↔
      ∀ x∈xs, x.term=r → x.sender=r.move.old → x.recipient=r.move.next →
        r.move.date.through x.done=true → x.done.through r.due=true →
          x.done.through x.known=true → x.known.through seen=false := by
    rw [←Bool.not_eq_true]
    simp [List.any_eq_true,matchesTerm,and_imp]
  rw [←none]
  unfold noticed
  generalize xs.any (fun x => matchesTerm r x seen)=e
  cases r.move.date.through r.due <;> cases cut.through seen <;>
    cases r.due.earlier cut <;> cases e <;> cases complete <;> decide

def make (r : Term) (seen : Moment) : Finding :=
  let m := r.move
  ⟨m.deal,m.key,m.old,r.due.day,seen.day,reason r.source,true,true,m⟩

def found (r : Term) (cut seen : Moment) (xs : List Act) (complete : Bool) :=
  if noticed r cut seen xs complete=.yes then [make r seen] else []

theorem valid (r cut seen xs complete ids ok) :
    reason r.source∈defects r.move (found r cut seen xs complete) cut.day seen.day ids ok ↔
      noticed r cut seen xs complete=.yes := by
  by_cases h : noticed r cut seen xs complete=.yes
  · obtain ⟨_,w,e,_⟩ := (missed ..).mp h
    rw [Moment.through_iff] at w
    rw [Moment.before_iff] at e
    have g : r.due.day≤cut.day := by omega
    have f : r.due.day≤seen.day := by omega
    rw [found,if_pos h]
    cases k : r.source <;>
      simp [defects,make,reaches,matched,inTime,reason,k,g,f,shift,h]
  · simp [found,h,defects]
theorem fixed {r cut seen xs complete foundOne}
    (g : foundOne ∈ found r cut seen xs complete) :
    foundOne.time=r.due.day ∧ foundOne.known=seen.day ∧ r.due.earlier cut=true := by
  unfold found at g
  split at g
  · rename_i eq
    have id : foundOne=make r seen := by simpa using g
    exact ⟨id ▸ rfl,id ▸ rfl,((missed ..).mp eq).2.2.1⟩
  · simp at g

theorem stable {r t u s xs c}
    (a : noticed r t s xs c=.yes) (b : noticed r u s xs c=.yes) :
    found r t s xs c=found r u s xs c := by
  simp [found,a,b]
end Dogma.Cession.Warranty.Additional
