import Dogma.MortalDocket
import Dogma.Liquidated
set_option autoImplicit false
namespace Dogma.Windup

inductive Kind where | liquidation | removal | starting | reorganization
  deriving Repr, DecidableEq

structure Entry where
  id : Key
  entity : Person
  when : Moment
  kind : Kind
  proof : Evidence
  known : Moment
  ordinary : Evidence
  deriving Repr, DecidableEq

inductive Step where | stays | ended | needFacts | special | invalid
  deriving Repr, DecidableEq

def finalEvent (e : Entry) := e.kind== .liquidation || e.kind== .removal

def status (e : Entry) (c s : Moment) : Step :=
  if !c.through s then .invalid
  else if !finalEvent e || !e.when.through c then .stays
  else if !e.when.through e.known then .invalid
  else if !e.known.through s then .needFacts
  else match e.proof with
  | .unknown => .needFacts | .no => .stays | .conflict => .invalid
  | .yes =>
    if e.kind== .liquidation then .ended else
    match e.ordinary with
    | .unknown => .needFacts | .conflict => .invalid | .yes => .ended | .no => .special

def Closed (e : Entry) (c s : Moment) :=
  c.through s=true ∧ e.when.through c=true ∧ e.when.through e.known=true ∧
    e.known.through s=true ∧ e.proof=.yes ∧
    (e.kind=.liquidation ∨ (e.kind=.removal ∧ e.ordinary=.yes))

theorem completed (e c s) : status e c s=.ended ↔ Closed e c s := by
  simp only [status,Closed,finalEvent]
  split
  · simp_all
  split
  · rename_i h; simp only [Bool.or_eq_true,Bool.not_eq_true'] at h
    rcases h with h|h
    · cases k : e.kind <;> simp_all
    · simp [h]
  split
  · simp_all
  split
  · simp_all
  next h i j k =>
    cases u : e.kind <;> cases v : e.proof <;> simp_all
    cases e.ordinary <;> simp

def ordinary (e : Entry) (c s : Moment) (noSpecial : Evidence) :=
  match status e c s with
  | .ended =>
    match noSpecial with
    | .yes => Step.ended | .no => .special | .unknown => .needFacts | .conflict => .invalid
  | k => k

theorem normal (e c s u) :
    ordinary e c s u=.ended ↔ Closed e c s ∧ u=.yes := by
  rw [←completed]
  cases h : status e c s <;> cases u <;> simp [ordinary,h]



structure Book where
  obligation : Bond
  entry : Entry
  settled : List (Item Delivery)
  deriving Repr, DecidableEq

def valid (q : Book) :=
  q.obligation.creditor != q.obligation.debtor && Trace.ordered q.settled &&
  q.settled.all fun x => q.obligation.direct x && x.time.earlier q.entry.when

def Record (q : Book) :=
  q.obligation.creditor≠q.obligation.debtor ∧ Trace.Admissible q.settled ∧
    ∀ x ∈ q.settled, Qualifies q.obligation x ∧ x.time.earlier q.entry.when=true

theorem records (q) : valid q=true ↔ Record q := by
  simp [valid,Record,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

def atClose (q : Book) := balance q.obligation q.entry.when q.settled
def rest (q : Book) := {q.obligation with units:=(atClose q).openAmount}

def writeOff (q : Book) (side : Cession.Side) (c s : Moment) (absent : Evidence) :=
  if valid q && q.entry.entity==Mortal.party q.obligation side &&
     ordinary q.entry c s absent== .ended
  then some (rest q).units else none

theorem ceased (q side c s absent n) :
    writeOff q side c s absent=some n ↔ Record q ∧
      q.entry.entity=Mortal.party q.obligation side ∧ Closed q.entry c s ∧ absent=.yes ∧
      ∃ k, Received q.obligation q.entry.when q.settled k ∧ q.obligation.units-k=n := by
  simp [writeOff,records,normal,rest,atClose,balance,settle,←received_iff,and_assoc]

theorem conservation (q side c s e n) (h : writeOff q side c s e=some n) :
    (atClose q).credited+n=q.obligation.units := by
  simp [writeOff] at h
  rw [←h.2]
  exact (settle_iff _ _ _ |>.mp rfl).1
end Dogma.Windup
