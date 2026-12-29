import Dogma.InstalmentDays



set_option autoImplicit false
namespace Dogma.Overdue.Overlap
open Injury.Selection (Event Lock Phase)
inductive LossView where | offset | cap | punitive deriving Repr, DecidableEq
def both (v : LossView) (i l : Nat) :=
  match v with
  | .offset => (i,l-i)
  | .cap => (min i l,l-i)
  | .punitive => (i,l)
theorem relation (i l) :
    both .offset i l=Injury.Selection.comparison .offset i l 0 0 ∧
    (both .offset i l).1+(both .offset i l).2=max i l ∧
    (both .offset i l=both .cap i l ↔ i≤l) ∧
    (both .offset i l=both .punitive i l ↔ i=0 ∨ l=0) := by
  simp [both,Injury.Selection.comparison,Injury.Selection.remaining,Injury.Selection.left,
    Injury.Selection.base,Injury.Selection.before,Injury.Selection.ceiling,Option.elim,
    Obligations.Penalty.DamagesRule.split,Obligations.Penalty.DamagesRule.remaining]
  omega

inductive View where | prohibition | assumedChoice | book deriving Repr, DecidableEq
inductive Rule where | interest | penalty | both | option | openIssue deriving Repr, DecidableEq
structure Fine where
  event : Event
  source : Injury.Selection.Basis
  effective : Evidence
  amount : Nat
  deriving Repr, DecidableEq
inductive Exception where | keepInterest | add | choose deriving Repr, DecidableEq
structure Clause where
  event : Event
  kind : Injury.Selection.Basis
  applicable : Evidence
  effect : Exception
  deriving Repr, DecidableEq
def ordinary : View → Rule
  | .book => .penalty
  | .prohibition => .interest
  | .assumedChoice => .option
def explicit : Exception → Rule
  | .keepInterest => .interest
  | .add => .both
  | .choose => .option
def change (t : Event) (v : View) : Option Clause → List Rule
  | none => [ordinary v]
  | some x =>
    if x.event=t then x.applicable.options.map fun k =>
      if k then explicit x.effect else ordinary v
    else [ordinary v]
def applyRule (t : Event) (v : View) (x : Option Clause) (f : Fine) :=
  match f.source with
  | .law _ => [Rule.openIssue]
  | .clause _ => change t v x

def choices (t : Event) (v : View) (x : Option Clause) (f : Option Fine) : List Rule :=
  match f with
  | none => [.interest]
  | some z =>
    if z.event=t then z.effective.options.bind fun b =>
      if b then applyRule t v x z else [.interest]
    else [.interest]

theorem applied (t v x f r) (h : r≠.interest) : r ∈ choices t v x (some f) ↔
    f.event=t ∧ f.effective.allows true=true ∧ r ∈ applyRule t v x f := by
  by_cases e : f.event=t
  · simp only [choices,if_pos e,Joint.collect,Evidence.option_iff,true_and]
    constructor
    · rintro ⟨b,k,m⟩
      cases b
      · simp [h] at m
      exact ⟨e,k,m⟩
    exact fun ⟨_,k,m⟩ => ⟨true,k,m⟩
  simp [choices,e,h]
theorem preference (t f) :
    Rule.penalty ∈ choices t .book none (some f) ↔
      f.event=t ∧ f.effective.allows true=true ∧ ∃ k, f.source=.clause k := by
  rw [applied _ _ _ _ _ (by decide)]
  cases q : f.source <;> simp [applyRule,q,change,ordinary]
theorem origin (t f) (k) (s : f.source=.clause k) (x : Clause) :
    Rule.interest ∈ choices t .book (some x) (some f) ↔
      f.event≠t ∨ f.effective.allows false=true ∨
      (f.effective.allows true=true ∧ x.event=t ∧
        x.applicable.allows true=true ∧ x.effect=.keepInterest) := by
  by_cases h : f.event=t
  · cases a : x.applicable <;> cases b : f.effective <;>
      cases c : x.effect <;> by_cases e : x.event=t <;>
      simp [choices,s,h,e,a,b,c,applyRule,change,Evidence.allows,Evidence.options,explicit,ordinary]
  simp [choices,h]
theorem size (t v x f n) :
    choices t v x (some {f with amount:=n})=choices t v x (some f) := by
  rfl

inductive Right where | interest | penalty deriving DecidableEq, Repr
structure Plea where
  event : Event
  party : Person
  phase : Phase
  right : Right
  known : Moment
  accepted : Evidence
  deriving DecidableEq, Repr



def encode (a : Item Plea) : Item Injury.Selection.Action :=
  let b := a.what.event.obligation
  ⟨a.uid,a.deal,a.time,⟨a.what.party,b.debtor,b.key,a.what.event.id,a.what.phase,
  if a.what.right==.penalty then .penalty else .damages,a.what.known,a.what.accepted⟩⟩
def statements (t : Event) (xs : List (Item Plea)) :=
  (xs.filter (fun e => e.what.event==t)).map encode
def select (t : Event) (v : Lock) (cut seen : Moment) (xs : List (Item Plea)) (r : Rule) :=
  match r with
  | .option =>
    (Injury.Selection.pick v t cut seen (statements t xs) .alternative).map
      (fun k => if k==Obligations.Penalty.DamagesRule.choosePenalty then Rule.penalty else .interest)
  | y => [y]
def plans (t : Event) (v : Lock) (cut seen : Moment) (xs : List (Item Plea))
    (x : Option Clause) (f : Option Fine) :=
  if Trace.ordered xs && t.stamp.through cut && cut.through seen then
    (choices t .book x f).bind (select t v cut seen xs)
  else []
theorem can (t v cut seen xs x f k) : k ∈ plans t v cut seen xs x f ↔
    Trace.Admissible xs ∧ t.stamp.through cut=true ∧ cut.through seen=true ∧
      ∃ r ∈ choices t .book x f, k ∈ select t v cut seen xs r := by
  simp [plans,Injury.Price.on,Joint.collect,Trace.ordered_iff,and_assoc]

theorem firstBinds (t v c s xs a rest k)
    (h : (statements t xs).filter (Injury.Selection.qualifies v t c)=a::rest)
    (e : Injury.Selection.evidence s a=.yes) (p : k ∈ select t v c s xs .option) :
    (a.what.remedy=.penalty ∧ k=.penalty) ∨ (a.what.remedy=.damages ∧ k=.interest) := by
  simp only [select,List.mem_map] at p
  obtain ⟨r,m,rfl⟩ := p
  rcases Injury.Selection.fixed v t c s (statements t xs) a rest h e r m with
    ⟨u,rfl⟩|⟨u,rfl⟩ <;> simp [u]
end Dogma.Overdue.Overlap
