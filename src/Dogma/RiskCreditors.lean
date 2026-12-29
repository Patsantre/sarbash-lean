import Dogma.RiskEvidence



set_option autoImplicit false
namespace Dogma.Indemnify.Dossier.Group
inductive Scope where
  | named (actor : Person)
  | outside
  | creditor
  | prior (acquired : Moment)
  deriving Repr, DecidableEq
structure Term where
  text : Agreement
  key : Key
  scope : Scope
  deriving Repr, DecidableEq
structure Claim where
  filing : Report
  debt : Bond
  born : Moment
  known : Moment
  standing : Evidence
  deriving Repr, DecidableEq

def confirmed (w : Window) (r : Report) (actor target : Person) (x : Claim) :=
  x.filing==r && x.debt.creditor==actor && x.debt.debtor==target &&
  x.born.through x.known && x.known.through w.seen && decide (0<x.debt.units)

def based (w : Window) (r : Report) (actor target : Person) (x : Option Claim) (earlier : Option Moment) :=
  match x with
  | none => Evidence.unknown
  | some k =>
    if confirmed w r actor target k then
      if k.born.through r.date && earlier.all (fun d => k.born.earlier d && d.earlier r.date)
      then k.standing else .no
    else .unknown

def holder (w : Window) (r : Report) (g : Scope) (actor target : Person) (x : Option Claim) :=
  match g with
  | .named y => Evidence.ofOption (some (actor==y))
  | .outside => .yes
  | .creditor => based w r actor target x none
  | .prior d => based w r actor target x (some d)

def selected (t : Term) (w : Window) (r : Report) (x : Option Claim) :=
  match r.fact with
  | .demand issuer _ y =>
    if external t.text issuer y then holder w r t.scope issuer y x else .no
  | _ => .no

theorem earlier (t : Term) (w : Window) (r : Report) (actor kind y x d)
    (p : r.fact=.demand actor kind y) (s : t.scope=.prior d) :
    selected t w r x=.yes ↔ external t.text actor y=true ∧
      ∃ c, x=some c ∧ confirmed w r actor y c=true ∧ c.born.through r.date=true ∧
        c.born.earlier d=true ∧ d.earlier r.date=true ∧ c.standing=.yes := by
  cases e : external t.text actor y <;> cases x <;>
    simp [selected,p,e,holder,s,based,Option.all,and_assoc]
  (repeat' split) <;> simp_all [and_assoc]
  all_goals intro a b c; contradiction

def statedGroup (t : Term) (b i w r) :=
  t.text.risk==Risk.other t.key && stated t.text b i w r

def decideOn (t : Term) (b i w r x xs) :=
  if statedGroup t b i w r && oneLedger xs then
    match selected t w r x with
    | .yes => consolidated .both .included w t.text i xs .afterReturns
    | .no => some 0
    | _ => none
  else none

theorem positive (t b i w r x xs n) (k : 0<n) :
    decideOn t b i w r x xs=some n ↔
      statedGroup t b i w r=true ∧ oneLedger xs=true ∧ selected t w r x=.yes ∧
      occurs .both .included t.text i w.cut=true ∧
      amount w t.text i xs .afterReturns=some n := by
  cases s : statedGroup t b i w r <;> cases m : oneLedger xs <;> cases p : selected t w r x <;>
    simp [decideOn,s,m,p,consolidated,Indemnify.positive _ _ _ _ _ _ _ _ k,Ne.symm (Nat.ne_of_gt k)]
end Dogma.Indemnify.Dossier.Group
