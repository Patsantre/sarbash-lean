import Dogma.EndEvents



set_option autoImplicit false
namespace Dogma.EndScope
structure Limits where
  law : Bool
  nature : Bool
  deriving Repr, DecidableEq

def free (t : Limits) := !t.law && !t.nature

structure Part where
  debt : Obligation
  units : Segment
  restrictions : Limits
  deriving Repr, DecidableEq



abbrev Clause := (Obligation × Segment) × Option Bool

structure Agreement where
  p : Person
  q : Person
  byP : Bool
  byQ : Bool
  effective : Moment
  subjects : List Clause
  deriving Repr, DecidableEq

def parties (a : Agreement) (u : Part) :=
  let b := u.debt.bond
  a.p != a.q && ((b.debtor == a.p && b.creditor == a.q) ||
    (b.debtor == a.q && b.creditor == a.p))

def Active (a : Agreement) (t : Moment) :=
  a.byP = true ∧ a.byQ = true ∧ a.effective.through t = true

def active (a : Agreement) (t : Moment) := a.byP && a.byQ && a.effective.through t

theorem active_iff (a : Agreement) (t : Moment) : active a t = true ↔ Active a t := by
  simp [active,Active,and_assoc]

def clauses (a : Agreement) (u : Part) :=
  a.subjects.filter fun w => w.1.1.bond.key == u.debt.bond.key &&
    w.1.1.bond.deal == u.debt.bond.deal

def named (a : Agreement) (u : Part) :=
  decide ((clauses a u).map Prod.fst = [(u.debt,u.units)])

def targets (a : Agreement) (u : Part) (t : Moment) :=
  let e : Event := ⟨u.debt.bond.key,.mutual,a.effective,a.p,a.byQ,true,a.byP⟩
  if !named a u then none else if parties a u && free u.restrictions then
    finish .act .express u.debt [authority u.debt .mutual .agreement] e u.units t
  else none

def Connected (a : Agreement) (u : Part) :=
  let b := u.debt.bond
  a.p ≠ a.q ∧ ((b.debtor = a.p ∧ b.creditor = a.q) ∨
    (b.debtor = a.q ∧ b.creditor = a.p))

def Changes (a : Agreement) (u : Part) (t : Moment) (n : Nat) :=
  named a u = true ∧ Active a t ∧ Connected a u ∧ u.restrictions.law = false ∧ u.restrictions.nature = false ∧
    Portion .act u.debt u.units ∧ u.units.low < u.units.high ∧
    n+(u.units.high-u.units.low) = u.debt.bond.units

theorem targets_iff (a : Agreement) (u : Part) (t : Moment) (n : Nat) :
    targets a u t = some n ↔ Changes a u t n := by
  have h : parties a u = true ↔ Connected a u := by simp [parties,Connected]
  by_cases k : named a u = true
  case neg => simp [Changes,targets,k]
  unfold targets Changes
  simp only [k,Bool.not_true,Bool.false_eq_true,if_false,true_and]
  split
  · next g =>
    simp only [Bool.and_eq_true,h,free,Bool.not_eq_true'] at g
    have l : a.p = u.debt.bond.debtor ∨ a.p = u.debt.bond.creditor :=
      g.1.2.elim (fun x => Or.inl x.1.symm) (fun x => Or.inr x.2.symm)
    simp only [finish_iff,Terminated,Occurred,Linked,authority,Active]
    simp [l,g.1,g.2.1,g.2.2,and_assoc,and_left_comm,and_comm]
    intro _ _ _ _ _ _
    exact ⟨authority u.debt .mutual .agreement,rfl,rfl,rfl,rfl,by simp [authority]⟩
  · next g =>
    simp only [Bool.and_eq_true,h,free,Bool.not_eq_true'] at g
    exact ⟨(fun u => by cases u),fun z => False.elim (g ⟨z.2.1,z.2.2.1,z.2.2.2.1⟩)⟩



structure After where
  statute : Option Bool := none
  implied : Option Bool := none
  inherent : Option Bool := none
  terms : Option Bool := none
  restrictions : Limits := ⟨false,false⟩
  deriving Repr, DecidableEq

def sources (c : After) (agreementActive : Bool) :=
  [c.statute,c.implied,c.inherent,if agreementActive && free c.restrictions then c.terms else none]

def effect (c : After) (g : Bool) :=
  (sources c g).foldr (fun v r => Evidence.meet (Evidence.ofOption v) r) Evidence.unknown

def Constraint (c : After) (g x : Bool) :=
  (∀ y, c.statute = some y → y = x) ∧ (∀ y, c.implied = some y → y = x) ∧
  (∀ y, c.inherent = some y → y = x) ∧
  (g = true → c.restrictions.law = false → c.restrictions.nature = false →
    ∀ y, c.terms = some y → y = x)

theorem effect_iff (c : After) (g x : Bool) :
    (effect c g).allows x = true ↔ Constraint c g x := by
  have h (o : Option Bool) :
      (Evidence.ofOption o).allows x = true ↔ ∀ y, o = some y → y = x := by
    cases o with
    | none => simp [Evidence.ofOption,Evidence.allows]
    | some y => cases y <;> cases x <;> decide
  simp only [effect,sources,List.foldr,Constraint,Evidence.meet_iff,h]
  cases g <;> cases a : c.restrictions.law <;> cases b : c.restrictions.nature <;>
    simp [free,a,b,Evidence.allows]

def agreedEffect (a : Agreement) (u : Part) (t : Moment) (c : After) :=
  effect {c with terms := (clauses a u).head?.bind Prod.snd} (targets a u t).isSome

theorem agreedEffect_iff (a u t c x) :
    (agreedEffect a u t c).allows x = true ↔
      Constraint {c with terms := (clauses a u).head?.bind Prod.snd} (targets a u t).isSome x :=
  effect_iff ..

def clear : Limits := ⟨false,false⟩
def cash : Part := ⟨contract 7 6 true,⟨0,6⟩,clear⟩
def delivery : Part :=
  ⟨⟨⟨8,8,1,.agreement,20,10,.doAct,.thing 5,3⟩,2,true,false,.changed⟩,⟨0,2⟩,clear⟩

def line (u : Part) (term : Option Bool := none) : Clause := ((u.debt,u.units),term)
def pact : Agreement := ⟨10,20,true,true,⟨12,0⟩,[line cash,line delivery]⟩

def net : Offset.Pair :=
  ⟨⟨cash.debt.bond,.missing,false,none,[],false⟩,
   ⟨delivery.debt.bond,.missing,false,none,[],true⟩,
   ⟨3,7,⟨12,0⟩,⟨10,20,8,7,2,some ⟨12,0⟩⟩⟩,none⟩

theorem different_items :
    targets pact cash ⟨12,0⟩ = some 0 ∧ targets pact delivery ⟨12,0⟩ = some 1 ∧
    targets {pact with byQ:=false} cash ⟨12,0⟩ = none ∧
    targets {pact with byQ:=false} delivery ⟨12,0⟩ = none ∧
    targets {pact with q:=9} delivery ⟨12,0⟩ = none ∧
    targets pact {cash with restrictions:=⟨true,false⟩} ⟨12,0⟩ = none ∧
    targets pact {delivery with restrictions:=⟨false,true⟩} ⟨12,0⟩ = none ∧
    Offset.reciprocal net.active.b net.passive.b = true ∧
    Offset.identified net = true ∧ Offset.address .listed net = true ∧
    Offset.available {} net ⟨12,0⟩ = true ∧
    Offset.sameKind net.active net.passive = false ∧
    Offset.qualifies {} {net with active:={net.active with
      b:={net.active.b with object:=.money 1}}} ⟨12,0⟩ = true ∧
    Offset.qualifies {} net ⟨12,0⟩ = false ∧
    effect {} true = .unknown ∧ effect {implied:=some true} false = .yes ∧
    effect {inherent:=some false} false = .no ∧
    effect {terms:=some true} false = .unknown ∧
    effect {terms:=some true,restrictions:=⟨false,true⟩} true = .unknown ∧
    effect {terms:=some true,statute:=some false} true = .conflict := by
  repeat' first | apply And.intro | rfl

namespace Archive

def machine : Part := ⟨⟨⟨18,17,1,.agreement,20,10,.doAct,.thing 6,1⟩,3,false,true,.failed⟩,
    ⟨0,1⟩,clear⟩
def tranche : Part := ⟨price 1,⟨0,40000⟩,clear⟩

def arrangement (day agreed met : Nat) :=
  let a := {pact with byQ:=agreed == 1, subjects:=[line machine,line tranche (some (met == 1 && decide (18 ≤ day)))]}
  let d := Moment.mk day 0
  let deliveryDue := (targets a machine d).getD 1
  let remains := (targets a tranche d).getD 120000
  let dueNow := agreedEffect a tranche d {}
  (deliveryDue,(settle remains (if 15 ≤ day then 30000 else 0)).openAmount,dueNow)

def p253 (day agreed met : Nat) :=
  if (arrangement day agreed met).2.2 == .yes then 1 else 0

theorem drawings :
    arrangement 11 1 1 = (1,120000,.unknown) ∧ arrangement 12 1 1 = (0,80000,.no) ∧
    arrangement 15 1 1 = (0,50000,.no) ∧ arrangement 17 1 1 = (0,50000,.no) ∧
    arrangement 18 1 1 = (0,50000,.yes) ∧ arrangement 19 1 0 = (0,50000,.no) ∧
    arrangement 18 0 1 = (1,90000,.unknown) := by
  repeat' first | apply And.intro | rfl

end Archive
end Dogma.EndScope
