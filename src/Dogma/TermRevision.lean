import Dogma.FeeTerms




set_option autoImplicit false
namespace Dogma.Unilateral.TermRevision
open Fees.Terms

structure State where
  days : Nat
  trigger : Option Key
  deriving Repr, DecidableEq

inductive Edit where
  | term (days : Nat)
  | condition (event : Option Key)
  | both (days : Nat) (event : Option Key)
  deriving Repr, DecidableEq

def replace (a : State) : Edit → State
  | .term n => {a with days := n}
  | .condition k => {a with trigger := k}
  | .both n k => ⟨n,k⟩



structure Limits where
  period : Faith.Authority
  events : List (Option Key)
  together : Bool
  deriving Repr, DecidableEq

inductive Scale where | duration | shift
  deriving Repr, DecidableEq

def size (v : Scale) (old n : Nat) : Nat :=
  match v with
  | .duration => n
  | .shift => (n-old) + (old-n)

def fits (v : Scale) (l : Limits) (a : State) (e : Edit) : Bool :=
  let period := fun n => decide (0 < n) && n != a.days &&
    Faith.within l.period (size v a.days n)
  let event := fun k => k != a.trigger && decide (k ∈ l.events)
  match e with
  | .term n => period n
  | .condition k => event k
  | .both n k => l.together && period n && event k

def InRange (v : Scale) (l : Limits) (a : State) (n : Nat) : Prop :=
  let m := if v = .duration then n else max n a.days - min n a.days
  0 < n ∧ n ≠ a.days ∧ (l.period = .open ∨
    ∃ lo hi, l.period = .band lo hi ∧ lo ≤ m ∧ m ≤ hi)

def Within (v : Scale) (l : Limits) (a : State) : Edit → Prop
  | .term n => InRange v l a n
  | .condition k => k ≠ a.trigger ∧ k ∈ l.events
  | .both n k => l.together = true ∧ InRange v l a n ∧ k ≠ a.trigger ∧ k ∈ l.events

theorem fits_iff (v l a e) : fits v l a e = true ↔ Within v l a e := by
  have eq (n : Nat) : size v a.days n =
      if v = .duration then n else max n a.days - min n a.days := by
    cases v <;> simp [size]
    omega
  cases e <;> cases h : l.period <;>
    simp [fits,Within,InRange,h,Faith.within,eq,and_assoc]

inductive Clause where
  | silent
  | gratis
  | due (fee : Fee)
  deriving Repr, DecidableEq

structure Pact where
  sides : Relation
  debt : Bond
  current : State
  source : Ground
  limits : Limits
  prior : Bool
  lag : Nat
  charge : Clause
  deriving Repr, DecidableEq

structure Letter where
  notice : Item Notice
  edition : Key
  debt : Bond
  previous : State
  edit : Edit
  deriving Repr, DecidableEq

abbrev Copies := (Person × Pact) × (Person × Pact)

structure File where
  q : Question
  signed : Item Copies
  letter : Letter
  events : List Condition
  account : AccountAt


  prohibitions : List Rule
  deriving Repr, DecidableEq

def File.p (x : File) := x.signed.what.1.2
def File.next (x : File) := replace x.p.current x.letter.edit

def endorsed (x : File) :=
  x.signed.deal == x.q.c.deal && x.p.sides == x.q.c &&
  x.signed.what.1.1 == x.q.c.first.id &&
  x.signed.what.2 == (x.q.c.second.id, x.p) && x.q.c.first.id != x.q.c.second.id

def Signed (x : File) :=
  x.signed.deal = x.q.c.deal ∧ x.p.sides = x.q.c ∧
  x.signed.what.1 = (x.q.c.first.id,x.p) ∧
  x.signed.what.2 = (x.q.c.second.id,x.p) ∧ x.q.c.first.id ≠ x.q.c.second.id

theorem endorsed_iff (x) : endorsed x = true ↔ Signed x := by
  simp only [endorsed,Signed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]
  have e : x.signed.what.1 = (x.q.c.first.id,x.p) ↔
      x.signed.what.1.1 = x.q.c.first.id :=
    ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
  rw [e]

def barred (x : File) := enabled {x.q with special := x.prohibitions}

def Ban (x : File) := ∃ r ∈ x.prohibitions, Applies x.q r ∧ r.ground ≠ .agreement

theorem barred_iff (x) : barred x = true ↔ Ban x := by
  simp only [barred,enabled,Ban,List.any_eq_true,Bool.and_eq_true,applies_iff,bne_iff_ne]
  rfl



def identifies (x : File) :=
  let b := x.p.debt
  let c := x.q.c
  x.letter.edition == x.signed.uid && x.letter.debt == b &&
  x.letter.previous == x.p.current && decide (0 < x.p.current.days) &&
  b.deal == c.deal && b.basis == Dogma.Ground.agreement && b.conduct == Mode.doAct &&
  decide (0 < b.units) &&
  ((b.debtor == c.first.id && b.creditor == c.second.id) ||
   (b.debtor == c.second.id && b.creditor == c.first.id))

def Identified (x : File) :=
  let b := x.p.debt
  let c := x.q.c
  x.letter.edition = x.signed.uid ∧ x.letter.debt = b ∧
  x.letter.previous = x.p.current ∧ 0 < x.p.current.days ∧
  b.deal = c.deal ∧ b.basis = .agreement ∧ b.conduct = .doAct ∧ 0 < b.units ∧
  ((b.debtor = c.first.id ∧ b.creditor = c.second.id) ∨
   (b.debtor = c.second.id ∧ b.creditor = c.first.id))

theorem identifies_iff (x) : identifies x = true ↔ Identified x := by
  simp [identifies,Identified,and_assoc]



def authorized (v : Scale) (x : File) :=
  endorsed x && identifies x && x.q.act == Act.alter && x.p.prior == x.q.prior &&
  decide (x.p.source ∈ grounds .notAll x.q) &&
  fits v x.p.limits x.p.current x.letter.edit

def Mandate (v : Scale) (x : File) :=
  Signed x ∧ Identified x ∧ x.q.act = .alter ∧ x.p.prior = x.q.prior ∧
  Power .notAll x.q x.p.source ∧ Within v x.p.limits x.p.current x.letter.edit

theorem authorized_iff (v x) : authorized v x = true ↔ Mandate v x := by
  simp only [authorized,Mandate,Bool.and_eq_true,endorsed_iff,identifies_iff,
    beq_iff_eq,decide_eq_true_eq,grounds_iff,fits_iff,and_assoc]

theorem different (v x) (h : Mandate v x) : x.next ≠ x.p.current := by
  have a := h.2.2.2.2.2
  unfold File.next
  cases e : x.letter.edit <;> rw [e] at a
  · exact fun eq => a.2.1 (congrArg State.days eq)
  · exact fun eq => a.1 (congrArg State.trigger eq)
  · exact fun eq => a.2.1.2.1 (congrArg State.days eq)

end Dogma.Unilateral.TermRevision
