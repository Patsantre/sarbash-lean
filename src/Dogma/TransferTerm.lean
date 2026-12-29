import Dogma.Subrogation
set_option autoImplicit false
namespace Dogma.Personal.Transfer
inductive Construction where | law | substitute
  deriving DecidableEq, Repr
structure Admission where
  key : Key
  author : Person
  day : Nat
  effective : Bool
  deriving DecidableEq, Repr
def recognizes (z : Result) (fromDay len cut : Nat) (u : Admission) :=
  u.key==z.successor.key && u.author==z.successor.debtor && u.effective &&
    decide (fromDay≤u.day ∧ u.day<fromDay+len ∧ u.day≤cut)
def origin (v : Construction) (z : Result) (first : Nat) :=
  match v with
  | .law => first
  | .substitute => z.date.day
def term (v : Construction) (z : Result) (first len cut : Nat) (a : Option Admission) :=
  let start := origin v z first
  let base := match a with
    | some u => if recognizes z start len cut u then u.day else start
    | none => start
  base+len-cut
theorem lapse (z : Result) (d n t : Nat) (u : Admission) :
    (term .law z d n t (some u) > term .law z d n t none) ↔
      u.key=z.successor.key ∧ u.author=z.successor.debtor ∧ u.effective=true ∧
      d<u.day ∧ u.day<d+n ∧ u.day≤t ∧ t<u.day+n := by
  simp [term,origin,recognizes]
  split
  · simp_all;omega
  · rename_i no
    constructor
    · intro h;omega
    · rintro ⟨a,b,c,k,l,f,_⟩; exact False.elim (no ⟨⟨⟨a,b⟩,c⟩,by omega,l,f⟩)
def onTime (z : Result) (d n : Nat) (u : Option Admission) (suit : Moment) :=
  z.date.through suit && decide (0<term .law z d n suit.day u)
def identity (v : Construction) (z : Result) (newId : Key) :=
  match v with
  | .law => (z.successor.key,z.terms.security,z.terms.interestTerms)
  | .substitute => (newId,none,none)
theorem rival (z : Result) (n : Key) (h : z.successor.key≠n) :
    identity .law z n≠identity .substitute z n ∧
    ∀ v, identity v z n=identity .law z n ↔ v=.law := by
  simp [identity,h];intro v;cases v <;> simp [Ne.symm h]

structure Breakdown where
  capital : Nat
  previousInterest : Nat
  other : Nat
  deriving Repr, DecidableEq
structure Expense where
  payment : Key
  established : Bool
  dueToSurety : Bool
  gross : Nat
  covered : Nat
  deriving Repr, DecidableEq
structure Further where
  debtor : Person
  creditor : Person
  since : Moment
  base : Nat
  loss : Nat
  deriving Repr, DecidableEq
def extraLoss (f : Fund) (e : Expense) :=
  if e.payment=f.paid.delivery.uid ∧ e.established=true ∧ e.dueToSurety=true then
    e.gross-e.covered else 0
def plus (f : Fund) (cut : Moment) (b : Breakdown) (e : Expense) (rate loss : Bool) : Option Further := do
  let z ← result f cut
  if b.capital+b.previousInterest+b.other≠z.successor.units then none else
  some ⟨z.successor.debtor,z.successor.creditor,z.date,
    if rate then z.successor.units else 0,if loss then extraLoss f e else 0⟩

theorem extras (f : Fund) (cut : Moment) (b : Breakdown) (e : Expense) (r l : Bool) (x : Further) :
    plus f cut b e r l=some x ↔
      Law f cut ∧ b.capital+b.previousInterest+b.other=f.paid.attributed ∧
      x=⟨f.i.debtor,f.i.surety,f.move.date,if r then f.paid.attributed else 0,if l then extraLoss f e else 0⟩ := by
  cases h : result f cut with
  | none =>
    have bad : ¬Law f cut := by
      intro law
      have ok := (title f cut (made f)).mpr ⟨law,rfl⟩;rw [h] at ok;contradiction
    simp [plus,bad,h,bind]
  | some z =>
    have law := ((title ..).mp h).1
    obtain ⟨_,_,a,c,_,s,q,_⟩ := extent f cut z h
    simp [plus,h,q,law,a,c,s,bind,Option.bind]
    <;> (repeat' split) <;> simp_all [eq_comm]

def large : Fund :=
  let f := credit 110
  {f with primary:={f.primary with b:=loan 7 110},i:={bank with totalPaymentLimit:=some 110}}
def specific : Expense := ⟨5,true,true,5,2⟩
def whenPaid : Moment := ⟨2,1⟩
theorem timeline :
    term .law (made (credit 40)) 0 3 2 none=1 ∧
    term .substitute (made (credit 40)) 0 3 2 none=3 ∧
    term .law (made (credit 40)) 0 3 2 (some ⟨7,0,2,true⟩)=3 ∧
    term .law (made (credit 40)) 0 3 2 (some ⟨8,0,2,true⟩)=1 ∧
    onTime (made (credit 40)) 0 3 none ⟨2,3⟩=true ∧
    onTime (made (credit 40)) 0 3 none ⟨3,1⟩=false ∧
    onTime (made (credit 40)) 0 3 (some ⟨7,0,2,true⟩) ⟨3,1⟩=true ∧
    plus large whenPaid ⟨100,10,0⟩ specific true false=some ⟨0,2,whenPaid,110,0⟩ ∧
    plus large whenPaid ⟨100,10,0⟩ specific false false=some ⟨0,2,whenPaid,0,0⟩ ∧
    plus (credit 40) whenPaid ⟨40,0,0⟩ specific false true=some ⟨0,2,whenPaid,0,3⟩ ∧
    plus (credit 40) whenPaid ⟨40,0,0⟩ {specific with payment:=9} false true=some ⟨0,2,whenPaid,0,0⟩ ∧
    plus (credit 40) whenPaid ⟨40,10,0⟩ specific true true=none := by
  repeat' first | apply And.intro | decide
end Dogma.Personal.Transfer
