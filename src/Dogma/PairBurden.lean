import Dogma.InternalMoney



set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Pair
open Passive

structure Shift where
  fromFirst : Nat
  fromSecond : Nat
  deriving Repr, DecidableEq

def balance (x y a b : Nat) :=
  if x+y = a+b then some (Shift.mk (a-x) (b-y)) else none
def Solves (x y a b : Nat) (s : Shift) :=
  x+s.fromFirst = a+s.fromSecond ∧ y+s.fromSecond = b+s.fromFirst ∧
    (s.fromFirst = 0 ∨ s.fromSecond = 0)

theorem balance_iff (x y a b : Nat) (s : Shift) :
    balance x y a b = some s ↔ Solves x y a b s := by
  cases s; unfold balance
  split <;> simp [Solves] <;> omega

theorem unique (x y a b : Nat) (s u : Shift) (h : Solves x y a b s) (v : Solves x y a b u) :
    s = u := Option.some.inj (((balance_iff ..).mpr h).symm.trans ((balance_iff ..).mpr v))

def agree (b : Debt) (p q : Person) (es : List Step) (t : Moment)
    (a : Accord) (ownBoth : Bool) : Option Shift := do
  if !((agreed b.file p t a || agreed b.file q t a) && ownBoth &&
      (b.file.group.payers.ids == [p,q] || b.file.group.payers.ids == [q,p])) then none else
    let .price rows := a.pact | none
    let xs ← Named.arrange b.file.group.payers.ids rows
    let z ← report b t es
    if z.due=0 ∧ 0<byPerson p z.credits ∧ 0<byPerson q z.credits then
      let i ← amount b.file .payers (some xs) p
      let j ← amount b.file .payers (some xs) q
      balance (byPerson p z.credits) (byPerson q z.credits) i j
    else none

theorem agree_iff (b : Debt) (p q : Person) (es : List Step) (t : Moment)
    (a : Accord) (ownBoth : Bool) (s : Shift) :
    agree b p q es t a ownBoth = some s ↔
      ((agreed b.file p t a || agreed b.file q t a) && ownBoth &&
      (b.file.group.payers.ids == [p,q] || b.file.group.payers.ids == [q,p])) = true ∧
      ∃ rows xs z, a.pact = .price rows ∧ Named.Same b.file.group.payers.ids rows xs ∧
      report b t es = some z ∧ z.due = 0 ∧
      0<byPerson p z.credits ∧ 0<byPerson q z.credits ∧ ∃ i j, amount b.file .payers (some xs) p = some i ∧ amount b.file .payers (some xs) q = some j ∧
        Solves (byPerson p z.credits) (byPerson q z.credits) i j s := by
  unfold agree
  cases ((agreed b.file p t a || agreed b.file q t a) && ownBoth &&
      (b.file.group.payers.ids == [p,q] || b.file.group.payers.ids == [q,p])) <;> simp
  cases a.pact with
  | personal => simp
  | price xs =>
    simp only [bind,Option.bind_eq_some,Named.arrange_iff]
    by_cases h : ∃ z, report b t es = some z
    · obtain ⟨z,ok⟩ := h
      by_cases k : z.due=0 ∧ 0<byPerson p z.credits ∧ 0<byPerson q z.credits
      · simp [ok,k.1,k.2.1,k.2.2,Option.bind_eq_some,balance_iff,and_assoc]
      · simp [ok,k]
        intro u _v w
        exact fun y i => (k ⟨w,y,i⟩).elim
    · cases p : report b t es with
      | none => simp [p]
      | some z => exact False.elim (h ⟨z,p⟩)

theorem permuted (b : Debt) (p q : Person) (es : List Step) (t : Moment)
    (a : Accord) (ownBoth : Bool) (xs ys : List (Person × Nat))
    (hx : Many.Distinct (xs.map Prod.fst)) (hy : Many.Distinct (ys.map Prod.fst))
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    agree b p q es t {a with pact:=.price xs} ownBoth =
    agree b p q es t {a with pact:=.price ys} ownBoth := by
  simp only [agree,agreed,concerns,Named.unchanged b.file.group.payers.ids xs ys hx hy same]

def wire (i p q n : Nat) := Trials.act i (.paid p q (.money 1) n)
def pact : Accord := ⟨7,17,⟨1,1⟩,10,true,.price [(10,50),(11,50)]⟩
def payments (n m : Nat) := [wire 1 10 20 n,wire 2 11 20 m]
def move (n m : Nat) (a := pact) := agree Trials.flat 10 11 (payments n m) ⟨2,3⟩ a true

theorem cases :
    move 40 30 = none ∧ move 40 60 = some ⟨10,0⟩ ∧ move 60 40 = some ⟨0,10⟩ ∧
    move 40 70 = some ⟨10,0⟩ ∧ move 40 60 {pact with time:=⟨2,3⟩} = some ⟨10,0⟩ ∧
    move 40 60 {pact with time:=⟨2,4⟩} = none ∧
    move 40 60 {pact with pact:=.price [(10,40),(11,60)]} = some ⟨0,0⟩ ∧
    calculate Trials.flat 11 ⟨2,3⟩ (payments 40 60) .yes .ordinary = some .outsideSingle ∧
    calculate Trials.flat 10 ⟨2,3⟩ (payments 40 60) .yes .ordinary = some .outsideSingle ∧
    calculate Trials.flat 10 ⟨2,3⟩ (payments 100 0) .yes .ordinary = some (.costs [(11,50)]) := by decide

theorem rows :
    move 40 60 {pact with pact:=.price [(11,50),(10,50)]}=some ⟨10,0⟩ ∧
    move 40 60 {pact with pact:=.price [(10,25),(11,75)]}=some ⟨0,15⟩ ∧
    move 40 60 {pact with pact:=.price [(11,75),(10,25)]}=some ⟨0,15⟩ ∧
    move 40 60 {pact with pact:=.price [(10,75),(11,25)]}=some ⟨35,0⟩ ∧
    move 40 60 {pact with pact:=.price [(10,50),(10,50)]}=none ∧
    move 40 60 {pact with pact:=.price [(10,50),(21,50)]}=none ∧
    move 40 60 {pact with pact:=.price [(10,100)]}=none ∧
    move 40 60 {pact with pact:=.price [(10,50),(11,49)]}=none := by decide

theorem twoPaid (b p q es t a own s) (h : agree b p q es t a own=some s) :
    (a.payer=p ∨ a.payer=q) ∧ own=true ∧
      ∃ z, report b t es=some z ∧ z.due=0 ∧ 0<byPerson p z.credits ∧ 0<byPerson q z.credits := by
  obtain ⟨ok,_,_,z,_,_,r,h0,h1,h2,_⟩ := (agree_iff ..).mp h
  simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
  refine ⟨?_,ok.1.2,z,r,h0,h1,h2⟩
  rcases ok.1.1 with u|u
  · left; simp [agreed,concerns] at u; exact u.1.1.2
  · right; simp [agreed,concerns] at u; exact u.1.1.2

theorem realPayments :
    agree Trials.flat 10 11 [wire 1 11 20 100] ⟨2,3⟩ pact true=none ∧
    agree Trials.flat 10 11 [wire 1 11 20 100] ⟨2,3⟩ {pact with payer:=11} true=none ∧
    move 40 60 {pact with payer:=11}=some ⟨10,0⟩ ∧
    move 40 60 {pact with payer:=12}=none ∧
    agree Trials.flat 11 10 (payments 40 60) ⟨2,3⟩ pact true=some ⟨0,10⟩ ∧
    move 100 10=none ∧ move 0 100=none ∧ move 1 99=some ⟨49,0⟩ := by decide

end Dogma.Plural.ShareBack.Pair
