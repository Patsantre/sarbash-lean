import Dogma.InterestLedger



set_option autoImplicit false
namespace Dogma.Interest.Compound
open Components

inductive View where | contract | status
  deriving Repr, DecidableEq
structure Contract where
  deposit : Bool
  bothEntrepreneurs : Bool
  connected : Bool
  clause : Bool
  deriving Repr, DecidableEq

inductive Effect where | absent | void | exception
  deriving Repr, DecidableEq

def qualifying (r : View) (c : Contract) :=
  c.deposit || (c.bothEntrepreneurs && (r == .status || c.connected))

def effect (r : View) (c : Contract) : Effect :=
  if !c.clause then .absent else if qualifying r c then .exception else .void

def ExceptionToBar (r : View) (c : Contract) :=
  c.deposit = true ∨ (c.bothEntrepreneurs = true ∧ (r = .contract → c.connected = true))

theorem qualifies_iff (v : View) (c : Contract) :
    qualifying v c = true ↔ ExceptionToBar v c := by
  cases v <;> simp [qualifying,ExceptionToBar]

theorem effect_iff (v : View) (c : Contract) :
    (effect v c = .exception ↔ c.clause = true ∧ ExceptionToBar v c) ∧
    (effect v c = .void ↔ c.clause = true ∧ ¬ExceptionToBar v c) ∧
    (effect v c = .absent ↔ c.clause = false) := by
  simp only [effect,← qualifies_iff]
  cases c.clause <;> cases qualifying v c <;> decide

def shift (s : Parts) (n : Nat) : Parts :=
  {s with capital:=s.capital+n,charge:=s.charge-n}

def addition (v : View) (c : Contract) (periodAndOtherGrounds : Bool)
    (s : Parts) (n : Nat) : Option Parts :=
  if effect v c == .exception && periodAndOtherGrounds && decide (n ≤ s.charge)
  then some (shift s n) else none

def Capitalized (v : View) (c : Contract) (applies : Bool) (s : Parts) (n : Nat) (z : Parts) :=
  c.clause = true ∧ ExceptionToBar v c ∧ applies = true ∧
  z.costs = s.costs ∧ z.late = s.late ∧ z.charge + n = s.charge ∧ z.capital = s.capital+n

theorem addition_iff (v : View) (c : Contract) (applies : Bool) (s : Parts) (n : Nat)
    (z : Parts) : addition v c applies s n = some z ↔ Capitalized v c applies s n z := by
  unfold addition Capitalized
  constructor
  · intro h
    split at h
    · next g =>
      cases h
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,(effect_iff v c).1] at g
      exact ⟨g.1.1.1,g.1.1.2,g.1.2,rfl,rfl,Nat.sub_add_cancel g.2,rfl⟩
    · cases h
  · rintro ⟨a,b,h,k,l,u,w⟩
    have ok := (effect_iff v c).1.mpr ⟨a,b⟩
    have bound : n ≤ s.charge := by omega
    cases z
    simp only [ok,h,beq_self_eq_true,Bool.true_and,decide_eq_true_eq,if_pos bound,
      Option.some.injEq,shift,Parts.mk.injEq] at *
    omega

theorem conserve (s : Parts) (n : Nat) (h : n ≤ s.charge) : (shift s n).total = s.total := by
  simp only [shift,Parts.total]
  omega

theorem once (v : View) (c : Contract) (a : Bool) (s t u : Parts) (n m : Nat)
    (f : addition v c a s n = some t) (g : addition v c a t m = some u) :
    n + m ≤ s.charge ∧ u.capital = s.capital + (n+m) ∧ u.total = s.total := by
  obtain ⟨_,_,_,w,k,e,i⟩ := (addition_iff _ _ _ _ _ _).mp f
  obtain ⟨_,_,_,x,l,h,j⟩ := (addition_iff _ _ _ _ _ _).mp g
  simp only [Parts.total]
  omega



def liabilityRule (statute businessExecution clause : Bool) :=
  statute || (businessExecution && clause)

theorem liability_iff (l b a : Bool) :
    liabilityRule l b a = true ↔ l = true ∨ (b = true ∧ a = true) := by
  simp [liabilityRule]


inductive Base where
  | original (debt : Key) (n : Nat)
  | separate (ticket : Key) (surety debtor : Person) (n : Nat)
  deriving Repr, DecidableEq

def original (id : Key) (s : Parts) := Base.original id s.capital
def separate (ticket : Key) (t d : Person) (paid : Parts) :=
  Base.separate ticket t d paid.total

theorem different (id ticket : Key) (t d : Person) (s y : Parts) :
    original id s ≠ separate ticket t d y := by simp [original,separate]

def privateDeal : Contract := ⟨false,true,false,true⟩
def commercial : Contract := {privateDeal with connected:=true}
def deposit : Contract := ⟨true,false,false,true⟩
def ordinary : Contract := ⟨false,false,false,true⟩
def accrued : Parts := ⟨0,10,100,0⟩
def tenPercent : Scale := ⟨10,100⟩

theorem variants :
    effect .contract privateDeal = .void ∧ effect .status privateDeal = .exception ∧
    effect .contract commercial = .exception ∧ effect .contract ordinary = .void ∧
    effect .contract deposit = .exception ∧
    effect .contract {deposit with clause:=false} = .absent ∧
    addition .contract commercial false accrued 10 = none ∧
    addition .contract deposit true accrued 10 = some ⟨0,0,110,0⟩ ∧
    addition .contract deposit true (shift accrued 10) 10 = none ∧
    addition .contract deposit true ⟨5,0,100,10⟩ 10 = none ∧
    tenPercent.exact (shift accrued 10).capital = some 11 ∧
    tenPercent.exact accrued.capital = some 10 ∧
    liabilityRule false false true = false ∧ liabilityRule true false false = true ∧
    original 17 (shift accrued 10) = .original 17 110 ∧
    separate 31 4 2 accrued = .separate 31 4 2 110 := by
  repeat' first | apply And.intro | rfl

def p47 (kind requested delay : Nat) : Option Nat :=
  let c := if kind == 0 then ordinary else if kind == 1 then deposit else commercial
  let s : Parts := ⟨5,20,100,delay⟩
  if effect .contract c == .void then some 0
  else (addition .contract c true s requested).map fun t => t.capital-s.capital

theorem ceilings :
    p47 0 21 0 = some 0 ∧ p47 1 20 0 = some 20 ∧ p47 1 20 9 = some 20 ∧
    p47 1 21 9 = none ∧ p47 2 10 0 = some 10 ∧ p47 2 21 0 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Interest.Compound
