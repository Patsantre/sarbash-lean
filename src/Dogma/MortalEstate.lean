import Dogma.Mortal
set_option autoImplicit false
namespace Dogma.Mortal
open Cession (Side)
open Personal.Rank (Estate possible)



structure Case where
  debt : Bond
  shape : Profile
  role : Side
  death : Death
  receipts : List (Item Delivery)
  deriving Repr, DecidableEq

def paid (f : Case) (t : Moment) := balance f.debt t f.receipts
def before (f : Case) (t : Moment) (real : Bool) :=
  f.debt.debtor != f.debt.creditor && Trace.ordered f.receipts &&
    f.receipts.all fun p => f.debt.direct p && p.time.through t &&
      (!affected f.debt f.role f.death t real || p.time.earlier f.death.happened)

def Good (f : Case) (t : Moment) (real : Bool) :=
  f.debt.debtor≠f.debt.creditor ∧ Trace.Admissible f.receipts ∧
    ∀ p ∈ f.receipts, Qualifies f.debt p ∧ p.time.through t=true ∧
    (affected f.debt f.role f.death t real=true → p.time.earlier f.death.happened=true)

theorem receipts (f t real) : before f t real=true ↔ Good f t real := by
  have h (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> cases b <;> decide
  simp only [before,Good,Bool.and_eq_true,Trace.ordered_iff,bne_iff_ne,
    List.all_eq_true,direct_iff,h,and_assoc]

def outcome (f : Case) (t : Moment) (real : Bool) :=
  if before f t real then
    some (phase f.debt f.shape f.role f.death t real,(paid f t).openAmount)
  else none

theorem transmitted (f t real n) :
    outcome f t real=some (.estate,n) ↔
      Good f t real ∧ party f.debt f.role=f.death.who ∧ f.death.happened.through t=true ∧
      real=true ∧ (nature f.shape f.role).personal=false ∧
      (nature f.shape f.role).otherwise=false ∧
      ∃ k, Received f.debt t f.receipts k ∧ f.debt.units-k=n := by
  simp [outcome,paid,receipts,succession,balance,settle,←received_iff,and_assoc]

structure Assent where
  estate : Key
  deceased : Person
  heir : Person
  date : Moment
  known : Moment
  accepted : Bool
  value : Nat
  consumed : Nat
  deriving Repr, DecidableEq

def accepts (d : Death) (a : Assent) (c s : Moment) :=
  a.estate==d.estate && a.deceased==d.who && a.heir != d.who &&
    d.happened.earlier a.date && a.date.through c && c.through s &&
    a.date.through a.known && a.known.through s && a.accepted && decide (a.consumed≤a.value)
def Accepted (d : Death) (a : Assent) (c s : Moment) :=
  a.estate=d.estate ∧ a.deceased=d.who ∧ a.heir≠d.who ∧
    d.happened.earlier a.date=true ∧ a.date.through c=true ∧ c.through s=true ∧
    a.date.through a.known=true ∧ a.known.through s=true ∧ a.accepted=true ∧ a.consumed≤a.value

theorem authorized (d a c s) : accepts d a c s=true ↔ Accepted d a c s := by
  simp [accepts,Accepted,and_assoc]

def passed (f : Case) (a : Assent) (n : Nat) :=
  Cession.replace {f.debt with units:=n} f.role a.heir

def acquire (f : Case) (a : Assent) (c s : Moment) (real : Bool) : Option Bond := do
  let (q,n) ← outcome f c real
  if q== .estate && accepts f.death a c s && decide (0<n)
    then some (passed f a n) else none

theorem entitled (f a c s real b) :
    acquire f a c s real=some b ↔
    ∃ n, outcome f c real=some (.estate,n) ∧ Accepted f.death a c s ∧ 0<n ∧ passed f a n=b := by
  cases h : outcome f c real with
  | none => simp [acquire,h]
  | some z =>
    obtain ⟨q,n⟩ := z
    cases q <;> simp [acquire,h,authorized,and_assoc]

theorem sameRight (f a c s d b) (h : acquire f a c s d=some b) :
    Cession.Content {f.debt with units:=(paid f c).openAmount} b ∧
    party b f.role=a.heir := by
  obtain ⟨n,q,_,_,rfl⟩ := (entitled ..).mp h
  have u : (paid f c).openAmount=n := by
    simp [outcome] at q
    exact q.2.2
  rw [u]
  refine ⟨((Cession.replace_iff ..).mp rfl).1,?_⟩
  unfold passed; cases f.role <;> rfl

def fund (f : Case) (a : Assent) : Estate :=
  ⟨a.heir,f.death.happened,true,a.accepted,a.value,a.consumed⟩



def limit (f : Case) (a : Assent) (b : Bond) :=
  if f.role== .debtor then possible (fund f a) b.units else b.units
def enforce (f : Case) (a : Assent) (c s : Moment) (real law natureRule : Bool) := do
  let b ← acquire f a c s real
  let fate := Unity.rule b law natureRule
  return (b,fate,if fate== Unity.Fate.separate then limit f a b else 0)

theorem recovery (f a c s d l m b k) :
    enforce f a c s d l m=some (b,.separate,k) ↔
    acquire f a c s d=some b ∧ b.debtor≠b.creditor ∧
    ((f.role=.debtor ∧ k=min b.units (a.value-a.consumed)) ∨
     (f.role=.creditor ∧ k=b.units)) := by
  cases v : acquire f a c s d with
  | none => simp [enforce,v]
  | some z =>
    by_cases h : z=b
    · subst z
      cases e : f.role <;> by_cases r : b.debtor=b.creditor <;>
        simp [enforce,v,limit,Personal.Rank.possible,Personal.Rank.remaining,
          fund,e,Unity.rule,r,and_assoc] <;> first | exact eq_comm | split <;> simp
    · simp [enforce,v,h]

end Dogma.Mortal
