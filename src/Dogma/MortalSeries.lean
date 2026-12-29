import Dogma.MortalTrials
set_option autoImplicit false
namespace Dogma.Mortal.Series
open Cession (Side)

inductive Reading where | reserve | detach | follows deriving Repr, DecidableEq
inductive Status where | untouched | ended | estate | needsBasis | paid
  deriving Repr, DecidableEq

structure Period where
  b : Bond
  due : Moment
  creditorPersonal : Link
  debtorPersonal : Link
  deriving Repr, DecidableEq

def facts (a : Period) (s : Side) (e : Death) (xs : List (Item Delivery)) : Case :=
  ⟨a.b,⟨a.debtorPersonal,a.creditorPersonal⟩,s,e,xs⟩

def matured (a : Period) (e : Death) (includeEdge : Bool) :=
  a.due.earlier e.happened || (includeEdge && a.due==e.happened)

def classify (v : Reading) (s : Side) (past : Bool) (q : State) (n : Nat) :=
  if n=0 then Status.paid else
  match q with
  | .original => .untouched
  | .estate => .estate
  | .ended =>
    if s== .creditor && past then
      match v with | .reserve => .needsBasis | .detach => .estate | .follows => .ended
    else .ended

theorem issue (s past q n) :
    classify .detach s past q n≠classify .follows s past q n ↔
    0<n ∧ s=.creditor ∧ past=true ∧ q=.ended := by
  cases n <;> cases s <;> cases q <;> cases past <;> simp [classify]

def read (v : Reading) (edge : Bool) (a : Period) (s : Side) (e : Death)
    (t : Moment) (xs : List (Item Delivery)) :=
  let f := facts a s e xs
  if xs.all (fun x => a.due.through x.time) then
    (outcome f t true).map (fun p => (classify v s (matured a e edge) p.1 p.2,p.2))
  else none

theorem future (v edge a s e t xs n) (later : e.happened.earlier a.due=true) :
    read v edge a s e t xs=some (.ended,n) ↔
    (∀ x ∈ xs,a.due.through x.time=true) ∧
    outcome (facts a s e xs) t true=some (.ended,n) ∧ 0<n := by
  have k : matured a e edge=false := by
    have w : a.due.earlier e.happened=false := by
      rw [←Bool.not_eq_true];simp only [Moment.before_iff] at later ⊢;omega
    have m : a.due≠e.happened := by
      intro h;rw [h] at later; simp [Moment.before_iff] at later
    simp [matured,w,m]
  cases h : outcome (facts a s e xs) t true with
  | none => simp [read,h]
  | some p =>
    obtain ⟨q,i⟩ := p
    cases q <;> cases i <;> simp [read,h,k,classify,List.all_eq_true,and_assoc] <;> omega

theorem separatePeriods (a b : Period) (x : Item Delivery) (h : a.b.key≠b.b.key)
    (p : a.b.direct x=true) : b.b.direct x=false := by
  have g := ((direct_iff ..).mp p).2.1
  rw [←Bool.not_eq_true,direct_iff]
  exact fun u => h (g.symm.trans u.2.1)

open Tests
def health (t : Moment) := Period.mk (loan 10) t named neutral
def visit (v : Reading) (s : Side) (t : Moment) (edge := false) (xs : List (Item Delivery) := []) :=
  read v edge (health t) s (event (party (loan 10) s)) now xs

theorem compare3823 :
    visit .reserve .creditor (day 5)=some (.ended,10) ∧
    visit .reserve .debtor (day 5)=some (.estate,10) ∧
    visit .reserve .creditor (day 2) false [first]=some (.needsBasis,7) ∧
    visit .follows .creditor (day 2) false [first]=some (.ended,7) ∧
    visit .detach .creditor (day 2) false [first]=some (.estate,7) ∧
    visit .reserve .creditor (day 4)=some (.ended,10) ∧
    visit .reserve .creditor (day 4) true=some (.needsBasis,10) ∧
    visit .reserve .creditor ⟨4,1⟩ true=some (.ended,10) ∧
    visit .reserve .creditor (day 2) false [small 2 10 (day 3) 2 3]=some (.paid,0) ∧
    visit .reserve .creditor (day 5) false [first]=none ∧
    visit .reserve .creditor (day 2) false [small 2 2 (day 5) 2 3]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Mortal.Series
