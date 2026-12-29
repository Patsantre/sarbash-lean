import Dogma.RiskAgreement


set_option autoImplicit false
namespace Dogma.Indemnify

inductive Attribution where | direct | inclusive deriving DecidableEq, Repr
inductive Timing where | incurred | committed deriving DecidableEq, Repr
inductive Basis where | occurrence | afterReturns deriving DecidableEq, Repr


structure Link where
  payer : Person
  recipient : Person
  main : Key
  duty : Key
  deriving DecidableEq, Repr

def link (a : Agreement) : Link :=
  ⟨a.group.obligor.person,a.group.claimant.person,a.main,a.duty⟩

def roles (a : Agreement) : Bool := match a.subject with
  | .own _ => true
  | .indirect c _ | .depreciation c _ =>
      c != a.group.claimant.person && c != a.group.obligor.person

structure Loss where
  id : Key
  unit : Key
  event : Key
  contract : Deal
  target : Person
  risk : Risk
  incidentDate : Moment
  bearer : Person
  subject : Subject
  currency : Key
  since : Moment
  due : Moment
  known : Moment
  related : Bool
  disadvantage : Bool
  gross : Nat
  restored : Nat
  beneficiary : Link
  deriving DecidableEq, Repr

def holder (a : Agreement) : Subject → Person
  | .indirect company _ => company
  | _ => a.group.claimant.person
def own (v : Attribution) : Subject → Bool
  | .own _ => true
  | _ => v==.inclusive
def matching (v : Attribution) (a : Agreement) (i : Incident) (x : Loss) :=
  x.event==i.key && x.contract==i.contract && x.contract==a.contract &&
    x.target==i.target && x.target==a.target && x.risk==i.risk && x.risk==a.risk &&
    x.incidentDate==i.date && x.subject==a.subject && x.bearer==holder a a.subject &&
    x.currency==a.currency && x.related && x.disadvantage && own v x.subject &&
    roles a && x.beneficiary==link a
theorem related (v a i x) : matching v a i x=true ↔
    x.event=i.key ∧ x.contract=i.contract ∧ x.contract=a.contract ∧
    x.target=i.target ∧ x.target=a.target ∧ x.risk=i.risk ∧ x.risk=a.risk ∧
    x.incidentDate=i.date ∧ x.subject=a.subject ∧ x.bearer=holder a a.subject ∧
    x.currency=a.currency ∧ x.related=true ∧ x.disadvantage=true ∧ own v x.subject=true ∧
    roles a=true ∧ x.beneficiary=link a := by
  simp [matching,and_assoc]

def mature (u : Moment) (v : Timing) (x : Loss) :=
  x.since.through u && (v==.committed || x.due.through u)
def supported (i : Incident) (s : Moment) (x : Loss) :=
  i.date.through x.since && x.since.through x.due && x.since.through x.known && x.known.through s
def unit (b : Basis) (x : Loss) :=
  match b with
  | .occurrence => x.gross
  | .afterReturns => x.gross-x.restored
def total (b : Basis) : List Loss → Nat
  | [] => 0
  | x::xs => unit b x+total b xs

def measure (r : Rate) (net : Nat) : Option Nat :=
  match r with
  | .fixed n => some (if 0<net then n else 0)
  | .fraction k none => (Scale.mk k 10000).exact net
  | .fraction k (some h) =>
    if h*10000≤net*k then some h else (Scale.mk k 10000).exact net
  | _ => none

theorem bargain (n x r) : measure r n=some x ↔
    (∃ f, r=.fixed f ∧ x=if 0<n then f else 0) ∨
    (∃ k, r=.fraction k none ∧ x*10000=n*k) ∨
    (∃ k h, r=.fraction k (some h) ∧ x*10000=min (h*10000) (n*k)) := by
  cases r with
  | fraction k o =>
    cases o with
    | none => simp [measure,Scale.exact_iff]
    | some h =>
      simp [measure,and_assoc]
      split <;> simp [Scale.exact_iff] <;> omega
  | fixed f => simp [measure,eq_comm (a:=x)]
  | _ => simp [measure]

theorem restrained (k m x n : Nat) (p : measure (.fraction k (some m)) n=some x) :
    x≤m ∧ (x=m ↔ m*10000≤n*k) := by
  simp [bargain,and_assoc] at p
  omega
theorem ceiling (h n m : Nat) :
    measure (.fraction 10000 (some h)) (n+m)=some (min h (n+m)) := by
  simp [bargain,and_assoc]; omega
theorem known (h n : Nat) :
    (∀ m : Nat, measure (.fraction 10000 (some h)) (n+m)=some (min h n)) ↔ h≤n := by
  simp only [ceiling,Option.some.injEq]
  exact ⟨fun f => by specialize f h; omega,fun k m => by omega⟩

structure Window where
  cut : Moment
  seen : Moment
  extending : Timing
  attribution : Attribution
  deriving DecidableEq, Repr

def relevant (w : Window) (a : Agreement) (i : Incident) (xs : List Loss) :=
  xs.filter fun x => matching w.attribution a i x && mature w.cut w.extending x
def verified (w : Window) (i : Incident) (xs : List Loss) :=
  w.cut.through w.seen && Many.distinct (xs.map Loss.id) &&
  Many.distinct (xs.map Loss.unit) && xs.all (supported i w.seen)



def settled (r : Rate) (n : Nat) (complete : Bool) := do
  let x ← measure r n
  if complete || measure r (n+1)==some x then some x else none

def credible (i : Incident) (x : Loss) :=
  i.date.through x.since && x.since.through x.due && x.since.through x.known

def consistent (w : Window) (i : Incident) (xs : List Loss) :=
  w.cut.through w.seen && Many.distinct (xs.map Loss.unit) && xs.all (credible i)

def documented (w : Window) (xs : List Loss) :=
  xs.filter fun x => x.known.through w.seen

def ready (w : Window) (xs : List Loss) :=
  xs.all fun x => x.known.through w.seen

def method (a : Agreement) (fixed : Basis) :=
  match a.rate with | .fixed _ => fixed | _ => Basis.afterReturns

def amount (w : Window) (a : Agreement) (i : Incident) (xs : List Loss) (fixed : Basis) :=
  let ys := relevant w a i xs
  if roles a && Many.distinct (xs.map Loss.id) && consistent w i ys then
    settled a.rate (total (method a fixed) (documented w ys)) (ready w ys)
  else none

theorem selected (w a i xs x) : x ∈ relevant w a i xs ↔
    x ∈ xs ∧ matching w.attribution a i x=true ∧ x.since.through w.cut=true ∧
      (w.extending=.committed ∨ x.due.through w.cut=true) := by
  simp [relevant,mature,List.mem_filter,and_assoc]
theorem strength (w i xs) : verified w i xs=true ↔
    w.cut.through w.seen=true ∧ Many.Distinct (xs.map Loss.id) ∧
    Many.Distinct (xs.map Loss.unit) ∧ ∀ x ∈ xs, i.date.through x.since=true ∧
      x.since.through x.due=true ∧ x.since.through x.known=true ∧ x.known.through w.seen=true := by
  simp [verified,Many.distinct_iff,List.all_eq_true,supported,and_assoc]
theorem estimate (w a i xs fixed x) : amount w a i xs fixed=some x ↔
    let ys := relevant w a i xs
    roles a=true ∧ Many.Distinct (xs.map Loss.id) ∧ consistent w i ys=true ∧
      settled a.rate (total (method a fixed) (documented w ys)) (ready w ys)=some x := by
  simp only [amount,Defects.if_result,Bool.and_eq_true,Many.distinct_iff,and_assoc]

def obligationAmount (v l) (w : Window) (a : Agreement) (i : Incident) (xs : List Loss) (b : Basis) :=
  if !Many.distinct (xs.map Loss.id) then none
  else if occurs v l a i w.cut then amount w a i xs b else some 0

theorem positive (v l w a i xs b x) (h : 0<x) :
    obligationAmount v l w a i xs b=some x ↔
      occurs v l a i w.cut=true ∧ amount w a i xs b=some x := by
  by_cases p : occurs v l a i w.cut=true <;>
    cases k : Many.distinct (xs.map Loss.id) <;>
    simp [obligationAmount,p,k,amount,Ne.symm (Nat.ne_of_gt h)]
end Dogma.Indemnify
