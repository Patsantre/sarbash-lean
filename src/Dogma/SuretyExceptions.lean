import Dogma.TransferTerm
set_option autoImplicit false
namespace Dogma.Personal.Exceptions
open Transfer

inductive Issue where | title | interest | loss | documents | security
  deriving Repr, DecidableEq
inductive Source where
  | statute
  | otherAct
  | contract (a b : Person)
  | relations (a b : Person)
  deriving Repr, DecidableEq
structure Clause where
  target : Key
  source : Source
  question : Issue
  suppress : Bool
  effective : Evidence
  deriving Repr, DecidableEq
inductive Reading where | literal | interPartes | exposition
  deriving Repr, DecidableEq

def pair (x y a b : Person) := (x==a && y==b) || (x==b && y==a)
def external : Issue → Bool
  | .documents | .security => true
  | _ => false
def permit (v : Reading) (i : Instrument) (q : Issue) : Source → Bool
  | .statute => true
  | .otherAct => decide (v≠.exposition)
  | .contract a b =>
    let pd := pair i.surety i.debtor a b
    let kp := pair i.creditor i.surety a b
    match v with
    | .literal => pd
    | .interPartes => if external q then kp else pd
    | .exposition => kp
  | .relations a b => pair i.surety i.debtor a b &&
    (decide (v=.literal) || (decide (v=.interPartes) && !external q))

theorem scope (v : Reading) (i : Instrument) (q : Issue) (a b : Person) :
    permit v i q (.contract a b)=true ↔
    (((v=.literal ∨ (v=.interPartes ∧ external q=false)) ∧
       ((i.surety=a ∧ i.debtor=b) ∨ (i.surety=b ∧ i.debtor=a))) ∨
     ((v=.exposition ∨ (v=.interPartes ∧ external q=true)) ∧
       ((i.creditor=a ∧ i.surety=b) ∨ (i.creditor=b ∧ i.surety=a)))) := by
  cases v <;> cases h : external q <;> simp [permit,h,pair]

def applies (v : Reading) (i : Instrument) (q : Issue) (x : Clause) :=
  x.target==i.id && x.question==q && permit v i q x.source
def flagged (v : Reading) (i : Instrument) (q : Issue) (xs : List Clause) (s : Bool) :=
  xs.any fun x => applies v i q x && x.suppress==s && x.effective==Evidence.yes
def unclear (v : Reading) (i : Instrument) (q : Issue) (xs : List Clause) :=
  xs.any fun x => applies v i q x && (x.effective==Evidence.unknown || x.effective==Evidence.conflict)
def retains (v : Reading) (i : Instrument) (q : Issue) (xs : List Clause) :=
  if unclear v i q xs || (flagged v i q xs true && flagged v i q xs false) then none
  else some (!flagged v i q xs true)
theorem flag_iff (v : Reading) (i : Instrument) (q : Issue) (xs : List Clause) (s : Bool) :
    flagged v i q xs s=true ↔ ∃ x ∈ xs, x.target=i.id ∧ x.question=q ∧
      permit v i q x.source=true ∧ x.suppress=s ∧ x.effective=.yes := by
  simp [flagged,applies,List.any_eq_true,and_assoc]
theorem resolved (v : Reading) (i : Instrument) (q : Issue) (xs : List Clause) (b : Bool) :
    retains v i q xs=some b ↔ unclear v i q xs=false ∧
      (flagged v i q xs true=false ∨ flagged v i q xs false=false) ∧
      flagged v i q xs true=(!b) := by
  cases a : unclear v i q xs <;> cases c : flagged v i q xs true <;>
    cases d : flagged v i q xs false <;> cases b <;> simp [retains,a,c,d]

def evaluate (v : Reading) (xs : List Clause) (f : Fund) (t : Moment) (u : Breakdown)
    (e : Expense) : Option (Further × Bool) := do
  let title ← retains v f.i .title xs
  if !title then none else
  let rate ← retains v f.i .interest xs
  let loss ← retains v f.i .loss xs
  let papers ← retains v f.i .documents xs
  let z ← plus f t u e rate loss
  some (z,papers)

def pd (q : Issue) : Clause := ⟨100,.contract 2 0,q,true,.yes⟩
def kp (q : Issue) : Clause := ⟨100,.contract 2 1,q,true,.yes⟩
def each (v : Reading) (xs : List Clause) :=
  evaluate v xs large whenPaid ⟨100,10,0⟩ specific
theorem alternatives :
    each .literal [pd .interest,pd .documents]=some (⟨0,2,whenPaid,0,3⟩,false) ∧
    each .interPartes [pd .interest,pd .documents]=some (⟨0,2,whenPaid,0,3⟩,true) ∧
    each .literal [pd .interest]=some (⟨0,2,whenPaid,0,3⟩,true) ∧
    each .interPartes [pd .interest,kp .documents]=some (⟨0,2,whenPaid,0,3⟩,false) ∧
    each .exposition [pd .interest,kp .documents]=some (⟨0,2,whenPaid,110,3⟩,false) ∧
    each .literal [{pd .interest with target:=101}]=some (⟨0,2,whenPaid,110,3⟩,true) ∧
    each .literal [{pd .interest with effective:=.unknown}]=none ∧
    each .literal [pd .interest,{pd .interest with suppress:=false}]=none ∧
    retains .literal bank .interest [{pd .interest with source:=.relations 0 2}]=some false ∧
    retains .literal bank .loss [{pd .loss with source:=.otherAct}]=some false ∧
    retains .exposition bank .title [{pd .title with source:=.statute}]=some false := by
  repeat' first | apply And.intro | decide
end Dogma.Personal.Exceptions
