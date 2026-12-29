import Dogma.RiskBallot



set_option autoImplicit false
namespace Dogma.Indemnify.Ballots.Vote
structure File where
  agreement : Agreement
  issue : Incident
  window : Window
  ballot : Option Record
  expense : Loss
  payments : List (Item Delivery)
  deriving Repr, DecidableEq
inductive Result where
  | outside
  | unresolved
  | expected
  | invalid
  | owed (assessed received due excess : Nat)
  deriving Repr, DecidableEq

def prepared (f : File) (v : Syntax) (l : Location) :=
  occurs v l f.agreement f.issue f.window.cut && f.window.cut.through f.window.seen &&
  Trace.ordered f.payments && f.payments.all (fun e =>
    !(obligation f.agreement 0).direct e || f.expense.since.through e.time)
def eligibleExpense (f : File) :=
  matching .direct f.agreement f.issue f.expense &&
    supported f.issue f.window.seen f.expense && mature f.window.cut f.window.extending f.expense
def evaluate (b : Basis) (f : File) := amount f.window f.agreement f.issue [f.expense] b
def awards := evaluate .afterReturns
def paid (f : File) n := volume (obligation f.agreement n) f.window.cut f.payments
def according (b : Basis) (f : File) (v : Syntax) (l : Location) :=
  if !eligible v l f.agreement.group then Result.outside
  else if !prepared f v l then .invalid
  else match f.ballot with
  | none => .unresolved
  | some r =>
    if !identified f.window f.agreement f.issue r then .unresolved
    else if !upset f.agreement r.choice then .expected
    else if !eligibleExpense f then .unresolved
    else match evaluate b f with
    | none => .unresolved
    | some n => .owed n (paid f n) (n-paid f n) (paid f n-n)

def issue := according .afterReturns

theorem hasScope (f v l) : issue f v l=.outside ↔ eligible v l f.agreement.group=false := by
  cases h : eligible v l f.agreement.group <;> simp [issue,according,h]
  (repeat' split) <;> simp

theorem twoReadings (f l) :
    (issue f .both l=.outside ∧ issue f .saleOnly l≠.outside) ↔
    ¬(f.agreement.group.obligor.business=true ∧ f.agreement.group.claimant.business=true) ∧
    (f.agreement.group.place=.clause ∨ l=.equivalent) ∧ f.agreement.group.kind=.corporate ∧
    f.agreement.group.obligor.individual=false ∧ f.agreement.group.claimant.individual=false := by
  rw [← grammar,Ne,hasScope,hasScope,Bool.not_eq_false]

def Due (z₀ : Basis) (f : File) (v : Syntax) (l : Location) (n k u x : Nat) :=
  eligible v l f.agreement.group=true ∧ prepared f v l=true ∧
  (∃ r, f.ballot=some r ∧ Identified f.window f.agreement f.issue r ∧
    upset f.agreement r.choice=true) ∧ eligibleExpense f=true ∧ evaluate z₀ f=some n ∧
  Received (obligation f.agreement n) f.window.cut f.payments k ∧ n-k=u ∧ k-n=x

theorem according_iff (z₀ f v l n k u x) :
    according z₀ f v l=.owed n k u x ↔ Due z₀ f v l n k u x := by
  simp only [Due,← identified_iff,← received_iff,← show
    paid f n=volume (obligation f.agreement n) f.window.cut f.payments from rfl]
  cases a : eligible v l f.agreement.group
  · simp [according,a]
  cases b : prepared f v l
  · simp [according,a,b]
  cases c : f.ballot with
  | none => simp [according,a,b,c]
  | some r =>
    cases d : identified f.window f.agreement f.issue r
    · simp [according,a,b,c,d]
    cases e : upset f.agreement r.choice
    · simp [according,a,b,c,d,e]
    cases h : eligibleExpense f
    · simp [according,a,b,c,d,e,h]
    cases z : evaluate z₀ f <;> simp [according,a,b,c,d,e,h,z]
    rintro rfl
    constructor <;> rintro ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩
def Payable := Due .afterReturns
theorem amount_iff (f v l n k u x) :
    issue f v l=.owed n k u x ↔ Payable f v l n k u x :=
  according_iff .afterReturns f v l n k u x
end Dogma.Indemnify.Ballots.Vote
