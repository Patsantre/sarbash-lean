import Dogma.LateDecision
import Dogma.ReplaceValue


set_option autoImplicit false
namespace Dogma.Redress.Delay.Need
open Injury.Replace (NewDeal Contract)
structure Occasion where
  purpose : Key
  ended : Moment
  title : Bond
  showFor : Person
  deriving DecidableEq, Repr

inductive Why where
  | date (stipulated : Key) (event : Occasion)
  | agreement (cover : NewDeal)
  | receipt (cover : NewDeal) (key : Key) (act : Item Delivery)
  deriving DecidableEq, Repr

structure History where
  plan : Calendar
  money : Key
  why : Why
  connection : Evidence
  found : Moment
  letter : Option Release.Refusal

def whenLost : Why → Moment
  | .date _ e => e.ended
  | .agreement d => d.agreed
  | .receipt _ _ u => u.time

def purchase (x : History) (d : NewDeal) :=
  let b := x.plan.debt
  d.source==b.key && d.contract != b.deal && d.victim==b.creditor &&
  d.seller != d.victim && d.seller != b.debtor && d.currency==x.money &&
  decide (0<d.qty) && d.qty==b.units && d.replaces==.yes && d.comparable==.yes &&
  d.agreed.through d.known && d.known.through x.found &&
  d.oldDeal==b.deal && d.before==b.object && Injury.Replace.alike d.before d.product &&
  covers x.plan ⟨0,b.units⟩ d.agreed

def replacement (d : NewDeal) (key : Key) : Bond :=
  ⟨key,d.contract,d.source,.agreement,d.seller,d.victim,.doAct,d.product,d.qty⟩

def evidence (x : History) :=
  match x.why with
  | .date n e => e.purpose==n && e.title==x.plan.debt && e.showFor==x.plan.debt.creditor
  | .agreement d => purchase x d
  | .receipt d k u => purchase x d && k != x.plan.debt.key &&
      d.agreed.earlier u.time && (replacement d k).direct u && u.what.units==d.qty

def title (x : History) : InterestCase :=
  ⟨⟨x.plan.debt,x.found,whenLost x.why,x.connection⟩,⟨0,x.plan.debt.units⟩,x.letter⟩

def option (x : History) (t : Moment) := evidence x && optionAt x.plan (title x) t
def refuses (x : History) (t : Moment) := evidence x && used x.plan (title x) t
def remains (x : History) (t : Moment) := evidence x && canStill x.plan (title x) t

theorem acquired (x t) : option x t=true ↔
    evidence x=true ∧ x.plan.debt.debtor≠x.plan.debt.creditor ∧
    x.connection=.yes ∧ (whenLost x.why).through x.found=true ∧ x.found.through t=true ∧
    0<x.plan.debt.units ∧ ∀ n, n<x.plan.debt.units → lateDebt x.plan n (whenLost x.why)=true := by
  simp [option,option_iff,title,and_assoc]

theorem action (x t) : refuses x t=true ↔ option x t=true ∧
    ∃ r, x.letter=some r ∧ reject .exclusion x.plan (title x).portion (whenLost x.why) t r=true := by
  simp [refuses,option,used_iff,title,and_assoc]

theorem still (x t) : remains x t=true ↔ option x t=true ∧
    (∀ n, n<x.plan.debt.units → openAt x.plan n t=true) ∧ refuses x t=false := by
  simp only [remains,canStill_iff,option,refuses,Bool.and_eq_true]
  cases evidence x <;> simp [title,and_assoc]

theorem handover (x t d k u) (why : x.why=.receipt d k u) (h : option x t=true) :
    purchase x d=true ∧ k≠x.plan.debt.key ∧ d.agreed.earlier u.time=true ∧
    Qualifies (replacement d k) u ∧ u.what.units=d.qty ∧
    u.time.through x.found=true ∧ x.found.through t=true := by
  obtain ⟨a,_,_,g,v,_⟩ := (acquired ..).mp h
  simp [evidence,why,direct_iff] at a
  rw [why] at g
  exact ⟨a.1.1.1.1,a.1.1.1.2,a.1.1.2,a.1.2,a.2,g,v⟩

theorem obstructed (x t n) (i : n<x.plan.debt.units)
    (k : prevents x.plan n (whenLost x.why)=true) :
    option x t=false ∧ refuses x t=false ∧ remains x t=false := by
  have q : option x t=false := by
    rw [←Bool.not_eq_true,acquired]
    intro a
    have b := a.2.2.2.2.2.2 n i
    simp [(excludes _ _ _ k).1] at b
  refine ⟨q,?_,?_⟩
  · rw [←Bool.not_eq_true,action];simp [q]
  · rw [←Bool.not_eq_true,still];simp [q]
end Dogma.Redress.Delay.Need
