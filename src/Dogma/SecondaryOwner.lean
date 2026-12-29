import Dogma.SecondaryAssets


set_option autoImplicit false
namespace Dogma.Secondary.Special.Assets

structure Register where
  entity : Person
  kind : Office
  owner : Person
  current : Moment
  unit : Key
  assets : List Entry
  verified : Evidence
  deriving Repr, DecidableEq

structure Question where
  a : Relation
  due : Moment
  h : History
  payments : List (Item Delivery)
  date : Moment
  estate : Register
  complete : Evidence
  deriving Repr, DecidableEq

def inventory (a : Relation) (c : Moment) (r : Register) :=
  r.verified==.yes && r.entity==a.debt.debtor && r.owner==a.additional && r.current==c &&
    (r.kind==.institution || r.kind==.publicCompany) && a.basis==.statute &&
    a.debt.conduct==.doAct && a.debt.object==.money r.unit &&
    Many.distinct (r.assets.map Entry.id) &&
    r.assets.all (fun e => e.entity==r.entity && e.asOf==c && e.unit==r.unit)

def Identified (a : Relation) (c : Moment) (r : Register) :=
  r.verified=.yes ∧ r.entity=a.debt.debtor ∧ r.owner=a.additional ∧ r.current=c ∧
    (r.kind=.institution ∨ r.kind=.publicCompany) ∧ a.basis=.statute ∧
    a.debt.conduct=.doAct ∧ a.debt.object=.money r.unit ∧
    Many.Distinct (r.assets.map Entry.id) ∧
    ∀ e∈r.assets,e.entity=r.entity ∧ e.asOf=c ∧ e.unit=r.unit

theorem property (a c r) : inventory a c r=true ↔ Identified a c r := by
  simp [inventory,Identified,Many.distinct_iff,List.all_eq_true,and_assoc]



def live (q : Question) :=
  let c := q.h.request
  let b := q.a.debt
  q.complete==.yes && applies .citation q.a q.due q.date q.h && c.what.amount==b.units &&
    q.h.answer.all (fun r => r.time.earlier q.date && r.what.received.all (fun t => t.earlier q.date) &&
      (r.what.refused==0 || r.what.refused==b.units)) &&
    Trace.ordered q.payments &&
    q.payments.all (fun p =>
      c.uid != p.uid && c.time.earlier p.time && p.time.earlier q.date && b.direct p &&
        q.h.answer.all (fun r => r.uid != p.uid && r.time.earlier p.time &&
          r.what.received.all (fun t => t.earlier p.time)))

def Valid (q : Question) :=
  let c := q.h.request
  let b := q.a.debt
  q.complete=.yes ∧ Established .citation q.a q.date ∧ addressed q.a q.due q.date c=true ∧
    (∀ r,q.h.answer=some r → valid c r=true) ∧ c.what.amount=b.units ∧
    (∀ r,q.h.answer=some r → r.time.earlier q.date=true ∧
      (∀ t,r.what.received=some t → t.earlier q.date=true) ∧
      (r.what.refused=0 ∨ r.what.refused=b.units)) ∧
    Trace.Admissible q.payments ∧
    ∀ p∈q.payments,c.uid≠p.uid ∧ c.time.earlier p.time=true ∧ p.time.earlier q.date=true ∧
      Qualifies b p ∧ ∀ r,q.h.answer=some r → r.uid≠p.uid ∧ r.time.earlier p.time=true ∧
        ∀ t,r.what.received=some t → t.earlier p.time=true

theorem provided (q) : live q=true ↔ Valid q := by
  have opt {α : Type} (u : Option α) (f : α → Bool) :
      u.all f=true ↔ ∀ x,u=some x → f x=true := by cases u <;> simp [Option.all]
  simp [live,Valid,applies,source_iff,opt,List.all_eq_true,Trace.ordered_iff,direct_iff,and_assoc]

inductive View where | refusal | includingSilence
  deriving Repr, DecidableEq

def needed (v : View) (q : Question) :=
  decide (0<denied q.h.answer q.date) ||
    (v==.includingSilence && silent .receipt q.h.request q.h.answer q.date)

def Refusal (q : Question) :=
  ∃ r t,q.h.answer=some r ∧ r.what.received=some t ∧ t.earlier q.date=true ∧ 0<r.what.refused

theorem expressed (q) : needed .refusal q=true ↔ Refusal q := by
  change (decide (0<denied q.h.answer q.date) || (false && _))=true ↔ _
  simp only [Bool.false_and,Bool.or_false,decide_eq_true_eq,Refusal]
  exact denial_iff _ _ 1 (by decide)

def unpaid (q : Question) := (balance q.a.debt q.date q.payments).openAmount
def assess (v : View) (q : Question) :=
  if live q && inventory q.a q.date q.estate then
    some (shortage (needed v q) (unpaid q) q.estate.assets) else none

theorem result (v q e) : assess v q=some e ↔
    Valid q ∧ Identified q.a q.date q.estate ∧ shortage (needed v q) (unpaid q) q.estate.assets=e := by
  cases k : live q <;> cases f : inventory q.a q.date q.estate <;>
    simp [assess,k,f,←provided,←property]

theorem two (q) : assess .refusal q=some .yes ↔
    Valid q ∧ Identified q.a q.date q.estate ∧
    (∃ n,Valued q.estate.assets n) ∧ Refusal q ∧
    ∀ n,Valued q.estate.assets n → n+volume q.a.debt q.date q.payments<q.a.debt.units := by
  rw [result,definite,expressed]
  have k (x y z : Nat) : x<y-z ↔ x+z<y := by omega
  simp only [unpaid,balance,settle,k]

end Dogma.Secondary.Special.Assets
