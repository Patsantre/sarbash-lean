import Dogma.ExchangeCases


set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Cession.Exchange

structure Expense where
  contract : Deal
  currency : Key
  item : Return.Cost
  deriving Repr, DecidableEq

def denomination (x : File) : Option Key :=
  match x.offer with | .sale u .. => some u | _ => none

def attached (x : File) (ps : Entries) (c : Expense) :=
  c.contract == x.contract && denomination x == some c.currency &&
    c.item.assignment == x.m && c.item.about == x.m.key && c.item.id != x.m.id &&
    ps.all (fun p => p.uid != c.item.id)

def bundle (x : File) (ps : Entries) (cs : List Expense) :=
  (denomination x).isSome && Many.distinct (cs.map fun c => c.item.id) && cs.all (attached x ps)

def auditCosts (x : File) (u : Review) (v : Return.Test) (t seen : Moment)
    (ps : Entries) (cs : List Expense) :=
  if bundle x ps cs then decideFile x u v t seen ps (cs.map Expense.item) else none

theorem auditCosts_iff (x u v t seen ps cs z) :
    auditCosts x u v t seen ps cs = some z ↔
      (denomination x).isSome = true ∧ Many.Distinct (cs.map fun c => c.item.id) ∧
      (∀ c ∈ cs, c.contract = x.contract ∧ denomination x = some c.currency ∧
        c.item.assignment = x.m ∧ c.item.about = x.m.key ∧ c.item.id ≠ x.m.id ∧
        ∀ p ∈ ps, p.uid ≠ c.item.id) ∧
      decideFile x u v t seen ps (cs.map Expense.item) = some z := by
  have gate (a : Bool) (b : Option Report) :
      (if a then b else none) = some z ↔ a = true ∧ b = some z := by cases a <;> simp
  simp [auditCosts,gate,bundle,Many.distinct_iff,List.all_eq_true,attached,and_assoc]

theorem documentFixed {x u v t seen ps cs z y w l d f qs ds a c}
    (h : auditCosts x u v t seen ps cs = some z)
    (j : auditCosts y w l d f qs ds = some a)
    (first : c∈cs) (other : c∈ds) :
    x.contract = y.contract ∧ x.m = y.m ∧ denomination x = denomination y := by
  obtain ⟨p,r,s,_⟩ := ((auditCosts_iff ..).mp h).2.2.1 c first
  obtain ⟨p',r',s',_⟩ := ((auditCosts_iff ..).mp j).2.2.1 c other
  exact ⟨p.symm.trans p',s.symm.trans s',r.trans r'.symm⟩

def assessed (x : File) (u : Review) (t seen : Moment) (cs : List Expense) :=
  let k : Return.Risk := ⟨x.m,.foundational u.ground,[],true,true⟩
  let why := Return.basis x.m k t.day seen.day [found x u]
  (cs.map Expense.item).filter (Return.eligible x.m why t.day seen.day)

theorem countedOnce {x u v t seen ps cs z r d}
    (h : auditCosts x u v t seen ps cs = some z)
    (j : z.title = .invalid (.due r d)) :
    r = paid x t ps ∧ Return.sum Return.Cost.included (assessed x u t seen cs) ≤ r ∧
    d + Return.sum Return.Cost.included (assessed x u t seen cs) =
      Return.sum (fun c => c.expense-c.anyway) (assessed x u t seen cs) := by
  have ok := ((auditCosts_iff ..).mp h).2.2.2
  have k := ((invalid_iff _ _ _ _ _ _ _ _ _ ok).mp j).2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,m,n⟩ := (Return.due_iff ..).mp k
  exact ⟨(priceOnly _ _ _ _ _ _ _ _ _ _ ok j).1,m,n⟩

namespace Trials
def paper : Expense := ⟨23,1,cs⟩
def outcome (d c : Nat) (proof : Expense) :=
  let x := {f (.sale c 7000 ⟨7,1⟩) with contract:=d}
  let ps := [{payIn 7000 (.money c) with deal:=d}]
  (auditCosts x {defect with contract:=d} .list ⟨10,3⟩ ⟨10,3⟩ ps [proof]).map Report.title

theorem noMigration :
    outcome 23 1 paper = some (.invalid (.due 7000 5)) ∧
    outcome 25 1 paper = none ∧ outcome 23 2 paper = none ∧
    outcome 25 2 {paper with currency:=2,contract:=25} = some (.invalid (.due 7000 5)) ∧
    outcome 23 1 {paper with item:={cs with id:=71}} = none ∧
    outcome 23 1 {paper with item:={cs with included:=3}} = some (.invalid (.due 7000 2)) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Exchange
