import Dogma.RiskRecipient



set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Indemnify

def oneLedger (xs : List Loss) :=
  Many.distinct (xs.map Loss.id) && Many.distinct (xs.map Loss.unit)

def consolidated (v l) (w : Window) (a : Agreement) (i : Incident) (xs : List Loss) (b : Basis) :=
  if oneLedger xs then obligationAmount v l w a i xs b else none

theorem consolidated_iff (v l w a i xs b n) :
    consolidated v l w a i xs b = some n ↔
      Many.Distinct (xs.map Loss.id) ∧ Many.Distinct (xs.map Loss.unit) ∧
      obligationAmount v l w a i xs b = some n := by
  simp only [consolidated,Defects.if_result,oneLedger,Bool.and_eq_true,Many.distinct_iff,and_assoc]

theorem oneRecord {xs : List Loss} {x y : Loss} (unique : Many.Distinct (xs.map Loss.unit))
    (hx : x∈xs) (hy : y∈xs) (h : x.unit=y.unit) : x = y := by
  induction xs with
  | nil => cases hx
  | cons z xs ih =>
    cases unique with
    | cons out tail =>
      rcases List.mem_cons.mp hx with rfl|u <;> rcases List.mem_cons.mp hy with rfl|v
      · rfl
      · exact False.elim (out (List.mem_map.mpr ⟨_,v,h.symm⟩))
      · exact False.elim (out (List.mem_map.mpr ⟨_,u,h⟩))
      · exact ih tail u v

theorem oneBeneficiary {v l w a i xs b n} (approved : consolidated v l w a i xs b = some n)
    {x y w' a' i'} (hx : x ∈ relevant w a i xs)
    (hy : y ∈ relevant w' a' i' xs) (same : x.unit = y.unit) :
    x = y ∧ a.group.claimant.person = a'.group.claimant.person ∧
      a.group.obligor.person = a'.group.obligor.person ∧ a.contract = a'.contract ∧
      a.main = a'.main ∧ a.duty = a'.duty ∧ a.subject = a'.subject := by
  have sameRow := oneRecord ((consolidated_iff ..).mp approved).2.1
    ((selected ..).mp hx).1 ((selected ..).mp hy).1 same
  subst y
  exact ⟨rfl,belongsToOne _ _ _ _ _ _ _ _ _ hx hy⟩

namespace Trials
def contested := bundle ++ updated.map (fun x => {x with id:=x.id+100})
def distinctExpenses := bundle ++ updated.map (fun x => {x with id:=x.id+100,unit:=x.unit+100})
def jointBill (a : Agreement) (xs : List Loss) :=
  consolidated .both .included window a (event a) xs .occurrence

theorem repeatedEvidence :
    claim window court (event court) contested = some 80000 ∧
    claim window forOther (event forOther) contested = some 80000 ∧
    jointBill court contested = none ∧ jointBill forOther contested = none ∧
    jointBill court bundle = some 80000 ∧ jointBill forOther bundle = some 0 ∧
    jointBill court distinctExpenses = some 80000 ∧
    jointBill forOther distinctExpenses = some 80000 := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify
