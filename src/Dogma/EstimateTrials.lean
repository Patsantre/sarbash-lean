import Dogma.Outage
set_option autoImplicit false
namespace Dogma.Injury.Estimate.Trials
open Redress.Fault.Trials (day)
open Outage.Trials (order)
def ruling (x y : Nat) := if x==1 then some (order y) else none
def question (s cause present amount : Nat) :=
  decideClaim 3 (day s) .yes (Evidence.ofOption (some (cause==1))) 40
    (some false) (ruling present amount)
def row (s c p n) :=
  match question s c p n with
  | .approximate x => [1,x,1]
  | .assess => [2,0,0]
  | .rejectedOrder => [3,0,0]
  | .causeMissing => [4,0,0]
  | _ => []

def uncertain (v : Reading) (odds : Nat) (r : Bool) (f c : Evidence) :=
  decideClaim 3 (day 10) f c 40 (sufficient v ⟨odds,100⟩ r) none

theorem casesBook :
    uncertain .explanation 50 true .yes .yes=.assess ∧
    uncertain .explanation 51 true .yes .yes=.exact 40 ∧
    uncertain .explanation 101 true .yes .yes=.unsettled ∧
    uncertain .quotation 50 true .yes .yes=.exact 40 ∧
    uncertain .quotation 51 false .yes .yes=.assess ∧
    uncertain .explanation 90 true .yes .unknown=.unsettled ∧
    uncertain .explanation 100 true .no .yes=.noLoss ∧
    uncertain .explanation 100 true .yes .no=.causeMissing ∧
    uncertain .explanation 100 true .yes .conflict=.dispute ∧
    row 8 1 1 40=[2,0,0] ∧ row 9 1 1 40=[1,40,1] ∧ row 9 1 0 40=[2,0,0] ∧
    row 9 1 1 0=[3,0,0] ∧ row 9 0 1 40=[4,0,0] := by decide

theorem assertionAlone (id s a b r) :
    decideClaim id s .yes .yes a (some false) r=
    decideClaim id s .yes .yes b (some false) r := rfl
theorem fixed (s n k) :
    question s 1 1 n=.approximate k ↔ 9≤s ∧ 0<k ∧ n=k := by
  rw [question,causal,judicial]
  simp [Evidence.ofOption,ruling,order,day,Moment.through_iff]
  omega
end Dogma.Injury.Estimate.Trials
