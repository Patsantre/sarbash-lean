import Dogma.WarningVerifiedTests
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Secondary.Warning.Classification



structure Reading where
  payment : Bool
  amount : Option Nat
  recourse : Option Answer
  followSecurity : Bool
  deriving DecidableEq, Repr

def assess (v : Horizon) (b : Folder) :=
  let p := b.demand
  Reading.mk (supported p b.asOf b.paid) (quota b.basis p)
    (decideCase v b) (defaultRoute p.obligation.basis == .assigned)

theorem limited (v b z) (h : (assess v b).recourse = some z) :
    (assess v b).payment = true ∧ (assess v b).followSecurity = false ∧
    (∃ n, (assess v b).amount = some n ∧ z.net ≤ n) ∧
    Established .citation b.demand.obligation b.demand.called ∧ z.net ≤ b.paid.what.units := by
  have a := entitlement v b z h
  obtain ⟨⟨_,_,s,_,g,_⟩,_⟩ := (decide_iff v b z).mp h
  exact ⟨s,by simp [assess,g],a.2.1,a.1,a.2.2.2.2.1⟩

theorem security (v) (b : Folder) (r : Bool) (h : b.demand.obligation.basis = .security r) :
    (assess v b).followSecurity = true ∧ (assess v b).recourse = none := by
  simp [assess,decideCase,admitted,h,defaultRoute]

open Trials
def numbers (p : Process) (letters := notified) :=
  let z := assess .paid {request with demand:=p,warned:=letters}
  (z.payment,z.amount,z.recourse.map Answer.net,z.followSecurity)

theorem wrongMember :
    numbers (byOrigin (.company [4] 2 1)) = (true,none,none,false) ∧
    numbers (byOrigin (.company [3] 2 1)) = (true,some 100,some 100,false) ∧
    numbers (byOrigin (.company [3] 2 1)) [] = (true,some 100,some 70,false) ∧
    numbers (byOrigin .benefit) = (true,none,none,false) ∧
    numbers (secure true) = (true,some 100,none,true) ∧
    numbers (secure false) = (true,none,none,true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Warning.Classification
