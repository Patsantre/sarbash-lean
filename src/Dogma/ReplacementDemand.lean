import Dogma.ReplacementLimit
set_option autoImplicit false
namespace Dogma.Optional.Time
open Alternative

theorem barred (r a z t h) (started : principalBegun a z h=true) :
    reply r a z t h≠.demand ∧ reply r a z t h≠.priorityOpen := by
  simp [reply,timely _ _ _ _ _ started,claim,started]
  repeat' first | split | simp_all

theorem textDemand (a z t h) (ok : compatible h=true)
    (f : fits a z=true) (atTime : a.fromTime.through t=true) (no : h.tender=none) :
    reply .literal a z t h=.demand ↔
      a.deadline.earlier t=true ∧ principalBegun a z h=false := by
  have k : tie .literal a z t h=false := by
    unfold tie; cases startOf h <;> cases h.primary <;> simp [Option.any,undecided]
  simp [reply,k,ok,f,atTime,settled,no,claim,principalReceipt,discrepancy,Option.any]

theorem observedDemand (a z t h) (ok : compatible h=true)
    (f : fits a z=true) (atTime : a.fromTime.through t=true) (no : h.tender=none) :
    reply .observed a z t h=.demand ↔
      a.deadline.earlier t=true ∧ principalBegun a z h=false ∧ commenced .observed a z t h=false := by
  have k : tie .observed a z t h=false := by
    unfold tie; cases startOf h <;> cases h.primary <;> simp [Option.any,undecided]
  simp [reply,k,ok,f,atTime,settled,no,claim,principalReceipt,discrepancy,Option.any,and_assoc]

def mainStart (i : Nat) := {blank with primary:=some (start 5 i sum)}
def otherStart := {blank with reserve:=some (start 5 4)}
theorem boundaries :
    test .literal blank ⟨5,3⟩=.noTitleHere ∧ test .literal blank ⟨5,4⟩=.noTitleHere ∧
    test .literal blank ⟨5,5⟩=.demand ∧ test .literal (mainStart 3)=.noTitleHere ∧
    test .literal (mainStart 4)=.noTitleHere ∧ test .literal (mainStart 5)=.demand ∧
    test .literal otherStart=.demand ∧ test .observed otherStart=.noTitleHere ∧
    test .firstDemand {otherStart with primary:=(mainStart 4).primary}=.inconsistent ∧
    test .firstDemand {otherStart with primary:=some {start 5 4 sum with uid:=99}}=.noTitleHere := by
  decide
end Dogma.Optional.Time
