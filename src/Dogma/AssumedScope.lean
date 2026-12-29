import Dogma.AssumptionPleas
import Obligations.AssumedSecurity
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace Dogma.Assumption.ScopeOfRight
open Obligations.DebtAssumption Defence.Tests

def relevant (rs : Rights Key Person) (k : RightKind Key) (t : Defence.Time) :=
  rs.excluded.filter fun e => e.right == k && !t.before e.effective

theorem includes_iff (rs : Rights Key Person) (k : RightKind Key) (t u : Defence.Time) :
    rs.includes rs.ref k t u = .ok true ↔
      ∀ e ∈ rs.excluded, e.right=k → t.before e.effective=true := by
  have h : relevant rs k t = [] ↔ ∀ e ∈ rs.excluded, e.right=k → t.before e.effective=true := by
    constructor
    · intro eq e mem a
      cases b : t.before e.effective
      · have p : e ∈ relevant rs k t := by simp [relevant,List.mem_filter,mem,a,b]
        simp [eq] at p
      · rfl
    · intro ok
      cases eq : relevant rs k t with
      | nil => rfl
      | cons e es =>
        have g : e ∈ relevant rs k t := by rw [eq]; simp
        simp [relevant,List.mem_filter] at g
        have r := ok e g.1 g.2.1
        simp [r] at g
  rw [← h]
  simp only [Rights.includes,bne_self_eq_false,Bool.false_eq_true,if_false,pure,Except.pure]
  change (if (relevant rs k t).any (fun e => !u.before e.known) then Except.ok false else if !(relevant rs k t).isEmpty then Except.error Problem.evidence else Except.ok true) = _ ↔ _
  cases _eq : relevant rs k t <;> simp [List.isEmpty] <;> split <;> simp

theorem excluded_iff (rs : Rights Key Person) (k : RightKind Key) (t u : Defence.Time) :
    rs.includes rs.ref k t u = .ok false ↔
      ∃ e ∈ rs.excluded, e.right=k ∧ t.before e.effective=false ∧ u.before e.known=false := by
  have h : (relevant rs k t).any (fun e => !u.before e.known) = true ↔
      ∃ e ∈ rs.excluded, e.right=k ∧ t.before e.effective=false ∧ u.before e.known=false := by
    simp [relevant,List.any_eq_true,List.mem_filter,and_assoc]
  rw [← h]
  simp only [Rights.includes,bne_self_eq_false,Bool.false_eq_true,if_false,pure,Except.pure]
  change (if (relevant rs k t).any (fun e => !u.before e.known) then Except.ok false else if !(relevant rs k t).isEmpty then Except.error Problem.evidence else Except.ok true) = _ ↔ _
  repeat' split <;> simp_all

namespace Tests
def acts (cut asOf act done : Nat) :=
  let f := file .release
  let r : Rights Key Person := ⟨f.agreement.ref,[⟨.act act,.contract,⟨2,0⟩,⟨6,0⟩⟩]⟩
  let side : SideDuty Key Person Nat :=
    ⟨17,21,81,⟨6,1,.perform 81⟩,⟨3,0⟩,if done=0 then none else some ⟨done,0⟩⟩
  f.incomingAct r side ⟨cut,0⟩ ⟨asOf,0⟩

def compare (cut asOf act done : Nat) : Option (List Nat) :=
  match acts cut asOf act done with
  | .ok (some ⟨who,1,.perform x⟩) => some [1,who,5,x]
  | .ok none => some [0,0,0,0]
  | .error .evidence => some [2,0,0,0]
  | _ => none

def r (b : Option ExceptionBasis) : Rights Key Person :=
  ⟨(file .release).agreement.ref,b.toList.map (fun x => ⟨.interest 44,x,⟨2,0⟩,⟨3,0⟩⟩)⟩
def principal (b : Option ExceptionBasis) :=
  ((file .release).incomingPrincipal (r b) none ⟨4,0⟩ ⟨6,0⟩ (fun _ => id)).toOption
def early (trigger : Bool) :=
  let call : EarlyCall Key Person :=
    ⟨17,21,16,1,7,if trigger then some ⟨3,0⟩ else none,⟨3,1⟩,.received ⟨4,0⟩,⟨5,0⟩,.immediate⟩
  ((file .release 100 10).incomingPrincipal (r none) (some call) ⟨6,0⟩ ⟨8,0⟩ (fun _ => id)).toOption

def interest (b : Option ExceptionBasis) :=
  let f := file .release
  let p : InterestPeriod Key Person :=
    {ref:=f.agreement.ref,id:=44,openingInterest:=5,fromExclusive:=1,through:=1,fixing:=0,
     regime:=.original true true,calendar:=fun _ => ⟨.common,none,none,none⟩,exercise:=f.debt.exercise}
  (f.interestPosition (r b) p ⟨4,0⟩ ⟨6,0⟩ (fun _ => id)).toOption.map
    fun k => (k.accrued,k.paid,k.againstIncoming)
def side (b : Option ExceptionBasis) :=
  ((file .release).incomingAct (r b) (⟨17,21,81,⟨6,1,.perform 81⟩,⟨3,0⟩,none⟩ : SideDuty Key Person Nat)
    ⟨4,0⟩ ⟨6,0⟩).toOption

theorem bundle (b : ExceptionBasis) :
    principal (some b)=some (some ⟨7,1,.perform 100⟩) ∧
    side (some b)=some (some ⟨7,1,.perform 81⟩) ∧
    interest (some b)=some (5,0,none) ∧
    interest none=some (5,0,some ⟨7,1,.perform 5⟩) ∧
    early false=some none ∧ early true=some (some ⟨7,1,.perform 100⟩) := by
  cases b <;> repeat' first | apply And.intro | rfl

end Tests
end Dogma.Assumption.ScopeOfRight
