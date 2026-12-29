import Dogma.Nature
set_option autoImplicit false
namespace Dogma.Redress.Nature.Personal
open Trials



def consider (v : Policy) (s : Suit) (t : Moment) (xs : List Limit) (m : Means) :=
  s.obligation.debtor != s.obligation.creditor && accepts v {s with specific:=express xs} t m

def Gates (a : Presumption) (s : Suit) (t : Moment) (xs : List Limit) :=
  s.obligation.debtor≠s.obligation.creditor ∧ 0<s.obligation.units ∧ s.obligation.answer=s.asked ∧ s.due.through t=true ∧
  (∀ d, s.completed=some d → t.earlier d=true) ∧ (∀ d, s.closed=some d → t.earlier d=true) ∧
  s.obligation.conduct=.doAct ∧ s.possible=true ∧ s.limits=[] ∧
  (a=.openRule ∨ Limit.code ∈ xs ∨ Limit.law ∈ xs ∨ Limit.nature ∈ xs)

theorem modes (a w s t xs m) (task : personal (Suit.obligation s).object=true) :
    consider ⟨a,w⟩ s t xs m=true ↔ Gates a s t xs ∧ m=.money ∧
      (w=.general ∨ w=.lastResort ∧ s.alternative=false) := by
  have no : tangible s.obligation.object=false := by
    cases k : s.obligation.object <;> simp [k,personal,tangible] at task ⊢
  have empty : s.limits.isEmpty=true ↔ s.limits=[] := by cases s.limits <;> simp [List.isEmpty]
  simp [consider,accepts,admits,Gates,exact_request,alive_iff,specific_iff,
    mode,task,no,empty,and_assoc,or_assoc,and_left_comm,and_comm]

theorem strict (a s t xs m) (task : personal (Suit.obligation s).object=true) :
    consider ⟨a,.barred⟩ s t xs m=false := by
  cases h : consider ⟨a,.barred⟩ s t xs m with
  | false => rfl
  | true => have := (modes _ _ _ _ _ _ task).mp h; simp at this

theorem last (a s t xs m) (task : personal (Suit.obligation s).object=true) :
    consider ⟨a,.lastResort⟩ s t xs m=true ↔
      Gates a s t xs ∧ m=.money ∧ s.alternative=false := by
  simp [modes a .lastResort s t xs m task]

def service := {claim {labor with object:=.service 81} with alternative:=false}
def question (s : Suit) (w : Labor) (ys := [Limit.law]) (m := Means.money) :=
  consider ⟨.permission,w⟩ s date ys m

theorem pair :
    question caseN .barred=false ∧ question caseN .lastResort=true ∧
    question service .barred=false ∧ question service .lastResort=true ∧
    question {service with alternative:=true} .lastResort=false ∧
    question {service with specific:=true} .lastResort [.contract]=false ∧
    question {service with limits:=[.law]} .lastResort=false ∧
    question service .lastResort [.code] .seizure=false ∧
    question service .lastResort [.nature] .force=false ∧
    question service .lastResort [.nature]=true ∧
    question {service with asked:=caseN.asked} .lastResort [.nature]=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Nature.Personal
