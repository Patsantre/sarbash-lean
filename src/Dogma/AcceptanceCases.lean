import Dogma.LateAcceptance
import Dogma.TwoPeriods


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Dogma.Accepted

def receipt (a : Evidence) : Item Decision := ⟨11,3,⟨5,6⟩,⟨20,6,8,a⟩⟩
def fine : Item Sum := ⟨9,3,⟨5,4⟩,⟨.penalty,6,10,20,2,2⟩⟩
def loss : Item Sum := ⟨10,3,⟨5,5⟩,⟨.damages,6,10,20,3,3⟩⟩
def file (pos : Nat) (bad : Bool) (a : Evidence) : File :=
  ⟨Quality.goods,Quality.truck pos true,bad,receipt a,[fine,loss],false⟩

def proper := {file 2 false .yes with awards:=[]}
def delayed := {file 3 false .yes with awards:=[]}
def accepted := file 2 true .yes
def t := Moment.mk 5 6
def outcome (v : View) (x : File) := (answers v x t).map Result.original

theorem natural :
    outcome .quotation proper = [.ended] ∧
    outcome .quotation delayed = [.noConclusion] ∧
    answers .acceptance delayed t = [⟨.ended,true,false,false,true⟩] ∧
    outcome .acceptance {delayed with decision:=receipt .no} = [.remains] ∧
    answers .acceptance delayed ⟨5,5⟩ = [] ∧
    answers .acceptance {delayed with decision:={receipt .yes with time:=⟨5,3⟩}} t = [] ∧
    outcome .acceptance {delayed with goods:=Quality.truck 3 false} = [] ∧
    outcome .acceptance {delayed with decision:={receipt .yes with
      what:={(receipt .yes).what with forEvent:=9}}} = [] := by
  repeat' first | apply And.intro | rfl

theorem quality_cases :
    answers .acceptance accepted t = [⟨.ended,false,true,true,true⟩] ∧
    answers .qualitySurvives accepted t = [⟨.remains,false,true,true,true⟩] ∧
    outcome .quotation accepted = [.noConclusion] ∧
    outcome .acceptance (file 2 true .no) = [.remains] ∧
    outcome .acceptance (file 2 true .unknown) = [.remains,.ended] ∧
    outcome .qualitySurvives (file 2 true .unknown) = [.remains,.remains] ∧
    outcome .acceptance (file 2 true .conflict) = [] ∧
    outcome .acceptance {accepted with otherGround:=true} = [.noConclusion] ∧
    outcome .qualitySurvives {accepted with awards:=[fine]} = [.noConclusion] ∧
    outcome .qualitySurvives {accepted with awards:=[fine,{loss with time:=⟨5,7⟩}]} =
      [.noConclusion] ∧
    outcome .qualitySurvives {accepted with awards:=[fine,{loss with uid:=9}]} = [] ∧
    outcome .qualitySurvives {accepted with awards:=[fine,{loss with time:=⟨5,4⟩}]} = [] ∧
    outcome .qualitySurvives {accepted with awards:=[fine,{loss with what:={loss.what with
      paid:=1}}]} = [.noConclusion] ∧
    outcome .qualitySurvives {accepted with awards:=[fine,{loss with what:={loss.what with
      debt:=8}}]} = [.noConclusion] ∧
    outcome .qualitySurvives {accepted with awards:=[fine,{loss with what:={loss.what with
      recipient:=12}}]} = [.noConclusion] := by
  repeat' first | apply And.intro | rfl

theorem tension (x : File) (h : x.faulty = true) (g : bothBefore x = true)
    (p : x.otherGround = false) :
    classify .acceptance x true = .ended ∧ classify .qualitySurvives x true = .remains ∧
    ¬∃ z, classify .acceptance x true = z ∧ classify .qualitySurvives x true = z := by
  have a : classify .acceptance x true = .ended :=
    (end_iff _ _ _).mpr ⟨p,rfl,Or.inr (Or.inl rfl)⟩
  have b : classify .qualitySurvives x true = .remains :=
    (remains_iff _ _ _).mpr ⟨p,Or.inr ⟨rfl,h,(both_iff x).mp g⟩⟩
  simp [a,b]

theorem payment_not_acceptance (v : View) (x : File) :
    classify v x false ≠ .ended := by rw [ne_eq,end_iff]; simp [Ended]

theorem no_revival (x : File) (y : Bool) (v : View)
    (h : classify v x y = .ended) (xs : List (Item Sum)) :
    classify v {x with awards:=xs} y = .ended :=
  (end_iff _ _ _).mpr ((end_iff v x y).mp h)

namespace Archive
open Maintenance.Periods

def amounts : Periods := ⟨⟨0,0,35,0⟩,⟨0,0,25,0⟩⟩
def chart (p method : Nat) :=
  let z := change amounts p (method != 1) (method == 2)
  if method == 0 then
    let other : Periods := ⟨amounts.second,amounts.first⟩
    let q := change other p true false
    Change.mk ⟨q.next.second,q.next.first⟩ q.secondPaid q.firstPaid q.pending
  else z

def p254 (p method : Nat) := (chart p method).pending

theorem margin (p m : Nat) :
    (chart p m).next.total + p = amounts.total + p254 p m ∧
    p254 p m = (if m == 0 then p-35 else if m == 1 ∨ m == 2 then p-60 else p-25) := by
  by_cases a : m = 0
  · simp [p254,chart,a,change,Periods.total,Amount.balance,amounts] <;> simp [Components.Parts.total]
    omega
  · by_cases b : m = 1 <;> by_cases c : m = 2 <;>
      simp [p254,chart,a,b,c,change,Periods.total,Amount.balance,amounts] <;> simp [Components.Parts.total] <;> omega

def left (p m : Nat) :=
  let z := chart p m
  (z.next.first.capital,z.next.second.capital,z.pending)

theorem count :
    left 40 0 = (0,25,5) ∧ left 40 1 = (0,20,0) ∧ left 40 2 = (20,0,0) ∧
    left 34 0 = (1,25,0) ∧ left 35 0 = (0,25,0) ∧ left 65 1 = (0,0,5) ∧
    left 60 2 = (0,0,0) := by
  repeat' first | apply And.intro | rfl
end Archive

end Dogma.Accepted
