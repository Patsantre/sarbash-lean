import Dogma.EdictTogether
set_option autoImplicit false
namespace Dogma.Edict.Risk
open Redress.Delay (Calendar Onset lateDebt shifted)



inductive Reading where | extend405 | exception417
  deriving Repr, DecidableEq

structure Case where
  ban : Order
  options : List Way
  motives : List Trigger
  calendar : Calendar
  index : Nat
  delay : Redress.Fault.File
  assessed : Moment
  accidental : Bool
  deriving Repr, DecidableEq

def barrier (a : Case) :=
  ongoing .inForce .debtor a.calendar.debt a.ban a.options a.motives a.ban.starts

def transfer (u : Onset) (a : Case) :=
  shifted .exclusion u a.calendar a.delay a.assessed
    ⟨a.ban.target,a.index,a.ban.starts,a.accidental,true⟩

def affected (a : Case) :=
  a.ban.scope.covers a.index && a.ban.starts.through a.assessed &&
    Redress.Delay.openAt a.calendar a.index a.ban.starts

def result (v : Reading) (u : Onset) (a : Case) :=
  affected a && (barrier a== .retained ||
    (barrier a== .ceased && v== .extend405 && transfer u a))

theorem liability (v u a) : result v u a=true ↔
    affected a=true ∧ (barrier a=.retained ∨
      barrier a=.ceased ∧ v=.extend405 ∧ transfer u a=true) := by
  simp [result,and_assoc]

def Dispute (u : Onset) (a : Case) :=
  affected a=true ∧ barrier a=.ceased ∧ transfer u a=true

theorem different (u a) :
    result .extend405 u a≠result .exception417 u a ↔ Dispute u a := by
  cases h : barrier a <;> cases k : transfer u a <;> cases p : affected a <;>
    simp [result,Dispute,h,k,p] <;> decide

theorem riskPeriod (u a) :
    transfer u a=true ↔ a.calendar.debt=a.delay.breach.debt ∧ a.delay.breach.kind=.missing ∧
    a.calendar.debt.debtor≠a.calendar.debt.creditor ∧
    a.ban.target=a.calendar.debt ∧ a.ban.starts.through a.assessed=true ∧ a.accidental=true ∧
    Redress.Delay.paused a.calendar a.index a.ban.starts=false ∧
    (a.delay.breach.event.earlier a.ban.starts=true ∧
     ∀ k,a.delay.breach.event.through k=true → k.earlier a.ban.starts=true →
       lateDebt a.calendar a.index k=true) ∧
    (u=.late ∨ lateDebt a.calendar a.index a.delay.breach.event=true ∧
      Redress.Fault.liable (Redress.Fault.resolve .business .text a.delay a.assessed)=.yes) := by
  rw [transfer,Redress.Delay.shifts];simp

theorem before (u a) (e : a.ban.starts.through a.delay.breach.event=true) :
    result .extend405 u a=result .exception417 u a := by
  apply Classical.byContradiction
  intro h
  have m := ((different ..).mp h).2.2
  have w := Redress.Delay.before .exclusion u a.calendar a.delay a.assessed
    ⟨a.ban.target,a.index,a.ban.starts,a.accidental,true⟩ e
  rw [transfer,w] at m
  cases m

theorem tension (u a) :
    (¬∃ x, result .extend405 u a=x ∧ result .exception417 u a=x) ↔ Dispute u a := by
  rw [←different]
  constructor
  · exact fun h w => h ⟨_,rfl,w.symm⟩
  · rintro h ⟨_,x,y⟩;exact h (x.trans y.symm)

def cost (v u a) (other : Bool) (n : Nat) :=
  Redress.Delay.overlapCost (result v u a) other n

theorem oneLoss (v u a other n) : cost v u a other n≤n := (Redress.Delay.counted ..).1

namespace Test
open Export

def story (d : Nat) : Case :=
  let m := {order with issued:=day 1,starts:=day d}
  let c := calendar goods (day 2) []
  let f := Redress.Delay.Trials.fault 3 false
  ⟨m,[route],[],c,2,{f with breach:=⟨goods,day 3,.missing⟩},day 9,true⟩
def after := story 4
def mine := {after with motives:=[{complaint with date:=day 0}]}

theorem risk3808 :
    result .extend405 .late after=true ∧ result .exception417 .late after=false ∧
    barrier after=.ceased ∧ (barrier after).canShip=false ∧
    result .extend405 .late (story 2)=false ∧ result .exception417 .late (story 2)=false ∧
    result .extend405 .late {after with accidental:=false}=false ∧
    result .extend405 .late {after with index:=7}=false ∧
    result .extend405 .late mine=true ∧ result .exception417 .late mine=true ∧
    barrier mine=.retained ∧ (barrier mine).canShip=false ∧
    cost .extend405 .late after true 6=6 := by
  repeat' first | apply And.intro | rfl

theorem t22 : ¬∃ x,result .extend405 .late after=x ∧ result .exception417 .late after=x :=
  (tension ..).mpr ⟨rfl,rfl,rfl⟩
end Test
end Dogma.Edict.Risk
