import Dogma.Redress
set_option autoImplicit false
namespace Dogma.Redress.Nature
inductive Limit where | code | law | contract | nature deriving DecidableEq, Repr
inductive Presumption where | openRule | permission deriving DecidableEq, Repr
inductive Labor where | barred | lastResort | general deriving DecidableEq, Repr
structure Policy where
  admission : Presumption
  task : Labor
  deriving DecidableEq, Repr
structure Suit where
  obligation : Bond
  due : Moment
  asked : Demand
  closed : Option Moment
  completed : Option Moment
  limits : List Limit
  specific : Bool
  possible : Bool
  alternative : Bool
  deriving DecidableEq, Repr



def alive (s : Suit) (t : Moment) :=
  s.completed.all (t.earlier ·) && s.closed.all (t.earlier ·)
theorem alive_iff (s t) :
    alive s t=true ↔ (∀ d, s.completed=some d → t.earlier d=true) ∧
      ∀ d, s.closed=some d → t.earlier d=true := by
  cases a : s.completed <;> cases b : s.closed <;> simp [alive,a,b,Option.all]

def personal : Object → Bool
  | .work _ | .service _ => true
  | _ => false

def mode (v : Labor) (s : Suit) :=
  !personal s.obligation.object || v==Labor.general || (v==Labor.lastResort && !s.alternative)

def admits (v : Policy) (s : Suit) (t : Moment) :=
  s.obligation.matches s.asked && s.due.through t && alive s t &&
  s.obligation.conduct==Mode.doAct && s.possible && s.limits.isEmpty &&
  (v.admission==Presumption.openRule || s.specific) && mode v.task s

def Eligible (v : Policy) (s : Suit) (t : Moment) :=
  Owes s.obligation s.asked.against s.asked.byWhom s.asked.conduct s.asked.object s.asked.quantity ∧
  s.due.through t=true ∧ alive s t=true ∧ s.obligation.conduct=.doAct ∧
  s.possible=true ∧ s.limits=[] ∧ (v.admission=.openRule ∨ s.specific=true) ∧
  (personal s.obligation.object=false ∨ v.task=.general ∨ v.task=.lastResort ∧ s.alternative=false)
theorem admits_iff (v s t) : admits v s t=true ↔ Eligible v s t := by
  cases h : s.limits <;> simp [admits,Eligible,h,List.isEmpty,Dogma.demand_iff,mode,Bool.and_eq_true,and_assoc,or_assoc]

theorem eachLimit (v s t l) (p : l ∈ Suit.limits s) : admits v s t=false := by
  cases h : admits v s t with
  | false => rfl
  | true =>
    have e := ((admits_iff ..).mp h).2.2.2.2.2.1
    simp [e] at p

theorem permission (w s t) :
    admits ⟨.permission,w⟩ s t=true ↔ admits ⟨.openRule,w⟩ s t=true ∧ s.specific=true := by
  cases h : s.specific <;> simp [admits,h]

theorem work (s t) (p : personal (Suit.obligation s).object=true) :
    admits ⟨.openRule,.barred⟩ s t=false ∧
    (admits ⟨.openRule,.lastResort⟩ s t=true ↔
      admits ⟨.openRule,.general⟩ s t=true ∧ s.alternative=false) := by
  simp [admits,mode,p]

inductive Means where | seizure | money | force deriving DecidableEq, Repr
def tangible : Object → Bool
  | .thing _ => true
  | _ => false
def accepts (v s t) (m : Means) :=
  admits v s t && decide (0<s.obligation.units) && (m==Means.money || (m==Means.seizure && s.specific && tangible s.obligation.object))
theorem nonviolent (v s t) : accepts v s t .force=false := by simp [accepts]
theorem economic (v s t) : accepts v s t .money=true ↔ Eligible v s t ∧ 0<s.obligation.units := by simp [accepts,admits_iff]

namespace Trials
open Redress.Cases
def labor := {part with object:=.work 81}
def claim (b : Bond) : Suit := ⟨b,⟨7,1⟩,b.answer,none,none,[],false,true,true⟩
def literal : Policy := ⟨.openRule,.general⟩
def narrow : Policy := ⟨.permission,.barred⟩
def reading : Policy := ⟨.openRule,.lastResort⟩
def date := Moment.mk 8 0
def repair := {claim labor with completed:=some ⟨12,0⟩}
def caseN := {repair with alternative:=false}



def express (xs : List Limit) := xs.any fun x =>
  x==Limit.code || x==Limit.law || x==Limit.nature
def basedOn (s : Suit) (xs : List Limit) := admits narrow {s with specific:=express xs} date
theorem specific_iff (xs) : express xs=true ↔
    Limit.code ∈ xs ∨ Limit.law ∈ xs ∨ Limit.nature ∈ xs := by
  simp [express,List.any_eq_true,exists_or,and_or_left,or_assoc]

theorem limits :
    basedOn (claim part) [.law]=true ∧ basedOn (claim part) [.contract]=false ∧
    basedOn {claim part with limits:=[.law]} [.law]=false ∧
    admits reading {claim part with limits:=[.law]} date=false ∧
    alive repair date=true ∧ admits reading repair date=false ∧
    admits literal repair date=true ∧ accepts reading caseN date .money=true ∧
    accepts narrow {caseN with specific:=true} date .money=false ∧
    accepts reading caseN date .force=false ∧ accepts reading caseN date .seizure=false ∧
    admits reading (claim part) date=true ∧ admits narrow (claim part) date=false ∧
    admits reading {claim part with limits:=[.contract]} date=false ∧
    admits reading {claim part with asked:={part.answer with against:=9}} date=false ∧
    admits reading {claim part with asked:={part.answer with quantity:=2}} date=false ∧
    admits reading {claim part with possible:=false} date=false ∧
    admits reading {claim part with closed:=some ⟨7,2⟩} date=false ∧
    admits reading (claim part) ⟨7,0⟩=false ∧ admits reading (claim part) ⟨7,1⟩=true := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Nature
