import Dogma.Estimate
set_option autoImplicit false
namespace Dogma.DamageMotion
open Redress




inductive Claim where | damages | penalty deriving DecidableEq, Repr
inductive Point where | presence | causation deriving DecidableEq, Repr
inductive Defence where | liability | admissibility | part deriving DecidableEq, Repr



structure Notice where
  raised : Moment
  support : Option Fault.Finding := none
  reply : Option Fault.Finding := none
  deriving Repr, DecidableEq

structure LossFile where
  loss : Loss
  known : Moment
  cut : Moment
  presence : Fault.Finding
  causation : Fault.Finding
  standard : Option (Moment × Bool)
  bar : Option Notice := none
  objection : Option Notice := none
  disputed : Nat := 0



structure Case where
  day : Forfeit.Day
  title : Forfeit.Title
  opened : Moment
  common : Option Notice
  harm : LossFile

def debt (x : Case) := x.day.file.breach.debt
def cutOff (x : Case) (t : Moment) := Fault.record x.day.file.close t
inductive Phase where | outside | pending | decided deriving DecidableEq, Repr

def phase (x : Case) (t : Moment) :=
  if x.opened.through (cutOff x t) then
    if Fault.locked x.day.file.close t then Phase.decided else .pending
  else .outside

theorem decided_iff (x t) :
    phase x t = .decided ↔ ∃ d, x.day.file.close = some d ∧
      x.opened.through d = true ∧ d.through t = true := by
  cases h : x.day.file.close with
  | none => simp [phase,Fault.locked,h,Option.any]; split <;> decide
  | some d =>
    cases v : d.through t <;> simp [phase,cutOff,Fault.record,Fault.locked,h,v,Option.any] <;> split <;> decide

def proofAt (x : Case) (t : Moment) (p : Point) :=
  Fault.visible (match p with | .presence => x.harm.presence | .causation => x.harm.causation)
    (cutOff x t)



def burden (x : Case) (t : Moment) (c : Claim) (p : Point) : Option (Person × Evidence) :=
  if c == .damages && x.opened.through (cutOff x t) then
    some ((debt x).creditor, proofAt x t p)
  else none

theorem burden_iff (x t c p who e) :
    burden x t c p = some (who,e) ↔
      c = .damages ∧ x.opened.through (cutOff x t) = true ∧
      (debt x).creditor = who ∧ proofAt x t p = e := by
  simp [burden,and_assoc]

theorem penalty_exempt (x t p) : burden x t .penalty p = none := rfl




inductive Stage where
  | silent | alleged | filed (support : Evidence) | answered (support reply : Evidence)
  deriving Repr, DecidableEq

def stage (start stop : Moment) : Option Notice → Stage
  | none => .silent
  | some n =>
    if n.raised.inside start stop then
      match n.support.filter (fun s => s.atTime.inside n.raised stop) with
      | none => .alleged
      | some s =>
        match n.reply.filter (fun r => r.atTime.inside s.atTime stop) with
        | none => .filed s.fact
        | some r => .answered s.fact r.fact
    else .silent

theorem progress (a t : Moment) (n : Notice) (s r : Fault.Finding)
    (hn : n.raised.inside a t = true) (hs : n.support = some s) (hr : n.reply = some r) :
    stage a t (some n) =
      if s.atTime.inside n.raised t then
        if r.atTime.inside s.atTime t then .answered s.fact r.fact else .filed s.fact
      else .alleged := by
  cases d : s.atTime.inside n.raised t <;> cases e : r.atTime.inside s.atTime t <;>
    simp [stage,hn,hs,hr,Option.filter,d,e]

def recordOf (x : Case) (t : Moment) (d : Defence) :=
  stage x.opened (cutOff x t) (match d with
    | .liability => x.common | .admissibility => x.harm.bar | .part => x.harm.objection)




def occasion : Defence → Stage → Bool
  | _, .silent | .liability, .alleged => false
  | _, _ => true

def mayRebut (x : Case) (t : Moment) (c : Claim) (d : Defence) : Option (Person × Person) :=
  if c == .damages && occasion d (recordOf x t d)
  then some ((debt x).creditor,(debt x).debtor) else none

theorem rebuttal_iff (x t c d a b) :
    mayRebut x t c d = some (a,b) ↔ c = .damages ∧
      recordOf x t d ≠ .silent ∧ (d = .liability → recordOf x t d ≠ .alleged) ∧
      (debt x).creditor = a ∧ (debt x).debtor = b := by
  cases h : recordOf x t d <;> cases d <;> simp [mayRebut,h,occasion,and_assoc]




def merits : Stage → Evidence
  | .silent | .alleged => .no
  | .filed s => s
  | .answered .conflict _ | .answered _ .conflict => .conflict
  | .answered _ .yes | .answered .no _ => .no
  | .answered s .no => s
  | .answered _ .unknown => .unknown

theorem merits_iff (s) :
    merits s = .yes ↔ s = .filed .yes ∨ s = .answered .yes .no := by
  cases s with
  | answered a b => cases a <;> cases b <;> decide
  | filed a => cases a <;> decide
  | _ => decide

def finding (x : Case) (t : Moment) (d : Defence) : Option Evidence :=
  if phase x t == .decided then some (merits (recordOf x t d)) else none

theorem confirmed_iff (x t d) :
    finding x t d = some .yes ↔
      (∃ s, x.day.file.close = some s ∧ x.opened.through s = true ∧ s.through t = true) ∧
      (recordOf x t d = .filed .yes ∨ recordOf x t d = .answered .yes .no) := by
  simp [finding,decided_iff,merits_iff]

theorem no_early_finding (x t d) (h : phase x t ≠ .decided) :
    finding x t d = none := by simp [finding,h]

end Dogma.DamageMotion
