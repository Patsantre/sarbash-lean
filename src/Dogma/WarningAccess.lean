import Dogma.WarningTrials
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Secondary.Warning
open Special



structure Basis where
  due : Moment
  first : Option History
  applies : Dogma.Evidence
  special : Law
  available : Nat
  deriving Repr, DecidableEq

def rule (a : Basis) : Option Law :=
  match a.applies with
  | .no => some .general
  | .yes => match a.special with
    | .general | .unknown => none
    | v => some v
  | _ => none

theorem chosen (a v) : rule a=some v ↔
    (a.applies=.no ∧ v=.general) ∨
    (a.applies=.yes ∧ a.special=v ∧ v≠.unknown ∧ v≠.general) := by
  cases i : a.applies <;> cases j : a.special <;> cases v <;> simp [rule,i,j] <;> exact eq_comm

def quota (a : Basis) (p : Process) : Option Nat := do
  let v ← rule a
  if existsAt .citation p.obligation p.called then
    net p.obligation a.due p.called a.first v a.available
  else none

theorem quota_iff (a p n) : quota a p=some n ↔
    Established .citation p.obligation p.called ∧
    ∃ v, rule a=some v ∧
      net p.obligation a.due p.called a.first v a.available=some n := by
  rw [←source_iff]
  cases j : existsAt .citation p.obligation p.called <;> cases k : rule a <;> simp [quota,j,k]

theorem fallback (a p) (j : a.applies=.no)
    (ok : Established .citation p.obligation p.called) :
    quota a p=net p.obligation a.due p.called a.first .general a.available := by
  simp [quota,rule,j,(source_iff ..).mpr ok]

theorem unchanged (a : Basis) (p : Process) (n : Nat) (s : a.applies=.yes)
    (h : a.special=.maximum n) :
    quota a p=(quota {a with applies:=.no} p).map (min n) := by
  cases k : existsAt .citation p.obligation p.called <;>
    simp [quota,rule,k,h,s,narrowed]



def previous (a : Basis) :=
  match a.first with
  | none => []
  | some h => h.request.uid :: EventKeys.opt h.answer

def enough (a : Basis) (p : Process) :=
  (quota a p).any (fun n => decide (0<p.amount ∧ p.amount≤n))

theorem enough_iff (a p) : enough a p=true ↔
    ∃ n, quota a p=some n ∧ 0<p.amount ∧ p.amount≤n := by
  cases k : quota a p <;> simp [enough,k,Option.any]

inductive Horizon where | paid | review
  deriving Repr, DecidableEq



def observed (v : Horizon) (p : Process) (pay cut : Moment)
    (ls rs : List DeliveryRecord) : Option Bool :=
  if !(pay.through cut && p.suit.all (fun u => p.called.through u.2)) then none else
  match v with
  | .paid =>
    if p.suit.any (fun u => u.2==pay) then none else some (duties p pay ls rs)
  | .review => some (informed p pay ls && joined p ⟨cut.day,cut.pos+1⟩ rs)

theorem prior (p pay cut ls rs b) : observed .paid p pay cut ls rs=some b ↔
    pay.through cut=true ∧ (∀ k t, p.suit=some (k,t) → p.called.through t=true ∧ t≠pay) ∧
    duties p pay ls rs=b := by
  cases h : p.suit with
  | none => cases e : pay.through cut <;> simp [observed,h,e,Option.all,Option.any]
  | some u =>
    obtain ⟨k,t⟩ := u
    cases e : pay.through cut <;> cases w : p.called.through t <;>
      by_cases q : t=pay <;> simp [observed,h,e,w,Option.all,Option.any,q] <;> simp_all

theorem later (p pay cut ls rs) : observed .review p pay cut ls rs=some true ↔
    pay.through cut=true ∧ (∀ k t, p.suit=some (k,t) → p.called.through t=true) ∧
    (∃ e ∈ ls, Proper p e p.callId p.called pay) ∧
    ∀ k t, p.suit=some (k,t) → t.through cut=true →
      ∃ e ∈ rs, Proper p e k t ⟨cut.day,cut.pos+1⟩ := by
  have close (t : Moment) :
      t.earlier ⟨cut.day,cut.pos+1⟩=t.through cut := Plural.Active.by_now t cut
  have z : p.suit.all (fun u => p.called.through u.2)=true ↔
      (∀ k t, p.suit=some (k,t) → p.called.through t=true) := by
    cases h : p.suit with
    | none => simp [Option.all]
    | some u => cases u;simp [Option.all]
  have l : joined p ⟨cut.day,cut.pos+1⟩ rs=true ↔
      ∀ k t, p.suit=some (k,t) → t.through cut=true → ∃ e ∈ rs, Proper p e k t ⟨cut.day,cut.pos+1⟩ := by
    cases h : p.suit with
    | none => simp [joined,h,Option.all]
    | some u =>
      obtain ⟨id,t⟩ := u
      cases w : t.through cut <;>
        simp [joined,h,Option.all,close,w,List.any_eq_true,good_iff]
  rw [←z,←l]
  simp only [observed]
  cases pay.through cut <;> cases p.suit.all (fun u => p.called.through u.2) <;>
    simp [informed,List.any_eq_true,good_iff]

end Dogma.Secondary.Warning
