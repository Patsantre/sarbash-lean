import Dogma.AssumedScopeLimit
set_option autoImplicit false
namespace Dogma.Assumption.ScopeOfRight
open Obligations.DebtAssumption
open Defence (Time)
abbrev Side := SideDuty Key Person Nat
abbrev Duty := Obligations.Obligation Person Nat

def OnFile (f : Defence.File) (s : Side) :=
  s.contract=f.agreement.ref.contract ∧ s.debt=f.agreement.ref.debt ∧
    s.duty.debtor=f.agreement.ref.original ∧ s.duty.creditor=f.agreement.ref.creditor

def changed (f : Defence.File) (s : Side) :=
  {s.duty with debtor:=f.agreement.ref.incoming}

theorem duty (f : Defence.File) (s : Side) (rs : Catalog) (c u : Time)
    (z : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime c u=.ok (z,d)) (ref : rs.ref=f.agreement.ref) (src : OnFile f s) :
    f.incomingAct rs s c u =
      if d.mode.owesIncoming && !c.before s.due && !s.performed.any (fun t => !c.before t) then
        (rs.includes rs.ref (.act s.id) c u).map (fun b => if b then some (changed f s) else none)
      else .ok none := by
  obtain ⟨a,b,g,h⟩ := src
  cases m : d.mode.owesIncoming <;>
   cases l : c.before s.due <;> cases j : s.performed.any (fun t => !c.before t) <;>
    simp [Obligations.DebtAssumption.File.incomingAct,Agreement.duties,ok,ref,a,b,g,h,
      m,l,j,changed,bind,Except.bind,pure,Except.pure]
  all_goals cases rs.includes f.agreement.ref (.act s.id) c u <;> rfl

theorem proper (f : Defence.File) (s : Side) (rs : Catalog) (c u : Time)
    (z : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime c u=.ok (z,d)) (ref : rs.ref=f.agreement.ref) (src : OnFile f s)
    (y : Duty) :
    f.incomingAct rs s c u=.ok (some y) ↔
      d.mode.owesIncoming=true ∧ c.before s.due=false ∧
      (∀ t,s.performed=some t → c.before t=true) ∧
      (∀ e∈rs.excluded,e.right=.act s.id → c.before e.effective=true) ∧
      changed f s=y := by
  rw [duty f s rs c u z d ok ref src,←includes_iff]
  cases w : rs.includes rs.ref (.act s.id) c u with
  | error => simp;split <;> simp [Except.map]
  | ok b =>
    cases b <;> cases s.performed <;> simp [Option.any,Except.map,and_assoc]
    all_goals split <;> simp_all [and_assoc]

theorem fixed (f : Defence.File) (s : Side) (x y : Catalog) (c u : Time)
    (z : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime c u=.ok (z,d))
    (ref : x.ref=f.agreement.ref) (rf : y.ref=f.agreement.ref) (src : OnFile f s)
    (same : Same x y (.act s.id)) :
    f.incomingAct x s c u=f.incomingAct y s c u := by
  rw [duty f s x c u z d ok ref src,duty f s y c u z d ok rf src,localDecision x y _ c u same]
end Dogma.Assumption.ScopeOfRight
