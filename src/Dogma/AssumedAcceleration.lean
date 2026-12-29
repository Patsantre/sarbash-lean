import Dogma.AssumedBundle


set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Dogma.Assumption.ScopeOfRight
open Obligations.DebtAssumption
open Defence (Time)
abbrev Money := Claims Person Nat

def earlier (f : Defence.File) (q : Call) (w : Time) : Defence.File :=
  let n := (q.allowance.window f.debt.exercise.calendar w.day).last
  let ex := {f.debt.exercise with maturity:=.fixed ⟨n,n,Nat.le_refl _⟩,calendar:={}}
  {f with debt:={f.debt with exercise:=ex}}

def Scheduled (f : Defence.File) (rs : Catalog) (q : Call) (c u w : Time)
    (a : Money) (d : Decision) :=
  let r := f.agreement.ref
  rs.ref=r ∧ q.contract=r.contract ∧ q.debt=r.debt ∧ q.creditor=r.creditor ∧
    f.claims c u (fun _ => id)=.ok a ∧ a.mode.owesIncoming=true ∧ a.remaining≠0 ∧
    a.incomingMaturity=.notDue ∧ a.againstIncoming=none ∧
    q.sent.before f.debt.time=false ∧
    deliveryAt q.sent q.delivery q.proved c u=.ok (some w) ∧
    f.agreement.decide f.facts w u=.ok d

def triggered (q : Call) := ∃ m,q.trigger=some m ∧ q.sent.before m=false

theorem ground (q : Call) :
    q.trigger.any (fun m => !q.sent.before m)=true ↔ triggered q := by
  cases h : q.trigger <;> simp [h,triggered,Option.any]

def required (f : Defence.File) (rs : Catalog) (q : Call) (w : Time) (d : Decision) :=
  (q.recipient=f.agreement.ref.incoming ∧ d.mode.owesIncoming=true ∧
    ¬∃ e,Live rs (.acceleration q.clause) w e) ∨
  (q.recipient≠f.agreement.ref.incoming ∧ q.recipient=f.agreement.ref.original ∧
     d.mode=.originalOnly)

theorem presentation (f rs q c u w a d)
    (h : Scheduled f rs q c u w a d) (y : Duty) :
    f.incomingPrincipal rs (some q) c u (fun _ => id)=.ok (some y) ↔
    triggered q ∧ required f rs q w d ∧
      ∃ s,(earlier f q w).claims c u (fun _ => id)=.ok s ∧ s.againstIncoming=some y := by
  obtain ⟨r,k,z,b,j,l,m,n,_,ts,v,x⟩ := h
  have s := (scope rs (.acceleration q.clause) w u).1
  rw [r] at s
  simp only [required,←s,←ground]
  simp [Obligations.DebtAssumption.File.incomingPrincipal,bind,Except.bind,pure,Except.pure,
    r,k,z,b,j,l,m,n,ts,v,x]
  dsimp only [earlier]
  cases g : q.trigger.any (fun m => !q.sent.before m) <;> simp [g]
  by_cases i : q.recipient=f.agreement.ref.incoming
  · cases p : d.mode.owesIncoming <;>
      cases q1 : rs.includes f.agreement.ref (.acceleration q.clause) w u <;>
        simp [i,p,q1]
    all_goals (repeat' first | split | contradiction) <;> simp_all
  by_cases t : q.recipient=f.agreement.ref.original <;>
    by_cases o : d.mode=.originalOnly <;> simp [i,t,o]
  all_goals (repeat' first | split | contradiction) <;> simp_all
end Dogma.Assumption.ScopeOfRight
