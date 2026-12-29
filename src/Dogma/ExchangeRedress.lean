import Dogma.ExchangeAccount
import Dogma.FaultJudgment




set_option autoImplicit false
namespace Dogma.Redress.ExchangeFile.Recovery
open Exchange

def asOf (a : Case) (t : Moment) := {a with xs:=shown a t}

def missed (a : Case) (f : Fault.File) (x : Loss) (t : Moment) :=
  pair a.p && f.breach.debt==a.p.first && f.breach.kind==.missing &&
    a.due.earlier f.breach.event && f.breach.event.through t &&
    Trace.ordered (shown a t) && decide (0<a.p.first.units) &&
    volume a.p.first f.breach.event (shown a t)==0 && x.id != a.p.second.key

def Missed (a : Case) (f : Fault.File) (x : Loss) (t : Moment) :=
  Linked a.p ∧ f.breach.debt=a.p.first ∧ f.breach.kind=.missing ∧
  a.due.earlier f.breach.event=true ∧ f.breach.event.through t=true ∧
  Trace.Admissible (shown a t) ∧ 0<a.p.first.units ∧
  Received a.p.first f.breach.event (shown a t) 0 ∧ x.id≠a.p.second.key

theorem missed_iff (a f x t) : missed a f x t=true ↔ Missed a f x t := by
  simp [missed,Missed,pair_iff,Trace.ordered_iff,←received_iff,and_assoc]

def creditable (xs : List (Item Delivery)) (b : Bond) (x : Loss) :=
  xs.all fun e => !(e.deal==b.deal && e.what.forKey==b.key) ||
    (x.atTime.earlier e.time && b.direct e)

def AfterLoss (xs : List (Item Delivery)) (b : Bond) (x : Loss) :=
  ∀ e∈xs, e.deal=b.deal → e.what.forKey=b.key →
    x.atTime.earlier e.time=true ∧ Qualifies b e

theorem after_iff (xs b x) : creditable xs b x=true ↔ AfterLoss xs b x := by
  have neg (b : Bool) : (!b)=true ↔ ¬ b=true := by cases b <;> decide
  simp only [creditable,AfterLoss,List.all_eq_true,Bool.or_eq_true,neg,
    Bool.and_eq_true,beq_iff_eq,direct_iff]
  constructor
  · intro h e i a k
    exact (h e i).resolve_left (fun f => f ⟨a,k⟩)
  intro h e i
  by_cases k : e.deal=b.deal ∧ e.what.forKey=b.key
  · exact Or.inr (h e i k.1 k.2)
  exact Or.inl k

def status (a : Case) (f : Fault.File) (x : Loss) (t : Moment) :=
  if missed a f x t then some (Fault.resolve .business .text f t) else none

def compensation (a : Case) (f : Fault.File) (x : Loss) (t : Moment) := do
  if !missed a f x t then none else
  let b ← Fault.award .business .text f t x
  if creditable (shown a t) b x then
    some (b,balance b t (shown a t))
  else none

theorem claim (a f x t b r) :
    compensation a f x t=some (b,r) ↔
    Missed a f x t ∧ Fault.liable (Fault.resolve .business .text f t)=.yes ∧
    Interest f.breach t x ∧ x.id≠f.breach.debt.key ∧ newDuty f.breach x=b ∧
    AfterLoss (shown a t) b x ∧ ∃ n, Received b t (shown a t) n ∧ Balances b.units n r := by
  have iff' : compensation a f x t=some (b,r) ↔
      missed a f x t=true ∧ Fault.award .business .text f t x=some b ∧
      creditable (shown a t) b x=true ∧ balance b t (shown a t)=r := by
    cases w : missed a f x t <;> cases z : Fault.award .business .text f t x <;>
      simp [compensation,w,z,bind,Option.bind]
    constructor
    · rintro ⟨c,rfl,k⟩; exact ⟨rfl,c,k⟩
    · rintro ⟨rfl,c,k⟩; exact ⟨c,rfl,k⟩
  simp only [iff',missed_iff,Fault.attach,after_iff,balance_iff,and_assoc]

theorem residual (a f x t b r) (h : compensation a f x t=some (b,r)) :
    r.credited + r.openAmount=x.units ∧ b.debtor=a.p.first.debtor ∧
    b.creditor=a.p.first.creditor ∧ b.key≠a.p.first.key ∧ b.key≠a.p.second.key := by
  obtain ⟨m,_,_,k,rfl,_,_,_,z⟩ := (claim ..).mp h
  exact ⟨z.1,by rw [←m.2.1]; rfl,by rw [←m.2.1]; rfl,
    by rw [←m.2.1]; exact k,m.2.2.2.2.2.2.2.2⟩



def reason (u : Attachment) (a : Case) (f : Fault.File) (v : Choice) (t : Moment) :=
  f.breach.event.through v.declaration.time && effective (asOf a t) v t false &&
    (u==.both || v.action==.abandon)

def grounds (u a f x v t) :=
  (compensation a f x t).map fun p => (p.1,p.2,reason u a f v t)

theorem one (u a f x v t b r m) :
    grounds u a f x v t=some (b,r,m) ↔ compensation a f x t=some (b,r) ∧
      ((f.breach.event.through v.declaration.time=true ∧ effective (asOf a t) v t false=true ∧
        (u=.both ∨ v.action=.abandon)) ↔ m=true) := by
  have e : reason u a f v t=m ↔
      ((f.breach.event.through v.declaration.time=true ∧ effective (asOf a t) v t false=true ∧
        (u=.both ∨ v.action=.abandon)) ↔ m=true) := by
    rw [Bool.eq_iff_iff]; simp [reason,and_assoc]
  rw [←e]
  cases s : compensation a f x t with
  | none => simp [grounds,s]
  | some p => cases p; simp [grounds,s,Option.map,and_assoc]

theorem oneAmount (u w a f x v t) :
    (grounds u a f x v t).map (fun p => (p.1,p.2.1))=
    (grounds w a f x v t).map (fun p => (p.1,p.2.1)) := by
  cases h : compensation a f x t <;> simp [grounds,h]

end Dogma.Redress.ExchangeFile.Recovery
