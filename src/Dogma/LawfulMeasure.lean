import Dogma.ExchangeRedress
import Dogma.SuspensionStatus




set_option autoImplicit false
namespace Dogma.Redress.ExchangeFile.Recovery
open Exchange

structure Reverse where
  action : Choice
  subject : Bond
  loss : Loss
  deriving Repr, DecidableEq

def fits (a : Case) (v : Choice) (t : Moment) (q : Reverse) :=
  let x := q.loss
  q.action==v && q.subject==a.p.second && x.id != a.p.first.key && x.id != a.p.second.key &&
    v.declaration.time.through x.atTime && x.atTime.through t &&
    x.deal==q.subject.deal && x.obligation==q.subject.key &&
    x.victim==q.subject.creditor && x.responsibleFor==q.subject.debtor &&
    x.linked && decide (0<x.units)

def Direct (a : Case) (v : Choice) (t : Moment) (q : Reverse) :=
  let x := q.loss
  q.action=v ∧ q.subject=a.p.second ∧ x.id≠a.p.first.key ∧ x.id≠a.p.second.key ∧
    v.declaration.time.through x.atTime=true ∧ x.atTime.through t=true ∧
    x.deal=q.subject.deal ∧ x.obligation=q.subject.key ∧
    x.victim=q.subject.creditor ∧ x.responsibleFor=q.subject.debtor ∧
    x.linked=true ∧ 0<x.units

theorem exactAct (a v t q) : fits a v t q=true ↔ Direct a v t q := by
  simp [fits,Direct,and_assoc]

def classify (a : Case) (v : Choice) (t : Moment) (risk : Bool) (q : Reverse) :=
  if effective (asOf a t) v t risk && fits a v t q then
    some (Incident.mk a.p.second v.declaration.time .none)
  else none

theorem covered (a v t risk q i) :
    classify a v t risk q=some i ↔
    effective (asOf a t) v t risk=true ∧ Direct a v t q ∧
    i=⟨a.p.second,v.declaration.time,.none⟩ := by
  unfold classify
  split
  · next h =>
    rw [Bool.and_eq_true,exactAct] at h
    simp [h.1,h.2,eq_comm]
  · next h =>
    rw [Bool.and_eq_true,exactAct] at h
    exact iff_of_false (by simp) (fun x => h ⟨x.1,x.2.1⟩)

theorem shielded (a v t risk q i) (p : classify a v t risk q=some i) :
    shield (asOf a t) v t risk q.action.declaration.uid q.loss.responsibleFor q.loss.victim=true ∧
    (∀ basis, consequence i t q.loss basis=none) ∧
    ∀ basis xs, demand i t q.loss basis xs=none := by
  obtain ⟨ok,⟨g,b,_,_,_,_,_,_,w,z,_⟩,rfl⟩ := (covered ..).mp p
  refine ⟨(shield_iff ..).mpr ⟨ok,by rw [g],by rw [z,b];rfl,by rw [w,b];rfl⟩,?_,?_⟩
  · intro basis; simp [consequence,relevant]
  · intro basis xs; simp [demand,consequence,relevant]




def bothWays (u : Attachment) (a : Case) (f : Fault.File) (x : Loss)
    (v : Choice) (q : Reverse) (t : Moment) := do
  if !f.breach.event.through v.declaration.time || x.id==q.loss.id then none else
  let i ← classify a v t false q
  let z ← grounds u a f x v t
  some (z,consequence i t q.loss true)

theorem relation (u a f x v q t b r m reverse) :
    bothWays u a f x v q t=some ((b,r,m),reverse) ↔
      f.breach.event.through v.declaration.time=true ∧ x.id≠q.loss.id ∧
      effective (asOf a t) v t false=true ∧ Direct a v t q ∧ compensation a f x t=some (b,r) ∧
      ((u=.both ∨ v.action=.abandon) ↔ m=true) ∧ reverse=none := by
  by_cases g : f.breach.event.through v.declaration.time=true ∧ x.id≠q.loss.id
  · cases j : classify a v t false q with
    | none =>
      have no : ¬(effective (asOf a t) v t false=true ∧ Direct a v t q) :=
        fun x => by
          have h := (covered _ _ _ _ _ ⟨a.p.second,v.declaration.time,.none⟩).mpr ⟨x.1,x.2,rfl⟩
          rw [j] at h; contradiction
      simp only [bothWays,g.1,decide_eq_true_eq,Bool.not_true,Bool.false_or,
        show (x.id==q.loss.id)=false from by simp [g.2],Bool.false_eq_true,if_false,j]
      exact iff_of_false (by simp) (fun h => no ⟨h.2.2.1,h.2.2.2.1⟩)
    | some i =>
      have ok := (covered ..).mp j
      have free := (shielded _ _ _ _ _ _ j).2.1 true
      have same : bothWays u a f x v q t=some ((b,r,m),reverse) ↔
          grounds u a f x v t=some (b,r,m) ∧ reverse=none := by
        cases h : grounds u a f x v t <;>
          simp [bothWays,g.1,g.2,j,h,free,bind,Option.bind]
        intro _; exact eq_comm
      rw [same,one]
      simp [g.1,g.2,ok.1,ok.2.1,and_assoc]
  · have bad : (!f.breach.event.through v.declaration.time || x.id==q.loss.id)=true := by
      cases r : f.breach.event.through v.declaration.time <;> simp_all
    simp only [bothWays,bad,if_true]
    exact iff_of_false (by simp) (fun h => g ⟨h.1,h.2.1⟩)

end Dogma.Redress.ExchangeFile.Recovery
