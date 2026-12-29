import Dogma.TreasuryResidual




set_option autoImplicit false
set_option maxHeartbeats 8500000
namespace Dogma.Edict.Treasury.Refusal
open Redress.Delay (Onset openAt)

structure Entry where
  record : Claim
  delay : Redress.Fault.File
  chance : Bool
  pathsKnown : Evidence
  historyKnown : Evidence

def caseOf (e : Entry) (t : Moment) : Risk.Case :=
  let a := e.record
  let f := a.caseFile
  ⟨orderOf a,f.ways,f.motives,calendar f.debt f.due (positions a t),a.index,e.delay,t,e.chance⟩

def usable (e : Entry) (t : Moment) :=
  let a := e.record
  e.pathsKnown==Evidence.yes && e.historyKnown==Evidence.yes &&
  a.caseFile.debt==e.delay.breach.debt && history a t &&
  Revival.lifted (orderOf a) (endOf a) t &&
  reaches .inForce a.caseFile.debt (orderOf a) a.caseFile.ways (orderOf a).starts

def review (e : Entry) (t : Moment) (u : Onset) (v : Risk.Reading) :=
  let a := e.record
  if usable e t then
    some (decided a t t,Revival.content a.caseFile (decided a t t),
      Revival.eligible a.interval a.caseFile t t,Residual.subject a t,Risk.result v u (caseOf e t))
  else none

theorem refused (e t u v c h l r) (q : review e t u v=some (.refused,c,h,l,r)) :
    c=none ∧ h=true ∧ e.record.revival=.each ∧
    (∃ x ∈ e.record.caseFile.refusals, Revival.Valid e.record.interval e.record.caseFile.events t t x) ∧
    Risk.barrier (caseOf e t)=.ceased ∧
    (r=true ↔ v=.extend405 ∧ Risk.transfer u (caseOf e t)=true) := by
  cases a : usable e t <;> simp [review,a] at q
  obtain ⟨p,rfl,rfl,rfl,rfl⟩ := q
  let f := e.record.caseFile
  have j : Revival.before f t=.ceased ∧ e.record.revival=.each ∧ Revival.eligible e.record.interval f t t=true := by
    change Revival.result e.record.revival e.record.interval f t t=.refused at p
    have h : Revival.before f t=.unaffected ∨ Revival.before f t=.retained ∨ Revival.before f t=.ceased := by
      unfold Revival.before ongoing
      split
      · exact .inl rfl
      split
      · exact .inr (.inl rfl)
      exact .inr (.inr rfl)
    rcases h with b|b|b <;> simp [Revival.result,b,Revival.follow] at p
    · split at p <;> contradiction
    cases n : e.record.revival <;> cases z : Revival.eligible e.record.interval f t t <;>
      cases w : Revival.exclude f.terms f.nature <;>
      cases k : Revival.lifted f.events.g f.events.liftedBy t <;>
      simp [Revival.verdict,Revival.allow,b,k,n,z,w] at p ⊢
  have u1 := (Revival.ceased _ _).mp j.1
  simp only [usable,Bool.and_eq_true,and_assoc] at a
  obtain ⟨_,_,_,m,g,b⟩ := a
  have s : Risk.barrier (caseOf e t)=.ceased :=
    (external ..).mpr ⟨(reach ..).mp b,u1.2⟩
  have y : Risk.affected (caseOf e t)=true := by
    simp only [history,Bool.and_eq_true] at m
    have p1 := (Revival.lifting ..).mp g
    have t1 : (orderOf e.record).starts.through t=true := by
      have p2 := p1.2.1
      have p3 := p1.2.2.1
      simp only [Moment.through_iff,Moment.before_iff] at p2 p3 ⊢
      omega
    exact (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨m.1.2,t1⟩,m.2⟩
  exact ⟨by rw [p];rfl,j.2.2,j.2.1,(Revival.addressed ..).mp j.2.2,s,
    by simp [Risk.liability,s,y]⟩

theorem subject (e t u v c h xs r) (q : review e t u v=some (.refused,c,h,some xs,r))
    (x : Revival.Refusal) (k : Residual.notices e.record t=[x]) (i : Nat) :
    i ∈ xs ↔ i ∈ (orderOf e.record).scope.members ∧
    openAt (calendar e.record.caseFile.debt e.record.caseFile.due (positions e.record t)) i x.received=true := by
  cases a : usable e t <;> simp [review,a] at q
  have o := q.2.2.2.1
  have z := o
  simp [Residual.subject,k,guard,q.1] at z
  simpa [o] using Residual.exactUnits _ _ _ k z.1.1 q.1 z.1.2 i



def riskProof (e : Entry) (t : Moment) (v : Risk.Reading) : Option Evidence := do
  let (f,_,_,_,x) ← review e t .late v
  if f=.refused then
    some (if x then Redress.Fault.liable (Redress.Fault.resolve .business .text e.delay t) else .no)
  else none

theorem responsible (e t v c h l r) (q : review e t .liable v=some (.refused,c,h,l,r)) :
    riskProof e t v=some .yes ↔ r=true := by
  have j := (refused _ _ _ _ _ _ _ _ q).2.2.2.2.2
  have l0 : Risk.transfer .liable (caseOf e t)=true ↔
      Risk.transfer .late (caseOf e t)=true ∧
      Redress.Fault.liable (Redress.Fault.resolve .business .text e.delay t)=.yes := by
    simp only [Risk.transfer,Redress.Delay.shifts]
    constructor
    · rintro ⟨a,b,d,i,g,k,n,o,z,h1⟩
      exact ⟨⟨a,b,d,i,g,k,n,o,z,.inl trivial⟩,(h1.resolve_left (by decide)).2⟩
    rintro ⟨⟨a,b,d,i,g,k,n,o,z,_⟩,h1⟩
    exact ⟨a,b,d,i,g,k,n,o,z,.inr ⟨z.2 _ (by simp [Moment.through]) z.1,h1⟩⟩
  have p : review e t .late v=some (.refused,c,h,l,Risk.result v .late (caseOf e t)) := by
    cases a : usable e t <;> simp [review,a] at q ⊢
    exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1⟩
  have u := (refused _ _ _ _ _ _ _ _ p).2.2.2.2.2
  rw [j,l0,← and_assoc,← u]
  cases m : Risk.result v .late (caseOf e t) <;> simp [riskProof,p,m,bind]
end Dogma.Edict.Treasury.Refusal
