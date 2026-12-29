import Dogma.ImpedimentJoin
import Dogma.LateAccident
import Dogma.ResumeDelay


set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Impediment.Delay
open Redress.Delay

def stopped (c : Calendar) (e : Loss) :=
  {c with stops:=(⟨0,c.debt.units⟩,e.when)::c.stops}

theorem noFurther (c e i m) : lateDebt (stopped c e) i m=true ↔
    m.earlier e.when=true ∧ lateDebt c i m=true := by
  simp only [lateDebt,late,stopped,openAt,Part.covers,List.all_cons,
    paused,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,Nat.zero_le,Bool.true_and]
  by_cases k : i<c.debt.units <;> simp [k,and_assoc,and_left_comm,and_comm]

theorem affected (c e p u) :
    covers (stopped c e) p u=true ↔ u.earlier e.when=true ∧ covers c p u=true := by
  rw [allParts,allParts]
  simp only [noFurther]
  constructor
  · rintro ⟨lo,hi,g⟩
    exact ⟨(g _ (Nat.le_refl _) lo).1,lo,hi,fun i l r => (g i l r).2⟩
  · rintro ⟨h,lo,hi,g⟩
    exact ⟨lo,hi,fun i l r => ⟨h,g i l r⟩⟩

theorem earlierOnly (c e p f t l b) :
    delayLoss (stopped c e) p f t l=some b ↔
      f.breach.event.earlier e.when=true ∧ delayLoss c p f t l=some b := by
  rw [delay_iff,delay_iff,affected]
  simp [stopped,and_assoc,and_left_comm,and_comm]

def statusAt (f : Redress.Fault.File) (t : Moment) :=
  Redress.Fault.liable (Redress.Fault.resolve .business .text f t)




def another (e : Loss) (c : Calendar) (f : Redress.Fault.File) :=
  !paused c 0 e.when && Interval.available c 0 f.breach.event e.when



def riskAt (u : Onset) (e : Loss) (c : Calendar) (f : Redress.Fault.File) (t : Moment) : Evidence :=
  if fromDelay e 0 true .late c f t then
    if u=.late then .yes else statusAt f t
  else if another e c f then .unknown else .no

theorem shiftKnown (u e c f t) : riskAt u e c f t=.yes ↔
    fromDelay e 0 true u c f t=true := by
  have eq : fromDelay e 0 true .liable c f t=true ↔
      fromDelay e 0 true .late c f t=true ∧ statusAt f t=.yes := by
    rw [allTime,allTime]
    constructor
    · rintro ⟨a,b,i,d,j,k,o,q,x,y,z⟩
      exact ⟨⟨a,b,i,d,j,k,o,q,x,y,Or.inl rfl⟩,(z.resolve_left (by decide)).2⟩
    · rintro ⟨⟨a,b,i,d,j,k,o,q,x,y,_⟩,g⟩
      exact ⟨a,b,i,d,j,k,o,q,x,y,.inr ⟨y.2 _ (by simp [Moment.through_iff]) y.1,g⟩⟩
  cases u
  · rw [eq]
    cases h : fromDelay e 0 true .late c f t <;> cases k : another e c f <;> simp [riskAt,h,k]
  · cases h : fromDelay e 0 true .late c f t <;> cases k : another e c f <;> simp [riskAt,h,k]

def known (s : Evidence) := s==.yes || s==.no
def readyForDecision (u e c f t) (l : Redress.Loss) :=
  known (riskAt u e c f t) &&
  (!(covers (stopped c e) ⟨0,1⟩ f.breach.event && Redress.relevant f.breach t l) ||
      known (statusAt f t))




def recordOf (r : Reading) (u : Onset) (a : Origin) (e : Loss) (c : Calendar)
    (f : Redress.Fault.File) (t : Moment) (l : Redress.Loss) := do
  if !(readyForDecision u e c f t l && a.b==c.debt && c.debt==f.breach.debt && a.formed.through c.due &&
       c.debt.debtor != c.debt.creditor && c.debt.units==1 && !blocked a.initial &&
       later a e t && openAt c 0 e.when && f.breach.kind==Redress.Breach.missing) then none else
    let took := fromDelay e 0 true u c f t
    let result ← decideAt r a e t ⟨took,false,false⟩
    let timing := delayLoss (stopped c e) ⟨0,1⟩ f t l
    let accident := award .independent u c f t (casualty e 0 true) l
    return (result,took,timing.isSome,accident.isSome,overlapCost timing.isSome accident.isSome l.units)

theorem determined (r u a e c f t l z) (h : recordOf r u a e c f t l=some z) :
    known (riskAt u e c f t)=true ∧
    (covers (stopped c e) ⟨0,1⟩ f.breach.event=true → Redress.relevant f.breach t l=true →
       known (statusAt f t)=true) := by
  unfold recordOf at h
  split at h
  · contradiction
  · rename_i ok
    simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true] at ok
    have g := ok.1.1.1.1.1.1.1.1.1
    rw [readyForDecision,Bool.and_eq_true] at g
    refine ⟨g.1,fun x y => ?_⟩
    simpa [x,y] using g.2

theorem before (e : Loss) (c) (f : Redress.Fault.File) (t u l) (p : e.when.through f.breach.event=true) :
    fromDelay e 0 true u c f t=false ∧
    delayLoss (stopped c e) ⟨0,1⟩ f t l=none ∧
    award .independent u c f t (casualty e 0 true) l=none := by
  have no : f.breach.event.earlier e.when≠true := by
    rw [Moment.through_iff] at p
    intro q;rw [Moment.before_iff] at q;omega
  constructor
  · rw [←Bool.not_eq_true,allTime]
    rintro ⟨_,_,_,_,_,_,_,_,_,⟨h,_⟩,_⟩
    exact no h
  constructor
  · cases g : delayLoss (stopped c e) ⟨0,1⟩ f t l with
    | none => rfl
    | some b => exact (no ((earlierOnly ..).mp g).1).elim
  · cases g : award .independent u c f t (casualty e 0 true) l with
    | none => rfl
    | some b =>
      obtain ⟨_,k,_⟩ := (loss_iff ..).mp g
      obtain ⟨_,_,_,_,_,_,_,_,⟨h,_⟩,_⟩ := (shifts ..).mp k
      exact (no h).elim

theorem reverse (r u a) (e : Loss) (c) (f : Redress.Fault.File) (t l z) (h : e.when.through f.breach.event=true)
    (g : recordOf r u a e c f t l=some z) :
    z=(.ended,false,false,false,0) := by
  have w := before e c f t u l h
  simp only [recordOf,bind,Option.bind,pure] at g
  split at g
  · contradiction
  · rename_i valid
    simp only [Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨_,ok⟩,later0⟩,_⟩,_⟩ := valid
    have j := (afterwards ..).mp later0
    have start : a.formed.through t=true := by
      have p := j.2.2.1
      have q := j.2.2.2.1
      rw [Moment.before_iff] at p
      rw [Moment.through_iff] at q ⊢
      omega
    have endNow : decideAt r a e t ⟨false,false,false⟩=some .ended :=
      (ended ..).mpr ⟨⟨start,ok⟩,j,.inr ⟨rfl,rfl⟩⟩
    simp only [w.1,endNow,w.2.1,w.2.2] at g
    exact (Option.some.inj g).symm
end Dogma.Impediment.Delay
