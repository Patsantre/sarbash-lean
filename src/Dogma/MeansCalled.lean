import Dogma.SecondDemand
import Dogma.DemandTime
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Called
open Offset





inductive Wait where | firstReply | afterTerm
  deriving DecidableEq
structure Calendar where
  wait : Wait
  loan : Bool := false
  other : Option (DemandTime.Source × Nat) := none

def contract (w : Calendar) (a : Docket) : DemandTime.Terms :=
  ⟨⟨.contract,if a.facts.principal.term=.missing then .unscheduled else .demand,none⟩,
    w.loan,w.other,none⟩
def letter (a : Docket) : Item DemandTime.Call :=
  let r := a.history.request
  ⟨r.uid,r.deal,r.time,⟨r.what.key,r.what.creditor,r.what.debtor,some r.time⟩⟩

def fixed (a : Docket) :=
  match a.facts.principal.term with
  | .on _ => true
  | _ => false

def elapsed (w : Calendar) (a : Docket) (t : Moment) :=
  fixed a || decide (w.wait=.firstReply) ||
    (DemandTime.deadlines a.facts.principal.b .receipt (contract w a) t [letter a]).any
      (fun k => decide (k<t.day))

def Reached (w : Calendar) (a : Docket) (t : Moment) :=
  (∃ d, a.facts.principal.term=.on d) ∨ w.wait=.firstReply ∨
  ∃ u, DemandTime.Begun a.facts.principal.b .receipt (contract w a) t [letter a] u ∧
    u.day+DemandTime.grace (contract w a)<t.day

theorem elapsed_iff (w a t) : elapsed w a t=true ↔ Reached w a t := by
  have pre : fixed a=true ↔ ∃ d, a.facts.principal.term=.on d := by
    cases h : a.facts.principal.term <;> simp [fixed,h]
  simp only [elapsed,Bool.or_eq_true,decide_eq_true_eq,pre,List.any_eq_true,
    DemandTime.deadlines_iff,Reached,or_assoc]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨_,⟨u,j,rfl⟩,h⟩
    exact ⟨u,j,h⟩
  · rintro ⟨u,k,h⟩
    exact ⟨_,⟨u,k,rfl⟩,h⟩




def checklist (a : Docket) :=
  if fixed a then a else
  {a with facts:={a.facts with principal:={a.facts.principal with term:=.on a.facts.birth}}}

theorem mainDebt (a) : (checklist a).facts.principal.b=a.facts.principal.b ∧
    (checklist a).facts.opposite=a.facts.opposite ∧
    (checklist a).relation=a.relation ∧ (checklist a).history=a.history := by
  unfold checklist
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

def pre (w : Calendar) (a : Docket) (t : Moment) :=
  (hear (checklist a) t).map fun n => if elapsed w a t then n else 0

def Admission (w : Calendar) (a : Docket) (t : Moment) (n : Nat) :=
  ∃ m, HearingAt (checklist a) t m ∧
    ((Reached w a t ∧ n=m) ∨ (¬Reached w a t ∧ n=0))

theorem pre_iff (w a t n) : pre w a t=some n ↔ Admission w a t n := by
  simp only [pre,Option.map_eq_some',hear_iff,Admission,←elapsed_iff]
  cases elapsed w a t <;> simp [eq_comm]

theorem amountBound {w a t n} (h : Admission w a t n) :
    n≤a.facts.principal.b.units ∧ a.facts.opposite.b.key≠a.facts.principal.b.key := by
  obtain ⟨m,b,u⟩ := h
  have j := eligible _ _ _ b
  rw [(mainDebt a).1,(mainDebt a).2.1] at j
  exact ⟨(u.elim (fun z => z.2.symm ▸ j.1) (fun z => z.2.symm ▸ Nat.zero_le _)),j.2⟩

theorem fixedCase (w a t) (h : fixed a=true) : pre w a t=hear a t := by
  cases k : hear a t <;> simp [pre,checklist,elapsed,h,k]

theorem onTime {w a t n} (h : Admission w a t n) (pos : 0<n) :
    Reached w a t ∧ a.history.request.time.earlier t=true := by
  obtain ⟨_,z,k⟩ := h
  obtain ⟨d,_,_,_,_,_,_,_,_,_,_,u,_⟩ := z
  have y := ((addressed_iff ..).mp u).2.2.2.2.2.2.2.1
  have e := (mainDebt a).2.2.2
  rw [e] at y
  exact ⟨(k.resolve_right (fun u => (Nat.ne_of_gt pos) u.2)).1,y⟩

end Dogma.Secondary.Means.Instant.Called
