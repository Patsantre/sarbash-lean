import Dogma.CommonFrame
set_option autoImplicit false
namespace Dogma.CommonFrame

structure Activity where
  actor : Person
  object : Object
  place : Nat

structure Watch where
  days : Timing.Window
  place : Nat
  throughDay : Nat
  complete : Bool
  acts : List (Item Activity)

def breaks (x : Demand) (w : Watch) (e : Item Activity) :=
  e.what.actor == x.against && e.what.object == x.object && e.what.place == w.place &&
  Timing.includes w.days e.time && decide (e.time.day ≤ w.throughDay)

def Violation (x : Demand) (w : Watch) :=
  ∃ e ∈ w.acts, e.what.actor=x.against ∧ e.what.object=x.object ∧ e.what.place=w.place ∧
  w.days.start ≤ e.time.day ∧ e.time.day ≤ w.days.last ∧ e.time.day ≤ w.throughDay

theorem breaches (x w) : w.acts.any (breaks x w)=true ↔ Violation x w := by
  simp [List.any_eq_true,breaks,Timing.includes,Violation,and_assoc]

def assess (x : Demand) (w : Watch) : Shop.State :=
  if w.acts.any (breaks x w) then .violation
  else if !w.complete then .incompleteData
  else if w.throughDay < w.days.start then .upcoming
  else if w.throughDay < w.days.last then .stillRunning
  else .completed

def Finding (x : Demand) (w : Watch) : Shop.State → Prop
  | .violation => Violation x w
  | .incompleteData => ¬Violation x w ∧ w.complete=false
  | .upcoming => ¬Violation x w ∧ w.complete=true ∧ w.throughDay<w.days.start
  | .stillRunning => ¬Violation x w ∧ w.complete=true ∧ w.days.start≤w.throughDay ∧ w.throughDay<w.days.last
  | .completed => ¬Violation x w ∧ w.complete=true ∧ w.days.start≤w.throughDay ∧ w.days.last≤w.throughDay

theorem observed (x w s) : assess x w=s ↔ Finding x w s := by
  cases s <;> simp only [assess,Finding,← breaches] <;>
    cases h : w.acts.any (breaks x w) <;> cases hc : w.complete <;>
    simp [h,hc] <;> repeat' first | split | simp_all | omega

def restraint (a : Relation) (x : Demand) (w : Watch) : Option Shop.State :=
  if describes a x && a.mode == .abstain && decide (w.days.start≤w.days.last) &&
      Trace.ordered w.acts then some (assess x w) else none

theorem negative (a x w s) : restraint a x w=some s ↔
    Describes a x ∧ a.mode=.abstain ∧ w.days.start≤w.days.last ∧
    Trace.Admissible w.acts ∧ Finding x w s := by
  unfold restraint
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true,describes_iff,beq_iff_eq,decide_eq_true_eq,Trace.ordered_iff,and_assoc] at h
  · simp [observed,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · refine iff_of_false (by decide) ?_
    rintro ⟨i,j,k,m,_⟩
    exact h ⟨i,j,k,m⟩

theorem independent (a g x w) : restraint (based a g) x w=restraint a x w := rfl

theorem notDelivery (a x w s) (h : restraint a x w=some s)
    (v places days e) : offer a x v places days e=false := by
  have c := ((negative ..).mp h).2.1
  cases k : offer a x v places days e
  · rfl
  · obtain ⟨_,_,_,_,_,_,_,g,_⟩ := (offered ..).mp k
    rw [c] at g
    contradiction

def store (t : Shop.Terms) : Relation :=
  ⟨⟨⟨⟨t.operator,[]⟩,⟨t.incumbent,[]⟩,.another⟩,t.key,t.deal,t.event,
     .agreement,.shop t.street t.kind,1⟩,.abstain⟩

def shopAct (e : Item Shop.Opening) : Item Activity :=
  ⟨e.uid,e.deal,e.time,⟨e.what.actor,.shop e.what.street e.what.kind,e.what.street⟩⟩

def district (r : Shop.Record) : Watch :=
  ⟨⟨r.terms.first,r.terms.last⟩,r.terms.street,r.throughDay,r.complete,r.openings.map shopAct⟩

theorem sameBreach (r : Shop.Record) :
    Violation (Shop.restraint r.terms).answer (district r) ↔ Shop.Infringement r := by
  constructor
  · rintro ⟨e,b,a,v,_,k,l,j⟩
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp b
    simp only [shopAct,Shop.restraint,Bond.answer,Object.shop.injEq] at v
    exact ⟨i,m,a,v.1,v.2,k,l,j⟩
  · rintro ⟨i,m,a,p,q,k,l,j⟩
    exact ⟨shopAct i,List.mem_map.mpr ⟨i,m,rfl⟩,a,Object.shop.injEq .. |>.mpr ⟨p,q⟩,p,k,l,j⟩

theorem sameObservation (r : Shop.Record) :
    assess (Shop.restraint r.terms).answer (district r)=Shop.assessment r := by
  apply (observed ..).mpr
  have k := (Shop.assessment_iff r (Shop.assessment r)).mp rfl
  cases h : Shop.assessment r <;> rw [h] at k <;>
    simp only [Finding,sameBreach] <;> exact k

end Dogma.CommonFrame
