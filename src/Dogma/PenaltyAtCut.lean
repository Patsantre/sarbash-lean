import Dogma.PenaltyOrigin



set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Advance.AtCut
open Obligations.Penalty (Selected)
open Source (key Due ruleAt)
def seen (p : Page) : Founding → Bool
  | .statute _ u => u.through p.asOf
  | .consent d c => d.time.through p.asOf && c.time.through p.asOf
  | .missing _ => false
def Seen (p : Page) : Founding → Prop
  | .statute _ u => u.through p.asOf=true
  | .consent d c => d.time.through p.asOf=true ∧ c.time.through p.asOf=true
  | .missing _ => False
theorem seen_iff (p w) : seen p w=true ↔ Seen p w := by
  cases w <;> simp [seen,Seen]

def priorText (v : View) (p : Page) (w : Founding) (g : Trigger) : Option Selected :=
  if seen p w && history v p w && (key p).debtor != (key p).creditor then
    match ruleAt p g (basis w) with
    | .chosen s => some s
    | _ => none
  else none

theorem rule (v p w g s) : priorText v p w g=some s ↔
    Seen p w ∧ established p w ∧ (v=.madeBefore ∨ p.papers.active.earlier (event p)=true) ∧
    (key p).debtor≠(key p).creditor ∧ ruleAt p g (basis w)=.chosen s := by
  cases h : ruleAt p g (basis w) <;>
    simp [priorText,h,seen_iff,history_iff,and_assoc]

def inTerm (p : Page) (u : Moment) :=
  p.papers.active.through u && p.papers.untilDay.all (fun e => u.earlier e)
def forecast (v : View) (p : Page) (w : Founding) (g : Trigger) :=
  if inTerm p (event p) then priorText v p w g else none
theorem predicted (v p w g s) : forecast v p w g=some s ↔
    p.papers.active.through (event p)=true ∧
    (∀ d, p.papers.untilDay=some d → (event p).earlier d=true) ∧ priorText v p w g=some s := by
  have lemma1 (u : Bool) (z : Option Selected) : (if u then z else none)=some s ↔ u=true ∧ z=some s := by
    cases u <;> simp
  rw [forecast,lemma1]
  cases q : p.papers.untilDay <;> simp [inTerm,q,Option.all,and_assoc]

theorem visible (p w) (a : established p w) (u : (event p).through p.asOf=true) :
    Seen p w := by
  have step (t : Moment) (h : t.earlier (event p)=true) : t.through p.asOf=true := by
    simp only [Moment.before_iff,Moment.through_iff] at h u ⊢
    omega
  cases w with
  | missing => contradiction
  | statute _ _ => exact step _ a.2
  | consent _ _ => exact ⟨step _ a.2.2.2.2.2.1,step _ a.2.2.2.2.2.2⟩

theorem covered (p w z) (h : Due p (basis w) z) :
    (event p).through p.asOf=true ∧ inTerm p (event p)=true := by
  obtain ⟨g,_,_,_,d,_⟩ := h
  have m := (Bool.and_eq_true ..).mp d.2.1
  refine ⟨m.2,(Bool.and_eq_true ..).mpr ⟨m.1,?_⟩⟩
  have a : ∀ u, p.papers.untilDay=some u → (event p).earlier u=true := d.2.2.1
  cases q : p.papers.untilDay with
  | none => rfl
  | some u => exact a u q

def claim (v : View) (p : Page) (w : Founding) :=
  if seen p w then select v p w else none
theorem previous (v p w) : claim v p w=select v p w := by
  cases h : select v p w with
  | none => simp [claim,h]
  | some z =>
    obtain ⟨a,_,d⟩ := (choice ..).mp h
    have e := (seen_iff ..).mpr (visible p w a (covered p w z d).1)
    simp [claim,h,e]
theorem consequence (v p w z) : claim v p w=some z ↔
    Due p (basis w) z ∧ ∃ g, observed p.incident.late p.incident.file.breach.kind=some g ∧
      forecast v p w g=some z := by
  rw [previous,choice]
  constructor
  · rintro ⟨e,t,d⟩
    have u := covered p w z d
    refine ⟨d,?_⟩
    obtain ⟨g,h,k,c,_⟩ := d
    refine ⟨g,h,?_⟩
    simp only [forecast,u.2,if_true]
    exact (rule ..).mpr ⟨visible p w e u.1,e,t,c,k⟩
  · rintro ⟨d,g,_,q⟩
    have a := (rule ..).mp ((predicted ..).mp q).2.2
    exact ⟨a.2.1,a.2.2.1,d⟩
end Dogma.Forfeit.Law.File.Advance.AtCut
