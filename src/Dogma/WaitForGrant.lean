import Dogma.CompanyAppearance
import Dogma.LateCalendar



set_option autoImplicit false
namespace Dogma.Verification.Company.Hold
open Redress.Delay

inductive Step where | defer | ask (method : Method)
  deriving Repr, DecidableEq


def menu (g : Grant) (p : Presentation) (t : Moment) (xs : List Notice) : List Step :=
  if ordinary g p && p.managerSigned && currentFace g t && special p t (relevant g xs)
  then [.defer,.ask .fromPrincipal,.ask .sealed] else []

theorem allowed (g p t xs a) : a∈menu g p t xs ↔
    Scope g p ∧ p.managerSigned=true ∧ currentFace g t=true ∧
    Waiting p t (relevant g xs) ∧ (a=.defer ∨ a=.ask .fromPrincipal ∨ a=.ask .sealed) := by
  unfold menu
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true,ordinary_iff,Verification.wait_iff,and_assoc] at h
  · simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · apply iff_of_false (by simp)
    exact fun m => h ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1⟩

theorem ready (g p t xs) : wait g p t xs=true ↔
    Step.defer∈menu g p t xs ∧ p.ready=true := by
  simp only [wait_iff,allowed]
  simp [and_assoc,and_left_comm,and_comm]

theorem named (g p t xs) (byName : p.handedByPrincipal=true ∨ p.named∈p.agreementNames)
    (step) : step∉menu g p t xs := by
  intro u
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,_,no,missing,_⟩,_⟩ := (allowed ..).mp u
  rcases byName with h|h
  · simp [no] at h
  · exact missing h

def onlyIdentity (p : Presentation) :=
  identityOnly p && personKnown p

theorem identity (p) : onlyIdentity p=true ↔
    (p.handedByPrincipal=true ∨ p.named∈p.agreementNames) ∧
    p.identified=true ∧ p.person=p.named := by
  simp [onlyIdentity,identityOnly,known_iff,List.any_eq_true]

def visible (t : Moment) (xs : List Notice) :=
  xs.filter (fun a => a.entry.time.through t)

def compatible (g : Grant) (p : Presentation) (c : Calendar) (n : Nat)
    (t : Moment) (xs : List Notice) :=
  ordinary g p && p.time.through t && p.managerSigned && currentFace g t && personKnown p &&
    c.debt==p.bond && decide (n<c.debt.units) &&
    EventKeys.distinct (g.document :: (visible t xs).map fun a => a.entry.uid)



def evaluate (g p c n t xs) :=
  if compatible g p c n t xs then
    some (lateDebt c n t && !wait g p t (visible t xs)) else none

theorem calculated (g p c n t xs z) : evaluate g p c n t xs=some z ↔
    compatible g p c n t xs=true ∧ (z=true ↔
      lateDebt c n t=true ∧ ¬(Step.defer∈menu g p t (visible t xs) ∧ p.ready=true)) := by
  unfold evaluate
  rw [←ready]
  cases compatible g p c n t xs <;> cases lateDebt c n t <;>
    cases wait g p t (visible t xs) <;> cases z <;> decide

theorem noDelay (g p c n t xs z) (h : evaluate g p c n t xs=some z)
    (right : Step.defer∈menu g p t (visible t xs)) (can : p.ready=true) :
    c.debt=p.bond ∧ n<c.debt.units ∧ z=false := by
  obtain ⟨a,d⟩ := (calculated ..).mp h
  simp only [compatible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  exact ⟨a.1.1.2,a.1.2,Bool.eq_false_iff.mpr (fun k => (d.mp k).2 ⟨right,can⟩)⟩

end Dogma.Verification.Company.Hold
