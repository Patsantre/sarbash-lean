import Dogma.LateTheft
import Dogma.DelayClaim


set_option autoImplicit false
namespace Dogma.Impediment.Delay.Theft
open Redress.Delay
open Redress.Delay.Edge (entries mark first)
abbrev File := Redress.Fault.File

def span (c : Calendar) (e : Loss) :=
  continuous .exclusion (entries c) 0 (mark c.due true) (mark e.when)

theorem across (c e) : span c e=true ↔ c.due.earlier e.when=true ∧
    ∀ m, (mark c.due true).through m=true → m.earlier (mark e.when)=true →
      lateDebt (entries c) 0 m=true := by
  rw [span,throughout,Edge.earlier]

theorem initial (c e) (ok : span c e=true) : first c ⟨0,1⟩ e.when=true := by
  obtain ⟨l,w⟩ := (across ..).mp ok
  have atStart := w (mark c.due true) (by simp [Moment.through_iff]) (by rw [Edge.earlier];exact l)
  have s := (Edge.state ..).mp atStart
  have h := s.1
  simp [openAt] at h
  rw [Edge.first_iff]
  refine ⟨l,by decide,h.1,?_⟩
  intro n _ hn
  have : n=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
  subst n
  exact ⟨s.1,s.2.2⟩

def interrupted (c : Calendar) (e : Loss) :=
  !paused c 0 e.when && !span c e &&
    Interval.available (entries c) 0 (mark c.due true) (mark e.when)

theorem resumption (c e) : interrupted c e=true ↔
    paused c 0 e.when=false ∧ span c e=false ∧
    ∃ w, (mark c.due true).through w=true ∧ w.earlier (mark e.when)=true ∧
      ∀ m, w.through m=true → m.earlier (mark e.when)=true →
        lateDebt (entries c) 0 m=true := by
  simp [interrupted,Interval.complete,and_assoc]

def earlier (c : Calendar) (e : Loss) := first c ⟨0,1⟩ e.when
def shiftsHere (u : Onset) (c : Calendar) (e : Loss) (f : File) (t : Moment) :=
  span c e && !paused c 0 e.when && (u==Onset.late || statusAt f t==Evidence.yes)

theorem switch (u c e f t) : shiftsHere u c e f t=true ↔
    earlier c e=true ∧ span c e=true ∧ paused c 0 e.when=false ∧
    (u=.late ∨ statusAt f t=.yes) := by
  simp [shiftsHere,and_assoc]
  exact fun h _ _ => initial _ _ h

theorem changeClock (u c e f t) (ok : e.occurred=true) (b : f.breach.debt=c.debt)
    (k : f.breach.kind=.missing) (ne : c.debt.debtor≠c.debt.creditor)
    (d : e.b=c.debt) (whenSeen : e.when.through t=true) (g : blocked e.routes=true) :
    shiftsHere u c e f t=true ↔
      fromDelay {e with when:=mark e.when} 0 true .late (entries c)
        {f with breach:={f.breach with event:=mark c.due true}} (mark t)=true ∧
      (u=.late ∨ statusAt f t=.yes) := by
  rw [allTime]
  simp only [shiftsHere,span,throughout,Edge.earlier,Edge.through,Edge.rests]
  change _ ↔ (_ ∧ c.debt=_ ∧ _ ∧ c.debt.debtor≠c.debt.creditor ∧
    e.b=c.debt ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
  simp [ok,b,k,ne,d,whenSeen,g,throughout,Edge.earlier,and_assoc,and_comm,and_left_comm]

end Dogma.Impediment.Delay.Theft
