import Dogma.FaultIntent


set_option autoImplicit false
namespace Dogma.Redress.Fault.Intent.Agreement
open Guarantee.Ceiling (Blame)



def future (b : Bond) (c : Cap.Clause) (today : Moment) := Cap.priorRestriction b c today




def suitable (a : File) (c : Cap.Clause) (t : Moment) :=
  Cap.parties a.breach.debt c && c.signed.through t && c.signed != a.breach.event &&
    c.intent && !c.otherBar && !c.consumer && !c.adhesion

def applyTo (a : File) (z : Loss) (c : Cap.Clause) (d : Finding) (t : Moment) := do
  if !suitable a c t then none else
    let b ← award .business .text (merged a d t) t z
    let blame ← assess a d t false
    let n ← fixed .literal .joint c.signed a.breach.event (some blame) c.cap b.units
    return (blame,n)

theorem accounts (a z c d t u n) :
    applyTo a z c d t=some (u,n) ↔ suitable a c t=true ∧
      award .business .text (merged a d t) t z=some (newDuty (merged a d t).breach z) ∧ assess a d t false=some u ∧
      fixed .literal .joint c.signed a.breach.event (some u) c.cap z.units=some n := by
  cases s : suitable a c t
  · simp [applyTo,s]
  cases k : award .business .text (merged a d t) t z with
  | none => simp [applyTo,s,k]
  | some b =>
    have same := ((attach ..).mp k).2.2.2
    subst b
    cases m : assess a d t false with
    | none => simp [applyTo,s,k,m]
    | some p =>
      cases g : fixed .literal .joint c.signed a.breach.event (some p) c.cap z.units <;>
        simp [applyTo,s,k,m,newDuty,g] <;> intro eq <;> subst u <;> simp [g]

theorem earlier (a : File) (z : Loss) (c : Cap.Clause) (d t u)
    (terms : suitable a c t=true) (less : c.cap<z.units)
    (h : award .business .text (merged a d t) t z=some (newDuty (merged a d t).breach z))
    (m : assess a d t false=some u) :
    applyTo a z c d t=some (u,z.units) ↔
    c.signed.earlier a.breach.event=true ∧ (u=.intent ∨ u=.burden) := by
  simp [accounts,terms,h,m,full _ _ _ _ _ _ _ less,applies]

open Trials
def term (s : Moment) := Cap.Clause.mk 4 7 2 3 30 s false false true false
def ask (n : Nat) (s : Moment) := applyTo (history n) harm (term s) missing (day 6)
def prior := {history 1 with grade:=some (day 3,.deliberate)}

theorem divided :
    future breach.debt (term (day 1)) (day 2)=true ∧
    future breach.debt (term (day 3)) (day 2)=false ∧
    future breach.debt {term (day 1) with intent:=false} (day 2)=false ∧
    Cap.void401 {Cap.Trials.entry with incident:={breach with kind:=.none}} (term (day 1))=true ∧
    applyTo {history 1 with breach:={breach with kind:=.none}} harm (term (day 1)) missing (day 6)=none ∧
    resolve .business .text prior (day 6)=.inconsistent ∧
    assess prior missing (day 6) false=none ∧
    assess (history 1) ⟨day 3,.yes⟩ (day 6) false=none ∧
    ask 1 (day 1)=some (.intent,90) ∧ ask 2 (day 1)=some (.absence,30) ∧
    ask 0 (day 1)=some (.burden,90) ∧ ask 1 (day 4)=none ∧
    ask 1 ⟨4,1⟩=some (.intent,30) ∧ ask 1 (day 7)=none ∧
    applyTo (history 1) harm {term (day 1) with byParty:=9} missing (day 6)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Intent.Agreement
