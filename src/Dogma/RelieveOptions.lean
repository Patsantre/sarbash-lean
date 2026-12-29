import Dogma.CeilingChoice
import Dogma.Nature





set_option autoImplicit false
namespace Dogma.Redress.Cap.Relieve
open Intent (File live blame agrees adjusted ask result views Consistent)
open Guarantee.Ceiling (Blame)



def Facts (x : File) (b : Blame) : Prop :=
  parties x.entry.incident.debt x.terms = true ∧
  x.terms.signed.through x.cut = true ∧ x.terms.signed ≠ x.entry.incident.event ∧
  blame x = some b ∧ (live x).breach = x.entry.incident ∧ x.loss.units = full x.entry ∧
  Fault.liable (Fault.resolve .business .text (live x) x.cut) = .yes ∧
  Interest (live x).breach x.cut x.loss ∧ x.loss.id ≠ (live x).breach.debt.key ∧
  Injury.Selection.live (issue x.docket x.entry) = true ∧
  (issue x.docket x.entry).suitable = true ∧ x.loss.id = x.docket.id ∧
  x.loss.currency = x.docket.currency ∧ x.loss.atTime = x.docket.date

theorem record_iff (x r v b i n) :
    result x r b i n ∈ views x r v .leaveOpen ↔
      Facts x b ∧ Consistent .leaveOpen b i ∧
      n = due r x.entry x.statute (adjusted x v i) x.cut := by
  rw [Intent.views_iff, ask, payable_iff]
  simp only [Facts, agrees, Bool.and_eq_true, bne_iff_ne, Injury.Selection.live,
    decide_eq_true_eq, Injury.Selection.suitable_iff, issue, and_assoc]
  constructor
  · rintro ⟨p,t,u,f,c,a,l,g,j,k,z,d,m,s,i',y,w⟩
    exact ⟨p,t,u,f,a,l,g,j,k,d,m,s,i',y,w,c,z.symm⟩
  rintro ⟨p,t,u,f,a,l,g,j,k,d,m,s,i',y,w,c,rfl⟩
  exact ⟨p,t,u,f,c,a,l,g,j,k,rfl,d,m,s,i',y,w⟩

theorem priorIntent (x r v n)
    (early : x.terms.signed.earlier x.entry.incident.event = true) :
    result x r .intent true n ∈ views x r v .leaveOpen ↔
    Facts x .intent ∧ n = statutory x.entry x.statute := by
  constructor
  · intro h
    exact ⟨((record_iff ..).mp h).1, Intent.earlier _ _ _ _ _ _ h early⟩
  rintro ⟨h,rfl⟩
  have q := (record_iff x r v .intent true _).mpr ⟨h,rfl,rfl⟩
  rwa [Intent.earlier _ _ _ _ _ _ q early] at q



theorem protectedPrior (x r v b i n)
    (bar : void400 r x.entry x.statute x.terms = true) :
    result x r b i n ∈ views x r v .leaveOpen ↔
    Facts x b ∧ Consistent .leaveOpen b i ∧ n = statutory x.entry x.statute := by
  constructor
  · intro h
    obtain ⟨p,c,_⟩ := (record_iff ..).mp h
    exact ⟨p,c,Intent.ordinary _ _ _ _ _ _ _ h bar⟩
  rintro ⟨p,c,rfl⟩
  have q := (record_iff x r v b i _).mpr ⟨p,c,rfl⟩
  rwa [Intent.ordinary _ _ _ _ _ _ _ q bar] at q

theorem subsequent (x r v b i n)
    (late : x.entry.incident.event.earlier x.terms.signed = true)
    (clear : x.terms.otherBar = false) (scope : i = true → x.terms.intent = true) :
    result x r b i n ∈ views x r v .leaveOpen ↔
    Facts x b ∧ Consistent .leaveOpen b i ∧
      n = min (statutory x.entry x.statute) x.terms.cap := by
  constructor
  · intro h
    obtain ⟨p,c,_⟩ := (record_iff ..).mp h
    exact ⟨p,c,Intent.later _ _ _ _ _ _ _ h late clear scope⟩
  rintro ⟨p,c,rfl⟩
  have q := (record_iff x r v b i _).mpr ⟨p,c,rfl⟩
  rwa [Intent.later _ _ _ _ _ _ _ q late clear scope] at q

def assessLoss (x : File) (r : Reach) (v : Intent.Severance) :=
  if agrees x && blame x == some Blame.intent then ask x r v true else none

theorem lossView (x r v n) :
    assessLoss x r v = some n ↔ result x r .intent true n ∈ views x r v .leaveOpen := by
  rw [Intent.views_iff]
  simp [assessLoss, Consistent, and_assoc]
  split
  · next h => simp [h]
  · next h => simp [← and_assoc, h]

def laterTerm (x : File) :=
  x.entry.incident.event.earlier x.terms.signed && x.terms.intent && !x.terms.otherBar

theorem loss_iff (x r v n) :
    assessLoss x r v = some n ↔ Facts x .intent ∧
    n = (if laterTerm x then min (statutory x.entry x.statute) x.terms.cap
         else statutory x.entry x.statute) := by
  rw [lossView]
  rcases Moment.total x.terms.signed x.entry.incident.event with a|a|a
  · have z : x.entry.incident.event.earlier x.terms.signed = false := by
      rw [← Bool.not_eq_true, Moment.before_iff]
      rw [Moment.before_iff] at a
      omega
    simp [priorIntent _ _ _ _ a, laterTerm, z]
  · simp [record_iff, Facts, a]
  · by_cases h : x.terms.intent = true ∧ x.terms.otherBar = false
    · rw [subsequent _ _ _ _ _ _ a h.2 (fun _ => h.1)]
      simp [laterTerm, a, h, Consistent]
    have z : (adjusted x v true).otherBar = true := by
      cases p : x.terms.intent <;> cases q : x.terms.otherBar <;>
        simp [adjusted,p,q] at h ⊢
    have off : laterTerm x = false := by
      rw [← Bool.not_eq_true]
      simp [laterTerm,a,h]
    simp [record_iff, Consistent, due, barred, z, off]

theorem coincident (x r v) (tie : x.terms.signed = x.entry.incident.event) :
    assessLoss x r v = none := by simp [assessLoss, agrees, tie]

end Dogma.Redress.Cap.Relieve
