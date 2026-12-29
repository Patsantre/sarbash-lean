import Dogma.PromiseTriangle
import Dogma.SuretyCalendar



set_option autoImplicit false
namespace Dogma.Personal.Period.TermPact
open Obligations Obligations.Surety.Deadline Promise.Triangle
open Backing.Schedule (Plan)

structure Copy where
  sign : Signature
  finalDay : Option Nat

inductive Gap where | necessary | unlimited | statutory deriving DecidableEq, Repr
inductive Answer where
  | unchecked | disagreement | noContract | indefinite | agreed (day : Nat) | byLaw (day : Nat)
  deriving DecidableEq, Repr

def wording (h g : Copy) : Writing := ⟨h.sign,g.sign,.family,none⟩
def accepted (p : Plan) (h g : Copy) := signed (wording h g) p && h.finalDay==g.finalDay
def issue (v : Gap) (c : PerformanceTerm.Calendar) (due : Date) (d : Option Nat) : Answer :=
  match d with
  | some a => .agreed a
  | none => match v with
    | .necessary => .noContract
    | .unlimited => .indefinite
    | .statutory => .byLaw (c.lastDay (due.afterYears 1))

def read (v : Gap) (c : PerformanceTerm.Calendar) (epoch : Nat) (due : Date)
    (p : Plan) (h g : Copy) :=
  if epoch+p.last.day≠due.serial then Answer.unchecked
  else if accepted p h g then issue v c due h.finalDay else Answer.disagreement

theorem terms (p h g) : accepted p h g=true ↔
    signed (wording h g) p=true ∧ h.finalDay=g.finalDay := by simp [accepted]

theorem fallback (c e d p h g k) :
    read .statutory c e d p h g=.byLaw k ↔
      e+p.last.day=d.serial ∧ signed (wording h g) p=true ∧
      h.finalDay=none ∧ g.finalDay=none ∧ k=c.lastDay (d.afterYears 1) := by
  unfold read
  split
  · next a => simp [a]
  next a =>
    have eq := Decidable.of_not_not a
    split
    · next b =>
      obtain ⟨u,r⟩ := (terms ..).mp b
      cases hh : h.finalDay <;> simp [issue,← r,hh,eq,u] <;> exact eq_comm
    · next b =>
      simp only [terms] at b
      constructor
      · intro f; cases f
      · rintro ⟨_,z,i,j,_⟩; exact (b ⟨z,i.trans j.symm⟩).elim

theorem selected (v c e d p h g k) :
    read v c e d p h g=.agreed k ↔
      e+p.last.day=d.serial ∧ signed (wording h g) p=true ∧
      h.finalDay=some k ∧ g.finalDay=some k := by
  unfold read
  split
  · next a => simp [a]
  next a =>
    have eq := Decidable.of_not_not a
    split
    · next b =>
      obtain ⟨u,r⟩ := (terms ..).mp b
      cases hh : h.finalDay <;> cases v <;> simp [issue,← r,hh,eq,u]
    · next b =>
      simp only [terms] at b
      constructor
      · intro f; cases f
      · rintro ⟨_,z,i,j⟩; exact (b ⟨z,i.trans j.symm⟩).elim

theorem models (c e d p h g)
    (a : e+p.last.day=d.serial) (b : signed (wording h g) p=true)
    (j : h.finalDay=none) (l : g.finalDay=none) :
    read .necessary c e d p h g=.noContract ∧ read .unlimited c e d p h g=.indefinite ∧
    read .statutory c e d p h g=.byLaw (c.lastDay (d.afterYears 1)) := by
  simp [read,a,terms,b,j,l,issue]

theorem mismatch (v c e d p h g)
    (a : e+p.last.day=d.serial) (b : h.finalDay≠g.finalDay) :
    read v c e d p h g=.disagreement := by simp [read,terms,a,b]

end Dogma.Personal.Period.TermPact
