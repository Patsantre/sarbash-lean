import Dogma.AssumedWarranty
set_option autoImplicit false
namespace Dogma.Assumption.Protection.Independent
open Guarantee.End.Accord
open Defence (Time)
abbrev Method := Guarantee.End.Reading
structure Views where
  wide : Option Bool
  autonomous : Bool
  deriving DecidableEq, Repr

def compare (b : Bool) (a : Option Bool) (e : Endings) : Views :=
  let live := third .autonomy .independent b false e
  let wide := if !live || !b then some live else a
  ⟨wide,live⟩

theorem both (b a e) :
    compare b (some a) e =
      ⟨some (third .general .independent b a e),third .autonomy .independent b a e⟩ := by
  cases b <;> cases a <;> simp [compare,third] <;> cases ended e <;> rfl

def answer (r : Method) (x : Case) : Option Views := do
  let (t,b) ← changes x
  guard (Closing.valid r x.letter)
  return compare b (affirm x t) (endings r x)

theorem review (r x y) :
    answer r x=some y ↔ ∃ t b, Changed x t b ∧ Closing.Fit r x.letter ∧
       compare b (affirm x t) (endings r x)=y := by
  simp only [←decision,←Closing.fit_iff]
  cases g : changes x with
  | none => simp [answer,g]
  | some p =>
    rcases p with ⟨t,b⟩
    simp [answer,g,guard]
    constructor
    · exact fun h => ⟨t,b,⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h

theorem kept (r x y) (h : answer r x=some y) :
    y.autonomous=true ↔ ¬Closing.Ended r x.letter (cut x) := by
  obtain ⟨_,b,_,_,rfl⟩ := (review ..).mp h
  exact (autonomous b false _).trans (alive r x)

def Dispute (r : Method) (x : Case) :=
  Closing.Fit r x.letter ∧ ¬Closing.Ended r x.letter (cut x) ∧
  ∃ t, Changed x t true ∧ Absent x t

def Open (r : Method) (x : Case) :=
  Closing.Fit r x.letter ∧ ¬Closing.Ended r x.letter (cut x) ∧
  ∃ t, Changed x t true ∧ ¬Proved x t ∧ ¬Absent x t

theorem difference (r x) : answer r x=some ⟨some false,true⟩ ↔ Dispute r x := by
  have k (t b) : compare b (affirm x t) (endings r x)=⟨some false,true⟩ ↔
      b=true ∧ Absent x t ∧ ¬Closing.Ended r x.letter (cut x) := by
    rw [←(consent x t).2,←alive,←autonomous b false]
    cases b <;> simp only [compare] <;>
      generalize third .autonomy .independent _ false (endings r x)=a <;>
      cases a <;> simp
  simp only [review,k,Dispute]
  constructor
  · rintro ⟨t,b,h,f,rfl,a,n⟩; exact ⟨f,n,t,h,a⟩
  · rintro ⟨f,n,t,h,a⟩; exact ⟨t,true,h,f,rfl,a,n⟩

theorem pending (r x) : answer r x=some ⟨none,true⟩ ↔ Open r x := by
  have k (t b) : compare b (affirm x t) (endings r x)=⟨none,true⟩ ↔
      b=true ∧ ¬Proved x t ∧ ¬Absent x t ∧ ¬Closing.Ended r x.letter (cut x) := by
    rw [←(consent x t).1,←(consent x t).2,←alive,←autonomous b false]
    cases b <;> simp only [compare] <;>
      generalize third .autonomy .independent _ false (endings r x)=a <;>
      cases a <;> cases affirm x t with
      | none => simp
      | some p => cases p <;> simp
  simp only [review,k,Open]
  constructor
  · rintro ⟨t,b,h,f,rfl,q,a,n⟩; exact ⟨f,n,t,h,q,a⟩
  · rintro ⟨f,n,t,h,q,a⟩; exact ⟨t,true,h,f,rfl,q,a,n⟩
end Dogma.Assumption.Protection.Independent
