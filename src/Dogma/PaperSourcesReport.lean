import Dogma.PaperSourcesRobust
set_option autoImplicit false
namespace Dogma.Personal.Papers.Listing.Sources.Robust
open Transfer Exceptions
open Transfer.Collateral (Case)

def titleOf (a : Acts) (b : Case) :=
  if bound b.payment b.claim b.paid && decideRule a b .title == some true then
    result b.payment b.cut else none

theorem title_iff (a b z) : titleOf a b=some z ↔ ∀ w, Right a (close w b) z := by
  unfold titleOf
  rw [Defects.if_result,Bool.and_eq_true,beq_iff_eq,decide_iff,title]
  constructor
  · rintro ⟨⟨p,q⟩,g,r⟩ w
    exact ⟨p,q w,g,r⟩
  · intro h
    obtain ⟨p,_,g,r⟩ := h low
    exact ⟨⟨p,fun w => (h w).2.1⟩,g,r⟩

def review (a : Acts) (b : Case) (z : Result) (v : Viewpoint) (f : File) (es : List Visit) :=
  match decideRule a b .documents with
  | none => Status.openFacts
  | some false => .changed
  | some true => if valid b v f es then .remaining (rest b z v f es b.cut) else .openFacts

def read (a b v f es) :=
  (titleOf a b).map fun z => (z,review a b z v f es)

theorem read_iff (a b v f es z s) : read a b v f es=some (z,s) ↔
    (∀ w, Right a (close w b) z) ∧ review a b z v f es=s := by
  rw [← title_iff]
  simp [read]
  exact ⟨fun ⟨_,x,rfl,y⟩ => ⟨x,y⟩,fun ⟨x,y⟩ => ⟨z,x,rfl,y⟩⟩

theorem change_iff (a b v f es z) : read a b v f es=some (z,.changed) ↔
    ∀ w, report a (close w b) v f es=some (z,.changed) := by
  have eq : review a b z v f es=.changed ↔ decideRule a b .documents=some false := by
    cases h : decideRule a b .documents with
    | none => simp [review,h]
    | some t => cases t <;> cases k : valid b v f es <;> simp [review,h,k]
  simp only [read_iff,eq,decide_iff,Sources.exact,Documents,forall_and]

theorem remaining_iff (a b v f es z ps) :
    read a b v f es=some (z,.remaining ps) ↔
    ∀ w, report a (close w b) v f es=some (z,.remaining ps) := by
  have eq : review a b z v f es=.remaining ps ↔ decideRule a b .documents=some true ∧
      valid b v f es=true ∧ rest b z v f es b.cut=ps := by
    cases h : decideRule a b .documents with
    | none => simp [review,h]
    | some t => cases t <;> cases k : valid b v f es <;> simp [review,h,k]
  simp only [read_iff,eq,decide_iff,Sources.exact,Documents]
  constructor
  · rintro ⟨p,q,r⟩ w
    exact ⟨p w,q w,r⟩
  · intro h
    exact ⟨fun w => (h w).1, fun w => (h w).2.1, (h low).2.2⟩

theorem gap_iff (a b v f es z) :
    read a b v f es=some (z,.openFacts) ↔
    (∀ w, Right a (close w b) z) ∧
    ¬(∀ w, report a (close w b) v f es=some (z,.changed)) ∧
    ¬∃ ps, ∀ w, report a (close w b) v f es=some (z,.remaining ps) := by
  simp only [←change_iff,←remaining_iff,read_iff]
  cases review a b z v f es <;> simp

theorem title_and_documents (a b v f es z s)
    (h : read a b v f es=some (z,s)) (k : s ≠ .openFacts) (w) :
    Right a (close w b) z ∧ Documents a (close w b) z v f es s := by
  apply (Sources.exact ..).mp
  cases s with
  | changed => exact (change_iff ..).mp h w
  | remaining p => exact (remaining_iff ..).mp h w
  | openFacts => contradiction
end Dogma.Personal.Papers.Listing.Sources.Robust
