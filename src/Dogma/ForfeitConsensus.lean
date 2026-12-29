import Dogma.ForfeitFine


set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Fine
def fileRows (x : Page) := results x.view x.papers x.incident
def item (x : Page) (r : Row) : Option Decision :=
  (present x r).bind (decideOne x)

def inquiry (x : Page) := (fileRows x).map fun r => (r,item x r)

theorem row (x r z) : (r,z) ∈ inquiry x ↔ r ∈ fileRows x ∧ item x r=z := by
  simp [inquiry]
  constructor
  · rintro ⟨a,m,rfl,n⟩;exact ⟨m,n⟩
  · rintro ⟨m,n⟩;exact ⟨r,m,rfl,n⟩

theorem positive (x r n) : item x r=some (.owed n) ↔
    ∃ q, present x r=some q ∧ q ∈ options x ∧
      Redress.Fault.liable (Redress.Fault.resolve .business .text x.incident.file x.asOf)=.yes ∧
      q.title.chosen.tariff.fine=n := by
  cases h : present x r <;> simp [item,h,owed]

def unanimous (x : Page) : Option Decision :=
  match fileRows x with
  | [] => none
  | a :: t => if t.all (fun r => decide (item x r=item x a)) then item x a else none

theorem allRows (x z) :
    unanimous x=some z ↔ fileRows x≠[] ∧ ∀ r ∈ fileRows x, item x r=some z := by
  cases h : fileRows x with
  | nil => simp [unanimous,h]
  | cons a t =>
    simp only [unanimous,h,List.all_eq_true,decide_eq_true_eq]
    split
    · next he =>
      constructor
      · intro hz
        refine ⟨by simp,?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | m
        · exact hz
        · exact (he r m).trans hz
      · intro h
        exact h.2 a (.head _)
    · next he =>
      refine iff_of_false (by simp) ?_
      intro hh
      apply he
      intro r m
      exact (hh.2 r (List.mem_cons_of_mem _ m)).trans (hh.2 a (.head _)).symm

theorem exact (x n) :
    unanimous x=some (.owed n) ↔ fileRows x≠[] ∧
    ∀ r ∈ fileRows x, ∃ q, present x r=some q ∧ q ∈ options x ∧
      Redress.Fault.liable (Redress.Fault.resolve .business .text x.incident.file x.asOf)=.yes ∧
      q.title.chosen.tariff.fine=n := by
  simp only [allRows,positive]

theorem dissent (x r) (h : r ∈ fileRows x) (a : item x r=none) :
    unanimous x=none := by
  cases e : unanimous x with
  | none => rfl
  | some z => have h0 := ((allRows ..).mp e).2 r h;rw [a] at h0;cases h0

theorem single (x n m) (h : unanimous x=some (.owed n)) (k : unanimous x=some (.owed m)) :
    n=m := by rw [h] at k;cases k;rfl
end Dogma.Forfeit.Law.File.Fine
