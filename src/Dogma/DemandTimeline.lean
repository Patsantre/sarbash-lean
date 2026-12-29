import Dogma.DemandCases

set_option autoImplicit false
namespace Dogma.Plural.Passive

def divideAt (b : Debt) (t : Moment) (es : List Step) (xs : Table) :=
  (report b t es).map (fun z => possibleDivision b z.due xs)

theorem division_iff (b : Debt) (t : Moment) (es : List Step) (xs : Table) :
    divideAt b t es xs = some true ↔
      Requirement b t es (xs.map Prod.fst) (sum xs) ∧ ∀ x ∈ xs, 0 < x.2 := by
  rw [← request_iff]
  unfold divideAt request
  cases report b t es <;> simp [possibleDivision,List.all_eq_true]

def history (b : Debt) (t : Moment) (es : List Step) :=
  (report b t es).map (fun _ => inspect b (start b) (Trace.snapshot es b.file.deal t))

theorem history_iff (b : Debt) (t : Moment) (es : List Step) (id : Key) (v : Bool) :
    (∃ xs, history b t es = some xs ∧ (id,v) ∈ xs) ↔
      Ready b ∧ Trace.Admissible es ∧ ∃ l e r,
        Trace.snapshot es b.file.deal t = l ++ e::r ∧ e.uid = id ∧
        measure b (process b (start b) l) e = some v := by
  unfold history report
  split
  · next h =>
    obtain ⟨ok,ord⟩ := (Bool.and_eq_true _ _).mp h
    simp [inspect_iff,← ready_iff,← Trace.ordered_iff,ok,ord]
  · next h =>
    simp
    intro ok ord
    exact False.elim (h (by simp [ready_iff,ok,Trace.ordered_iff,ord]))

open Trials
theorem jointLog :
    divideAt firm ⟨2,1⟩ sent [(11,500),(12,500)] = some true ∧
    divideAt firm ⟨2,2⟩ sent [(11,500),(12,500)] = some false ∧
    divideAt firm ⟨2,2⟩ sent [(11,300),(12,300)] = some true ∧
    divideAt firm ⟨2,2⟩ sent [(11,599),(12,1)] = some true ∧
    divideAt firm ⟨2,2⟩ sent [(11,599),(12,2)] = some false ∧
    divideAt firm ⟨2,2⟩ sent [(11,300),(11,300)] = some false ∧
    history firm ⟨2,6⟩ post = some [(1,true),(3,true),(6,false)] ∧
    history firm ⟨2,2⟩ post = some [(1,true)] ∧
    history firm ⟨2,5⟩ other = some [(1,true),(2,true),(3,true)] ∧
    history firm ⟨2,5⟩ sent.reverse = none ∧
    divideAt firm ⟨2,5⟩ (sent ++ [moneyIn 2 10 400]) [(11,1)] = none := by decide
end Dogma.Plural.Passive
