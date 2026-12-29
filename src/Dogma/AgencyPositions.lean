import Dogma.AgencyBook


set_option autoImplicit false
namespace Dogma.Agency.Ledger

def allBefore (xs : List Pay) (t : Moment) :=
  (arrange xs).filter fun e => e.time.through t

theorem registered (xs t e) : e∈allBefore xs t ↔ e∈xs ∧ e.time.through t=true := by
  simp [allBefore,List.mem_filter,orderedSet]

theorem uniqueTime (xs : List Pay) (h : Trace.Admissible xs) (e f : Pay)
    (a : e∈xs) (b : f∈xs) (k : e.time=f.time) : e=f := by
  induction h with
  | nil => contradiction
  | cons x xs _ bound ih =>
    rcases List.mem_cons.mp a with rfl|i <;> rcases List.mem_cons.mp b with rfl|j
    · rfl
    · have n := (bound f j).2;rw [k] at n;omega
    · have n := (bound e i).2;rw [k] at n;omega
    exact ih i j

theorem inTime (xs t) (h : Trace.Admissible (allBefore xs t))
    (e f : Pay) (a : e∈xs) (b : f∈xs) (p : e.time.through t) (q : f.time.through t)
    (k : e.time=f.time ∨ e.uid=f.uid) : e=f := by
  have i := (registered ..).mpr ⟨a,p⟩
  have j := (registered ..).mpr ⟨b,q⟩
  exact k.elim (uniqueTime _ h _ _ i j) (Trace.unique_id h i j)
end Dogma.Agency.Ledger
