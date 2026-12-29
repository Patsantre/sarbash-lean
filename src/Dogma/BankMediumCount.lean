import Dogma.BankMediumTests




set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4500000
namespace Dogma.Guarantee.BankMedium.Practice

def ref (o : Observation) :=
  (o.file.d.text.parties.guarantor,o.file.d.text.id)
def independent : List Observation → Bool
  | [] => true
  | x::xs => xs.all (fun y => ref x != ref y) && independent xs
def Distinct : List Observation → Prop
  | [] => True
  | x::xs => (∀ y ∈ xs, ref x ≠ ref y) ∧ Distinct xs

theorem independent_iff (s) : independent s=true ↔ Distinct s := by
  induction s with
  | nil => simp [independent,Distinct]
  | cons x xs g => simp [independent,g,Distinct]

def issueRank (s : List Observation) :=
  if independent s then rank s else none

theorem byIssue (s r) : issueRank s=some r ↔ Distinct s ∧ Classified s ∧
    Ord.compare (count inGroup s) (count (fun m => !inGroup m) s)=r := by
  unfold issueRank
  split <;> simp_all [rank_iff,independent_iff]

theorem duplicate (front middle tail : List Observation) (a b : Observation)
    (same : ref a=ref b) :
    issueRank (front ++ a::(middle ++ b::tail))=none := by
  have no : ¬Distinct (front ++ a::(middle ++ b::tail)) := by
    induction front with
    | nil =>
      intro h
      rw [List.nil_append,Distinct] at h
      have present (l : List Observation) : b ∈ l ++ b::tail := by
        induction l with
        | nil => simp
        | cons _ _ ih => exact List.mem_cons_of_mem _ ih
      exact h.1 b (present middle) same
    | cons w rest g =>
      intro h
      rw [List.cons_append,Distinct] at h
      exact g h.2
  simp [issueRank,independent_iff,no]

namespace Trial
open BankMedium.Tests
theorem twoCopies :
    rank [first,e6]=some .eq ∧
    rank [first,e6,{first with cut:=endTime}]=some .gt ∧
    issueRank [first,e6,{first with cut:=endTime}]=none ∧
    issueRank [first,d6,e6]=none ∧
    issueRank [first,e6,p7]=some .gt ∧
    issueRank [first,e6,e7]=some .lt ∧
    issueRank [first,e6]=some .eq := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Guarantee.BankMedium.Practice
