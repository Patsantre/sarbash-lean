import Dogma.AgencyBook
set_option autoImplicit false
namespace Dogma.Agency.Ledger

def count (k : Key) : List Pay → Nat
  | [] => 0
  | x::xs => (if x.uid=k then 1 else 0)+count k xs

theorem used (k xs) : 0<count k xs ↔ ∃ e∈xs,e.uid=k := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    by_cases e : x.uid=k
    · simp [count,e,or_and_right,exists_or]
      omega
    · simp [count,e,ih,or_and_right,exists_or]

theorem countedOnce (k xs) (h : Trace.Admissible xs) : count k xs≤1 := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons x xs _ b ih =>
    by_cases e : x.uid=k
    · have n : ¬0<count k xs := by
        intro p
        obtain ⟨y,m,q⟩ := (used ..).mp p
        exact (b y m).1 (e.trans q.symm)
      simp only [count,if_pos e]
      omega
    · simpa [count,e] using ih

theorem putCount (k e xs) : count k (put e xs)=count k (e::xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [put]
    split
    · rfl
    · rw [count,ih]
      simp only [count]
      omega

theorem allCount (k xs) : count k (arrange xs)=count k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [arrange,putCount,count,ih];rfl

theorem noReuse (f xs) (h : accepted f xs=true) (k) :
    count k (allRows (fun a => a.first::a.later) xs)≤1 := by
  have b := countedOnce k _ ((history ..).mp h).1
  rwa [rows,allCount] at b

end Dogma.Agency.Ledger
