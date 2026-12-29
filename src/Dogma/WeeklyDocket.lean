import Dogma.WeeklyObligation


set_option autoImplicit false
namespace Dogma.Forfeit.Period.Fixed.Docket
open Redress

def recorded (s : Story) (d : Nat) :=
  (s.proof d).breach = (daily s.late (s.proof d) ⟨d,0⟩).file.breach

def linked (s : Story) : Nat → Bool
  | 0 => true
  | n+1 => linked s n && (s.proof (s.late.due.day+1+n)).breach ==
    (daily s.late (s.proof (s.late.due.day+1+n)) ⟨s.late.due.day+1+n,0⟩).file.breach

def Coherent (s : Story) (n : Nat) : Prop :=
  ∀ d, s.late.due.day < d → d ≤ s.late.due.day + n → recorded s d

theorem linked_iff (s n) : linked s n=true ↔ Coherent s n := by
  induction n with
  | zero =>
    constructor
    · intro _ d a b; omega
    · intro; rfl
  | succ n ih =>
    rw [linked,Bool.and_eq_true,ih,beq_iff_eq]
    constructor
    · rintro ⟨a,b⟩ d lo hi
      by_cases e : d=s.late.due.day+1+n
      · subst d; exact b
      exact a d lo (by omega)
    · intro a
      exact ⟨fun d lo hi => a d lo (by omega), a _ (by omega) (by omega)⟩

def read (x : Terms) (s : Story) (w : Choice) (v : Use) (n : Nat) :=
  if linked s n then assess x s w v n else none
theorem read_iff (x s w v n a) : read x s w v n=some a ↔
    Coherent s n ∧ Applicable x s w n ∧ ∃ k, Charged v x.grid n k ∧ payable x k=a := by
  by_cases h : linked s n=true <;> simp [read,←linked_iff,h,formula]

theorem unchanged (x s w v n) (h : Coherent s n) :
    read x s w v n=assess x s w v n := by simp [read,linked_iff,h]

theorem unrelated (x) (s : Story) (w v n d)
    (lo : s.late.due.day < d) (hi : d ≤ s.late.due.day+n)
    (h : ¬ recorded s d) : read x s w v n=none := by
  have b : ¬ Coherent s n := fun e => h (e d lo hi)
  simp [read,linked_iff,b]

theorem exactFile (x s w v n a) (u : read x s w v n=some a)
    (d) (lo : s.late.due.day < d) (hi : d ≤ s.late.due.day+n) :
    (s.proof d).breach.debt=x.title.obligation ∧
    (s.proof d).breach.event=⟨d,0⟩ ∧ ((history x s).day d).file = s.proof d := by
  obtain ⟨ok,c,_⟩ := (read_iff ..).mp u
  have h := ok d lo hi
  unfold recorded at h
  constructor
  · rw [h,c.1]; rfl
  constructor
  · rw [h]; rfl
  · change {s.proof d with breach:=(daily s.late (s.proof d) ⟨d,0⟩).file.breach} = s.proof d
    rw [←h]

def together (x : Terms) (s : Story) (ws : List (Choice × Use)) (rows : List Row) :=
  ws.any (fun p => rows.all (fun e => read x s p.1 p.2 e.1==some e.2))
theorem oneFile (x s ws rows) : together x s ws rows=true ↔
    ∃ p ∈ ws, ∀ e ∈ rows, Coherent s e.1 ∧ Applicable x s p.1 e.1 ∧
      ∃ k, Charged p.2 x.grid e.1 k ∧ payable x k=e.2 := by
  simp [together,List.any_eq_true,List.all_eq_true,read_iff]

end Dogma.Forfeit.Period.Fixed.Docket
