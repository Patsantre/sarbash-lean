import Dogma.FormerPortions
set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period.Portions



def follow (a : Agreement) : Nat → State → List Edit → List State
  | _,s,[] => [s]
  | n,s,x::xs =>
    if check (book a) n x then
      (vote a.loan (stop (book a) xs) x.row).options.bind fun b =>
        follow a x.row.version.day (step a s x b) xs
    else []

def answers (a : Agreement) (xs : List Edit) :=
  let f := book a
  let ys := shown f xs
  if startOK f ys then follow a f.loan.first.day (initial a) ys else []

inductive Path (a : Agreement) : Nat → State → List Edit → State → Prop
 | done n s : Path a n s [] s
 | next {n s x xs b z t} :
     check (book a) n x=true → Choice a.loan (stop (book a) xs) x.row b →
     Agreed a s x b z → Path a x.row.version.day z xs t → Path a n s (x::xs) t

theorem follow_iff (a n s xs t) : t ∈ follow a n s xs ↔ Path a n s xs t := by
  constructor
  · induction xs generalizing n s with
    | nil => simp [follow]; rintro rfl; exact .done _ _
    | cons x xs ih =>
      rw [follow]
      split
      · next h =>
        intro k
        obtain ⟨b,w,r⟩ := Joint.collect.mp k
        exact .next h ((vote_iff ..).mp w) ((step_iff ..).mp rfl) (ih _ _ r)
      simp
  intro k
  induction k with
  | done => exact List.mem_cons_self ..
  | @next n s x xs b z t i j r _ ih =>
    rw [follow,if_pos i]
    exact Joint.collect.mpr ⟨b,(vote_iff ..).mpr j,by rw [(step_iff ..).mpr r]; exact ih⟩

theorem answers_iff (a xs z) :
    z ∈ answers a xs ↔ Opening a.loan ∧ dated (book a).original=true ∧
      a.loan.advance.explicit=false ∧
      EventKeys.Unique (a.loan.first.key :: keys ((shown (book a) xs).map Edit.row)) ∧
      Path a a.loan.first.day (initial a) (shown (book a) xs) z := by
  have h : z ∈ answers a xs ↔ startOK (book a) (shown (book a) xs)=true ∧
      Path a a.loan.first.day (initial a) (shown (book a) xs) z := by
    simp only [answers]
    split
    · next ok => simp [ok,follow_iff]; exact Iff.rfl
    · next no => simp [no]
  rw [h]
  have eq : (book a).loan = a.loan := rfl
  simp [startOK,opening_iff,EventKeys.distinct_iff,eq,and_assoc]

theorem formerHistory (f n s xs) :
    follow (former f) n s xs = process f n s xs := by
  induction xs generalizing n s with
  | nil => rfl
  | cons x xs ih =>
    have e : book (former f) = f := rfl
    simp only [follow,process,e,sameStep,ih]
    rfl

theorem formerAnswers (f xs) : answers (former f) xs = decideTerms f xs := by
  have e : book (former f) = f := rfl
  simp only [answers,decideTerms,e,formerHistory]
  rfl

def Limited (a : Agreement) (z : State) :=
  z.room ≤ accepted a z.basis ∧ z.room ≤ accepted a z.debt

theorem stable (a n s xs z) (k : Path a n s xs z) :
    Limited a s → z.debt=latest s.debt xs ∧ Limited a z := by
  induction k with
  | done => exact fun r => ⟨rfl,r⟩
  | next _ _ rule _ ih =>
    intro p
    obtain ⟨d,h⟩ := rule
    suffices w : _ by
      have t := ih w
      rw [d] at t
      exact t
    unfold Limited
    rcases h with ⟨_,_,o,v⟩|⟨_,o,v⟩
    · rw [v,o,d]
      exact ⟨Nat.le_trans (Nat.min_le_left _ _) p.1,Nat.min_le_right _ _⟩
    · rw [v,o,d]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem limits (a xs z) (k : z ∈ answers a xs) :
    z.debt=latest (book a).original (shown (book a) xs) ∧
    z.limit (book a) ≤ 1000*a.loan.cap ∧ z.limit (book a) ≤ accepted a z.basis ∧
    z.limit (book a) ≤ accepted a z.debt ∧ z.limit (book a) ≤ z.debt.value .both := by
  have w := stable _ _ _ _ _ ((answers_iff ..).mp k).2.2.2.2 ⟨Nat.le_refl _,Nat.le_refl _⟩
  have b : z.limit (book a) ≤ z.room := Nat.min_le_right ..
  exact ⟨w.1,Nat.min_le_left ..,Nat.le_trans b w.2.1,Nat.le_trans b w.2.2,
    Nat.le_trans (Nat.le_trans b w.2.2) (part a z.debt)⟩

end Dogma.Personal.Amend.FormerRate.Period.Portions
