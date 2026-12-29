import Dogma.CessionPast
set_option autoImplicit false
namespace Dogma.Cession.Defence
open Mail

inductive Start where | informed | acquired
  deriving Repr, DecidableEq



def inOffice (v : Start) (s : State) (b : Box) (p : Plea) (k : Person) (t : Moment) :=
  present p s k t && p.against==k &&
    s.history.getLast?.any (fun m => m.next==k && m.date.through p.arisen &&
      (v==Start.acquired || seen b p.arisen m))

theorem inOffice_iff (v s b p k t) : inOffice v s b p k t=true ↔
    Existing p s k t ∧ p.against=k ∧
    ∃ m, s.history.getLast?=some m ∧ m.next=k ∧ m.date.through p.arisen=true ∧
      (v=.acquired ∨ ∃ x ∈ b.letters, Effective b.view m p.arisen x) := by
  cases g : s.history.getLast? <;> simp [inOffice,present_iff,g,Option.any,notified,and_assoc]

def lodged (v : Start) (r : Right) (b : Box) (xs : List (Item Action))
    (p : Plea) (k : Person) (submitted t : Moment) :=
  (review r b submitted xs).map fun s =>
    submitted.through t && p.learned.through submitted && inOffice v s b p k submitted

theorem lodged_iff (v r b xs p k submitted t) :
    lodged v r b xs p k submitted t=some true ↔
      ∃ s, review r b submitted xs=some s ∧ submitted.through t=true ∧
        p.learned.through submitted=true ∧ inOffice v s b p k submitted=true := by
  cases h : review r b submitted xs <;> simp [lodged,h,and_assoc]

theorem between (s b p k t) :
    (inOffice .acquired s b p k t=true ∧ inOffice .informed s b p k t=false) ↔
    Existing p s k t ∧ p.against=k ∧
    ∃ m, s.history.getLast?=some m ∧ m.next=k ∧ m.date.through p.arisen=true ∧
      ¬∃ x ∈ b.letters, Effective b.view m p.arisen x := by
  rw [←Bool.not_eq_true,inOffice_iff,inOffice_iff]
  cases h : s.history.getLast? <;> simp [h]
  constructor
  · rintro ⟨⟨i,d,n,h⟩,no⟩
    exact ⟨i,d,n,h,no i d n h⟩
  · rintro ⟨i,d,n,h,no⟩
    exact ⟨⟨i,d,n,h⟩,fun _ _ _ _ => no⟩

namespace Trials
open Mail.Trials Cession.Trials
def facts (x learned : Moment) := {since x with learned:=learned}
def answered (x : Moment) (l : Moment := ⟨9,1⟩) (who := 6) :=
  let p := facts x l
  let b := inbox (letter (back 6) 7 8 3 :: letters.letters)
  let xs := trail++[changeOf (back 6)]
  let next := fun v => lodged v right b xs p who ⟨9,5⟩ ⟨10,0⟩
  (file .notified .basis right b xs p who ⟨9,5⟩ ⟨10,0⟩,next .acquired,next .informed)

theorem fresh :
    answered ⟨6,9⟩=(some true,some false,some false) ∧
    answered ⟨7,0⟩=(some false,some true,some false) ∧
    answered ⟨8,2⟩=(some false,some true,some false) ∧
    answered ⟨8,3⟩=(some false,some true,some true) ∧
    answered ⟨8,4⟩ ⟨9,6⟩=(some false,some false,some false) ∧
    answered ⟨8,4⟩ ⟨9,5⟩ 7=(some false,some false,some false) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Defence
