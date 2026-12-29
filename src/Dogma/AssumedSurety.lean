import Dogma.AssumedPledge
set_option autoImplicit false
namespace Dogma.Assumption.Protection
open Life.Surety



structure Reply where
  security : Key
  transfer : Key
  person : Person
  explicit : Bool
  circle : Option (List Person)
  day : Nat
  deriving DecidableEq, Repr

structure Notice where
  security : Key
  transfer : Key
  person : Person
  incoming : Person
  dispatch : Nat
  delivered : Nat
  interval : Nat
  deriving DecidableEq, Repr

def last (a : Clock) (n : Notice) :=
  (match a with | .dispatch => n.dispatch | .receipt => n.delivered) + n.interval
def consent (a : Clock) (n : Notice) (rs : List Reply) :=
  rs.any fun r => r.security==n.security && r.transfer==n.transfer && r.person==n.person &&
    r.explicit && r.circle.any (fun c => decide (n.incoming ∈ c)) &&
    decide (n.dispatch ≤ n.delivered) && decide (n.delivered < r.day) && decide (r.day ≤ last a n)
def Satisfies (a : Clock) (n : Notice) (r : Reply) :=
  r.security=n.security ∧ r.transfer=n.transfer ∧ r.person=n.person ∧ r.explicit=true ∧
    (∃ c, r.circle=some c ∧ n.incoming ∈ c) ∧ n.dispatch ≤ n.delivered ∧ n.delivered < r.day ∧ r.day ≤ last a n

theorem consent_iff (a : Clock) (n : Notice) (rs : List Reply) :
    consent a n rs=true ↔ ∃ r ∈ rs, Satisfies a n r := by
  simp only [consent,List.any_eq_true]
  apply exists_congr;intro r
  cases c : r.circle <;> simp [c,Satisfies,Option.any,Bool.and_eq_true,and_assoc]

theorem clocks (n : Notice) (r : Reply) :
    consent .dispatch n [r]=false ∧ consent .receipt n [r]=true ↔
      Satisfies .receipt n r ∧ n.dispatch+n.interval < r.day := by
  rw [← Bool.not_eq_true,consent_iff,consent_iff]
  simp
  simp only [Satisfies,last]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨g, Nat.gt_of_not_le ?_⟩
    intro y
    exact h ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,y⟩
  · rintro ⟨g,y⟩
    exact ⟨fun h => (Nat.not_le.mpr y) h.2.2.2.2.2.2.2,g⟩



def covers (v : OldReading) (refused yes : Bool) :=
  let p := stop (some true) (some true) (some yes)
  ((oldRule v (some (!refused)) p).value,some yes)
theorem old_iff (v : OldReading) (refused agreed : Bool) :
    (covers v refused agreed).1=some true ↔
      refused=true ∧ (v=.byPerson ∨ agreed=true) := by
  cases v <;> cases refused <;> cases agreed <;> simp [covers,stop,oldRule,Cover.value]
theorem differs (refused agreed : Bool) :
    covers .byPerson refused agreed ≠ covers .whole refused agreed ↔
    refused=true ∧ agreed=false := by
  cases refused <;> cases agreed <;> decide

namespace Tests
def note : Notice := ⟨2,3,4,3,1,8,5⟩
def message : Reply := ⟨2,3,4,true,some [3],9⟩
theorem clear :
    consent .receipt note [message]=true ∧ consent .dispatch note [message]=false ∧
    consent .receipt note [{message with explicit:=false}]=false ∧
    consent .receipt note [{message with person:=1}]=false ∧
    consent .receipt note [{message with circle:=none}]=false ∧
    consent .receipt note [{message with circle:=some [5]}]=false ∧
    consent .receipt note [{message with day:=13}]=true ∧
    consent .receipt note [{message with day:=14}]=false ∧
    covers .byPerson true false = (some true,some false) ∧
    covers .whole true false = (some false,some false) ∧
    covers .byPerson false false = (some false,some false) ∧
    covers .whole false true = (some false,some true) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Assumption.Protection
