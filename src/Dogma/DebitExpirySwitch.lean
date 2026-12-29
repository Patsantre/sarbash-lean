import Dogma.DebitExpiryTests
set_option autoImplicit false
namespace Dogma.DebitExpiry



theorem substitute (g h : Grant) (o : Secondary.Means.Instant.Order)
    (keys : h.number ≠ g.number) (past : g.right o=.no) :
    Book.access ⟨g,some h⟩ o=h.right o := by
  have a : Book.distinct ⟨g,some h⟩=true := by simp [Book.distinct,keys,Option.all]
  have b : Book.additional ⟨g,some h⟩ o=h.right o := rfl
  rw [Book.access,if_pos a,past,b]
  cases h.right o <;> rfl

namespace Tests
set_option maxHeartbeats 9800000
set_option maxRecDepth 19000
def nextRight (u : Moment) : Book :=
  ⟨expiry.cited,some {other with issued:={other.issued with atTime:=u}}⟩

theorem sameSecond :
    rows (nextRight day7) (part 55) 2=[(true,(.yes,0,57,55,0),true)] ∧
    rows (nextRight day7) (part 55) 3=[(true,(.no,0,57,55,0),false)] ∧
    rows (nextRight ⟨7,2⟩) (part 55) 57=[(false,(.yes,0,57,0,0),true)] ∧
    rows uncertain (part 55) 2=
      [(false,(.yes,0,57,0,0),true),(true,(.yes,0,57,55,0),true)] ∧
    rows uncertain (part 55) 3=
      [(false,(.unknown,0,57,0,0),true),(true,(.unknown,0,57,55,0),false)] ∧
    rows uncertain (part 55) 58=
      [(false,(.no,0,57,0,0),false),(true,(.no,0,57,55,0),false)] := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.DebitExpiry
