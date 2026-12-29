import Dogma.ElectionClock
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Alternative.Clock

theorem momentOnly (v : View) (a t) (before after : List Event) (x : Event) (l u) (e : x.what.way=.written l) :
    decideAt v a t (before++x::after)=decideAt v a t (before++{x with time:=u}::after) := by
  have k : row v.count t x=row v.count t {x with time:=u} := by
    simp [row,moment,e]
  have same : timeline v.count t (before++x::after) =
      timeline v.count t (before++{x with time:=u}::after) := by
    induction before with
    | nil => simp [timeline,k]
    | cons y ys ih => simp [timeline,ih]
  have d : (before++x::after).all coherent=(before++{x with time:=u}::after).all coherent := by
    clear same
    induction before with
    | nil => simp [coherent,e]
    | cons y ys ih => simp [ih]
  simp [decideAt,same,d]

def both (xs : List Event) (v : View := {}) :=
  (decideAt {v with count:=.sent} bake cut xs,decideAt {v with count:=.reached} bake cut xs)
def one := Decision.decided (.claim (owes bake (cookies 7)))
def two := Decision.decided (.claim (owes bake (cookies 8)))
def later := letter 1 10 20 (cookies 7) ⟨8,1⟩ none

theorem sameLetter :
    both [packet 2,act8]=(one,one) ∧ both [packet 2 .sent,act8]=(one,one) ∧
    both [act8,packet 2]=(one,one) ∧
    both [act8,{packet 2 with time:=⟨99,7⟩}]=(one,one) ∧
    both [packet 6,act8]=(one,two) ∧ both [act8,packet 6]=(one,two) ∧
    both [lead 2,act8]=(two,one) ∧ both [lead 2,act8] strict=(two,two) ∧
    both [later,act8]=(one,two) ∧ both [later]=(one,.decided (.selectOne 20)) ∧
    both [packet 8,act8]=(one,two) := by
  repeat' first | apply And.intro | rfl

theorem mixed :
    both [act8,packet 5]=(one,.orderOpen) ∧
    both [later,packet 2]=(.duplicate,.duplicate) ∧
    both [broken .sent,act8]=(.impossibleDates,.impossibleDates) ∧
    both [hand 3 7 8 6,act8,packet 2]=(.decided .discharged,.decided .discharged) ∧
    both [act8,hand 3 7 8 6,packet 7]=(.decided .discharged,two) ∧
    both [act8,act7 3]=(one,one) ∧ both [act8,act7 4]=(two,two) := by
  repeat' first | apply And.intro | rfl

end Dogma.Alternative.Clock
