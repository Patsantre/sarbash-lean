import Dogma.ElectionClockCases
import Dogma.OptionalMenu
set_option autoImplicit false
namespace Dogma.Optional.Doubt
open Alternative


inductive Outcome where
  | qualified (r : Regime)
  | applied (d : Clock.Decision)
  deriving Repr, DecidableEq

def examine (x : Text) (v : View) (t : Moment) (xs : List Event) :=
  if classify x=.alternative then Outcome.applied (Clock.decideAt v x.terms t xs)
  else .qualified (classify x)

theorem full (x v t xs d) :
    examine x v t xs=.applied d ↔
      (x.evaluated=.clearAlternative ∨ x.evaluated=.doubt) ∧
      Admissible x.terms ∧ Clock.decideAt v x.terms t xs=d := by
  by_cases h : classify x=.alternative <;> simp [examine,← and_assoc,← alternative_iff,h]

theorem same (x : Text) (h : x.evaluated=.doubt) (ok : Admissible x.terms) (v t xs) :
    examine x v t xs = examine {x with evaluated:=.clearAlternative} v t xs := by
  simp [examine,alternative_iff,h,ok]

theorem before (x v t xs p) :
    examine x v t xs=.applied (.decided (.selectOne p)) ↔
      let ys := Clock.timeline v.count t xs
      (x.evaluated=.clearAlternative ∨ x.evaluated=.doubt) ∧
      (∀ e ∈ xs, coherent e=true) ∧ EventKeys.Unique (xs.map Item.uid) ∧
      Well x.terms t ys ∧ (∀ e ∈ ys, ¬ Effective v x.terms t e) ∧
      beforeChoice v.reading x.terms t=p := by
  have ask (a ys) : result v a t ys=some (.selectOne p) ↔ state v a t ys=some (.free p) := by
    unfold result
    cases state v a t ys with
    | none => simp
    | some s =>
      cases s <;> simp
      split <;> simp
  simp only [full,Clock.decided_iff,ask,free_iff]
  constructor
  · rintro ⟨m,_,c,k,_,h⟩
    exact ⟨m,c,k,h⟩
  · rintro ⟨m,c,k,w,g,a⟩
    exact ⟨m,w.1,c,k,w.2.2.1,w,g,a⟩

def five : Text := ⟨many,.doubt,false⟩
def checkAt (xs : List Event) (x := five) (v : View := {}) := examine x v cut xs

theorem history :
    checkAt []=.applied (.decided (.selectOne 20)) ∧
    checkAt [act7 3,act8]=.applied (.decided (.claim (owes many (cookies 7)))) ∧
    checkAt [act7 4,act8]=.applied (.decided (.claim (owes many (cookies 8)))) ∧
    checkAt [act8,packet 6]=.applied (.decided (.claim (owes many (cookies 8)))) ∧
    checkAt [act8,packet 6] five {count:=.sent}=.applied (.decided (.claim (owes many (cookies 7)))) ∧
    checkAt [act8,packet 5]=.applied .orderOpen ∧
    checkAt [hand 1 11 8 3,act8]=.applied (.decided .discharged) ∧
    checkAt [act8] {five with evaluated:=.incomplete}=.qualified .unexamined ∧
    checkAt [act8] {five with evaluated:=.inconsistent}=.qualified .inconsistent ∧
    checkAt [act8] optional=.qualified (.optional clause) ∧
    checkAt [act8] onlyMoney=.qualified .ordinary := by
  repeat' first | apply And.intro | rfl

end Dogma.Optional.Doubt
