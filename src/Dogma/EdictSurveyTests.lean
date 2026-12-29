import Dogma.EdictSurvey
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Dogma.Edict.Passage.Picture
open Impediment.Surveys (examine)
theorem barred (s b t i r) (h : read s b t i=some (.legalQuestion,r)) :
    i<b.units ∧ r=reason s b t i ∧ r≠.canShip ∧
    ∃ x ∈ s.paths, physical b x=true := by
  cases m : surveyed s && decide (i<b.units) <;> simp [read,m] at h
  have u := (Bool.and_eq_true ..).mp m
  have a := (Bool.and_eq_true ..).mp u.1
  have b0 := (denial _ _ _ _ a.1).mp h.1
  have q := b0
  simp only [view,a.1,if_true,Edict.denial] at q
  refine ⟨of_decide_eq_true u.2,h.2.symm.trans (by simp [state,b0]),?_,q.2.2⟩
  intro h1
  have q1 := (mayShip ..).mp (h.2.trans h1)
  simp [b0] at q1

theorem cannotForce (s b t i) (h : state s b t i=.retained ∨ state s b t i=.closed) :
    view s b t i=.restricted := by
  cases v : view s b t i <;> simp [state,v] at h ⊢

namespace Tests
open Export
open Passage.Tests (both run)
def own := {both with wrongs:=[complaint,{complaint with concerns:=42}]}
def doubtful := {both with paths:=[{route with action:={route.action with legal:=false}}]}
def out := {both with paths:=[{route with action:={route.action with possible:=false}}]}
theorem exportBan :
    read both goods ⟨9,99⟩ 3=some (.possible,.canShip) ∧
    read both goods (day 10) 3=some (.legalQuestion,.closed) ∧
    read both goods (day 10) 6=some (.possible,.canShip) ∧
    read both goods (day 10) 10=none ∧
    read own goods (day 10) 3=some (.legalQuestion,.retained) ∧
    read {both with wrongs:=[complaint]} goods (day 10) 3=some (.legalQuestion,.causeOpen) ∧
    read {both with allActs:=false} goods (day 10) 3=none ∧
    read {both with allPaths:=false} goods (day 10) 3=some (.missing,.needFacts) ∧
    read {both with paths:=route::via::[{via with area:=8}]} goods (day 10) 3=some (.possible,.canShip) ∧
    read doubtful goods (day 10) 3=none ∧
    read out goods (day 10) 3=some (.temporary,.physicalGap) ∧
    run both=some (6,4,0,0,0,0) ∧ run own=some (6,0,4,0,0,0) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Edict.Passage.Picture
