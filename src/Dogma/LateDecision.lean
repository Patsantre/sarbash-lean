import Dogma.LateSeparate
set_option autoImplicit false
namespace Dogma.Redress.Delay



def afterLetter (c : Calendar) (i : InterestCase) (t : Moment) :=
  if used c i t then
    match i.letter with
    | none => c
    | some r => recordEnd .exclusion c i.portion i.lost.occurred t r
  else c

structure Decision where
  initial : Calendar
  exercised : Bool
  available : Bool
  remedy : Option Bond
  result : Calendar

def decideOnce (v : Scope) (c : Calendar) (i : InterestCase) (a : Fault.File)
    (t : Moment) (l : Loss) : Decision :=
  ⟨c,used c i t,canStill c i t,compensation v c i a t l,afterLetter c i t⟩

theorem effect (v c i a t l r n d) (p : i.letter=some r) :
    openAt (decideOnce v c i a t l).result n d=true ↔
      openAt c n d=true ∧
        (used c i t=true → i.portion.covers n=true → d.earlier r.received=true) := by
  cases e : used c i t
  · simp [decideOnce,afterLetter,e]
  · obtain ⟨_,s,eq,h⟩ := (used_iff ..).mp e
    rw [p] at eq
    cases eq
    simp [decideOnce,afterLetter,e,p,remaining,h]

theorem cannotRenew (v c i a t l t') (first : (decideOnce v c i a t l).exercised=true) :
    used (decideOnce v c i a t l).result i t'=false := by
  change used c i t=true at first
  obtain ⟨_,r,p,_⟩ := (used_iff ..).mp first
  rw [←Bool.not_eq_true,used_iff]
  rintro ⟨_,s,e,h⟩
  rw [p] at e
  cases e
  obtain ⟨_,lt,_,stay,_⟩ := (refusal ..).mp h
  have here := stay _ (Nat.le_refl _) lt
  have bad := ((effect _ _ _ _ _ _ _ _ _ p).mp here).2 first
    (by simp [Part.covers,lt])
  simp [Moment.earlier] at bad

theorem attachedDecision (c i a t l b) :
    (decideOnce .attached c i a t l).remedy=some b ↔
      (decideOnce .attached c i a t l).exercised=true ∧
      (decideOnce .autonomous c i a t l).remedy=some b := dependent_iff ..

theorem uniqueAmount (v c i a t l b) (h : (decideOnce v c i a t l).remedy=some b) :
    delayLoss c i.portion a t l=some b :=
  ((combination ..).mp h).2.2.1

theorem sameClaim (c i a t l b b') (p : (decideOnce .attached c i a t l).remedy=some b)
    (q : (decideOnce .autonomous c i a t l).remedy=some b') : b=b' :=
  Option.some.inj (((attachedDecision ..).mp p).2.symm.trans q)

namespace Trials
open Fault.Trials (day)
def letterCase : InterestCase :=
  ⟨⟨sale,day 7,day 2,.yes⟩,all,some (refusalAt 4 7)⟩
def decision (v c i) := decideOnce v c i (fault 2 false) (day 8) (loss true)
def readDecision (v c i) :=
  let a := decision v c i
  (a.exercised,a.available,a.remedy.map Bond.units,left a.result,used a.result i (day 8))
theorem original :
    let c := history 2 5 8
    let noLetter := {letterCase with letter:=none}
    let partialCase := {letterCase with portion:=side 0}
    let after := (decision .attached c partialCase).result
    readDecision .attached c letterCase=(true,false,some 40,0,false) ∧
    readDecision .autonomous c letterCase=(true,false,some 40,0,false) ∧
    readDecision .attached c noLetter=(false,true,none,2,false) ∧
    readDecision .autonomous c noLetter=(false,true,some 40,2,false) ∧
    readDecision .attached accepted letterCase=(false,false,none,0,false) ∧
    readDecision .attached c partialCase=(true,false,some 40,1,false) ∧
    openAt after 0 (day 6)=true ∧ openAt after 0 (day 7)=false ∧
    openAt after 1 (day 7)=true := by
  intro c noLetter partialCase after
  repeat' first | apply And.intro | rfl
theorem merged :
    let b := {sale with creditor:=3}
    let c := {base with debt:=b}
    let i := {letterCase with lost:={letterCase.lost with debt:=b},letter:=some (refusalAt 3 7)}
    optionAt c i (day 8)=false ∧ used c i (day 8)=false ∧
    readDecision .attached c i=(false,false,none,2,false) := by
  intro b c i; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Delay
