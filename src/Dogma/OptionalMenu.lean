import Dogma.OptionalTerms
set_option autoImplicit false
namespace Dogma.Optional.Menu
open Alternative

theorem principalOnly (x : Text) (z : Pair) (h : classify x = .optional z) (t : Moment) (i : Act) :
    menu t x i = some true ↔ i = z.principal := by simp [menu,h]

theorem reserveNever (x : Text) (z : Pair) (h : classify x = .optional z) (t : Moment) :
    menu t x z.backup = some false := by
  have k := (optional_iff x z).mp h
  have n : z.principal ≠ z.backup := k.2.2.2.2.2.1
  simp [menu,h,Ne.symm n]



theorem noDelivery (v : View) (a : Case) (t : Moment) (e : Event)
    (late : e.time.through a.deadline = false) (actor : e.what.actor = a.d)
    (mode : e.what.act.mode = .abstain) (r : v.after = .performance) :
    can v a t e = false := by
  have no : form v a e = false := by
    cases w : e.what.way <;> simp [form,said,w,late,r,actor,Bond.direct,owes,mode]
  simp [can,no]

def trial := {(contract .creditor) with acts:=[cookies 7,refrain]}
def say := oral 42 10 20 refrain 8 4
def asSpeech : View := {after:=.expression}

theorem twoWays :
    maySelect {} trial cut [] 10 refrain = true ∧
    can {} trial cut say = false ∧ can asSpeech trial cut say = true ∧
    state {} trial cut [say] = some (.free 10) ∧
    state asSpeech trial cut [say] = some (.fixed say) ∧
    can {} trial cut (hand 42 7 8 4) = true ∧
    menu cut optional work = some false ∧ menu cut alternative work = some true := by
  repeat' first | apply And.intro | rfl
end Dogma.Optional.Menu
