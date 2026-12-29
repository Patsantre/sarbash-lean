import Dogma.PrincipalReceipt
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Optional.Copy
open Alternative




inductive Additional where
  | noMore
  | confirmation (e : Step)
  | separate (e : Step)

def read (b : Tender) (d s : Option Step) : Additional → Option Time.History
  | .noMore => some ⟨none,none,d,s,some b⟩
  | .confirmation e => if e = b.start then some ⟨none,none,d,s,some b⟩ else none
  | .separate e => if e.uid = b.start.uid then none else some ⟨some e,none,d,s,some b⟩

def check (r : Time.Rule) (x : Text) (z : Pair) (t : Moment)
    (b : Tender) (d s : Option Step) (w : Additional) :=
  (read b d s w).bind (decision r x z t)

theorem confirm (r x z t b d s) :
    check r x z t b d s (.confirmation b.start) = check r x z t b d s .noMore := by
  simp [check,read]

theorem distinct (b : Tender) (d s) (e : Step) :
    (read b d s (.separate e)).isSome = true ↔ e.uid ≠ b.start.uid := by
  by_cases h : e.uid=b.start.uid <;> simp [read,h]

theorem reserved (r : Time.Rule) (x : Text) (z : Pair) (t : Moment) (b : Tender) (d s : Option Step) :
    decision r x z t ⟨none,some b.start,d,s,some b⟩ =
    check r x z t b d s .noMore := by
  simp [check,read,decision,Time.reply,Time.compatible,Time.identifiers,Time.startOf,Time.tie,
    Time.undecided,Time.alreadyBlocked,Time.claim,Time.commenced,Time.usable,
    Time.principalBegun,Time.settled,Time.discrepancy,Time.principalReceipt,Option.any,Option.all]

open Examples
theorem exampleFive (r : Time.Rule) :
    decision r optional clause time {withPayment actual with primary:=some actual.start} = some .inconsistent ∧
    decision r optional clause time {withPayment actual with reserve:=some actual.start} = some .replacementDone ∧
    check r optional clause time actual none none (.confirmation actual.start) = some .replacementDone ∧
    check r optional clause time actual none none (.confirmation {actual.start with deal:=18}) = none ∧
    check r optional clause time actual none none (.separate actual.start) = none := by
  cases r <;> repeat' first | apply And.intro | rfl
end Dogma.Optional.Copy
