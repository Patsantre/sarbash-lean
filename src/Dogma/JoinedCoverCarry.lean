import Dogma.JoinedCoverLimits
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments.Backstop
open Cession Offset
open Dogma.Personal




def document (f : Events) (y : Conclusion) :=
  req f.right.acquired.b f.security.provider f.security.limit y.written

def afterSetoff (f : Events) (p : Plan) (y : Conclusion) :=
  match p.toward with
  | .free => f.security.limit
  | .covered => f.security.limit - y.setoff.used

def current (f : Events) (p : Plan) (y : Conclusion) :=
  (Backing.capacity (document f y)).map (min (afterSetoff f p y))

theorem adjusted (b p y) (h : (p,y) ∈ (evaluate b).decisions) :
    current b.original p y = some y.secondPart.balance.secured ∧
    y.secondPart.balance.secured = min (afterSetoff b.original p y) y.written := by
  have d := (compatible b p y h).1
  have e := (bothOrders b p y h).2.1
  simp only [current,document,d,Option.map_some,Option.some.injEq,afterSetoff]
  cases j : p.toward <;> rw [j] at e <;> simp at e ⊢ <;> omega

theorem excessive (b p y) (h : (p,y) ∈ (evaluate b).decisions) :
    y.secondPart.balance.secured < min b.original.security.limit y.written ↔
      p.toward = .covered ∧ 0 < y.setoff.used ∧
        b.original.security.limit - y.setoff.used < y.written := by
  have a := (adjusted b p y h).2
  have pos : 0 < b.original.security.limit := (samePlan b p y h).2.1.1.2.1.2.2.1
  rw [a]
  cases j : p.toward <;> simp [afterSetoff,j] <;> omega

def filed (f : Events) (p : Plan) (n : Nat) :=
  if f.presented p then min n f.court.amount else 0

theorem kept (b p y) (h : (p,y) ∈ (evaluate b).decisions) :
    (current b.original p y).map (filed b.original p) = some y.preserved := by
  rw [(adjusted b p y h).1,(samePlan b p y h).1]
  rfl

theorem beforeClose (b p y) (h : (p,y) ∈ (evaluate b).decisions)
    (a : b.original.InTime) :
    y.preserved = min (min (afterSetoff b.original p y) y.written) b.original.court.amount := by
  have x := kept b p y h
  rw [(adjusted b p y h).1,(adjusted b p y h).2] at x
  change some (filed _ _ _) = some _ at x
  have z := (Option.some.inj x).symm
  rw [filed,if_pos ((b.original.timely p).mpr a)] at z
  exact z

theorem missed (b p y) (h : (p,y) ∈ (evaluate b).decisions) (a : ¬ b.original.InTime) :
    y.preserved = 0 := by
  have x := kept b p y h
  rw [(adjusted b p y h).1] at x
  have m := mt (b.original.timely p).mp a
  change some (filed _ _ _) = some _ at x
  have z := (Option.some.inj x).symm
  rw [filed,if_neg m] at z
  exact z

end Dogma.Joined.Payments.Backstop
