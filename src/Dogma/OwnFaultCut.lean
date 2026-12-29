import Dogma.OwnFaultTests


set_option autoImplicit false
namespace Dogma.Defects.OwnFault

def receiptsAt (x : Input) (xs : Receipts) :=
  xs.filter fun e => e.time.through x.c.asOf

def asOf (v : Reading) (x : Input) (f : Files) (z : Expense) (xs : Receipts) :=
  evaluate v x f z (receiptsAt x xs)

theorem at_iff (v x f z xs g b a) : asOf v x f z xs = some (g,b,a) ↔
    Recoverable x f z (receiptsAt x xs) g b a := evaluate_iff ..

theorem future (v x f z xs e) (h : e.time.through x.c.asOf = false) :
    asOf v x f z (xs ++ [e]) = asOf v x f z xs := by
  have q (ys : Receipts) : receiptsAt x (ys ++ [e]) = receiptsAt x ys := by
    induction ys with
    | nil => simp [receiptsAt,List.filter,h]
    | cons d ds ih =>
      cases m : d.time.through x.c.asOf <;> simp [receiptsAt,List.filter,m] at ih ⊢ <;> exact ih
  rw [asOf,q,asOf]

theorem old (v x f z xs) (h : ∀ e ∈ xs, e.time.through x.c.asOf = true) :
    asOf v x f z xs = evaluate v x f z xs := by
  have q : receiptsAt x xs = xs := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      have p := ih (fun a m => h a (List.mem_cons_of_mem _ m))
      simp [receiptsAt,List.filter,h d (by simp)] at p ⊢
      exact p
  rw [asOf,q]

namespace Tests
def lateCopy := {first with time := ⟨11,0⟩}

theorem twoQuestions :
    run d (partials ++ [lateCopy]) = none ∧
    asOf .context d (files d) bill (partials ++ [lateCopy]) =
      some (.preparation,money 10 40,⟨25,15,0⟩) ∧
    asOf .context t (files t) bill (partials ++ [lateCopy]) =
      some (.independent,money 30 40,⟨25,15,0⟩) ∧
    asOf .context d (files d) bill (partials ++ [first]) = none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Defects.OwnFault
