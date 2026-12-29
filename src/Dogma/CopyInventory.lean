import Dogma.CopyRecourseTests
import Dogma.OptionalDesk



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside.Copy.Inventory
open Call.Bundle.Revision (Closed fill witness)
open Call (Annexure)

def leaves (x : File) := x.request.main.annexes
def put (x : File) (xs : List Annexure) :=
  {x with request:={x.request with main:={x.request.main with annexes:=xs}}}

theorem allSettled (xs ys) (h : Closed xs ys) :
    ys.all (fun a => a.conforms.isSome)=true := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [Call.Bundle.Revision.set,ih]

theorem sameContent (xs ys) (h : Closed xs ys) (f : Annexure → Bool)
    (k : ∀ a b, f (Call.Bundle.Revision.set b a)=f a) : ys.any f=xs.any f := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [k,ih]

theorem sameShape (x xs) (h : Closed (leaves x) xs) :
    lack (put x xs)=lack x := by
  have m := sameContent _ _ h (fun a => decide (x.request.ground ∈ a.stated)) (by intros;rfl)
  have k : (fun r => !(xs.any (fun a => fits a r)))=
      (fun r => !((leaves x).any (fun a => fits a r))) := by
    funext r
    rw [sameContent _ _ h (fun a => fits a r) (by intros;rfl)]
  simp only [lack,put,Call.mentions,Call.written,rule,m,k]
  rfl

theorem inventory (x : File) (xs) (h : Closed (leaves x) xs) :
    Call.Bundle.known (put x xs).request=x.request.main.inventoryKnown := by
  simp [Call.Bundle.known,put,allSettled _ _ h]

theorem sameAct (x xs ys) (h : Closed (leaves x) xs) (g : Closed (leaves x) ys) :
    actual (put x xs)=actual (put x ys) := by
  simp only [actual,Call.Bundle.ready,inventory _ _ h,inventory _ _ g]
  rfl

theorem fixed (xs : List Annexure) (h : xs.all (fun a => a.conforms.isSome)=true) :
    Closed xs xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    have p := Bool.and_eq_true _ _ |>.mp (show a.conforms.isSome && xs.all (fun x => x.conforms.isSome) from h)
    have q : Call.Bundle.Revision.set false a=a := by
      cases a with
      | mk k f c s =>
        cases c <;> first | rfl | contradiction | simp_all
    have t := Closed.cons a false (ih p.2)
    rw [q] at t
    exact t

end Dogma.Guarantee.Recourse.Inside.Copy.Inventory
