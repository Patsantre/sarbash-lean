import Dogma.FutureHorizon
set_option autoImplicit false
namespace Dogma.Cession.Prospect

def ref (x : Sale) := x.right.b.key




def pair (x : Sale) := (x.right.b.deal, ref x)
def sphere (x : Sale) (xs : List Sale) : Choice → List Sale
  | .one => xs
  | .each => xs.filter (fun y => y.right.b.deal==x.right.b.deal)
  | .byEntry id _ _ => xs.filter (fun y => ref y==id)


theorem among (x xs v y) (m : y ∈ sphere x xs v) : y ∈ xs := by
  cases v <;> simp only [sphere,List.mem_filter] at m <;> first | exact m | exact m.1

theorem combined (x xs ys v) : sphere x (xs++ys) v=sphere x xs v ++ sphere x ys v := by
  have join (p : Sale → Bool) : (xs++ys).filter p=xs.filter p++ys.filter p := by
    induction xs with
    | nil => rfl
    | cons a u ih => cases g : p a <;> simp [List.filter_cons,g,ih]
  cases v <;> simp [sphere,join]

end Dogma.Cession.Prospect
