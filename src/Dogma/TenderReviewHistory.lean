import Dogma.OwnDeliveryTenderProof


set_option autoImplicit false
namespace Dogma.Cession.OwnDelivery.Tender.Later
open Mail Redress

def seen (xs : List (Item Action)) (t : Moment) :=
  xs.filter fun x => x.time.through t

theorem twice (xs : List (Item Action)) (u t : Moment) (h : u.through t = true) :
    seen (seen xs t) u = seen xs u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases a : x.time.through t
    · have z : x.time.through u = false := by
        apply Bool.eq_false_iff.mpr
        intro k
        have e := Bool.eq_false_iff.mp a
        simp only [Ne,Moment.through_iff] at e h k
        omega
      simp [seen,List.filter,a,z] at ih ⊢
      exact ih
    · cases c : x.time.through u <;> simp [seen,List.filter,a,c] at ih ⊢ <;> exact ih

theorem earlier {xs : List (Item Action)} (ord : Trace.Admissible xs) (u : Moment) :
    ∃ ys, xs = seen xs u ++ ys := by
  induction ord with
  | nil => exact ⟨[],rfl⟩
  | cons x xs _ h ih =>
    cases a : x.time.through u
    · have none : seen (x::xs) u = [] := by
        apply List.filter_eq_nil.mpr
        intro y m
        rcases List.mem_cons.mp m with rfl | g
        · simp [a]
        have lt := (h y g).2
        have e := Bool.eq_false_iff.mp a
        simp only [Ne,Moment.through_iff] at e ⊢
        omega
      exact ⟨_,by rw [none,List.nil_append]⟩
    · obtain ⟨ys,eq⟩ := ih
      exact ⟨ys,by simpa [seen,List.filter,a] using congrArg (List.cons x) eq⟩

theorem chain (b s xs ys) :
    run b s (xs ++ ys) = (run b s xs).bind (fun u => run b u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,run]
    cases next b s x <;> simp [ih]

theorem continuation (f : File) (u t : Moment) (s z : State)
    (time : u.through t = true) (first : review f.initial f.box u f.trail = some s)
    (last : review f.initial f.box t f.trail = some z) :
    ∃ ys, seen f.trail t = seen f.trail u ++ ys ∧ History f.box s ys z ∧
      assigned z = assigned s ∧ paid z = paid s + cash ys := by
  obtain ⟨ord,h⟩ := (Mail.checked ..).mp last
  obtain ⟨ys,e⟩ := earlier ord u
  change seen f.trail t = seen (seen f.trail t) u ++ ys at e
  rw [twice _ _ _ time] at e
  have x : run f.box (beginAt f.initial) (seen f.trail u) = some s :=
    (run_iff ..).mpr ((Mail.checked ..).mp first).2
  have y : run f.box (beginAt f.initial) (seen f.trail t) = some z := (run_iff ..).mpr h
  rw [e,chain,x] at y
  have g : History f.box s ys z := (run_iff ..).mp y
  exact ⟨ys,e,g,Mail.balance _ _ _ _ g⟩

end Dogma.Cession.OwnDelivery.Tender.Later
