import Dogma.CessionDemand
set_option autoImplicit false
namespace Dogma.Cession.Mail.Holder
def Agrees (s : State) :=
  s.current.b.creditor=(s.history.getLast?.map Move.next).getD s.first

theorem keeps (b : Box) (s u : State) (x : Item Action) (q : Agrees s)
    (ok : next b s x=some u) : Agrees u := by
  unfold next at ok
  split at ok
  · contradiction
  · cases z : x.what with
    | pass m c a =>
      simp only [z] at ok
      split at ok
      · obtain ⟨w,h,_,rfl⟩ := (step_iff ..).mp ok
        obtain ⟨_,_,_,_,_,_,_,_,_,g,_⟩ := h
        simp [Agrees,g,List.getLast?_concat]
      · contradiction
    | pay d =>
      simp only [z] at ok
      split at ok
      · contradiction
      · cases ok; exact q

theorem throughout (s b xs z) (h : History b s xs z) : Agrees s → Agrees z := by
  induction h with
  | empty => exact id
  | add s u _ x _ ok _ ih => exact fun a => ih (keeps b s u x a ok)

theorem current (r b t xs z) (ok : review r b t xs=some z) :
    Agrees z := throughout _ _ _ _ ((checked ..).mp ok).2 rfl

theorem creditor_iff (r b t xs z) (ok : review r b t xs=some z) (p : Person) :
    z.current.b.creditor=p ↔
      (z.history.getLast?=none ∧ z.first=p) ∨
      ∃ m, z.history.getLast?=some m ∧ m.next=p := by
  have a := current _ _ _ _ _ ok
  unfold Agrees at a
  rw [a];cases z.history.getLast? <;> simp

theorem ends (r b t xs z m) (ok : review r b t xs=some z)
    (tail : z.history.getLast?=some m) (informed : last b t z.history=some m) :
    z.current.b.creditor=m.next ∧ target b t z.first z.history=m.next := by
  exact ⟨(creditor_iff _ _ _ _ _ ok _).mpr (Or.inr ⟨m,tail,rfl⟩),by simp [target,informed]⟩

theorem atRequest (r b t xs c m) (ok : Demand.FileAt r b t xs c m) :
    ∃ z, review r b t xs=some z ∧ 0 < z.current.b.units ∧
      z.current.b.creditor=m.next ∧ target b t z.first z.history=m.next := by
  obtain ⟨z,a,h,_,g,w,_⟩ := ok
  exact ⟨z,a,g,ends _ _ _ _ _ _ a w ((last_iff ..).mpr h)⟩

open Cession.Trials Mail.Trials
def back := {u with next:=3}
def again (letters : List Letter) (who : Person) :=
  runAt (inbox letters) [changeOf m, changeOf back, payAt 30 who 40 10 2]

theorem returnTrip :
    again [] 3=some (3,3,60,40,0,0) ∧
    again [] 6=some (3,3,100,0,0,40) ∧
    again [x] 6=some (3,6,60,0,40,0) ∧
    again [x,letter back 6 8 2] 6=some (3,3,100,0,0,40) ∧
    again [x,letter back 6 8 2] 3=some (3,3,60,40,0,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Holder
