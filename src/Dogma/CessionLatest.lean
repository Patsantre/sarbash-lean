import Dogma.CessionLetters
set_option autoImplicit false
namespace Dogma.Cession.Mail



def last (b : Box) (t : Moment) : List Move → Option Move
  | [] => none
  | m :: xs => match last b t xs with
    | some a => some a
    | none => if seen b t m then some m else none

def Silent (b : Box) (t : Moment) (ms : List Move) := ∀ m ∈ ms, seen b t m = false

theorem none_iff (b : Box) (t : Moment) (ms : List Move) :
    last b t ms = none ↔ Silent b t ms := by
  induction ms with
  | nil => simp [last,Silent]
  | cons m ms ih =>
    have u : Silent b t (m::ms) ↔ seen b t m = false ∧ Silent b t ms := by simp [Silent]
    rw [u,←ih,last]
    cases last b t ms <;> simp

def Final (b : Box) (t : Moment) (ms : List Move) (x : Move) :=
  seen b t x = true ∧ ∃ pre post, ms = pre ++ x::post ∧ Silent b t post

theorem last_iff (b : Box) (t : Moment) (ms : List Move) (x : Move) :
    last b t ms = some x ↔ Final b t ms x := by
  constructor
  · induction ms with
    | nil => simp [last]
    | cons m ms ih =>
      rw [last]
      cases k : last b t ms with
      | some a =>
        intro h
        obtain ⟨e,u,v,hv,g⟩ := ih (k.trans h)
        exact ⟨e,m::u,v,by simp [hv],g⟩
      | none =>
        cases e : seen b t m
        · simp [e]
        · simp [e];intro h;subst x;exact ⟨e,[],ms,rfl,(none_iff ..).mp k⟩
  · rintro ⟨h,u,v,rfl,n⟩
    induction u with
    | nil => simp [last,(none_iff ..).mpr n,h]
    | cons m rest ih => simp [last,ih]

theorem unique (b : Box) (t : Moment) (ms : List Move) (x y : Move)
    (a : Final b t ms x) (c : Final b t ms y) : x=y :=
  Option.some.inj (((last_iff ..).mpr a).symm.trans ((last_iff ..).mpr c))

def target (b : Box) (t : Moment) (origin : Person) (ms : List Move) :=
  match last b t ms with | some m => m.next | none => origin

theorem target_iff (b : Box) (t : Moment) (o : Person) (ms : List Move) (p : Person) :
    target b t o ms = p ↔
      (Silent b t ms ∧ o=p) ∨ ∃ m, Final b t ms m ∧ m.next=p := by
  simp only [target,←none_iff,←last_iff]
  cases last b t ms <;> simp

def gaps (b : Box) (t : Moment) (ms : List Move) :=
  match last b t ms with
  | none => []
  | some y => ms.filter (fun (m : Move) => m.date.through y.date && !clear b t m)

theorem gaps_iff (b : Box) (t : Moment) (ms : List Move) (m : Move) :
    m ∈ gaps b t ms ↔ ∃ y, Final b t ms y ∧ m ∈ ms ∧ m.date.through y.date = true ∧
      clear b t m = false := by
  simp only [gaps,←last_iff]
  cases last b t ms <;> simp [List.mem_filter,and_assoc]

theorem prior (b : Box) (t : Moment) (o : Person) (m : Move) (different : m.next ≠ o) :
    target b t o [m] = o ↔ ∀ x ∈ b.letters, ¬Effective b.view m t x := by
  rw [show (∀ x ∈ b.letters, ¬Effective b.view m t x) ↔ ¬seen b t m = true by simp [notified]]
  cases h : seen b t m <;> simp [target,last,h,different]
end Dogma.Cession.Mail
