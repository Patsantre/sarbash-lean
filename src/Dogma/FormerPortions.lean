import Dogma.FormerPeriodLimit



set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period.Portions

inductive Portion where
  | before (c : Cover)
  | interest
  deriving Repr, DecidableEq

inductive Measure where
  | gross
  | afterLimit
  deriving Repr, DecidableEq

structure Agreement where
  loan : Loan
  firstDay : Nat
  portion : Portion
  test : Measure

def former (f : Record) : Agreement := ⟨f.loan,f.initialDay,.before f.cover,.gross⟩




def book (a : Agreement) : Record :=
  ⟨a.loan,a.firstDay,match a.portion with | .before c => c | .interest => .both⟩

def accepted (a : Agreement) (t : Text) :=
  match a.portion with
  | .before c => t.value c
  | .interest => Volume.value t.parts (fun c => decide (c = Obligations.Surety.Component.interest))

theorem interest (a t) (p : a.portion = .interest) :
    accepted a t = t.edition.price.principal * t.edition.price.percent * t.days ∧
    accepted a t + t.value .principal = t.value .both := by
  have eq : accepted a t = t.edition.price.principal * t.edition.price.percent * t.days := by
    simp [accepted,p,Volume.value,Volume.slice,Volume.net,Text.parts]
  exact ⟨eq,by rw [eq,(amount t).1,(amount t).2,Nat.add_comm]⟩

theorem part (a t) : accepted a t ≤ t.value .both := by
  cases e : a.portion with
  | before c => simpa [accepted,e] using included t c
  | interest => rw [← (interest a t e).2]; exact Nat.le_add_right _ _

def initial (a : Agreement) : State :=
  ⟨(book a).original,(book a).original,accepted a (book a).original⟩

def price (a : Agreement) (n : Nat) :=
  match a.test with
  | .gross => n
  | .afterLimit => min (1000*a.loan.cap) n

def Risk (a : Agreement) (s : State) (x : Edit) :=
  price a s.room < price a (accepted a x.text) ∨ x.row.timeRisk=true ∨ x.row.otherHarm=true

def step (a : Agreement) (s : State) (x : Edit) (b : Bool) :=
  let n := accepted a x.text
  if !b && (decide (price a s.room < price a n) || x.row.timeRisk || x.row.otherHarm) then
    State.mk x.text s.basis (min s.room n)
  else State.mk x.text x.text n

def Agreed (a : Agreement) (s : State) (x : Edit) (b : Bool) (z : State) :=
  z.debt=x.text ∧
    ((b=false ∧ Risk a s x ∧ z.basis=s.basis ∧
       z.room=min s.room (accepted a x.text)) ∨
     ((b=true ∨ ¬ Risk a s x) ∧ z.basis=x.text ∧ z.room=accepted a x.text))

theorem step_iff (a s x b z) : step a s x b=z ↔ Agreed a s x b z := by
  have cond :
      (!b && (decide (price a s.room < price a (accepted a x.text)) ||
        x.row.timeRisk || x.row.otherHarm))=true ↔ b=false ∧ Risk a s x := by
    simp [Risk,or_assoc]
  rcases z with ⟨d,l,n⟩
  unfold step Agreed
  dsimp only
  split <;> rename_i h
  · obtain ⟨rfl,k⟩ := cond.mp h
    simp [k,eq_comm]
  rw [cond] at h
  cases b with
  | false =>
    have no : ¬ Risk a s x := fun e => h ⟨rfl,e⟩
    simp [no,eq_comm]
  | true => simp [eq_comm]

theorem adverse (a s x z) (bad : Risk a s x) :
    step a s x false=z ↔ z.debt=x.text ∧ z.basis=s.basis ∧
      z.room=min s.room (accepted a x.text) := by simp [step_iff,Agreed,bad]

theorem onlyInterest (a s x) (i : a.portion=.interest) (k : a.test=.gross)
    (increase : s.room < x.text.edition.price.principal *
      x.text.edition.price.percent * x.text.days) :
    step a s x false = ⟨x.text,s.basis,s.room⟩ := by
  rw [← (interest a x.text i).1] at increase
  have risk : Risk a s x := .inl (by simpa [price,k] using increase)
  exact (adverse a s x _ risk).mpr ⟨rfl,rfl,(Nat.min_eq_left (Nat.le_of_lt increase)).symm⟩

theorem sameStep (f s x b) : step (former f) s x b = stepAt f s x b := rfl

end Dogma.Personal.Amend.FormerRate.Period.Portions
