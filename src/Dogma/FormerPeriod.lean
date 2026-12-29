import Dogma.FormerRateChain
import Dogma.SuretyTotal




set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period

inductive Cover where | principal | both deriving DecidableEq, Repr
structure Text where
  edition : Edition
  firstDay : Nat
  deriving DecidableEq, Repr

def Text.days (x : Text) := x.edition.price.due-x.firstDay
def Text.parts (x : Text) : Volume.Claim :=
  let p := x.edition.price
  ⟨1000*p.principal,p.principal*p.percent*x.days,0,0,0⟩
def Text.value (x : Text) (c : Cover) :=
  Volume.value x.parts (match c with | .principal => Volume.debt | .both => Volume.all)

theorem amount (x : Text) :
    x.value .principal=1000*x.edition.price.principal ∧
    x.value .both=1000*x.edition.price.principal+
      x.edition.price.principal*x.edition.price.percent*x.days := by
  simp [Text.value, Text.parts,(Volume.whole _).1,(Volume.whole _).2.1]

theorem wholePeriod (x : Text) (full : x.days=10) :
    x.value .both=10*x.edition.price.total := by
  rw [(amount x).2,full,Price.total,Nat.mul_add,← Nat.mul_assoc 10 100,Nat.mul_comm _ 10]

theorem included (x : Text) (c : Cover) : x.value c ≤ x.value .both := by
  cases c with
  | both => exact Nat.le_refl _
  | principal => rw [(amount x).1,(amount x).2]; exact Nat.le_add_right ..

structure Record where
  loan : Loan
  initialDay : Nat
  cover : Cover

def Record.original (f : Record) : Text := ⟨f.loan.first,f.initialDay⟩

structure Edit where
  row : Update
  firstDay : Nat
  citedDay : Option Nat

def Edit.text (x : Edit) : Text := ⟨x.row.version,x.firstDay⟩
def dated (t : Text) :=
  decide (t.edition.day ≤ t.firstDay ∧ t.firstDay ≤ t.edition.price.due ∧ t.days ≤ 10)
def matched (x : Edit) :=
  x.citedDay == Option.map (fun _ => x.firstDay) x.row.letter

def check (f : Record) (n : Nat) (x : Edit) :=
  valid f.loan n x.row && dated x.text && matched x

theorem check_iff (f n x) :
    check f n x=true ↔ Valid f.loan n x.row ∧
      x.row.version.day ≤ x.firstDay ∧ x.firstDay ≤ x.row.version.price.due ∧
      x.row.version.price.due-x.firstDay ≤ 10 ∧
      x.citedDay = Option.map (fun _ => x.firstDay) x.row.letter := by
  simp [check,valid_iff,dated,Text.days,Edit.text,matched,and_assoc]

structure State where
  debt : Text
  basis : Text
  room : Nat
  deriving DecidableEq, Repr
def opening (f : Record) :=
  State.mk f.original f.original (f.original.value f.cover)
def State.limit (s : State) (f : Record) := min (1000*f.loan.cap) s.room

def Worse (f : Record) (s : State) (x : Edit) :=
  s.room < x.text.value f.cover ∨ x.row.timeRisk=true ∨ x.row.otherHarm=true

def stepAt (f : Record) (s : State) (x : Edit) (b : Bool) :=
  let gross := x.text.value f.cover
  if !b && (decide (s.room < gross) || x.row.timeRisk || x.row.otherHarm) then
    State.mk x.text s.basis (min s.room gross)
  else State.mk x.text x.text gross

def Next (f : Record) (s : State) (x : Edit) (b : Bool) (z : State) :=
  z.debt=x.text ∧
  ((b=false ∧ Worse f s x ∧ z.basis=s.basis ∧ z.room=min s.room (x.text.value f.cover)) ∨
   ((b=true ∨ ¬Worse f s x) ∧ z.basis=x.text ∧ z.room=x.text.value f.cover))

theorem next_iff (f s x b z) : stepAt f s x b=z ↔ Next f s x b z := by
  rcases z with ⟨a,t,u⟩
  have condition :
      (!b && (decide (s.room < x.text.value f.cover) || x.row.timeRisk || x.row.otherHarm))=true ↔
      b=false ∧ Worse f s x := by simp [Worse,or_assoc]
  unfold stepAt Next
  dsimp only
  split <;> rename_i h
  · obtain ⟨rfl,k⟩ := condition.mp h
    simp [k]
    exact ⟨fun j => ⟨j.1.symm,j.2.1.symm,j.2.2.symm⟩, fun j => ⟨j.1.symm,j.2.1.symm,j.2.2.symm⟩⟩
  rw [condition] at h
  cases b <;> simp at h ⊢
  · simp [h]
    exact ⟨fun j => ⟨j.1.symm,j.2.1.symm,j.2.2.symm⟩, fun j => ⟨j.1.symm,j.2.1.symm,j.2.2.symm⟩⟩
  ·
    exact ⟨fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩, fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩

theorem adverse (f s x z) (bad : Worse f s x) :
    stepAt f s x false=z ↔ z.debt=x.text ∧ z.basis=s.basis ∧
      z.room=min s.room (x.text.value f.cover) := by simp [next_iff,Next,bad]
end Dogma.Personal.Amend.FormerRate.Period
