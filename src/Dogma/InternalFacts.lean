import Dogma.InternalTerms



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Internal
structure Facts where
  text : Text
  payment : Life.Event
  effective : Moment
  own : Option Nat
  file : File

def supports (x : Record) (t : Timing) (f : Facts) :=
  f.text==x.text && f.payment==x.transfer && present t f.effective &&
    f.own.all (fun n => decide (n≤amount x))

def Supports (x : Record) (t : Timing) (f : Facts) :=
  f.text=x.text ∧ f.payment=x.transfer ∧ present t f.effective=true ∧
    ∀ n,f.own=some n → n≤amount x

theorem linked (x t f) : supports x t f=true ↔ Supports x t f := by
  cases h : f.own <;> simp [supports,Supports,h,Option.all,and_assoc]

inductive Reading where | part | full deriving DecidableEq, Repr
inductive Decision where
  | claim (n : Nat)
  | own
  | short
  | excluded (contract nature : Evidence)
  | openAllocation
  | openException (contract nature : Evidence)
  | conflict
  deriving DecidableEq, Repr

def exception (a b : Evidence) : Option Decision :=
  if a=.conflict ∨ b=.conflict then some .conflict else
  if a=.yes ∨ b=.yes then some (.excluded a b) else
  if a=.unknown ∨ b=.unknown then some (.openException a b) else none

theorem notExcluded (a b) : exception a b=none ↔ a=.no ∧ b=.no := by
  cases a <;> cases b <;> decide
theorem barred (a b c d) :
    exception a b=some (.excluded c d) ↔
    a≠.conflict ∧ b≠.conflict ∧ (a=.yes ∨ b=.yes) ∧ a=c ∧ b=d := by
  cases a <;> cases b <;> simp [exception]

def part (x : Record) (v : Reading) (own : Option Nat) :=
  if v=.full ∧ amount x<face x then Decision.short else
  match own with
  | none => .openAllocation
  | some n => if n<amount x then .claim (amount x-n) else .own

def result (x : Record) (t : Timing) (f : Facts) (v : Reading) :=
  if proper x && supports x t f then
    some ((exception (agreement x t f.file) f.file.nature).getD (part x v f.own))
  else none

def Ordinary (x t f) :=
  Valid x ∧ Supports x t f ∧ f.file.complete=.yes ∧
    (¬∃ p,Deal x t f.file p) ∧ f.file.nature=.no

theorem assess (x t f v r) :
    result x t f v=some r ↔
    (Ordinary x t f ∧ part x v f.own=r) ∨
    (Valid x ∧ Supports x t f ∧ exception (agreement x t f.file) f.file.nature=some r) := by
  have e : Ordinary x t f ↔
      Valid x ∧ Supports x t f ∧ exception (agreement x t f.file) f.file.nature=none := by
    simp only [Ordinary,notExcluded,(agreed ..).2,and_assoc]
  rw [e]
  cases h : exception (agreement x t f.file) f.file.nature <;>
    cases g : proper x <;> cases a : supports x t f <;>
      simp [result,h,g,a,←actual,←linked,and_assoc]

theorem monetary (x t f v r) (u : ∀ a b, exception a b≠some r) :
    result x t f v=some r ↔ Ordinary x t f ∧ part x v f.own=r := by
  rw [assess]
  simp [u]

theorem attributed (x t f v n) :
    result x t f v=some (.claim n) ↔
    Ordinary x t f ∧ (v=.part ∨ amount x=face x) ∧
    ∃ k,f.own=some k ∧ 0<n ∧ k+n=amount x := by
  rw [monetary x t f v _ (by intro a b;cases a <;> cases b <;> simp [exception])]
  apply and_congr_right
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,le⟩ := h.1
  unfold part
  generalize amount x=m at le ⊢
  generalize face x=k at le ⊢
  cases v <;> cases f.own <;> simp <;> (repeat' split) <;> simp <;> omega

theorem cash (x t f v n) (h : result x t f v=some (.claim n)) :
    ∃ k,f.own=some k ∧ 0<n ∧ n≤amount x ∧
      (Compare.D.nBook (face x) (amount x)).remaining+n+k=face x := by
  obtain ⟨m,_,k,w,j,q⟩ := (attributed ..).mp h
  have p := (prior x m.1).2.2.1
  refine ⟨k,w,j,?_,?_⟩
  · rw [←q]; exact Nat.le_add_left _ _
  rw [Nat.add_assoc,Nat.add_comm n k,q,p]
end Dogma.Assumption.Takeover.Internal
