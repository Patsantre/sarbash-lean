import Dogma.LoanDemand
import Dogma.SuretySpan



set_option autoImplicit false
namespace Dogma.Personal.Period.Span.Loan
open Obligations Year Year.Ordered
open Accelerate.LoanDemand (applyAt Asked Charge Lawful debt apply_iff)
abbrev LoanFile := Accelerate.LoanDemand.File

structure Link where
  original : Dogma.Bond
  zeroDay : Nat
  signed : Obligations.Surety.Deadline.Date
  position : Nat
  due : Obligations.Surety.Deadline.Date
  security : Key
  surety : Person
  own : Option Nat

def corresponds (f : LoanFile) (a : Link) :=
  a.original==debt f && a.due.serial==a.zeroDay+f.loan.due.day &&
  a.security != a.original.key && a.surety != a.original.debtor &&
  a.surety != a.original.creditor

def bindDates (a : Link) (z : Asked) : Contract :=
  ⟨⟨⟨a.security,a.original.key,a.original.creditor,a.surety,a.signed,a.due,
         some (a.zeroDay+z.whenAt.day)⟩,a.position,z.original.pos,z.whenAt.pos⟩,.known,a.own⟩

def examine (v : Applies) (k : DemandTime.Clock) (f : LoanFile) (cut : Moment)
    (i : Charge) (a : Link) :=
  if corresponds f a then (applyAt v k f cut i).map fun z => (z,bindDates a z)
  else none

theorem exact (v k f cut i a z b) : examine v k f cut i a=some (z,b) ↔
    a.original=debt f ∧ a.due.serial=a.zeroDay+f.loan.due.day ∧
    a.security≠a.original.key ∧ a.surety≠a.original.debtor ∧ a.surety≠a.original.creditor ∧
    Lawful v k f cut i z ∧ b=bindDates a z := by
  have g : examine v k f cut i a=some (z,b) ↔
      corresponds f a=true ∧ Lawful v k f cut i z ∧ b=bindDates a z := by
    cases h : corresponds f a <;> simp [examine,h,Option.map_eq_some',←apply_iff,eq_comm (a:=b)]
    constructor
    · rintro ⟨x,u,rfl,l⟩; exact ⟨u,l⟩
    · rintro ⟨u,l⟩; exact ⟨z,u,rfl,l⟩
  rw [g]
  simp [corresponds,and_assoc]

theorem endDate (v k f cut i a z b) (h : examine v k f cut i a=some (z,b))
    (c : PerformanceTerm.Calendar) (s : Settings) :
    bound c s b=a.own.getD (c.lastDay (a.due.afterYears 1)) ∧
    a.due.serial=a.zeroDay+z.original.day ∧ z.whenAt.earlier z.original=true := by
  obtain ⟨_,d,_,_,_,u,rfl⟩ := (exact ..).mp h
  have q := (Accelerate.LoanDemand.original _ _ _ _ _ _ ((apply_iff ..).mpr u) id).2
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := u
  exact ⟨rfl,by rw [r]; exact d,q⟩

theorem earlierRipe (a strict d) (ok : ripe strict (maturity a false) d=true) :
    ripe strict (maturity a true) d=true := by
  simp only [maturity,Bool.false_and,if_false,Bool.false_eq_true] at ok
  simp only [maturity]
  split
  · rename_i h
    cases strict <;> simp [ripe,Moment.before_iff,Moment.through_iff] at h ok ⊢ <;> omega
  exact ok




theorem favorable (c) (v : Settings) (u a d xs t)
    (h : Span.live c {v with earlyEffective:=false} u ⟨a,.known,d⟩ xs t=true) :
    Span.live c {v with earlyEffective:=true} u ⟨a,.known,d⟩ xs t=true := by
  rw [survives] at h ⊢
  obtain ⟨p,q,g|⟨x,m,e,r,s,w,y,z,b,l,j⟩⟩ := h
  · exact ⟨p,q,.inl g⟩
  exact ⟨p,q,.inr ⟨x,m,e,r,s,w,y,z,earlierRipe _ _ _ b,l,j⟩⟩
end Dogma.Personal.Period.Span.Loan
