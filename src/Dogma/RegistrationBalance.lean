import Dogma.RegistrationOrder
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration
open Mercy.Notice Ledger



def clear (x : CaseFile) :=
  x.xs.all fun a => !land a.what.move ||
    (x.letter.delivery != some a.time && x.letter.mailed.all (fun n => n.time != a.time))

def safe (x : CaseFile) (t : Moment) :=
  separates x t || (aligned x t && clear x)

theorem protectedOrder {x t} (h : safe x t=true) : aligned x t=true := by
  simp only [safe,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.elim relaxed And.left

def inspect (x : CaseFile) (t : Moment) :=
  if check x.f x.d x.xs t == some (.out .buyer) && safe x t then
    (issue .throughEnd .final (detail x) t t).filter (fun p => settledNotice p.1)
  else none

theorem result (x t f z) :
    inspect x t = some (f,z) ↔
    Accounted x.f x.d x.xs t (.out .buyer) ∧ safe x t=true ∧ Trace.Admissible x.paid ∧
    (∀ e ∈ x.paid, nonoverlap (detail x) e=true) ∧
    readAt .throughEnd x.f.debt x.letter t=some f ∧
    figure (detail x) t (since .final f)=z ∧ settledNotice f=true := by
  have e : inspect x t=some (f,z) ↔
      check x.f x.d x.xs t = some (.out .buyer) ∧ safe x t=true ∧
      issue .throughEnd .final (detail x) t t=some (f,z) ∧ settledNotice f=true := by
    unfold inspect
    simp only [Bool.and_eq_true,beq_iff_eq]
    split
    next h =>
      rw [and_iff_right h.1,and_iff_right h.2]
      cases issue .throughEnd .final (detail x) t t with
      | none => simp [Option.filter]
      | some p =>
        cases p with
        | mk g y =>
          cases s : settledNotice g <;> simp [Option.filter,s]
          · rintro rfl rfl; exact s
          · rintro rfl rfl; exact s
    next h =>
      exact ⟨(fun w => by cases w),fun k => False.elim (h ⟨k.1,k.2.1⟩)⟩
  rw [e,check_iff,calculated]
  simp [detail,Moment.through,and_assoc]

theorem separateObstacle (x : CaseFile) (t : Moment) (b : Bool) :
    inspect {x with obstacle:=b} t=inspect x t := rfl


theorem retained {x t f z} (h : Residue.inspect x t=some (f,z)) :
    inspect x t=some (f,z) := by
  obtain ⟨i,j,k⟩ := (Residue.result ..).mp h
  exact (result ..).mpr ⟨i,by simp [safe,j],k⟩

theorem returnedFirst {x t f z} (h : inspect x t=some (f,z)) :
    ∃ a, payments (part x.xs t)=[a] ∧
      (∃ o n, a.what.move=.paid .buyer o n) ∧ a.time.earlier x.letter.message.time=true ∧
      ∀ p ∈ x.paid, a.time.earlier p.time=true := by
  obtain ⟨⟨_,_,a,l,m,_⟩,k,_⟩ := (result ..).mp h
  have u : a ∈ payments (part x.xs t) := by rw [l]; exact .head _
  obtain ⟨j,w⟩ := List.mem_filter.mp u
  exact ⟨a,l,m,Registration.prior (protectedOrder k) a
    (List.mem_filter.mpr ⟨(part_iff ..).mp j |>.1,w⟩)⟩

theorem added {x t f z} (h : inspect x t=some (f,z))
    (n : Residue.inspect x t=none) : separates x t=false ∧ aligned x t=true ∧ clear x=true := by
  obtain ⟨i,j,k⟩ := (result ..).mp h
  cases e : separates x t with
  | true =>
    rw [(Residue.result ..).mpr ⟨i,e,k⟩] at n
    contradiction
  | false => simpa [safe,e] using j

def price (x : CaseFile) (t : Moment) : Option Nat := do
  let (_,z) ← inspect x t
  if gate x t && decide (0 < z.stillDue) then some z.stillDue else none

theorem collectible (x t n) :
    price x t = some n ↔
      PriceDue x t ∧ 0 < n ∧ ∃ f z, inspect x t = some (f,z) ∧ z.stillDue=n := by
  rw [← gate_iff]
  unfold price
  cases e : inspect x t with
  | none => simp
  | some q =>
    obtain ⟨f,z⟩ := q
    cases g : gate x t <;> simp [g]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨h,f,z,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨h,_,_,⟨rfl,rfl⟩,rfl⟩; exact ⟨h,rfl⟩

theorem balance (x t f z) (h : inspect x t=some (f,z)) :
    (∀ p, check x.f x.d x.xs t=some p → settled x.f p=0) ∧
    z.forgiven+z.received+z.stillDue=x.f.debt.units ∧
    z.received+z.excess=volume x.f.debt t x.paid ∧
    (z.stillDue=0 ∨ z.excess=0) := by
  obtain ⟨a,_,_,_,_,r,_⟩ := (result ..).mp h
  constructor
  · intro p j
    rw [exclusive _ _ _ _ _ _ ((check_iff ..).mp j) a]
    rfl
  · unfold figure at r
    split at r
    · exact ((arithmetic ..).mp r).2.2.2
    · split at r <;> exact ((arithmetic ..).mp r).2.2.2

theorem changed (x t u z) :
    inspect x t=some (.discharged u,z) ↔
    Accounted x.f x.d x.xs t (.out .buyer) ∧ safe x t=true ∧ Trace.Admissible x.paid ∧
    (∀ e ∈ x.paid, nonoverlap (detail x) e=true) ∧
    Successful .throughEnd x.f.debt x.letter t u ∧
    Accounting x.f.debt.units (volume x.f.debt u x.paid)
      (volume x.f.debt t x.paid) x.limit z := by
  rw [result,discharge]
  simp only [since,settledNotice, and_true]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro h
  exact figureAt (detail x) t u h.2.2.1 z


end Dogma.Deposit.Returned.Registration
