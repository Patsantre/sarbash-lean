import Dogma.GroundOutstanding



set_option autoImplicit false
namespace Dogma.Overdue.GroundOutstanding
open Period (Case)


def credited (c : Case) (d : Nat) :=
  if d = c.start.day then paid c c.start else delivered c.book d

def Credited (c : Case) (d q : Nat) :=
  if d = c.start.day then Received c.book.reason.debt c.start c.book.payments q
  else Received c.book.reason.debt ⟨d,0⟩ (firstDay c.book d) q

theorem credited_iff (c d q) : credited c d = q ↔ Credited c d q := by
  simp only [credited,Credited,paid,delivered,← received_iff]
  split <;> rfl


def outstanding (f : Form) (face q : Nat) : Nat :=
  match f with
  | .part p _ => p.hi - max p.lo q
  | _ => face - q

theorem partition (lo hi face q : Nat) (a : lo ≤ hi) (b : hi ≤ face) :
    (lo - q) + outstanding (.part ⟨lo,hi⟩ .yes) face q +
      (face - max hi q) = face - q := by
  simp only [outstanding]
  omega

def Within (c : Case) :=
  begins .presumed c.book.reason = some c.start.day ∧ c.throughDay ≤ c.book.complete ∧
  Trace.Admissible c.book.payments ∧ paid c c.start < c.book.reason.debt.units

theorem window {c f} (h : Accepted f c) : Within c := by
  have take (ctx : Context c) : Within c := by
    obtain ⟨_,_,_,_,_,x,_,_,_,_,_,y,z,m⟩ := ctx
    exact ⟨x,y,z,m⟩
  cases f with
  | original =>
    obtain ⟨_,x,_,_,_,_,y,z,m⟩ := (Period.valid c).mp h
    exact ⟨x,y,z,m⟩
  | current => exact take h.1
  | part _ _ => exact take h.1

theorem paid_bound {c f} (h : Accepted f c) (d : Nat) :
    outstanding f c.book.reason.debt.units (credited c d) ≤
      c.book.reason.debt.units - credited c d := by
  cases f with
  | original | current => exact Nat.le_refl _
  | part p a =>
    have k := h.2.2.2.1
    simp only [outstanding]
    omega

theorem record_bound {c : Case} (h : Context c) (d) (lo : c.start.day ≤ d) :
    c.book.reason.debt.units - credited c d ≤ Overlap.atStart c.book c.start ∧
      Overlap.atStart c.book c.start ≤ left c := by
  refine ⟨?_,(cuts h).2.2.2⟩
  unfold credited
  split
  · exact Nat.le_refl _
  · have g : paid c c.start ≤ delivered c.book d :=
      Period.priorDay _ _ _ _ (by omega)
    unfold paid at g
    unfold Overlap.atStart
    omega




def principal (f : Form) (v : Injury.Reading) (c : Case) (u : Nat → Evidence) :
    Interest.Schedule :=
  match f with
  | .part p _ => fun d =>
    let n := p.hi - max p.lo (credited c d)
    if n = 0 then some 0 else (Period.principal v c u d).map (min n)
  | _ => Period.principal v c u

def assessed (v : Injury.Reading) (c : Case) (u : Nat → Evidence) (d n : Nat) : Option Nat :=
  if shortened v c.book.limit d = true ∨ n = 0 then some 0
  else match u d with
    | .no => some 0
    | .yes => some n
    | _ => none

theorem whole_day (v c u d) (w : Within c) (lo : c.start.day ≤ d)
    (hi : d ≤ c.throughDay) :
    Period.principal v c u d =
      assessed v c u d (c.book.reason.debt.units - credited c d) := by
  obtain ⟨s,x,t,pos⟩ := w
  have ok := (Trace.ordered_iff ..).mpr t
  have time : d ≤ c.book.complete := Nat.le_trans hi x
  have le : c.book.reason.debt.units - credited c d ≤ openAmount c.book d := by
    unfold credited
    split
    · next e =>
      subst d
      have p := Overlap.prior c.book.reason.debt c.start c.book.payments
      unfold paid openAmount delivered firstDay
      omega
    · exact Nat.le_refl _
  have same : (if d = c.start.day then min (openAmount c.book d)
      (Overlap.atStart c.book c.start) else openAmount c.book d) =
      c.book.reason.debt.units - credited c d := by
    unfold credited at *
    split <;> simp_all only [if_true,if_false]
    · exact Nat.min_eq_right le
    · rfl
  have zero : c.book.reason.debt.units - credited c d = 0 ↔ openAmount c.book d = 0 := by
    by_cases e : d = c.start.day
    · simp only [credited,e,if_true] at le ⊢
      omega
    · simp [credited,e,openAmount]
  simp only [Period.principal,capital,s,bind,Option.bind,ok,decide_eq_true time,
    active,decide_eq_true lo,Bool.true_and,assessed,zero]
  cases shortened v c.book.limit d <;> cases u d <;>
    by_cases z : openAmount c.book d = 0 <;> simp [z,same]

theorem day (f v c u d) (h : Accepted f c) (lo : c.start.day ≤ d)
    (hi : d ≤ c.throughDay) : principal f v c u d =
      assessed v c u d (outstanding f c.book.reason.debt.units (credited c d)) := by
  have same := whole_day v c u d (window h) lo hi
  have le := paid_bound h d
  cases f with
  | original | current => exact same
  | part p a =>
    simp only [outstanding,principal,same] at le ⊢
    by_cases z : p.hi - max p.lo (credited c d) = 0
    · simp [z,assessed]
    have big : c.book.reason.debt.units - credited c d ≠ 0 := by omega
    cases k : shortened v c.book.limit d <;> cases r : u d <;>
      simp [z,big,assessed,k,r,Nat.min_eq_left le]


def daily (f v) (c : Case) (u) (d : Nat) :=
  if ready f c && decide (c.start.day ≤ d ∧ d ≤ c.throughDay)
  then principal f v c u d else none

theorem daily_iff (f v c u d n) (pos : 0 < n) :
    daily f v c u d = some n ↔
    Accepted f c ∧ c.start.day ≤ d ∧ d ≤ c.throughDay ∧
    shortened v c.book.limit d = false ∧ u d = .yes ∧
    ∃ q, Credited c d q ∧ outstanding f c.book.reason.debt.units q = n := by
  simp only [daily,Defects.if_result,Bool.and_eq_true,ready_iff,decide_eq_true_eq,
    ← credited_iff,exists_eq_left',and_assoc]
  apply and_congr_right
  intro h
  apply and_congr_right
  intro lo
  apply and_congr_right
  intro hi
  rw [day _ _ _ _ _ h lo hi]
  cases k : shortened v c.book.limit d <;> cases r : u d <;>
    simp [assessed,k,r,Ne.symm (Nat.ne_of_gt pos)]
  split <;> simp_all

theorem ceiling (f v c u d n) (pos : 0 < n) (h : daily f v c u d = some n)
    (newForm : f ≠ .original) : n ≤ Overlap.atStart c.book c.start ∧
      Overlap.atStart c.book c.start ≤ left c := by
  obtain ⟨a,lo,_,_,_,q,p,r⟩ := (daily_iff _ _ _ _ _ _ pos).mp h
  have ctx : Context c := by
    cases f with
    | original => contradiction
    | current | part _ _ => exact a.1
  rw [← (credited_iff ..).mpr p] at r
  obtain ⟨i,j⟩ := record_bound ctx d lo
  exact ⟨r ▸ Nat.le_trans (paid_bound a d) i,j⟩

end Dogma.Overdue.GroundOutstanding
