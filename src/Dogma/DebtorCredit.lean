import Dogma.MarketDiscipline


set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline.Comparison

structure Opportunity where
  reference : Bond
  borrower : Person
  currency : Key
  fromTime : Moment
  throughDay : Nat
  known : Moment
  capacity : Nat
  rate : Nat
  feasible : Evidence
  comparable : Evidence
  deriving Repr, DecidableEq

def concerns (c : Case) (o : Opportunity) :=
  c.book.reason.debt == o.reference && o.borrower == o.reference.debtor &&
    o.reference.object == .money o.currency && o.known.through c.start &&
    o.fromTime.through c.start &&
    decide (c.throughDay ≤ o.throughDay ∧ Overlap.atStart c.book c.start ≤ o.capacity)

def Open (c : Case) (o : Opportunity) :=
  c.book.reason.debt = o.reference ∧ o.borrower = c.book.reason.debt.debtor ∧
  c.book.reason.debt.object = .money o.currency ∧ o.known.through c.start = true ∧
  o.fromTime.through c.start = true ∧ c.throughDay ≤ o.throughDay ∧
  Overlap.atStart c.book c.start ≤ o.capacity ∧ o.feasible = .yes ∧ o.comparable = .yes

theorem relevant (c o) :
    (concerns c o && o.feasible == .yes && o.comparable == .yes) = true ↔ Open c o := by
  simp only [concerns,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,Open]
  apply and_congr_right
  intro h
  rw [h]

def cost (v) (c : Case) (u) (i : Inquiry) (y w) (o : Opportunity) :=
  if plain c i && (concerns c o && o.feasible == .yes && o.comparable == .yes) then
    price (principal v c u) (fun _ => some o.rate) c.start.day (count c) y w
  else none

theorem cost_iff (v c u i y w o n) : cost v c u i y w o = some n ↔
    Normal c i ∧ Open c o ∧ amount v c u (fun _ => some o.rate) y w n := by
  unfold cost
  rw [Defects.if_result,Bool.and_eq_true,plain_iff,relevant,computed]
  exact and_assoc

def stimulus (v) (c : Case) (u) (i : Inquiry) (y w o) :=
  difference (bill v c u i.papers y w) (cost v c u i y w o)

theorem stimulus_iff (v c u i y w o saved more) :
    stimulus v c u i y w o = some (saved,more) ↔
    ∃ a b, bill v c u i.papers y w = some a ∧
      (Normal c i ∧ Open c o ∧ amount v c u (fun _ => some o.rate) y w b) ∧
      saved = b - a ∧ more = a - b := by
  simp only [stimulus,cheaper,cost_iff]

theorem weaker (v c u i y w o) :
    (∃ saved more, stimulus v c u i y w o = some (saved,more) ∧ 0 < saved) ↔
    ∃ a b, bill v c u i.papers y w = some a ∧ cost v c u i y w o = some b ∧ a < b := by
  simp only [stimulus,cheaper]
  constructor
  · rintro ⟨_,_,⟨a,b,p,q,rfl,rfl⟩,h⟩
    exact ⟨a,b,p,q,by omega⟩
  · rintro ⟨a,b,p,q,h⟩
    exact ⟨_,_,⟨a,b,p,q,rfl,rfl⟩,by omega⟩



def report (v) (c : Case) (u) (i : Inquiry) (y w) (o : Opportunity) (m : Market) (k : Nat) :=
  (answers v c u i y w k |>.1,
    lending v c u i y w 0, lending v c u i y w k, deposit v c u i m y w,
    if concerns c o then some o.feasible else none,stimulus v c u i y w o)

theorem fixed_rule (v c u i y w o m k) :
    (report v c u i y w o m k).1 = bill v c u i.papers y w := rfl

theorem no_offer {v c u i y w o} (h : o.feasible ≠ .yes) :
    stimulus v c u i y w o = none := by
  simp [stimulus,cost,h,difference]

theorem incomparable {v c u i y w o} (h : o.comparable ≠ .yes) :
    stimulus v c u i y w o = none := by
  simp [stimulus,cost,h,difference]

end Dogma.Overdue.Period.Discipline.Comparison
