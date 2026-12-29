import Dogma.LoanChecks
import Dogma.TwoInterests




set_option autoImplicit false
namespace Dogma.Bilateral.History.Late

structure Conditions where
  loan : Bond
  due : Moment
  fee : Option Bool
  liability : Option Bool
  deriving Repr, DecidableEq

structure Book where
  file : DealFile
  paid : List (Item Delivery)
  cut : Moment
  deriving Repr, DecidableEq

def record (a : Conditions) (x : Book) :=
  atIssue .exactAmount x.file x.cut == some a.loan &&
  x.file.issue.time.through a.due &&
  Trace.ordered (x.file.issue :: x.paid) &&
  (x.paid.all fun e => a.loan.direct e && e.time.through x.cut &&
      x.file.terms.all (fun k => k.uid != e.uid)) &&
  decide (volume a.loan x.cut x.paid ≤ a.loan.units)

def Reliable (a : Conditions) (x : Book) :=
  Origin .exactAmount x.file x.cut a.loan ∧ x.file.issue.time.through a.due=true ∧
  Trace.Admissible (x.file.issue :: x.paid) ∧
  (∀ e ∈ x.paid, Qualifies a.loan e ∧ e.time.through x.cut=true ∧
      ∀ k, x.file.terms=some k → k.uid≠e.uid) ∧
  volume a.loan x.cut x.paid ≤ a.loan.units

theorem record_iff (a x) : record a x=true ↔ Reliable a x := by
  simp only [record,Reliable,Bool.and_eq_true,beq_iff_eq,origin_iff,Trace.ordered_iff,
    List.all_eq_true,direct_iff,decide_eq_true_eq]
  cases x.file.terms <;> simp [and_assoc]

def amount (a : Conditions) (x : Book) := a.loan.units-volume a.loan x.cut x.paid

def further (a : Conditions) (x : Book) : Option (Nat × Option Bool × Option Bool) :=
  if record a x then
    let n := amount a x
    some (n,if n=0 then some false else a.fee,
      if n=0 ∨ a.due.earlier x.cut=false then some false else a.liability)
  else none

theorem together (a x n) :
    further a x=some (n,some true,some true) ↔
      Reliable a x ∧ volume a.loan x.cut x.paid + n=a.loan.units ∧
      0<n ∧ a.due.earlier x.cut=true ∧ a.fee=some true ∧ a.liability=some true := by
  by_cases k : Reliable a x
  · have le := k.2.2.2.2
    have r := (record_iff ..).mpr k
    by_cases h : amount a x=0
    · simp [further,r,h,k]
      unfold amount at h
      omega
    cases b : a.due.earlier x.cut
    · simp [further,r,h,b]
    · simp [further,r,h,k,b]
      unfold amount at *
      constructor
      · rintro ⟨eq,u,v⟩
        exact ⟨by omega,by omega,u,v⟩
      · rintro ⟨eq,_,u,v⟩
        exact ⟨by omega,u,v⟩
  · simp [further,record_iff,k]

theorem discharged (a x) (h : Reliable a x) (f : volume a.loan x.cut x.paid=a.loan.units) :
    further a x=some (0,some false,some false) := by
  simp [further,record_iff,h,amount,f]

end Dogma.Bilateral.History.Late
