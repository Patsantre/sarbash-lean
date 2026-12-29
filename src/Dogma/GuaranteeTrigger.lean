import Dogma.GuaranteeAll
import Dogma.Performance


set_option autoImplicit false
namespace Dogma.Guarantee.Call.Trigger
structure Context where
  debt : Bond
  request : Order
  receipts : List (Item Dogma.Delivery)
  complete : Evidence
  basis : Evidence
  noObjections : Evidence
  qualityDefect : Evidence
  due : Moment

def before (c : Context) :=
  c.receipts.filter fun a => a.time.through c.due
def paid (c : Context) := volume c.debt c.due (before c)
def scope (g : Undertaking) (c : Context) :=
  issue .applicant g c.debt c.request && c.debt.conduct==Mode.doAct && decide (0<c.debt.units)
def missing (c : Context) (t : Moment) : Evidence :=
  if !c.due.through t then .unknown
  else if c.complete==Evidence.conflict || !Trace.ordered (before c) then .conflict
  else if c.complete≠Evidence.yes then .unknown
  else if paid c<c.debt.units then .yes else .no

theorem short (c t) : missing c t=.yes ↔ c.due.through t=true ∧ c.complete=.yes ∧
    Trace.Admissible (before c) ∧ ∃ n, Received c.debt c.due (before c) n ∧ n<c.debt.units := by
  unfold missing
  cases c.complete <;> cases c.due.through t <;> cases h : Trace.ordered (before c) <;>
    simp [←received_iff,←Trace.ordered_iff,h,paid] <;> split <;> simp_all

structure Other where
  contract : Deal
  person : Person
  key : Key
  date : Moment
  without : Nat
  actual : Nat
  caused : Evidence

def harm (g : Undertaking) (c : Context) (t : Moment) (a : Other) (k : Key) : Evidence :=
  if a.contract≠c.debt.deal ∨ a.person≠g.parties.named ∨ a.key≠k ∨ a.date.through t=false then .unknown
  else if a.actual<a.without then a.caused else .no
theorem adverse (g c t a k) : harm g c t a k=.yes ↔ a.contract=c.debt.deal ∧
    a.person=g.parties.named ∧ a.key=k ∧ a.date.through t=true ∧
    a.actual<a.without ∧ a.caused=.yes := by
  unfold harm
  split
  · next h =>
    constructor
    · intro k;cases k
    · rintro ⟨b,d,u,m,_⟩
      simp [b,d,u,m] at h
  · next h => simp at h; by_cases u : a.actual<a.without <;> simp [h,u]

def bad (c : Context) (t : Moment) :=
  if !c.due.through t then Evidence.unknown
  else if c.complete==Evidence.conflict || !Trace.ordered (before c) then .conflict
  else if 0<paid c then c.qualityDefect
  else if c.complete=.yes then .no else .unknown

theorem bad_iff (c t) : bad c t=.yes ↔ c.due.through t=true ∧ c.complete≠.conflict ∧
    Trace.Admissible (before c) ∧ 0<paid c ∧ c.qualityDefect=.yes := by
  unfold bad
  cases c.complete <;> cases c.due.through t <;> cases u : Trace.ordered (before c) <;>
    simp [←Trace.ordered_iff,u] <;> split <;> simp_all <;> omega

def occurs (g : Undertaking) (c : Context) (t : Moment) (a : Other)
    (e : Key) (why : Cause) : Option Evidence :=
  if scope g c && g.trigger==e then
    some (match why with
      | .defaulted => missing c t
      | .defective => bad c t
      | .another k => harm g c t a k)
  else none

def compare (x : Review.Inquiry) (f : Request) (e : Item Ledger.Payment) (t : Moment)
    (c : Context) (a : Other) (why : Cause) :=
  (occurs x.base c (Review.point f.main.sent) a f.ground why,
    c.basis,c.noObjections,Unified.withInspection x f e t)

theorem documentary (x f e t c a w d b v) :
    (compare x f e t c a w).2.2.2=(compare x f e t d b v).2.2.2 := rfl

end Dogma.Guarantee.Call.Trigger
