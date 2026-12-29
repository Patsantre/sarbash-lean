import Dogma.DepositChoice


set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline
open PublicationFile (Papers)
structure Inquiry where
  papers : Papers
  site : Place
  deposits : Survey
  stats : Sample
  factor : Gauge
  deriving DecidableEq

def fits (c : Case) (i : Inquiry) (k : Nat) :=
  allow i.stats i.factor c.start k &&
    (k==0 || (i.factor.market==i.papers.rates.forum.home.address &&
      c.book.reason.debt.object==.money i.factor.currency))

theorem fits_iff (c i k) : fits c i k=true ↔
    Permitted i.stats i.factor c.start k ∧
    (k=0 ∨ (i.factor.market=i.papers.rates.forum.home.address ∧
      c.book.reason.debt.object=.money i.factor.currency)) := by
  simp [fits,allow_iff]

def borrowing (v) (c : Case) (u) (i : Inquiry) (y w k) :=
  if fits c i k then (PolicyTest.compare v c u i.papers y w k).bind Prod.snd
  else none

def amount (v) (c : Case) (u) (r : Interest.Schedule) (y w n) :=
  ∃ a, Interest.InterestDue (principal v c u) (scale y w r) c.start.day (count c) a ∧
    0<10000*y ∧ n*(10000*y)≤a+10000*y/2 ∧ a+10000*y/2<(n+1)*(10000*y)

theorem borrowing_iff (v c u i y w k n) : borrowing v c u i y w k=some n ↔
    fits c i k=true ∧ ready c=true ∧ i.papers.rates.special=none ∧
    amount v c u (PolicyTest.credit c.book.reason.debt c.asOf i.papers k) y w n := by
  have empty (x : Option Special) : x.isNone=true ↔ x=none := by cases x <;> simp
  by_cases ok : ready c=true ∧ i.papers.rates.special=none
  · simp [borrowing,PolicyTest.compare,ok.1,ok.2,Defects.if_result,computed,amount]
  · have h : ¬ (ready c && i.papers.rates.special.isNone)=true := by
      simpa [empty] using ok
    simp [borrowing,PolicyTest.compare,h,Defects.if_result,← and_assoc,ok]

def savings (v) (c : Case) (u) (i : Inquiry) (y w) :=
  if ready c && i.papers.rates.special.isNone then
    price (principal v c u) (saving c.book.reason.debt i.site c.asOf i.deposits)
      c.start.day (count c) y w
  else none

theorem savings_iff (v c u i y w n) : savings v c u i y w=some n ↔
    ready c=true ∧ i.papers.rates.special=none ∧
    amount v c u (saving c.book.reason.debt i.site c.asOf i.deposits) y w n := by
  have empty (x : Option Special) : x.isNone=true ↔ x=none := by cases x <;> simp
  simp [savings,Defects.if_result,empty,amount,computed,and_assoc]

def answers (v) (c : Case) (u) (i : Inquiry) (y w k) :=
  (bill v c u i.papers y w, savings v c u i y w,
   borrowing v c u i y w 0, borrowing v c u i y w k)

theorem ordinary (v c u i y w k) :
    (answers v c u i y w k).1=bill v c u i.papers y w := rfl

theorem agreement (v c u i y w k a b d e) :
    answers v c u i y w k=(some a,some b,some d,some e) ↔
    bill v c u i.papers y w=some a ∧
    (ready c=true ∧ i.papers.rates.special=none ∧
      amount v c u (saving c.book.reason.debt i.site c.asOf i.deposits) y w b) ∧
    (fits c i 0=true ∧ ready c=true ∧ i.papers.rates.special=none ∧
      amount v c u (PolicyTest.credit c.book.reason.debt c.asOf i.papers 0) y w d) ∧
    (fits c i k=true ∧ ready c=true ∧ i.papers.rates.special=none ∧
      amount v c u (PolicyTest.credit c.book.reason.debt c.asOf i.papers k) y w e) := by
  simp only [answers,Prod.mk.injEq,savings_iff,borrowing_iff]

theorem independent (v c u i y w k cash gain loan) :
    answers v (PolicyTest.vary c cash gain loan) u i y w k=answers v c u i y w k := rfl




def difference (cost loan : Option Nat) :=
  cost.bind fun a => loan.map fun b => (b-a,a-b)

theorem cheaper (cost loan z p) : difference cost loan=some (z,p) ↔
    ∃ a b, cost=some a ∧ loan=some b ∧ z=b-a ∧ p=a-b := by
  cases cost <;> cases loan <;> simp [difference,eq_comm]

theorem weakPressure (a b : Nat) : 0<b-a ↔ a<b := by omega
theorem crossing (a b : Nat) : a-b=0 ∧ b-a=0 ↔ a=b := by omega

end Dogma.Overdue.Period.Discipline
