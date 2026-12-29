import Dogma.InterestWindow



set_option autoImplicit false
namespace Dogma.Overdue.Period.PolicyTest
open PublicationFile (Papers situated)
def vary (c : Case) (held profit loan : Nat) :=
  {c with book:={c.book with reason:={c.book.reason with cash:=held,gain:=profit,borrowed:=loan}}}
theorem independent (v c u f y w held profit loan) :
    bill v (vary c held profit loan) u f y w=bill v c u f y w := by
  rfl

def credit (b : Bond) (s : Moment) (f : Papers) (k d : Nat) :=
  if situated b s d f then published b f.rates.forum (.byCredit k) s.day f.rates.table d
  else none

theorem needed (b s f k d n) : credit b s f k d=some n ↔
    situated b s d f=true ∧
    (∃ q ∈ f.rates.table, b.creditor=f.rates.forum.creditor ∧ b.object=.money q.currency ∧
      q.market=f.rates.forum.home.address ∧ q.product=.privateLoan ∧ q.lo≤d ∧ d≤q.hi ∧
      q.known≤s.day ∧ d≤s.day ∧ q.rate+k=n) ∧
    ∀ m ∈ curve b f.rates.forum (.byCredit k) d s.day f.rates.table, m=n := by
  rw [credit,Defects.if_result,confirmed]
  apply and_congr_right;intro _
  apply and_congr_left;intro _
  simp [curve,List.mem_map,List.mem_filter,appliesRate,rightMarket,surcharge,and_assoc]

def compare (v) (c : Case) (u) (f : Papers) (y w k) :=
  if ready c && f.rates.special.isNone then
    some (bill v c u f y w,
      price (principal v c u) (credit c.book.reason.debt c.asOf f k) c.start.day (count c) y w)
  else none

theorem both (v c u f y w k) (x z : Nat) :
    compare v c u f y w k=some (some x,some z) ↔
    ready c=true ∧ f.rates.special=none ∧ bill v c u f y w=some x ∧
    ∃ a, Interest.InterestDue (principal v c u)
     (scale y w (credit c.book.reason.debt c.asOf f k)) c.start.day (count c) a ∧
     0<10000*y ∧ z*(10000*y)≤a+10000*y/2 ∧ a+10000*y/2<(z+1)*(10000*y) := by
  rw [compare,Defects.if_result]
  have empty (p : Option Special) : p.isNone=true ↔ p=none := by cases p <;> simp
  simp [computed,and_assoc,empty]

theorem sameFacts (v c u f y w k cash gain loan) :
    compare v (vary c cash gain loan) u f y w k=compare v c u f y w k := by rfl
end Dogma.Overdue.Period.PolicyTest
