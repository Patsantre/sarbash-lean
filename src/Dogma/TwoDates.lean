import Dogma.WholePrice
import Dogma.BatchCases
set_option autoImplicit false
namespace Dogma.Exchange.Batch.Postpay



def file (o : Order) (goodsDue : Moment) (xs : Entries) : Case :=
  ⟨o.link,goodsDue,xs,o.rules⟩

def atPayment (o : Order) (goodsDue : Moment) (xs : Entries) (t : Moment) (r : Remedy) :=
  if o.sequence == Sequence.calendar && goodsDue.earlier o.due && o.due.earlier t then
    some (available (file o goodsDue xs) o.cash.debtor r t false)
  else none

theorem twoDates (o xs t d) (q : totals o xs t=some ⟨0,0⟩) (a : Trace.Admissible xs)
    (s : o.sequence=.calendar) (early : Moment.earlier d o.due=true)
    (due : o.due.earlier t=true) (law : o.rules={}) (div : divisible o=true) :
    (∀ r, atPayment o d xs t r=some true) ∧ change (file o d xs) none t false=.unchanged ∧
    ∀ n, sue .accepted o {} xs t {} (priceClaim o n) none ≠ some .pass := by
  obtain ⟨⟨⟨link,p,g,_,_,cash⟩,_⟩,x,y⟩ := (totals_iff ..).mp q
  have c : 0<o.cash.units := cash.symm ▸ Nat.mul_pos g p
  have h : o.link.first=o.lot := by simp [Order.link,s]
  have k : o.link.second=o.cash := by simp [Order.link,s]
  refine ⟨?_,rfl,?_⟩
  · intro r
    simp only [atPayment,s,early,due,beq_self_eq_true,Bool.and_self,if_true,
      Option.some.injEq,available_iff,Available,file,h,k]
    exact ⟨link,trivial,a,g,c,y,by cases r <;> simp [law,ceiling,cap],x,Or.inl (Moment.trans early due)⟩
  · intro n pass
    obtain ⟨_,pos,_,bad⟩ := (Equivalent.seller _ _ _ _ n q div).mp pass
    simp [acceptedValue] at bad
    omega

open Trials
def deal := {sale 4 10 with due:=⟨2,2⟩}
def tape (m : Moment) : Entries := [sent deal.lot 4 7 m]
def collect (m : Moment) :=
  sue .accepted deal {} (tape m) ⟨2,3⟩ {} (priceClaim deal 40) none
def can (m : Moment) := atPayment deal ⟨1,9⟩ (tape m) ⟨2,3⟩ .suspend

theorem sameDay :
    atPayment deal ⟨1,9⟩ [] ⟨2,3⟩ .suspend=some true ∧
    atPayment deal ⟨1,9⟩ [] ⟨2,3⟩ .abandon=some true ∧
    atPayment deal ⟨2,4⟩ [] ⟨2,5⟩ .abandon=none ∧
    atPayment deal ⟨1,9⟩ [] ⟨2,2⟩ .abandon=none ∧
    can ⟨2,4⟩=some true ∧ collect ⟨2,4⟩=some .insufficient ∧
    can ⟨2,3⟩=some false ∧ collect ⟨2,3⟩=some .pass := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Batch.Postpay
