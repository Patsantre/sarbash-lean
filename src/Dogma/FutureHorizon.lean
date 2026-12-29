import Dogma.FutureFactory
set_option autoImplicit false
namespace Dogma.Cession.Prospect



def stock (xs : List Sale) (date : Moment) := xs.filter (fun y => y.born.through date)

theorem stock_iff (xs : List Sale) (date : Moment) (x : Sale) :
    x ∈ stock xs date ↔ x ∈ xs ∧ x.born.through date=true := List.mem_filter

def snapshot (a : Agreement) (d : Description) (xs : List Sale) (x : Sale) (v : Choice)
    (cut seen : Moment) (ok completeToDate : Bool) : Option Outcome := do
  let date ← whenAt a x x.born
  receive a d (stock xs date) x v cut seen ok completeToDate

theorem snapshot_iff (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (cut seen : Moment) (ok c : Bool) (z : Outcome) :
    snapshot a d xs x v cut seen ok c = some z ↔
    ∃ date, whenAt a x x.born=some date ∧ c=true ∧ cut.through seen=true ∧ d.seller=a.seller ∧
      Selected d (stock xs date) x v date seen ∧ Change x.right (shift a x date) cut ok z.part ∧
      z.atStart=⟨a.seller,x.born⟩ ∧ z.acquired=⟨a.buyer,date⟩ := by
  cases h : whenAt a x x.born <;> simp [snapshot, h, received_iff]

theorem noFuture (a : Agreement) (d : Description) (xs ys : List Sale) (x : Sale) (v : Choice)
    (cut seen date : Moment) (ok c : Bool) (h : whenAt a x x.born=some date)
    (late : ∀ y ∈ ys, date.earlier y.born=true) :
    snapshot a d (xs ++ ys) x v cut seen ok c = snapshot a d xs x v cut seen ok c := by
  have gone : stock ys date=[] := by
    apply List.filter_eq_nil.mpr
    intro y hy hn
    have e := late y hy
    simp [Moment.earlier] at e
    rw [Moment.through_iff] at hn
    omega
  have eq : stock (xs ++ ys) date=stock xs date := by
    induction xs with
    | nil => exact gone
    | cons hd tl ih =>
      unfold stock at *
      simp only [List.cons_append,List.filter_cons,ih]
  simp [snapshot,h,eq]

namespace Trials
def secondDate (d : Nat) := {another with born:=⟨d,0⟩,right:={another.right with b:={another.right.b with deal:=17}}}
def atTransfer (a : Agreement) (date s : Nat) (seen := 20) :=
  (snapshot a bySale [first,secondDate s] first .one ⟨date,0⟩ ⟨seen,0⟩ true true).isSome

theorem lateSale :
    (receive now bySale [first] first .one first.born first.born true true).isSome=true ∧
    receive now bySale [first,secondDate 19] first .one first.born first.born true true=none ∧
    atTransfer now 10 19 10=true ∧ atTransfer now 20 19=true ∧
    atTransfer now 10 10=false ∧ atTransfer now 10 11=true ∧
    atTransfer delayed 12 11=false ∧ atTransfer delayed 12 12=false ∧
    atTransfer delayed 12 13=true ∧
    snapshot now bySale [first] first .one first.born first.born true false=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Prospect
