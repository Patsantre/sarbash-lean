import Dogma.SeriesExtensionData
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

def changed (f : Series.File) (p : Path) (b : Batch) (x y : Series.Entry) :=
  let i := x.history
  let j := y.history
  let extra := b.credit (origin x)
  agrees f x y &&
  j.actual.payments==i.actual.payments++(b.forSource (origin x)).map Transfer.mark &&
  j.actual.paid==i.actual.paid+extra && j.returned==i.returned &&
  j.cash.fromCreditor==i.cash.fromCreditor+(if p=.refund then extra else 0) &&
  j.cash.fromDebtor==i.cash.fromDebtor+(if p=.repeatRegress then extra else 0) &&
  decide (j.actual.paid≤j.e.claim.limit)

def Progress (f : Series.File) (p : Path) (b : Batch) (x y : Series.Entry) :=
  let i := x.history
  let j := y.history
  let extra := b.credit (origin x)
  Dates.Extends f x y ∧
  j.actual.payments=i.actual.payments++(b.forSource (origin x)).map Transfer.mark ∧
  j.actual.paid=i.actual.paid+extra ∧ j.returned=i.returned ∧
  j.cash.fromCreditor=i.cash.fromCreditor+(if p=.refund then extra else 0) ∧
  j.cash.fromDebtor=i.cash.fromDebtor+(if p=.repeatRegress then extra else 0) ∧
  j.actual.paid≤j.e.claim.limit

theorem changed_iff (f p b x y) : changed f p b x y=true ↔ Progress f p b x y := by
  simp only [changed,Progress,Bool.and_eq_true,agrees_iff,beq_iff_eq,decide_eq_true_eq,and_assoc]

def matchEnd (f : Series.File) (p : Path) (b : Batch) (u v : Version) :=
  u.course.map origin==v.course.map origin &&
  (b.transfers.all fun z => u.course.any (matchesParty z)) &&
  (u.course.all fun x => v.course.any (changed f p b x)) &&
  (v.course.all fun y => u.course.any (fun x => changed f p b x y))

def Reconciled (f : Series.File) (p : Path) (b : Batch) (u v : Version) :=
  u.course.map origin=v.course.map origin ∧
  (∀ z ∈ b.transfers, ∃ x ∈ u.course, Linked z x) ∧
  (∀ x ∈ u.course, ∃ y ∈ v.course, Progress f p b x y) ∧
  (∀ y ∈ v.course, ∃ x ∈ u.course, Progress f p b x y)

theorem end_iff (f p b u v) : matchEnd f p b u v=true ↔ Reconciled f p b u v := by
  simp only [matchEnd,Reconciled,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.any_eq_true,linked_iff,changed_iff,and_assoc]

def follows (i : Calendar.Input) (p : Path) (b : Batch) (a c : List Page) :=
  (a.all fun r => decide (r.1<b.day → r ∈ c)) &&
  a.any fun r => r.1==Calendar.last i &&
    c.any fun s => s.1==b.day && matchEnd i.file p b r.2 s.2

def Continuation (i : Calendar.Input) (p : Path) (b : Batch) (a c : List Page) :=
  (∀ r ∈ a, r.1<b.day → r ∈ c) ∧
  ∃ u v, (Calendar.last i,u) ∈ a ∧ (b.day,v) ∈ c ∧ Reconciled i.file p b u v

theorem follows_iff (i p b a c) : follows i p b a c=true ↔ Continuation i p b a c := by
  simp only [follows,Continuation,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq,end_iff]
  apply and_congr_right;intro _
  constructor
  · rintro ⟨⟨d,u⟩,h,rfl,⟨e,v⟩,k,rfl,link⟩
    exact ⟨u,v,h,k,link⟩
  rintro ⟨u,v,h,k,link⟩
  exact ⟨_,h,rfl,_,k,rfl,link⟩

end Dogma.Repeat.Slice.Resolution.Next
