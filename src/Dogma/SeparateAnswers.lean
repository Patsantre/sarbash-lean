import Dogma.SeparateReview
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)



theorem extendsAnswer (v i s q f ys u) (m : SecondLook.Admitted v i s q f ys u) :
    Published v i s q f ys u := by
  obtain ⟨a,b,c,d,e,g,h⟩ := (SecondLook.criterion ..).mp m
  exact (criterion ..).mpr ⟨a,b,c,d,original _ _ _ _ e,g,h⟩

theorem certificate (v i s q z a ys u) :
    Published v i s q ⟨.certified,z,a⟩ ys u ↔
      SecondLook.Admitted v i s q ⟨.certified,z,a⟩ ys u := by
  rw [criterion,SecondLook.criterion]
  rfl

variable {v : Reading} {i : Integrated.Request} {s : Packet} {q : Question}
    {f : Frame} {ys : List Rated} {u : Finding}

theorem explainsChange (m : Published v i s q f ys u)
    (old : ¬ SecondLook.Admitted v i s q f ys u) :
    ∃ a, a ∈ assigned i f q u.course ∧ a.source = q.discharge ∧ a.path = .refund ∧
      (∀ x ∈ u.course, ∀ n ∈ x.history.actual.payments,
        a.payment ≠ n.payment ∧ a.source ≠ n.source) := by
  obtain ⟨a,b,c,d,e,g,h⟩ := (criterion ..).mp m
  have bad : ¬Complete f.stamp f.book u.course :=
    fun j => old ((SecondLook.criterion ..).mpr ⟨a,b,c,d,j,g,h⟩)
  obtain ⟨r,t⟩ := necessary _ _ _ _ e bad
  have ownR := ((side_iff ..).mp t).2
  exact ⟨r,t,ownR.1,ownR.2.1,distinct a d ownR⟩

theorem samePayment (m : Published v i s q f ys u) (x y : Cell) (a : x ∈ u.course)
    (b : y ∈ u.course) (p j : Model.Recourse) (hp : p ∈ x.history.actual.payments)
    (hj : j ∈ y.history.actual.payments) :
    (p.payment=j.payment → p=j ∧ x.history.e.claim.source=y.history.e.claim.source) ∧
    (q.unit=.together → p.path=j.path) := by
  obtain ⟨r,_,_,d,_⟩ := (criterion ..).mp m
  exact noReuse r.2.1 d x y a b p j hp hj

theorem conserved (m : Published v i s q f ys u) :
    cash i q.discharge .refund + remainder i f.book q.discharge =
      capacity f.book.answer.principal q.discharge ∧
    (∀ x ∈ u.course,
      x.history.actual.paid ≤ x.history.e.claim.limit ∧
      (x.history.cash.fromCreditor=0 ∨ x.history.cash.fromDebtor=0)) := by
  obtain ⟨r,_,_,⟨_,_,_,d⟩,_⟩ := (criterion ..).mp m
  exact ⟨identity r.2.1 _,fun x j => once (localValid _ _ _ _ _ d x j)⟩



structure View where
  paidToDebtor : Nat
  excessLeft : Nat
  separate : List Model.Recourse
  letters : List Rated
  result : List Path × List SecondLook.Row

def showLine (i : Integrated.Request) (f : Frame) (s : Packet) (q : Question)
    (ys : List Rated) (u : Finding) : View :=
  ⟨cash i q.discharge .refund,remainder i f.book q.discharge,
    assigned i f q u.course,ys,SecondLook.present f s q ys u⟩

def report (v i s q) :=
  (study v i s q).2.map fun w =>
    (w.sheet,w.acceptable.map fun a => showLine i w.sheet s q a.1 a.2)

theorem bothWays (v i s q f x) :
    (∃ rows, report v i s q = some (f,rows) ∧ x ∈ rows) ↔
    ∃ ys u, Published v i s q f ys u ∧ x = showLine i f s q ys u := by
  simp only [report,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨w,t,rfl,rfl⟩,g⟩
    obtain ⟨⟨ys,u⟩,m,rfl⟩ := List.mem_map.mp g
    exact ⟨ys,u,⟨w,t,rfl,m⟩,rfl⟩
  · rintro ⟨ys,u,⟨w,t,rfl,m⟩,rfl⟩
    exact ⟨_,⟨w,t,rfl,rfl⟩,List.mem_map.mpr ⟨(ys,u),m,rfl⟩⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
