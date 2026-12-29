import Dogma.VendingBoundary


set_option autoImplicit false
namespace Dogma.Timing.Vending.Visit.Duty

inductive Term where
  | fewMinutesAfter (receipt : Key) (atTime : Moment)
  | agreed (minutes : Nat)
  deriving Repr, DecidableEq

structure Award where
  sale : Sale
  term : Term
  deriving Repr, DecidableEq

def entitled (f : File) (t : Moment) : Bool :=
  f.sale.seller != f.sale.buyer && 0 < f.sale.price &&
  f.payment.deal == f.sale.deal && f.payment.what.sale == f.sale &&
  f.payment.what.paid == f.sale.price && f.payment.what.credited &&
  f.payment.time.through t

def Paid (f : File) (t : Moment) : Prop :=
  f.sale.seller ≠ f.sale.buyer ∧ 0 < f.sale.price ∧
  f.payment.deal = f.sale.deal ∧ f.payment.what.sale = f.sale ∧
  f.payment.what.paid = f.sale.price ∧ f.payment.what.credited = true ∧
  f.payment.time.through t = true

theorem paid_iff (f t) : entitled f t = true ↔ Paid f t := by
  simp [entitled,Paid,and_assoc]

def require (a : Terms) (f : File) (t : Moment) : Option Award :=
  if walkUp a f && entitled f t then
    some ⟨a.order,.fewMinutesAfter f.payment.uid f.payment.time⟩
  else none

theorem duty_iff (a f t d) : require a f t = some d ↔
    Ordinary a f ∧ Paid f t ∧ d.sale = f.sale ∧
    d.term = .fewMinutesAfter f.payment.uid f.payment.time := by
  unfold require
  split
  next h =>
    obtain ⟨i,j⟩ := Bool.and_eq_true _ _ |>.mp h
    have x := (ordinary_iff ..).mp i
    cases d
    simp [x,(paid_iff ..).mp j,x.1,eq_comm]
  next h =>
    exact ⟨fun i => by contradiction, fun ⟨i,j,_⟩ => (h ((Bool.and_eq_true ..).mpr
      ⟨(ordinary_iff ..).mpr i,(paid_iff ..).mpr j⟩)).elim⟩

theorem independent (a f t os b) :
    require a {f with outputs:=os,complete:=b} t = require a f t := rfl

theorem known (f t) (h : Record f t) : Paid f t := by
  obtain ⟨_,b,c,d,e,g,i,j,_⟩ := h
  exact ⟨b,c,d,e,g,i,j⟩



def under (a : Terms) (f : File) (t : Moment) (k : Nat) : Option Finding := do
  let d ← require a f t
  match d.term with
  | .fewMinutesAfter _ _ => check f t (some k)
  | .agreed _ => none

theorem under_iff (a f t k z) : under a f t k = some z ↔
    Ordinary a f ∧ Record f t ∧ 0 < k ∧ (z.delivered = true ↔ Issued f t) ∧
    (z.missed = true ↔ Miss f t k) := by
  by_cases h : walkUp a f && entitled f t
  · obtain ⟨i,_⟩ := Bool.and_eq_true _ _ |>.mp h
    simp only [under,require,if_pos h,(ordinary_iff ..).mp i,true_and]
    exact check_iff ..
  · have u : ¬(Ordinary a f ∧ Record f t) :=
      fun ⟨i,j⟩ => h (Bool.and_eq_true _ _ |>.mpr
        ⟨(ordinary_iff ..).mpr i,(paid_iff ..).mpr (known _ _ j)⟩)
    simp only [under,require,if_neg h,Option.bind]
    exact ⟨fun e => by contradiction,fun ⟨i,j,_⟩ => (u ⟨i,j⟩).elim⟩

theorem halfHour (a f t) (s : Ordinary a f) (r : Record f t)
    (h : f.payment.time.day + 30 ≤ t.day) (n : ¬Issued f t)
    (few : Nat → Prop) (outer : ∀ k, few k → 0 < k ∧ k < 30)
    (k) (i : few k) : under a f t k = some ⟨false,true⟩ := by
  obtain ⟨lo,hi⟩ := outer _ i
  have j : Miss f t k := ⟨by omega,fun e l m w => (n ⟨e,l,m,w⟩).elim⟩
  exact (under_iff ..).mpr ⟨s,r,lo,by simp [n],by simp [j]⟩

def combined (a : Terms) (f : File) (u v : Moment) (ks : List Nat) :=
  ks.bind fun k => values (under a f u k) |>.bind fun x =>
    (values (under a f v k)).map fun y => (x,y)

theorem oneTerm (a f u v ks x y) : (x,y) ∈ combined a f u v ks ↔
    ∃ k ∈ ks, under a f u k = some x ∧ under a f v k = some y := by
  simp only [combined,Joint.collect,List.mem_map,Prod.mk.injEq,in_values]
  constructor
  · rintro ⟨k,i,p,j,q,h,rfl,rfl⟩
    exact ⟨k,i,j,h⟩
  · rintro ⟨k,i,j,h⟩
    exact ⟨k,i,x,j,y,h,rfl,rfl⟩

end Dogma.Timing.Vending.Visit.Duty
