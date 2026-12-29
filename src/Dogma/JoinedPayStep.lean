import Dogma.JoinedPayDates
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset



def addresses (f : Events) (x : Item Delivery) :=
  Mail.participant f.balance x && Mail.addressee f.box f.balance x

def Directed (f : Events) (x : Item Delivery) :=
  x.deal=f.principal.deal ∧ x.what.forKey=f.principal.key ∧
  x.what.giver=f.principal.debtor ∧ x.what.object=.money f.principal.currency ∧
  0<x.what.units ∧ (x.what.recipient=f.sale.buyer ∨
    x.what.recipient=f.principal.lender ∧ x.time.earlier f.sale.arrived=true)

theorem whereTo (f : Events) (h : f.Admissible) (t : Moment) :
    Mail.target f.box t f.principal.lender [f.move]=
      if t.earlier f.sale.arrived then f.principal.lender else f.sale.buyer := by
  have opposite : f.sale.arrived.through t = !t.earlier f.sale.arrived := by
    rw [Bool.eq_iff_iff]
    simp only [Moment.through_iff,Moment.before_iff,Bool.not_eq_true']
    cases k : t.earlier f.sale.arrived
    · have ne : ¬ t.earlier f.sale.arrived=true := by simp [k]
      simp only [Moment.before_iff] at ne
      simp;omega
    · simp only [Moment.before_iff] at k
      simp;omega
  simp only [Mail.target,Mail.last,(f.receipt h _).2,opposite]
  cases t.earlier f.sale.arrived <;> rfl

theorem addresses_iff (f : Events) (h : f.Admissible) (x : Item Delivery) :
    addresses f x=true ↔ Directed f x := by
  unfold addresses
  change (Bond.direct {f.initial.b with creditor:=x.what.recipient} x &&
    (x.what.recipient == f.sale.buyer ||
     x.what.recipient == Mail.target f.box x.time f.principal.lender [f.move]))=true ↔ _
  rw [whereTo f h]
  cases k : x.time.earlier f.sale.arrived <;> simp [Directed,Bond.direct,Events.initial,k,and_assoc]

structure Balance where
  openDebt : Nat
  secured : Nat
  deriving Repr, DecidableEq

def Balance.Safe (b : Balance) := b.secured≤b.openDebt

def first (f : Events) : Balance := ⟨f.principal.amount,f.security.limit⟩

structure Receipt where
  actual : Item Delivery
  addressed : Bool
  used : Nat
  unapplied : Nat
  after : Balance
  deriving Repr, DecidableEq

def post (f : Events) (b : Balance) (x : Item Delivery) :=
  let ok := addresses f x
  let n := debit ok b.openDebt x.what.units x.what.units
  Receipt.mk x ok n (x.what.units-n) ⟨b.openDebt-n,min b.secured (b.openDebt-n)⟩

def Proper (f : Events) (b : Balance) (x : Item Delivery) (r : Receipt) :=
  r.actual=x ∧ (r.addressed=true ↔ Directed f x) ∧
  Extent (Directed f x) b.openDebt x.what.units x.what.units r.used ∧
  r.used+r.unapplied=x.what.units ∧ r.used+r.after.openDebt=b.openDebt ∧
  Priority .free b.openDebt b.secured r.used r.after.secured

theorem funds (f b x) :
    (post f b x).used≤b.openDebt ∧ (post f b x).used≤x.what.units ∧
    (post f b x).used+(post f b x).unapplied=x.what.units ∧
    (post f b x).used+(post f b x).after.openDebt=b.openDebt ∧
    (post f b x).after.Safe := by
  have h := (account (addresses f x) b.openDebt x.what.units 0 x.what.units).2
  exact ⟨h.1,h.2.1,Nat.add_sub_of_le h.2.1,Nat.add_sub_of_le h.1,Nat.min_le_right _ _⟩

theorem post_iff (f : Events) (h : f.Admissible) (b : Balance) (g : b.Safe) (x r) :
    post f b x=r ↔ Proper f b x r := by
  have t := addresses_iff f h x
  have amount (n) : (post f b x).used=n ↔ Extent (Directed f x) b.openDebt x.what.units x.what.units n :=
    extent _ _ _ _ _ _ t
  obtain ⟨k,_,paid,owed,_⟩ := funds f b x
  have share (n) : (post f b x).after.secured=n ↔
      Priority .free b.openDebt b.secured (post f b x).used n :=
    allocation .free _ _ _ _ g k
  constructor
  · rintro rfl;exact ⟨rfl,t,(amount _).mp rfl,paid,owed,(share _).mp rfl⟩
  · obtain ⟨i,a,n,u,⟨d,s⟩⟩ := r
    rintro ⟨ieq,j,w,c,v,p⟩
    change i=x at ieq
    subst i
    have eq : addresses f x=a := Bool.eq_iff_iff.mpr (t.trans j.symm)
    have num : (post f b x).used=n := (amount _).mpr w
    change n+u=x.what.units at c
    change n+d=b.openDebt at v
    change Priority .free b.openDebt b.secured n s at p
    subst n
    have cash := Nat.add_left_cancel (paid.trans c.symm)
    have left := Nat.add_left_cancel (owed.trans v.symm)
    have rem := (share _).mpr p
    subst a;subst u;subst d;subst s
    rfl

theorem original (f : Events) (h : f.Admissible) :
    (post f (first f) f.cash).used=f.paid ∧
    (post f (first f) f.cash).after=⟨f.afterCash,f.cashCover⟩ := by
  have n : (post f (first f) f.cash).used=f.paid := by
    simp only [post,first,Events.paid,Mail.discharge,debit,addresses]
    split
    · exact Nat.min_eq_left (Nat.min_le_right _ _)
    · rfl
  have q : f.afterCash=f.principal.amount-f.paid := by
    have u : f.afterCash+f.paid=f.principal.amount := f.bounds.2.2.1
    omega
  refine ⟨n,?_⟩
  rw [f.firstFree h,q,←n]
  rfl

end Dogma.Joined.Payments
