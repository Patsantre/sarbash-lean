import Dogma.TimeRule




set_option autoImplicit false
namespace Dogma.Timing.Vending
structure Sale where
  deal : Deal
  seller : Person
  buyer : Person
  machineId : Key
  product : Key
  price : Nat
  deriving Repr, DecidableEq

structure Receipt where
  sale : Sale
  paid : Nat
  credited : Bool
  deriving Repr, DecidableEq

structure Release where
  sale : Sale
  receipt : Key
  handed : Bool
  deriving Repr, DecidableEq

structure File where
  sale : Sale
  payment : Item Receipt
  outputs : List (Item Release)
  complete : Bool
  deriving Repr, DecidableEq

def seen (f : File) (t : Moment) := f.outputs.filter fun e => e.time.through t

def ready (f : File) (t : Moment) (k : Nat) :=
  let a := f.payment
  f.complete && f.sale.seller != f.sale.buyer && 0 < f.sale.price &&
    a.deal==f.sale.deal && a.what.sale==f.sale && a.what.paid==f.sale.price &&
    a.what.credited && a.time.through t && 0 < k &&
    Trace.ordered (seen f t) && (seen f t).all fun e =>
      e.uid != a.uid && e.time != a.time

def matchesSale (f : File) (e : Item Release) :=
  e.deal==f.sale.deal && e.what.sale==f.sale && e.what.receipt==f.payment.uid &&
    e.what.handed && f.payment.time.earlier e.time

def Given (f : File) (e : Item Release) :=
  e.deal=f.sale.deal ∧ e.what.sale=f.sale ∧ e.what.receipt=f.payment.uid ∧
    e.what.handed=true ∧ f.payment.time.earlier e.time=true

theorem matched (f e) : matchesSale f e=true ↔ Given f e := by
  simp [matchesSale,Given,and_assoc]

structure Finding where
  delivered : Bool
  missed : Bool
  deriving Repr, DecidableEq

def finding (f : File) (t : Moment) (k : Nat) : Finding :=
  ⟨(seen f t).any (matchesSale f),
   decide (f.payment.time.day+k<t.day) && !((seen f t).any fun e =>
     matchesSale f e && e.time.day ≤ f.payment.time.day+k)⟩

def check (f : File) (t : Moment) (limit : Option Nat) :=
  limit.bind fun k => if ready f t k then some (finding f t k) else none

theorem payment (f t k z) (h : check f t k=some z) :
    f.complete=true ∧ f.sale.seller≠f.sale.buyer ∧ 0<f.sale.price ∧
    f.payment.deal=f.sale.deal ∧ f.payment.what.sale=f.sale ∧
    f.payment.what.paid=f.sale.price ∧ f.payment.what.credited=true ∧
    f.payment.time.through t=true ∧
    ∃ n,k=some n ∧ 0<n ∧ Trace.Admissible (seen f t) := by
  obtain ⟨n,rfl,e⟩ := Option.bind_eq_some.mp h
  split at e <;> rename_i a
  · simp only [ready,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,
      Trace.ordered_iff,and_assoc] at a
    obtain ⟨p,q,r,s,u,w,x,y,l,b,_⟩ := a
    exact ⟨p,q,r,s,u,w,x,y,n,rfl,l,b⟩
  · contradiction

theorem findings (f t k z) (h : check f t (some k)=some z) :
    (z.delivered=true ↔ ∃ e∈f.outputs,e.time.through t=true ∧ Given f e) ∧
    (z.missed=true ↔ f.payment.time.day+k<t.day ∧
      ∀ e∈f.outputs,e.time.through t=true → Given f e → f.payment.time.day+k<e.time.day) := by
  have e : finding f t k=z := by
    simp only [check,Option.bind] at h
    split at h <;> simp_all
  subst z
  have no (b : Bool) : (!b)=true ↔ ¬ b=true := by cases b <;> simp
  simp only [finding,seen,Bool.and_eq_true,no,List.any_eq_true,matched,
    List.mem_filter,decide_eq_true_eq,and_assoc,not_exists,not_and,Nat.not_le,and_self]

theorem halfHour (f t k z) (h : check f t (some k)=some z)
    (d : t.day=f.payment.time.day+30) (s : k<30) (n : z.delivered=false) :
    z.missed=true := by
  obtain ⟨a,b⟩ := findings _ _ _ _ h
  exact b.mpr ⟨by omega,fun e m r u =>
    False.elim (by have y := a.mpr ⟨e,m,r,u⟩; rw [n] at y; contradiction)⟩

end Dogma.Timing.Vending
