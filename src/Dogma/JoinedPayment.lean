import Dogma.JoinedTransfer
set_option autoImplicit false
namespace Dogma.Joined.Events
open Cession

def Accepts (f : Events) :=
  f.cash.deal=f.principal.deal ∧ f.cash.what.forKey=f.principal.key ∧
  f.cash.what.giver=f.principal.debtor ∧ f.cash.what.object=.money f.principal.currency ∧
  (f.cash.what.recipient=f.sale.buyer ∨
    f.cash.what.recipient=f.principal.lender ∧ f.cash.time.earlier f.sale.arrived=true)

def paid (f : Events) := Mail.discharge f.box f.balance f.cash

theorem cut (f : Events) (h : f.Admissible) :
    Mail.target f.box f.cash.time f.principal.lender [f.move]=
      if f.cash.time.earlier f.sale.arrived then f.principal.lender else f.sale.buyer := by
  have opposite : f.sale.arrived.through f.cash.time = !f.cash.time.earlier f.sale.arrived := by
    rw [Bool.eq_iff_iff]
    simp only [Moment.through_iff,Moment.before_iff,Bool.not_eq_true']
    cases k : f.cash.time.earlier f.sale.arrived
    · have ne : ¬ f.cash.time.earlier f.sale.arrived=true := by simp [k]
      simp only [Moment.before_iff] at ne
      simp;omega
    · simp only [Moment.before_iff] at k
      simp;omega
  simp only [Mail.target,Mail.last,(receipt f h _).2,opposite]
  cases f.cash.time.earlier f.sale.arrived <;> rfl

theorem effect (f : Events) (h : f.Admissible) :
    (Mail.participant f.balance f.cash && Mail.addressee f.box f.balance f.cash)=true ↔
    Accepts f := by
  have z := (f.face h).2.2.2.1
  change ({f.initial.b with creditor:=f.cash.what.recipient}.direct f.cash &&
    (f.cash.what.recipient == f.sale.buyer ||
     f.cash.what.recipient == Mail.target f.box f.cash.time f.principal.lender [f.move]))=true ↔ _
  rw [cut f h]
  cases k : f.cash.time.earlier f.sale.arrived <;>
    simp [Accepts,Bond.direct,initial,z,and_assoc,k]

def Credited (f : Events) (x : Nat) :=
  (Accepts f ∧ x≤f.principal.amount ∧ x≤f.cash.what.units ∧
    (x=f.principal.amount ∨ x=f.cash.what.units)) ∨ (¬Accepts f ∧ x=0)

theorem paid_iff (f : Events) (h : f.Admissible) (x : Nat) :
    f.paid=x ↔ Credited f x := by
  unfold paid Mail.discharge Credited
  rw [←effect f h]
  change (if _ then min f.principal.amount f.cash.what.units else 0)=x ↔ _
  split
  · next c =>
    simp only [c,true_and,not_true_eq_false,false_and,or_false]
    rw [Nat.min_def]
    split <;> constructor <;> intro u <;> omega
  · next c => simp [c,eq_comm]

theorem bounds (f : Events) :
    f.paid ≤ f.principal.amount ∧ f.paid ≤ f.cash.what.units ∧
    (Mail.consume f.box f.balance f.cash).current.b.units+f.paid=f.principal.amount ∧
    (Mail.consume f.box f.balance f.cash).ineffective+f.paid=f.cash.what.units := by
  change f.paid ≤ f.principal.amount ∧ f.paid ≤ f.cash.what.units ∧
    f.principal.amount-f.paid+f.paid=f.principal.amount ∧
    0+(f.cash.what.units-f.paid)+f.paid=f.cash.what.units
  have val : f.paid=0 ∨ f.paid=min f.principal.amount f.cash.what.units := by
    unfold paid Mail.discharge
    split
    · exact .inr rfl
    · exact .inl rfl
  omega

theorem positive_iff (f : Events) (h : f.Admissible) :
    0<f.paid ↔ Accepts f := by
  have p := (f.face h).1
  have q := (f.face h).2.2.2.1
  rcases (paid_iff f h f.paid).mp rfl with ⟨a,_,_,d⟩|⟨a,b⟩
  · exact ⟨fun _ => a,fun _ => by omega⟩
  · simp [a,b]

theorem old (f : Events) (h : f.Admissible)
    (p : f.cash.what.recipient=f.principal.lender) :
    0<f.paid ↔
      f.cash.deal=f.principal.deal ∧ f.cash.what.forKey=f.principal.key ∧
      f.cash.what.giver=f.principal.debtor ∧ f.cash.what.object=.money f.principal.currency ∧
      f.cash.time.earlier f.sale.arrived=true := by
  rw [positive_iff f h]
  simp [Accepts,p,(f.parties h).2.2.2.1]

def cashCover (f : Events) :=
  (Personal.Cash.left ⟨f.security.limit,f.principal.amount-f.security.limit⟩ f.paid).secured

theorem cashCover_iff (f : Events) (h : f.Admissible) (z : Nat) :
    f.cashCover=z ↔ ∃ free backed, free=min (f.principal.amount-f.security.limit) f.paid ∧
      free+backed=f.paid ∧ z+backed=f.security.limit := by
  rw [cashCover,Personal.Cash.exact _ _ _ _ (f.face h).2.1]
  simp only [Personal.Cash.Keep,Nat.min_eq_left (bounds f).1]

theorem firstFree (f : Events) (h : f.Admissible) :
    f.cashCover=min f.security.limit (f.principal.amount-f.paid) := by
  have lim := (f.face h).2.1
  simp only [cashCover,(Personal.Cash.payment ..).1]
  omega

end Dogma.Joined.Events
