import Dogma.AgencyPaid
import Dogma.AgencyRelease


set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Redress.Replacement.Repair.Postings.Triple
open Agency.Posted Agency.Ledger
open Release.Postings (Money cutMoney raw moves)
abbrev Cash := List (Item Delivery)

structure Books where
  work : Money
  supplier : Option Money
  refunds : List Money
  details : Pay.Log

def slot (b : Bond) (m : Money) (s t : Moment) :=
  let q := cutMoney m t
  m.receiver.bond==b && anchored m.paths t && valid q.receiver q.paths &&
    q.paths.all fun a => a.first.what.giver==b.debtor && s.earlier a.first.time

def Bound (b : Bond) (m : Money) (s t : Moment) :=
  m.receiver.bond=b ∧ Anchored m.paths t ∧ Proven m.receiver (known m.paths t) ∧
    ∀ a∈known m.paths t, a.first.what.giver=b.debtor ∧ s.earlier a.first.time=true

theorem slot_iff (b m s t) : slot b m s t=true ↔ Bound b m s t := by
  simp only [slot,cutMoney,Bound,Bool.and_eq_true,beq_iff_eq,anchored_iff,valid_iff,List.all_eq_true,and_assoc]

def wires (m : Money) (t : Moment) := raw (cutMoney m t)
def credits (v : Recipient.Reading) (t : Moment) (m : Money) := moves v (cutMoney m t)

theorem paidRow (v b m s t) (h : Bound b m s t) (e) (i : e∈credits v t m) :
    Qualifies b e ∧ e.time.through t=true ∧
    ∃ y∈raw m,e.uid=y.uid ∧ e.time=y.time ∧ e.deal=y.deal ∧
      e.what.object=y.what.object ∧ e.what.units=y.what.units := by
  obtain ⟨q,y,p,k,u,w⟩ := source v m.receiver _ h.2.2.1 _ i
  obtain ⟨j,z⟩ := throughDate _ _ _ p
  exact ⟨h.1 ▸ q,by rw [u];exact z,y,j,k,u,w⟩

theorem amount (v b m s t) (h : Bound b m s t) :
    volume b t (credits v t m)=total v m.receiver (known m.paths t) t := by
  rw [←h.1]
  exact (Agency.Posted.paid v _ _ t h.2.2.1).1

def invoice (x : Rights.Case) (a : Books) (t : Moment) :=
  match x.expense,a.supplier with
  | none,none => true
  | some e,some m =>
    slot (Billing.owed e.cost.invoice) m e.cost.invoice.time t &&
    Billing.present e.cost t==wires m t
  | _,_ => false

def Invoice (x : Rights.Case) (a : Books) (t : Moment) :=
  (x.expense=none ∧ a.supplier=none) ∨
  ∃ e m,x.expense=some e ∧ a.supplier=some m ∧
    Bound (Billing.owed e.cost.invoice) m e.cost.invoice.time t ∧ Billing.present e.cost t=wires m t

theorem invoice_iff (x a t) : invoice x a t=true ↔ Invoice x a t := by
  cases e : x.expense <;> cases m : a.supplier <;>
    simp [invoice,Invoice,e,m,slot_iff]

def payments (t : Moment) (a : Books) := a.refunds.bind (wires · t)
def paid (v : Recipient.Reading) (t : Moment) (a : Books) := arrange (a.refunds.bind (credits v t))

def confirmed (v : Recipient.Reading) (x : Rights.Case) (a : Books) (t : Moment) :=
  (a.refunds.all fun m => (Rights.portions .specific x true).any fun d =>
      slot (Pay.debt x d) m x.asOf t) &&
    Pay.money (Pay.before a.details t)==paid v t a

def Confirmed (v : Recipient.Reading) (x : Rights.Case) (a : Books) (t : Moment) :=
  (∀ m∈a.refunds, ∃ d∈Rights.portions .specific x true, Bound (Pay.debt x d) m x.asOf t) ∧
    Pay.money (Pay.before a.details t)=paid v t a

theorem confirmed_iff (v x a t) : confirmed v x a t=true ↔ Confirmed v x a t := by
  simp [confirmed,Confirmed,List.all_eq_true,List.any_eq_true,slot_iff]

theorem sourceOf (v x a t) (h : Confirmed v x a t) (e) (k : e∈Pay.before a.details t) :
    ∃ m∈a.refunds, ∃ d∈Rights.portions .specific x true, Bound (Pay.debt x d) m x.asOf t ∧
      Qualifies (Pay.debt x d) e.paid ∧ e.paid.time.through t=true ∧
      ∃ y∈raw m,e.paid.uid=y.uid ∧ e.paid.time=y.time ∧ e.paid.deal=y.deal ∧
        e.paid.what.object=y.what.object ∧ e.paid.what.units=y.what.units := by
  have g : e.paid∈Pay.money (Pay.before a.details t) := List.mem_map_of_mem _ k
  rw [h.2,paid,orderedSet,Joint.collect] at g
  obtain ⟨m,i,j⟩ := g
  obtain ⟨d,p,q⟩ := h.1 m i
  exact ⟨m,i,d,p,q,paidRow v _ _ _ _ q _ j⟩

end Dogma.Redress.Replacement.Repair.Postings.Triple
