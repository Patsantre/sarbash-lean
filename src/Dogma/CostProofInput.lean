import Dogma.RepairPay
import Dogma.LossValue




set_option autoImplicit false

namespace Dogma.Redress.Replacement.Repair.CostProof
open Obligations.Damages (Trading)
open Shares (Units Part)
open Billing (Cost Invoice)
open Rights (Expense Another)

inductive LaborView where | strict | assessed
  deriving DecidableEq

inductive WorkValue where
  | unpaid (hours rate : Nat) (substantiated : Bool)
  | missed (otherJob : Key) (feasible : Bool) (trade : Trading)

def price (v : LaborView) : WorkValue → Nat
  | .unpaid h r ok => if v = .assessed ∧ ok = true then h*r else 0
  | .missed _ ok t => if ok then t.shortfall else 0

theorem unpaid_iff (v h r ok n) :
    price v (.unpaid h r ok) = n ↔
    (v = .assessed ∧ ok = true ∧ n = h*r) ∨
    ((v = .strict ∨ ok = false) ∧ n = 0) := by
  cases v <;> cases ok <;> simp [price, eq_comm]

theorem missed_iff (v j ok t n) :
    price v (.missed j ok t) = n ↔
    (ok = false ∧ n = 0) ∨ (ok = true ∧ Injury.Value.reaches t n ∧
      ∀ k, Injury.Value.reaches t k → n ≤ k) := by
  cases ok <;> simp [price, ← Injury.Value.exact,eq_comm]

structure Labor where
  id : Key
  job : Key
  worker : Person
  during : Moment
  currency : Key
  caused : Bool
  value : WorkValue
  mapOfLoss : Units



structure Charge where
  invoiceKey : Key
  claim : Key
  necessary : Nat
  saved : Nat
  mapOfLoss : Units



structure Wire where
  invoiceUid : Key
  transfer : Item Delivery

inductive Row where
  | bill (i : Item Invoice)
  | wire (w : Wire)
  | charge (c : Charge)
  | loss (l : Another)
  | labor (l : Labor)
  | refund (p : Pay.Applied)

structure File where
  order : Billing.Order
  finish : Item Completion
  deadline : When
  assessed : Moment
  seen : Moment
  liable : Evidence
  rows : List Row

structure Reading where
  view : Billing.View
  basis : Rights.Basis
  labor : LaborView

namespace File
def bills (x : File) := x.rows.bind fun | .bill i => [i] | _ => []
def charges (x : File) := x.rows.bind fun | .charge c => [c] | _ => []
def losses (x : File) := x.rows.bind fun | .loss l => [l] | _ => []
def labor (x : File) := x.rows.bind fun | .labor l => [l] | _ => []
def wires (x : File) := (x.rows.bind fun | .wire w => [w] | _ => []).filter
  fun w => w.transfer.time.through x.seen
def refunds (x : File) := x.rows.bind fun | .refund p => [p] | _ => []
def paid (x : File) := Pay.before x.refunds x.seen

def fits (x : File) (l : Labor) :=
  l.job == x.order.j.key && l.worker == x.order.j.orderedBy &&
  l.during.inside x.order.j.start x.finish.time && l.currency == x.order.c.unit &&
  match l.value with
  | .unpaid .. => true
  | .missed j _ _ => j != l.job

def Fits (x : File) (l : Labor) :=
  l.job = x.order.j.key ∧ l.worker = x.order.j.orderedBy ∧
  l.during.inside x.order.j.start x.finish.time = true ∧ l.currency = x.order.c.unit ∧
  ∀ j f t, l.value = .missed j f t → j ≠ l.job

theorem fits_iff (x l) : fits x l = true ↔ Fits x l := by
  cases h : l.value <;> simp [fits,Fits,h,and_assoc]

def laborLine (x : File) (v : LaborView) (l : Labor) : Another :=
  let b := x.order.c.q.debt
  let n := price v l.value
  ⟨⟨l.id,b.deal,b.key,l.worker,b.debtor,l.during,l.caused,l.currency,n⟩,
    l.mapOfLoss.take n⟩

def others (x : File) (v : LaborView) := x.losses ++ x.labor.bind fun l =>
  if l.caused && decide (0 < price v l.value) then [x.laborLine v l] else []

theorem others_iff (x v a) : a ∈ others x v ↔ a ∈ x.losses ∨
    ∃ l ∈ x.labor, l.caused = true ∧ 0 < price v l.value ∧ a = x.laborLine v l := by
  rw [others,Joint.append,Joint.collect]
  have m (l : Labor) :
      a ∈ (if l.caused && decide (0 < price v l.value) then [x.laborLine v l] else []) ↔
      l.caused = true ∧ 0 < price v l.value ∧ a = x.laborLine v l := by
    split <;> simp_all [Bool.and_eq_true]
  simp only [m]

def transfers (x : File) (i : Item Invoice) :=
  (x.wires.filter fun w => w.invoiceUid == i.uid).map Wire.transfer

theorem transfers_iff (x i p) : p ∈ transfers x i ↔
    Row.wire ⟨i.uid,p⟩ ∈ x.rows ∧ p.time.through x.seen = true := by
  simp only [transfers,wires,List.mem_map,List.mem_filter,beq_iff_eq,Joint.collect]
  constructor
  · rintro ⟨w,⟨⟨⟨r,h,q⟩,date⟩,key⟩,rfl⟩
    cases r <;> simp at q
    subst w
    exact ⟨by rw [←key];exact h,date⟩
  rintro ⟨h,d⟩
  exact ⟨⟨i.uid,p⟩,⟨⟨⟨_,h,by simp⟩,d⟩,rfl⟩,rfl⟩

def cost (x : File) (i : Item Invoice) (c : Charge) : Cost :=
  ⟨i,c.necessary,c.saved,c.claim,x.transfers i⟩

def line (x : File) (v : Billing.View) (i : Item Invoice) (c : Charge) : Expense :=
  let k := x.cost i c
  ⟨k,c.mapOfLoss.take (Billing.net v k x.assessed)⟩

def expenses (x : File) (v : Billing.View) := x.bills.bind fun i =>
  (x.charges.filter fun c => c.invoiceKey == i.what.key).map (x.line v i)

theorem expenses_iff (x v a) : a ∈ expenses x v ↔
    ∃ i ∈ x.bills, ∃ c ∈ x.charges, c.invoiceKey = i.what.key ∧ a = x.line v i c := by
  simp only [expenses,Joint.collect,List.mem_map,List.mem_filter,beq_iff_eq,
    and_assoc, @eq_comm Expense _ a]

def slice (x : File) (r : Reading) (e : Option Expense) : Rights.Case :=
  ⟨x.order,x.assessed,.complete x.deadline x.finish,r.view,e,x.others r.labor,x.liable⟩


def names (x : File) :=
  x.order.c.q.debt.key :: x.order.j.key ::
  (x.bills.map (·.what.key) ++ x.charges.map Charge.claim ++
    x.losses.map (·.loss.id) ++ x.labor.map Labor.id)

def events (x : File) :=
  x.order.opening.uid :: x.finish.uid ::
  ((prior x.order.c x.seen).map Item.uid ++ x.bills.map Item.uid ++
    x.wires.map (·.transfer.uid) ++ (Pay.money x.paid).map Item.uid)

def joined (x : File) :=
  EventKeys.distinct x.names && EventKeys.distinct x.events &&
  EventKeys.distinct (x.charges.map Charge.invoiceKey) &&
  (x.bills.all fun i => x.charges.any fun c => c.invoiceKey == i.what.key) &&
  (x.charges.all fun c => x.bills.any fun i => c.invoiceKey == i.what.key) &&
  (x.wires.all fun w => x.bills.any fun i => w.invoiceUid == i.uid) &&
  x.labor.all x.fits

def Joined (x : File) :=
  EventKeys.Unique x.names ∧ EventKeys.Unique x.events ∧
  EventKeys.Unique (x.charges.map Charge.invoiceKey) ∧
  (∀ i ∈ x.bills, ∃ c ∈ x.charges, c.invoiceKey = i.what.key) ∧
  (∀ c ∈ x.charges, ∃ i ∈ x.bills, c.invoiceKey = i.what.key) ∧
  (∀ w ∈ x.wires, ∃ i ∈ x.bills, w.invoiceUid = i.uid) ∧
  ∀ l ∈ x.labor, Fits x l

theorem joined_iff (x) : joined x = true ↔ Joined x := by
  simp only [joined,Joined,Bool.and_eq_true,EventKeys.distinct_iff,List.all_eq_true,
    List.any_eq_true,beq_iff_eq,fits_iff,and_assoc]

end File
end Dogma.Redress.Replacement.Repair.CostProof
