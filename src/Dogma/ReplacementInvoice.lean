import Dogma.CostProofExact




set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook
open Billing (Invoice Cost)

structure Use where
  original : Item Invoice
  equipment : Key
  user : Person
  during : Moment
  deriving Repr, DecidableEq

def matchesUse (x : File) (i : Item Invoice) (u : Use) :=
  x.order.j.way == .self && !i.what.materials && u.original == i &&
    u.user == x.order.j.orderedBy && u.during.inside x.order.j.start x.finish.time

def Rental (x : File) (i : Item Invoice) (u : Use) :=
  x.order.j.way = .self ∧ i.what.materials = false ∧ u.original = i ∧
    u.user = x.order.j.orderedBy ∧ x.order.j.start.through u.during = true ∧
    u.during.through x.finish.time = true

theorem use_iff (x i u) : matchesUse x i u = true ↔ Rental x i u := by
  simp [matchesUse,Rental,Moment.inside,and_assoc]

def allPrices (x : File) := sumLines (fun i : Item Invoice => i.what.amount) x.bills

def complete (x : File) (us : List Use) :=
  EventKeys.distinct (us.map fun u => u.original.uid) &&
    (us.all fun u => x.bills.any fun i => matchesUse x i u) &&
    match x.order.j.way with
    | .self => true
    | .hire _ => x.labor.isEmpty && !x.bills.isEmpty && allPrices x == x.order.j.amount

def Complete (x : File) (us : List Use) :=
  EventKeys.Unique (us.map fun u => u.original.uid) ∧
  (∀ u ∈ us, ∃ i ∈ x.bills, Rental x i u) ∧
  (∀ p, x.order.j.way = .hire p → x.labor = [] ∧ x.bills ≠ [] ∧ allPrices x = x.order.j.amount)

theorem complete_iff (x us) : complete x us = true ↔ Complete x us := by
  cases w : x.order.j.way <;> cases c : x.labor <;> cases d : x.bills <;>
    simp [complete,Complete,EventKeys.distinct_iff,List.all_eq_true,List.any_eq_true,
      use_iff,w,c,d,List.isEmpty,and_assoc]

def basis (x : File) (us : List Use) (v : Item Invoice) :=
  let k := x.order
  let b := v.what
  let j := k.j
  v.uid != k.opening.uid && v.deal == k.opening.deal && k.opening.time.earlier v.time &&
    v.time.through x.assessed && b.job == j.key && b.key != j.key && b.charged == j.orderedBy &&
    b.supplier != j.orderedBy && b.supplier != k.c.q.debt.debtor && b.item == j.item &&
    b.currency == j.currency && decide (0 < b.amount) && b.binding && b.causal &&
    match j.way with
    | .hire p => b.supplier == p && !b.materials
    | .self => b.materials || us.any (matchesUse x v)

def Supported (x : File) (us : List Use) (v : Item Invoice) :=
  let k := x.order
  let b := v.what
  let j := k.j
  v.uid ≠ k.opening.uid ∧ v.deal = k.opening.deal ∧ k.opening.time.earlier v.time = true ∧
    v.time.through x.assessed = true ∧ b.job = j.key ∧ b.key ≠ j.key ∧ b.charged = j.orderedBy ∧
    b.supplier ≠ j.orderedBy ∧ b.supplier ≠ k.c.q.debt.debtor ∧ b.item = j.item ∧
    b.currency = j.currency ∧ 0 < b.amount ∧ b.binding = true ∧ b.causal = true ∧
    ((∃ p, j.way = .hire p ∧ b.supplier = p ∧ b.materials = false) ∨
      (j.way = .self ∧ (b.materials = true ∨ ∃ u ∈ us, Rental x v u)))

theorem basis_iff (x us v) : basis x us v = true ↔ Supported x us v := by
  cases w : x.order.j.way <;>
    simp [basis,Supported,w,List.any_eq_true,use_iff,and_assoc]

theorem oldBill (x v) (w : x.order.j.way = .self) :
    basis x [] v = Billing.rightBill x.order v x.assessed := by
  simp [basis,Billing.rightBill,w]

def sound (x : File) (us : List Use) (w : Cost) :=
  let k := x.order
  let t := x.assessed
  let xs := Billing.present w t
  Billing.legal k t && basis x us w.invoice && EventKeys.distinct (Billing.ids k w) &&
  EventKeys.disjoint [w.invoice] (prior k.c t) &&
  EventKeys.disjoint xs (prior k.c t) && Trace.ordered xs &&
  (xs.all fun e => e.uid != w.invoice.uid && e.uid != k.opening.uid &&
    w.invoice.time.earlier e.time && (Billing.owed w.invoice).direct e) &&
  decide (Billing.used w t ≤ w.invoice.what.amount)

def Sound (x : File) (us : List Use) (w : Cost) :=
  let k := x.order
  let t := x.assessed
  let xs := Billing.present w t
  Open k.rule k.c k.j k.scale k.opening t ∧ Supported x us w.invoice ∧
  EventKeys.Unique (Billing.ids k w) ∧
  (∀ e ∈ prior k.c t, w.invoice.uid ≠ e.uid) ∧
  (∀ p ∈ xs, ∀ e ∈ prior k.c t, p.uid ≠ e.uid) ∧
  Trace.Admissible xs ∧
  (∀ e ∈ xs, e.uid ≠ w.invoice.uid ∧ e.uid ≠ k.opening.uid ∧
    w.invoice.time.earlier e.time = true ∧ Qualifies (Billing.owed w.invoice) e) ∧
  Billing.used w t ≤ w.invoice.what.amount

theorem sound_iff (x us w) : sound x us w = true ↔ Sound x us w := by
  simp [sound,Sound,Billing.legal,signature,basis_iff,EventKeys.distinct_iff,
    EventKeys.disjoint_iff,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook
