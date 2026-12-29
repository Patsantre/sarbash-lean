import Dogma.InterestReceiptsProofs




set_option autoImplicit false
namespace Dogma.Cession.Exchange.ReturnAndLoss
open Bank Bank.Receipts



structure Voucher where
  move : Move
  contract : Deal
  cause : Key
  payment : Item Delivery
  available : Moment
  causal : Evidence
  anyway : Nat
  included : Nat
  deriving DecidableEq, Repr



structure Inventory where
  b : Book
  f : Finance
  ns : List Need
  currency : Key
  service : Deal
  purpose : Key
  vendor : Person
  docs : List Voucher
  closed : Option Moment

def serviceRows (i : Inventory) :=
  (Trace.snapshot i.b.s.entries i.service i.b.t).filter fun e => e.what.forKey == i.purpose

def servicePaid (i : Inventory) := Return.sum (fun e => e.what.units) (serviceRows i)


def serviceBond (i : Inventory) : Bond :=
  ⟨i.purpose,i.service,i.b.x.m.id,.agreement,i.b.x.m.next,i.vendor,.doAct,.money i.currency,servicePaid i⟩

theorem service_iff (i e) : e ∈ serviceRows i ↔
    e ∈ i.b.s.entries ∧ e.deal = i.service ∧ e.time.through i.b.t = true ∧
    e.what.forKey = i.purpose := by
  simp [serviceRows,Trace.snapshot,List.mem_filter,and_assoc]

def paper (i : Inventory) (w : Voucher) : Expense :=
  ⟨w.contract,i.currency,⟨w.payment.uid,w.move.key,.foundational w.cause,w.payment.time.day,
    w.available.day,w.payment.what.units,w.anyway,w.included,w.move⟩⟩

def verify (i : Inventory) (w : Voucher) :=
  w.move == i.b.x.m && w.contract == i.b.x.contract && w.cause == i.b.u.ground &&
  w.causal == .yes && (serviceBond i).direct w.payment &&
  i.b.x.m.date.through w.payment.time && w.payment.time.through w.available &&
  i.b.u.known.through w.available && w.available.through i.b.seen &&
  decide (w.included + w.anyway ≤ w.payment.what.units)

def Supported (i : Inventory) (w : Voucher) :=
  w.move = i.b.x.m ∧ w.contract = i.b.x.contract ∧ w.cause = i.b.u.ground ∧
  w.causal = .yes ∧ Qualifies (serviceBond i) w.payment ∧
  i.b.x.m.date.through w.payment.time = true ∧ w.payment.time.through w.available = true ∧
  i.b.u.known.through w.available = true ∧ w.available.through i.b.seen = true ∧
  w.included + w.anyway ≤ w.payment.what.units

theorem verify_iff (i w) : verify i w = true ↔ Supported i w := by
  simp [verify, Supported, direct_iff, and_assoc]

def inventoryRows (i : Inventory) := rows i.b i.ns ++ i.docs.map (fun w => (paper i w).item)

def inspectDocs (i : Inventory) :=
  denomination i.b.x == some i.currency && i.service != i.b.x.contract &&
  i.service != i.b.x.m.deal && i.service != i.f.loan.issue.deal &&
  i.vendor != i.b.x.m.next && i.docs.map Voucher.payment == serviceRows i &&
  i.docs.all (verify i) && Many.distinct ((inventoryRows i).map Return.Cost.id) &&
  Trace.ordered i.b.s.entries &&
  i.closed.any (fun t => i.b.t.through t && t.through i.b.seen)

def Documents (i : Inventory) :=
  denomination i.b.x = some i.currency ∧ i.service ≠ i.b.x.contract ∧
  i.service ≠ i.b.x.m.deal ∧ i.service ≠ i.f.loan.issue.deal ∧
  i.vendor ≠ i.b.x.m.next ∧ i.docs.map Voucher.payment = serviceRows i ∧
  (∀ w ∈ i.docs, Supported i w) ∧ Many.Distinct ((inventoryRows i).map Return.Cost.id) ∧
  Trace.Admissible i.b.s.entries ∧
  ∃ t, i.closed = some t ∧ i.b.t.through t = true ∧ t.through i.b.seen = true

theorem inspectDocs_iff (i) : inspectDocs i = true ↔ Documents i := by
  cases h : i.closed <;>
    simp [inspectDocs,Documents,h,Option.any,Trace.ordered_iff,Many.distinct_iff,
      List.all_eq_true,verify_iff,and_assoc]

theorem exact_service {i} (h : Documents i) (e : Item Delivery) :
    (∃ w ∈ i.docs, w.payment = e) ↔
    e ∈ i.b.s.entries ∧ e.deal = i.service ∧ e.time.through i.b.t = true ∧
    e.what.forKey = i.purpose := by
  rw [← List.mem_map,h.2.2.2.2.2.1,service_iff]

def further (i : Inventory) := Return.sum (fun w => Return.net (paper i w).item) i.docs
def overlap (i : Inventory) := Return.sum Need.included i.ns + Return.sum Voucher.included i.docs

theorem further_balance {i} (h : Documents i) :
    further i + Return.sum Voucher.included i.docs + Return.sum Voucher.anyway i.docs =
      servicePaid i := by
  obtain ⟨_,_,_,_,_,eq,all,_⟩ := h
  unfold further servicePaid
  rw [← eq]
  clear eq
  generalize i.docs = ws at all ⊢
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have cap := (all w (by simp)).2.2.2.2.2.2.2.2.2
    specialize ih (fun v j => all v (List.mem_cons.mpr (.inr j)))
    simp only [Return.sum,Return.net,paper,List.map_cons] at ih ⊢
    omega

structure Basis where
  claimant : Person
  against : Person
  ground : Key
  refund : Nat
  finance : Nat
  other : Nat
  deriving DecidableEq, Repr

def Basis.damage (a : Basis) := a.finance + a.other



def basis (i : Inventory) (v : Return.Test) : Option Basis := do
  let a ← relief i.b i.f i.ns v
  let n ← a.loss
  if inspectDocs i && decide (overlap i ≤ a.refund) then
    some ⟨a.claimant,a.against,i.b.u.ground,a.refund,n,further i⟩
  else none

def Admissible (i : Inventory) (v : Return.Test) :=
  Facts i.b i.f i.ns ∧ v = .list ∧ Documents i ∧
  (∀ n ∈ i.ns, n.included + n.anyway ≤ (event n).what.units) ∧
  overlap i ≤ paid i.b.x i.b.t i.b.ps



def Founded (i : Inventory) (v : Return.Test) (a : Basis) :=
  Admissible i v ∧ a.claimant = i.b.x.m.next ∧ a.against = i.b.x.m.old ∧
  a.ground = i.b.u.ground ∧ a.refund = paid i.b.x i.b.t i.b.ps ∧
  a.finance + Return.sum Need.included i.ns + Return.sum Need.anyway i.ns = gross i.b i.f ∧
  a.other + Return.sum Voucher.included i.docs + Return.sum Voucher.anyway i.docs = servicePaid i

theorem old_iff (i v a) : basis i v = some a ↔
    relief i.b i.f i.ns v = some ⟨a.claimant,a.against,a.refund,some a.finance⟩ ∧
    Documents i ∧ overlap i ≤ a.refund ∧ a.ground = i.b.u.ground ∧ a.other = further i := by
  cases a with
  | mk c d g r n o =>
    simp only [basis,bind,Option.bind_eq_some]
    constructor
    · rintro ⟨⟨c',d',r',l⟩,old,w,hw,k⟩
      split at k
      · rename_i yes
        simp only [Bool.and_eq_true,inspectDocs_iff,decide_eq_true_eq] at yes
        cases k
        exact ⟨hw ▸ old,yes.1,yes.2,rfl,rfl⟩
      contradiction
    · rintro ⟨old,h,le,rfl,rfl⟩
      exact ⟨_,old,_,rfl,by simp [h,le,inspectDocs_iff]⟩

theorem basis_iff (i v a) : basis i v = some a ↔ Founded i v a := by
  rw [old_iff,relief_iff,Receipts.demand_iff]
  constructor
  · rintro ⟨⟨c,d,f,m,k,_,r,n⟩,h,le,g,o⟩
    obtain ⟨q,j⟩ := f.1
    exact ⟨⟨f,m,h,k,r ▸ le⟩,c,d,g,r,n.trans (outlay_eq j),o.symm ▸ further_balance h⟩
  · rintro ⟨⟨f,m,h,k,le⟩,c,d,g,r,n,o⟩
    obtain ⟨q,j⟩ := f.1
    rw [← r] at le
    have short : Return.sum Need.included i.ns ≤ a.refund :=
      Nat.le_trans (Nat.le_add_right _ _) le
    have eq := further_balance h
    exact ⟨⟨c,d,f,m,k,short,r,n.trans (outlay_eq j).symm⟩,h,le,g,by omega⟩

theorem finance_bound {i : Inventory} (facts : Facts i.b i.f i.ns)
    (cap : ∀ n ∈ i.ns, n.included + n.anyway ≤ (event n).what.units) :
    Return.sum Need.included i.ns + Return.sum Need.anyway i.ns ≤ gross i.b i.f := by
  obtain ⟨q,a⟩ := facts.1
  rw [← outlay_eq a]
  clear a facts
  generalize i.ns = ns at cap ⊢
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    have w := cap n (by simp)
    specialize ih (fun k x => cap k (List.mem_cons.mpr (.inr x)))
    simp only [outlay,Return.sum] at ih ⊢
    omega

theorem existence (i v) : (∃ a, basis i v = some a) ↔ Admissible i v := by
  constructor
  · rintro ⟨a,z⟩
    exact ((basis_iff ..).mp z).1
  · intro ok
    have le := finance_bound (i := i) ok.1 ok.2.2.2.1
    let n := gross i.b i.f - (Return.sum Need.included i.ns + Return.sum Need.anyway i.ns)
    exact ⟨⟨i.b.x.m.next,i.b.x.m.old,i.b.u.ground,paid i.b.x i.b.t i.b.ps,n,further i⟩,
      (basis_iff ..).mpr ⟨ok,rfl,rfl,rfl,rfl,by dsimp [n]; omega,further_balance ok.2.2.1⟩⟩

theorem refused_iff (i v) : basis i v = none ↔ ¬Admissible i v := by
  rw [← existence]
  cases basis i v <;> simp

theorem bank_only {i : Inventory} (d : Documents i) (empty : i.docs = []) (v c k r n) :
    basis i v = some ⟨c,k,i.b.u.ground,r,n,0⟩ ↔
    relief i.b i.f i.ns v = some ⟨c,k,r,some n⟩ := by
  rw [old_iff]
  refine ⟨And.left,fun old => ⟨old,d,?_,rfl,?_⟩⟩
  · have h := ((Receipts.demand_iff ..).mp ((relief_iff ..).mp old)).2.2.2.2.2.1
    simpa [overlap,empty,Return.sum] using h
  · simp [further,empty,Return.sum]

end Dogma.Cession.Exchange.ReturnAndLoss
