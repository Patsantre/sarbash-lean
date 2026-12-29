import Dogma.SuspensionStatus
import Dogma.BatchCases



set_option autoImplicit false
namespace Dogma.Exchange.Rest

def room (a : Case) (r : Remedy) (t : Moment) :=
  min (a.p.second.units - volume a.p.second t a.xs)
    (ceiling (cap a.law r) a.p.second.units)

theorem extent (a r t n) (pos : 0 < n) :
    n ≤ room a r t ↔
    (∃ paid, Received a.p.second t a.xs paid ∧ paid+n ≤ a.p.second.units) ∧
    n ≤ (cap a.law r).agreed.getD a.p.second.units ∧
    ∀ k, (cap a.law r).mandatory = some k → n ≤ k := by
  simp [room,Nat.le_min,ceiling_iff,←received_iff]
  omega

def basis (a : Case) (who : Person) (t : Moment) (risk : Bool) :=
  Linked a.p ∧ who = a.p.second.debtor ∧ Trace.Admissible a.xs ∧ 0 < a.p.first.units ∧
  Received a.p.first t a.xs 0 ∧ (a.due.earlier t = true ∨ risk = true)

theorem full (a who r t risk) :
    available a who r t risk = true ↔
      basis a who t risk ∧ 0 < a.p.second.units ∧ a.p.second.units ≤ room a r t := by
  rw [available_iff]
  simp only [Available,basis,room,Nat.le_min,←received_iff]
  constructor
  · rintro ⟨h,w,u,p,n,z,l,d,e⟩
    exact ⟨⟨h,w,u,p,d,e⟩,n,by omega,l⟩
  · rintro ⟨⟨h,w,u,p,d,e⟩,n,k,l⟩
    exact ⟨h,w,u,p,n,by omega,l,d,e⟩

theorem spent (a who r t risk n) (proof : Received a.p.second t a.xs n)
    (paid : 0 < n) : available a who r t risk = false := by
  have g := (received_iff ..).mpr proof
  cases w : available a who r t risk with
  | false => rfl
  | true =>
    have k := (received_iff ..).mpr ((available_iff ..).mp w).2.2.2.2.2.1
    omega

theorem noExit (a : Case) (v : Choice) (t : Moment) (risk : Bool) (n : Nat)
    (proof : Received a.p.second v.declaration.time a.xs n) (paid : 0 < n) :
    change a (some v) t risk = .unchanged := by
  simp [change,effective,spent a _ _ _ risk n proof paid]

theorem separated (a v t risk) (h : effective a v t risk = true) :
    ∀ x ∈ a.xs, x.time.through t = true →
        x.uid ≠ v.declaration.uid ∧ x.time ≠ v.declaration.time := by
  exact ((effective_iff ..).mp h).2.2.2.2.2.1



theorem batch (o : Batch.Order) (r : Remedy) (xs : Batch.Entries) (t : Moment)
    (z : Batch.Totals) (ok : Batch.totals o xs t = some z)
    (act : Batch.active o z t) (empty : z.taken = 0) :
    Batch.view .author r o xs t =
      some (.fixed (room ⟨o.link,o.due,xs,o.rules⟩ r t)) := by
  obtain ⟨support,_,received⟩ := (Batch.totals_iff ..).mp ok
  have size := support.1.2.2.2.2.2
  have pay := (received_iff ..).mpr received
  have link : o.link.second = o.cash := by simp [Batch.Order.link,act.2.2.1]
  simp only [Batch.view,ok,Option.map,Batch.author_limit _ _ _ _ act,room,link,
    Batch.openPrice,Batch.deficiency,empty,Nat.sub_zero,pay,←size]

open Trials

def customer (n : Nat) (atTime : Moment := ⟨2,0⟩) (id : Nat := 10) :=
  {project with xs := [sent (price 40) n id atTime]}
def stop (a : Case) := change a (some (chosen .abandon)) cutoff (apparent accident)

theorem history :
    stop project = .dissolved ∧
    room (customer 39) .abandon cutoff = 1 ∧ stop (customer 39) = .unchanged ∧
    room (customer 40) .abandon cutoff = 0 ∧ stop (customer 40) = .unchanged ∧
    available (customer 40) 1 .abandon cutoff (apparent accident) = false ∧
    room (customer 41) .abandon cutoff = 0 ∧ stop (customer 41) = .unchanged ∧
    stop (customer 40 ⟨2,2⟩) = .dissolved ∧
    stop {project with xs := [sent {price 40 with creditor:=2} 40 10 ⟨2,0⟩]} = .dissolved ∧
    stop {project with xs := [sent {price 40 with creditor:=2} 40 9 ⟨2,0⟩]} = .unchanged ∧
    stop {project with xs := [sent {price 40 with creditor:=2} 40 10 ⟨2,1⟩]} = .unchanged ∧
    Batch.view .author .abandon (Batch.Trials.sale 4 10) (Batch.Trials.record 0 39)
      cutoff = some (.fixed 1) ∧
    Batch.view .author .abandon (Batch.Trials.sale 4 10) (Batch.Trials.record 0 40)
      cutoff = some (.fixed 0) := by decide

end Dogma.Exchange.Rest
