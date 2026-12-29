import Dogma.PriorNotice





set_option autoImplicit false

namespace Dogma.PriorNotice
open Assumption.Takeover Secondary Secondary.Triangle

structure Source where
  key : Key
  call : Key
  doc : Return.Grounding

structure Filing where
  cites : Key
  request : Opposition.Request

def Filing.amount (q : Filing) := q.request.bill.what.amount



def matchesBill (x : Case) (p : Payment) (a : Notice.File) (g : Source) (q : Filing) :=
  belongs x p.x.file p.x.demand.time && Return.proper x p g.doc q.request &&
    g.key == q.cites && g.call == p.x.demand.uid &&
    Opposition.permitted p a q.amount q.request

def Recorded (x : Case) (s : Order.Sources) (p : Payment) (a : Notice.File) (g : Source)
    (q : Filing) :=
  Order.Applies s p.x.file p.x.demand.time ∧ Chain x p.x.file p.x.demand.time ∧
  Return.Same x p g.doc q.request ∧ g.key = q.cites ∧ g.call = p.x.demand.uid ∧
  Opposition.InBounds p a q.amount q.request

theorem recorded_iff (x s p a g q) : Recorded x s p a g q ↔
    Order.Applies s p.x.file p.x.demand.time ∧ matchesBill x p a g q = true := by
  simp [Recorded, matchesBill, linked, Return.address, Opposition.within, and_assoc]

theorem amount_iff (p a n q) : Opposition.InBounds p a n q ↔
    Opposition.InBounds p a q.bill.what.amount q ∧ q.bill.what.amount ≤ n := by
  simp [Opposition.InBounds, and_assoc, and_left_comm, and_comm]

def ceiling (p : Payment) :=
  (ledger p p.x.file.relation.debt.units).map Flow.used



def Accounted (p : Payment) (n : Nat) :=
  Proper p ∧
  (∃ r, Reviewed p.x r ∧ r.booked.principalLeft = p.x.demand.what.amount) ∧
  n = min (p.x.demand.what.amount - further p) p.actual.what.units

theorem ceiling_iff (p n) : ceiling p = some n ↔ Accounted p n := by
  have reduced (r : Means.Instant.Result) (h : Reviewed p.x r)
      (j : r.booked.principalLeft = p.x.demand.what.amount) :
      (compute p r p.x.file.relation.debt.units).used =
        min (p.x.demand.what.amount - further p) p.actual.what.units := by
    have b := (bound ((hearing ..).mpr h)).2.2.2.1
    simp only [compute, previously, initial]
    omega
  simp only [ceiling, Option.map_eq_some', closed]
  constructor
  · rintro ⟨_,⟨k,_,r,h,j,rfl⟩,rfl⟩
    exact ⟨k,⟨r,h,j⟩,reduced r h j⟩
  · rintro ⟨k,⟨r,h,j⟩,rfl⟩
    exact ⟨_,⟨k,Nat.le_refl _,r,h,j,rfl⟩,reduced r h j⟩

inductive Finding where
  | basis (e : Evidence)
  | within (limit : Nat)
  | excess (limit difference : Nat)
  deriving DecidableEq, Repr

def compareBill (e : Evidence) (k n : Nat) : Finding :=
  if e != .yes then .basis e
  else if k ≤ n then .within n else .excess n (k-n)



def assess (x : Case) (s : Order.Sources) (p : Payment) (a : Notice.File)
    (g : Source) (q : Filing) : Option (Order.Decision Finding) :=
  if matchesBill x p a g q then
    (ceiling p).map fun n =>
      Order.screen s p.x.file p.x.demand.time (compareBill g.doc.right q.amount n)
  else none

theorem assess_iff (x s p a g q z) : assess x s p a g q = some (.ordinary z) ↔
    Recorded x s p a g q ∧
    ∃ n, Accounted p n ∧ compareBill g.doc.right q.amount n = z := by
  by_cases h : matchesBill x p a g q = true
  · simp only [assess, h, if_true, Option.map_eq_some', Order.procedure, recorded_iff,
      ceiling_iff, and_true]
    exact ⟨fun ⟨n,r,l,w⟩ => ⟨l,n,r,w⟩,fun ⟨l,n,r,w⟩ => ⟨n,r,l,w⟩⟩
  · simp [assess, h, recorded_iff]

theorem within_iff (x s p a g q n) : assess x s p a g q = some (.ordinary (.within n)) ↔
    Recorded x s p a g q ∧ g.doc.right = .yes ∧ Accounted p n ∧ q.amount ≤ n := by
  rw [assess_iff]
  have law (e : Evidence) (k v : Nat) : compareBill e k v = .within n ↔
      e = .yes ∧ v = n ∧ k ≤ n := by
    cases e <;> simp [compareBill]
    split <;> simp <;> omega
  simp only [law]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨_,r,h,rfl,k⟩ => ⟨h,r,k⟩,fun ⟨h,r,k⟩ => ⟨n,r,h,rfl,k⟩⟩

theorem excess_iff (x s p a g q n d) :
    assess x s p a g q = some (.ordinary (.excess n d)) ↔
    Recorded x s p a g q ∧ g.doc.right = .yes ∧ Accounted p n ∧
    n < q.amount ∧ d = q.amount - n := by
  rw [assess_iff]
  have law (e : Evidence) (k v : Nat) : compareBill e k v = .excess n d ↔
      e = .yes ∧ v = n ∧ n < k ∧ d = k - n := by
    cases e <;> simp [compareBill]
    split <;> simp <;> omega
  simp only [law]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨_,r,h,rfl,k⟩ => ⟨h,r,k⟩,fun ⟨h,r,k⟩ => ⟨n,r,h,rfl,k⟩⟩

theorem basis_iff (x s p a g q e) : assess x s p a g q = some (.ordinary (.basis e)) ↔
    Recorded x s p a g q ∧ (∃ n, Accounted p n) ∧ g.doc.right = e ∧ e ≠ .yes := by
  rw [assess_iff]
  have law (u : Evidence) (k v : Nat) : compareBill u k v = .basis e ↔
      u = e ∧ e ≠ .yes := by
    cases u <;> cases e <;> simp [compareBill] <;> split <;> simp
  simp only [law, exists_and_right, and_assoc]



theorem noClipping {x s p a g q n d}
    (h : assess x s p a g q = some (.ordinary (.excess n d)))
    (v : Warning.Horizon) (m : Opposition.Objection) :
    Order.reply x s v p a g.doc q.request m = some (.ordinary none) := by
  obtain ⟨⟨law,ch,base,_⟩,yes,cap,high,_⟩ := (excess_iff ..).mp h
  have b := (linked ..).mpr ch
  have k := (Return.address ..).mpr base
  have u : Return.unchanged x p q.request = true := by
    simp only [Return.proper, Bool.and_eq_true] at k
    exact k.2
  obtain ⟨f,l,rfl⟩ := Option.map_eq_some'.mp ((ceiling_iff ..).mpr cap)
  have no : Opposition.permitted p a f.used q.request = false := by
    cases ok : Opposition.permitted p a f.used q.request with
    | false => rfl
    | true => exact (Nat.not_le_of_lt high ((amount_iff ..).mp ((Opposition.within ..).mp ok)).2).elim
  simp [Order.reply, b, u, Order.procedure, law, Return.ask, k, yes, Opposition.ask, l,
    Opposition.rule, Opposition.respond, no]

end Dogma.PriorNotice
