import Dogma.ReactionCases
import Dogma.Instalments



set_option autoImplicit false
namespace Dogma.Exchange.Batch

inductive Sequence where | advance | calendar | afterAll
  deriving Repr, DecidableEq

structure Order where
  supply : Instalments.Case
  cash : Bond
  divisiblePrice : Bool
  unitPrice : Nat
  sequence : Sequence
  due : Moment
  rules : Rules := {}
  voluntaryPieces : List Key := []

  awaitWhole : Bool := false

  daily : List (Nat × Nat) := []
  deriving Repr, DecidableEq

def Order.lot (o : Order) := o.supply.debt
def Order.link (o : Order) : Pair :=
  if o.sequence == .advance then ⟨o.cash,o.lot,true⟩ else ⟨o.lot,o.cash,true⟩

def priced (o : Order) :=
  pair o.link && decide (0 < o.unitPrice) && decide (0 < o.lot.units) &&
    o.lot.conduct == .doAct && o.cash.conduct == .doAct &&
    o.cash.units == o.lot.units * o.unitPrice

def Priced (o : Order) :=
  Linked o.link ∧ 0 < o.unitPrice ∧ 0 < o.lot.units ∧ o.lot.conduct = .doAct ∧
    o.cash.conduct = .doAct ∧ o.cash.units = o.lot.units * o.unitPrice

theorem price_iff (o : Order) : priced o = true ↔ Priced o := by
  simp [priced,Priced,pair_iff,and_assoc]

def allowed (o : Order) (x : Item Delivery) :=
  o.cash.direct x ||
  (o.lot.direct x && (x.what.units == o.lot.units ||
    (Instalments.inside o.supply x &&
      (Instalments.permits o.supply x || decide (x.uid ∈ o.voluntaryPieces)))))

theorem allowed_iff (o : Order) (x : Item Delivery) :
    allowed o x = true ↔ Qualifies o.cash x ∨ Qualifies o.lot x ∧
      (x.what.units = o.lot.units ∨
        Instalments.Divisible o.supply x ∧ ((∃ p ∈ o.supply.provisions, Instalments.Matches x p) ∨
          x.uid ∈ o.voluntaryPieces)) := by
  simp [allowed,direct_iff,Instalments.inside_iff,Instalments.permission_iff]

abbrev Entries := List (Item Delivery)

def seen (xs : Entries) (t : Moment) := xs.filter (fun e => e.time.through t)


def prior (xs : Entries) (x : Item Delivery) := xs.filter (fun e => e.time.earlier x.time)
def unpaid (b : Bond) (xs : Entries) (x : Item Delivery) :=
  { b with units:=b.units - volume b x.time (prior xs x) }

def policy (o : Order) : Instalments.Policy :=
  ⟨o.supply.separable,o.supply.together,o.supply.inconvenience,o.supply.provisions,.citation,.ordinary⟩

def atEntry (o : Order) (xs : Entries) (x : Item Delivery) :=
  let b := unpaid o.lot xs x
  o.cash.direct x || Instalments.mustTake (policy o) b x ||
    (decide (x.uid ∈ o.voluntaryPieces) && Instalments.inside ((policy o).forDebt b) x)

def ValidEntry (o : Order) (xs : Entries) (x : Item Delivery) :=
  Qualifies o.cash x ∨ ∃ k, Received o.lot x.time (prior xs x) k ∧
    (let b := {o.lot with units:=o.lot.units - k}
     Instalments.Due (policy o) b x ∨
      x.uid ∈ o.voluntaryPieces ∧ Instalments.Divisible ((policy o).forDebt b) x)
theorem entry_iff (o xs x) : atEntry o xs x=true ↔ ValidEntry o xs x := by
  simp [atEntry,ValidEntry,← received_iff,unpaid,direct_iff,Instalments.must_iff,
    Instalments.inside_iff,or_assoc]

theorem completes (o xs x k) (p : Received o.lot x.time (prior xs x) k)
    (h : Qualifies o.lot x) (u : k + x.what.units = o.lot.units) :
    atEntry o xs x=true := by
  apply (entry_iff ..).mpr
  refine Or.inr ⟨k,p,Or.inl (Or.inl (And.intro ?_ ?_))⟩
  rw [← direct_iff] at h ⊢
  exact h
  simp; omega

def onDay (b : Bond) (t : Moment) (xs : Entries) (day : Nat) :=
  volume b t (xs.filter (fun p => p.time.day == day))

def withinDay (o : Order) (xs : Entries) (t : Moment) :=
  o.daily.all (fun r => decide (onDay o.lot t xs r.1 ≤ r.2))

def Daily (o : Order) (xs : Entries) (t : Moment) :=
  ∀ r ∈ o.daily, ∃ n, Received o.lot t (xs.filter (fun p => p.time.day == r.1)) n ∧ n ≤ r.2

theorem calendar_iff (o xs t) : withinDay o xs t = true ↔ Daily o xs t := by
  simp [withinDay,onDay,List.all_eq_true,Daily,← received_iff]

def supported (o : Order) (xs : Entries) (t : Moment) :=
  priced o && Trace.ordered (seen xs t) && (seen xs t).all (atEntry o xs) && withinDay o xs t &&
  decide (volume o.lot t xs ≤ o.lot.units) && decide (volume o.cash t xs ≤ o.cash.units)

def Compatible (o : Order) (xs : Entries) (t : Moment) :=
  Priced o ∧ Trace.Admissible (seen xs t) ∧
    ((∀ e ∈ xs, e.time.through t = true → ValidEntry o xs e) ∧ Daily o xs t) ∧
    volume o.lot t xs ≤ o.lot.units ∧ volume o.cash t xs ≤ o.cash.units

theorem supported_iff (o : Order) (xs : Entries) (t : Moment) :
    supported o xs t = true ↔ Compatible o xs t := by
  simp [supported,Compatible,price_iff,Trace.ordered_iff,List.all_eq_true,calendar_iff,and_assoc]
  simp [seen,List.mem_filter,and_imp,entry_iff]

structure Totals where
  taken : Nat
  paid : Nat
  deriving Repr, DecidableEq

def totals (o : Order) (xs : Entries) (t : Moment) :=
  if supported o xs t then some (Totals.mk (volume o.lot t xs) (volume o.cash t xs)) else none

theorem totals_iff (o : Order) (xs : Entries) (t : Moment) (z : Totals) :
    totals o xs t = some z ↔ Compatible o xs t ∧ Received o.lot t xs z.taken ∧
      Received o.cash t xs z.paid := by
  cases z
  simp only [totals,← supported_iff,← received_iff]
  cases supported o xs t <;> simp

theorem day_limit (o xs t z day cap)
    (ok : totals o xs t = some z) (bound : (day,cap) ∈ o.daily) :
    onDay o.lot t xs day ≤ cap := by
  obtain ⟨n,paid,h⟩ := ((totals_iff ..).mp ok).1.2.2.1.2 _ bound
  exact Nat.le_trans (Nat.le_of_eq ((received_iff ..).mpr paid)) h

def acceptedValue (o : Order) (z : Totals) := z.taken * o.unitPrice
def deficiency (o : Order) (z : Totals) := (o.lot.units - z.taken) * o.unitPrice
def openPrice (o : Order) (z : Totals) := o.cash.units - z.paid

theorem parts (o : Order) (xs : Entries) (t : Moment) (z : Totals)
    (h : totals o xs t = some z) :
    acceptedValue o z + deficiency o z = o.cash.units ∧ z.paid + openPrice o z = o.cash.units := by
  obtain ⟨⟨a,_,_,b,c⟩,u,v⟩ := (totals_iff _ _ _ _).mp h
  rw [(received_iff _ _ _ _).mpr u] at b
  rw [(received_iff _ _ _ _).mpr v] at c
  constructor
  · unfold acceptedValue deficiency
    rw [← Nat.add_mul,Nat.add_sub_of_le b]
    exact a.2.2.2.2.2.symm
  · unfold openPrice; omega

def divisible (o : Order) := o.supply.separable && !o.supply.together && o.divisiblePrice

def mature (o : Order) (z : Totals) (t : Moment) :=
  o.due.earlier t && (o.sequence != .afterAll || z.taken == o.lot.units)

theorem ready_iff (o : Order) (z : Totals) (t : Moment) :
    mature o z t = true ↔ o.due.earlier t = true ∧
     (o.sequence ≠ .afterAll ∨ z.taken = o.lot.units) := by simp [mature]

end Dogma.Exchange.Batch
