import Dogma.ExchangeRest
import Dogma.FaultRefusal



set_option autoImplicit false
namespace Dogma.PartialExchange
open Exchange Exchange.Batch

structure Ledger where
  o : Order
  rows : Entries
  supplyDue : Moment
  interlocked : Bool
  warning : Option (Moment × Accident) := none
  deriving Repr, DecidableEq

def Ledger.sale (d : Ledger) : Exchange.Case :=
  ⟨⟨d.o.lot,d.o.cash,d.interlocked⟩,d.supplyDue,d.rows,d.o.rules⟩



def primary (d : Ledger) := d.rows.filter fun e =>
  e.what.forKey == d.o.lot.key || e.what.forKey == d.o.cash.key

theorem project (d : Ledger) (b : Bond) (t : Moment)
    (h : b = d.o.lot ∨ b = d.o.cash) :
    volume b t (primary d) = volume b t d.rows := by
  unfold primary
  induction d.rows with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filter]
    split
    · simp only [volume,ih]
    · rename_i no
      have bad : b.direct e ≠ true := by
        intro k
        have j := ((direct_iff ..).mp k).2.1
        rcases h with rfl | rfl <;> simp [j] at no
      simp [volume,bad,ih]

def standard (d : Ledger) :=
  d.interlocked && d.o.sequence == .calendar && divisible d.o &&
  d.o.rules.suspend.agreed == none && d.o.rules.abandon.agreed == none &&
  (match d.o.cash.object with | .money _ => true | _ => false)

def Standard (d : Ledger) :=
  d.interlocked = true ∧ d.o.sequence = .calendar ∧ divisible d.o = true ∧
  d.o.rules.suspend.agreed = none ∧ d.o.rules.abandon.agreed = none ∧
  ∃ c, d.o.cash.object = .money c

theorem standard_iff (d) : standard d = true ↔ Standard d := by
  cases h : d.o.cash.object <;> simp [standard,Standard,h,and_assoc]

def read (d : Ledger) (t : Moment) :=
  if standard d && Trace.ordered (seen d.rows t) then totals d.o (primary d) t else none

def Facts (d : Ledger) (t : Moment) (z : Totals) :=
  Standard d ∧ Trace.Admissible (seen d.rows t) ∧ Compatible d.o (primary d) t ∧
  Received d.o.lot t d.rows z.taken ∧ Received d.o.cash t d.rows z.paid

theorem read_iff (d t z) : read d t = some z ↔ Facts d t z := by
  have q : read d t = some z ↔ (standard d && Trace.ordered (seen d.rows t)) = true ∧
      totals d.o (primary d) t = some z := by
    unfold read
    split <;> simp_all
  simp only [q,Bool.and_eq_true,standard_iff,Trace.ordered_iff,totals_iff,Facts,
    ← received_iff,project d _ t (.inl rfl),project d _ t (.inr rfl),and_assoc]

theorem batch (d t z) (h : Facts d t z) : totals d.o (primary d) t = some z :=
  (totals_iff ..).mpr ⟨h.2.2.1,by
    rw [← received_iff,project d _ _ (.inl rfl)]
    exact (received_iff ..).mpr h.2.2.2.1,by
    rw [← received_iff,project d _ _ (.inr rfl)]
    exact (received_iff ..).mpr h.2.2.2.2⟩

theorem connected (d t z) (h : Facts d t z) : Linked d.sale.p := by
  have k := h.2.2.1.1.1
  simp only [Order.link,h.1.2.1] at k
  simpa [Ledger.sale,h.1.1] using k

def earned (d : Ledger) (z : Totals) := acceptedValue d.o z - z.paid
def room (d : Ledger) (z : Totals) := min (openPrice d.o z) (deficiency d.o z)

theorem splitPrice (d t z) (h : Facts d t z) :
    acceptedValue d.o z + deficiency d.o z = d.o.cash.units ∧
    z.paid + earned d z + room d z = d.o.cash.units ∧
    earned d z + room d z = openPrice d.o z := by
  obtain ⟨a,b⟩ := parts _ _ _ _ (batch _ _ _ h)
  unfold earned room
  omega


theorem price_iff (d t z) (h : Facts d t z) (n held : Nat) (k : held ≤ room d z) :
    decideClaim .accepted d.o {} (primary d) z t {} (priceClaim d.o n) held = .pass ↔
    d.o.due.earlier t = true ∧ 0 < n ∧ n ≤ earned d z := by
  have p := (received_iff ..).mpr h.2.2.2.2
  have l := (splitPrice _ _ _ h).2.1
  have a := (author_rule d.o (primary d) z t {} n).1
  simp only [pass_iff,Passes,priceClaim,sued,basedOnAcceptance,input,ready_iff,
    h.1.2.1,project d _ _ (.inr rfl),p,a]
  unfold earned at *
  simp
  constructor
  · rintro ⟨pos,due,_,bound⟩
    exact ⟨due,pos,by omega⟩
  · rintro ⟨due,pos,bound⟩
    have le : z.paid ≤ acceptedValue d.o z := by
      apply Nat.le_of_not_gt
      intro over
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt over)] at bound
      omega
    exact ⟨pos,due,by omega,by omega⟩

def warned (d : Ledger) (t : Moment) :=
  d.warning.any fun w => w.1.through t && apparent w.2

def Warning (d : Ledger) (t : Moment) :=
  ∃ s x, d.warning = some (s,x) ∧ s.through t = true ∧ x.uniqueEquipment = true ∧
    x.destroyed = true ∧ x.notReplaceableInTime = true ∧ x.knownToCustomer = true

theorem warned_iff (d t) : warned d t = true ↔ Warning d t := by
  cases h : d.warning with
  | none => simp [warned,Warning,h,Option.any]
  | some p => cases p; simp [warned,Warning,h,Option.any,apparent_iff,and_assoc]

def ground (d : Ledger) (t : Moment) (z : Totals) :=
  d.supplyDue.earlier t || (z.taken == 0 && warned d t)

def Ground (d : Ledger) (t : Moment) (z : Totals) :=
  d.supplyDue.earlier t = true ∨ z.taken = 0 ∧ Warning d t

theorem ground_iff (d t z) : ground d t z = true ↔ Ground d t z := by
  simp [ground,Ground,warned_iff]

def limit (d : Ledger) (r : Remedy) (z : Totals) :=
  min (openPrice d.o z) (ceiling (cap d.o.rules r) (deficiency d.o z))

theorem limit_iff (d t z) (h : Facts d t z) (r n) :
    n ≤ limit d r z ↔ z.paid + n ≤ d.o.cash.units ∧
    acceptedValue d.o z + n ≤ d.o.cash.units ∧
    ∀ k, (cap d.o.rules r).mandatory = some k → n ≤ k := by
  have a : (cap d.o.rules r).agreed = none := by
    cases r
    · exact h.1.2.2.2.1
    · exact h.1.2.2.2.2.1
  obtain ⟨b,c⟩ := parts _ _ _ _ (batch _ _ _ h)
  simp only [limit,Nat.le_min,ceiling_iff,a,Option.getD_none]
  exact and_congr (by omega) (and_congr (by omega) Iff.rfl)

theorem ordinary (d : Ledger) (r z) (h : cap d.o.rules r = {}) :
    limit d r z = room d z := by simp [limit,room,h,ceiling]

theorem batchLimit (d t z) (h : Facts d t z) (r) (due : d.o.due.earlier t = true)
    (short : z.taken ≠ d.o.lot.units) :
    view .author r d.o (primary d) t = some (.fixed (limit d r z)) := by
  have a : active d.o z t :=
    ⟨h.1.2.2.1,(ready_iff ..).mpr ⟨due,.inl (by simp [h.1.2.1])⟩,
      by simp [h.1.2.1],short⟩
  simp [view,batch _ _ _ h,author_limit _ _ _ _ a,limit]

theorem restLimit (d t z) (h : Facts d t z) (r) (empty : z.taken = 0) :
    limit d r z = Rest.room d.sale r t := by
  have e := (splitPrice _ _ _ h).1
  simp [acceptedValue,empty] at e
  simp [limit,Rest.room,Ledger.sale,openPrice,e,(received_iff ..).mpr h.2.2.2.2]

def may (d : Ledger) (t : Moment) (who : Person) (r : Remedy) (n : Nat) :=
  (read d t).any fun z =>
    who == d.o.cash.debtor && ground d t z && decide (0 < n ∧ n ≤ limit d r z)

def Right (d : Ledger) (t : Moment) (who : Person) (r : Remedy) (n : Nat) :=
  ∃ z, Facts d t z ∧ who = d.o.cash.debtor ∧ Ground d t z ∧ 0 < n ∧
    z.paid + n ≤ d.o.cash.units ∧ z.taken * d.o.unitPrice + n ≤ d.o.cash.units ∧
    ∀ k, (cap d.o.rules r).mandatory = some k → n ≤ k

theorem may_iff (d t who r n) : may d t who r n = true ↔ Right d t who r n := by
  cases h : read d t with
  | none => simp [may,h,Right,←read_iff,Option.any]
  | some z =>
    simp [may,Right,←read_iff,h,Option.any,ground_iff,
      limit_iff _ _ _ ((read_iff ..).mp h),acceptedValue,and_assoc]

structure Act where
  v : Choice
  amount : Nat
  deriving DecidableEq, Repr

def Act.time (a : Act) := a.v.declaration.time

def notice (d : Ledger) (a : Act) (t : Moment) :=
  (read d t).isSome && directed d.o.cash a.v.declaration t && distinctChoice d.sale a.v t

def Notice (d : Ledger) (a : Act) (t : Moment) :=
  (∃ z, Facts d t z) ∧ a.v.declaration.deal = d.o.cash.deal ∧
  a.v.declaration.what.debt = d.o.cash.key ∧ a.v.declaration.what.who = d.o.cash.debtor ∧
  a.v.declaration.what.toWhom = d.o.cash.creditor ∧ a.time.through t = true ∧
  ∀ x ∈ d.rows, x.time.through t = true →
    x.uid ≠ a.v.declaration.uid ∧ x.time ≠ a.time

theorem notice_iff (d a t) : notice d a t = true ↔ Notice d a t := by
  simp only [notice,Notice,Bool.and_eq_true,Option.isSome_iff_exists,read_iff,
    directed_iff,distinctChoice_iff,and_assoc]
  rfl

def used (d : Ledger) (a : Act) (t : Moment) :=
  notice d a t && may d a.time a.v.declaration.what.who a.v.action a.amount

def Lawful (d : Ledger) (a : Act) (t : Moment) :=
  Notice d a t ∧ Right d a.time a.v.declaration.what.who a.v.action a.amount

theorem used_iff (d a t) : used d a t = true ↔ Lawful d a t := by
  simp only [used,Lawful,Bool.and_eq_true,notice_iff,may_iff]


def effect (d : Ledger) (a : Act) (t : Moment) :=
  if used d a t then
    (read d a.time).map fun z => exercise a.v.action (openPrice d.o z) a.amount
  else none

theorem effect_iff (d a t e) : effect d a t = some e ↔
    Lawful d a t ∧ ∃ z, Facts d a.time z ∧
      z.paid + e.kept + a.amount = d.o.cash.units ∧
      (a.v.action = .suspend ∧ e.postponed = a.amount ∧ e.extinguished = 0 ∨
       a.v.action = .abandon ∧ e.postponed = 0 ∧ e.extinguished = a.amount) := by
  by_cases ok : Lawful d a t
  · obtain ⟨z,h,_,_,_,le,_⟩ := ok.2
    cases e
    cases r : a.v.action <;>
      simp [effect,(used_iff ..).mpr ok,ok,← read_iff,(read_iff ..).mpr h,r,
        exercise,openPrice] <;> omega
  · simp [effect,used_iff,ok]

end Dogma.PartialExchange
