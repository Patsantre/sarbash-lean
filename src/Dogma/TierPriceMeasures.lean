import Dogma.TierPrice

set_option autoImplicit false
namespace Dogma.Exchange.Batch.TierPrice



inductive Phase where
  | waiting | complete | short
  deriving Repr, DecidableEq

structure Basis where
  own : Bond
  remaining : Nat
  missing : Nat
  phase : Phase
  deriving Repr, DecidableEq

def timing (ready complete : Bool) :=
  if !ready then Phase.waiting else if complete then .complete else .short

def basis (a : Table) (z : Totals) (t : Moment) : Basis :=
  let o := a.order
  if o.sequence == .advance then
    ⟨o.lot, a.qty-z.taken, a.qty-touched a.prices z.paid,
      timing (o.due.earlier t && (!o.awaitWhole || z.paid == a.face)) (z.paid == a.face)⟩
  else
    ⟨o.cash, a.face-z.paid, a.face-cost a.prices z.taken,
      timing (mature o z t) (z.taken == a.qty)⟩


inductive Bound where
  | deferred (remaining : Nat)
  | fixed (n : Nat)
  | openUpTo (upper : Nat)
  deriving Repr, DecidableEq

inductive Verdict where
  | allowed | excluded | unresolved
  deriving Repr, DecidableEq

def Bound.test (b : Bound) (n : Nat) : Verdict :=
  match b with
  | .deferred _ => .excluded
  | .fixed k => if 0 < n ∧ n ≤ k then .allowed else .excluded
  | .openUpTo k => if 0 < n ∧ n ≤ k then .unresolved else .excluded

def limit (b : Basis) (v : Reading) (r : Remedy) (l : Limits) : Bound :=
  match b.phase with
  | .waiting => .deferred b.remaining
  | .complete => .fixed 0
  | .short =>
    if v == .narrow && r == .suspend && l.agreed.isNone then
      let k := min b.remaining (l.mandatory.getD b.remaining)
      if k = 0 then .fixed 0 else .openUpTo k
    else
      let d := if v == .plusFull && r == .suspend then b.remaining else b.missing
      .fixed (min b.remaining (ceiling l d))

def Unknown (v : Reading) (r : Remedy) (l : Limits) :=
  v = .narrow ∧ r = .suspend ∧ l.agreed = none

def Outer (b : Basis) (l : Limits) (n : Nat) :=
  b.phase = .short ∧ 0 < n ∧ n ≤ b.remaining ∧ ∀ k, l.mandatory = some k → n ≤ k

def Entitled (b : Basis) (v : Reading) (r : Remedy) (l : Limits) (n : Nat) :=
  Outer b l n ∧ ¬Unknown v r l ∧
    (∀ k, l.agreed = some k → n ≤ k) ∧
    (l.agreed = none → (v ≠ .plusFull ∨ r ≠ .suspend) → n ≤ b.missing)

theorem bounds_iff (b v r l n) :
    ((limit b v r l).test n = .allowed ↔ Entitled b v r l n) ∧
    ((limit b v r l).test n = .unresolved ↔ Outer b l n ∧ Unknown v r l) := by
  have unk : (v == Reading.narrow && r == Remedy.suspend && l.agreed.isNone) = true ↔
      Unknown v r l := by cases e : l.agreed <;> simp [Unknown,and_assoc,e]
  have outer : (0 < n ∧ n ≤ min b.remaining (l.mandatory.getD b.remaining)) ↔
      0 < n ∧ n ≤ b.remaining ∧ ∀ k, l.mandatory = some k → n ≤ k := by
    cases h : l.mandatory <;> simp [h,Nat.le_min]
  have fixed (k : Nat) :
      ((Bound.fixed k).test n = .allowed ↔ 0 < n ∧ n ≤ k) ∧
      (Bound.fixed k).test n ≠ .unresolved := by
    by_cases hn : 0 < n ∧ n ≤ k <;> simp only [Bound.test,hn] <;> simp
  have opened (k : Nat) :
      (Bound.openUpTo k).test n ≠ .allowed ∧
      ((Bound.openUpTo k).test n = .unresolved ↔ 0 < n ∧ n ≤ k) := by
    by_cases hn : 0 < n ∧ n ≤ k <;> simp only [Bound.test,hn] <;> simp
  have zero : ¬ (0 < n ∧ n ≤ 0) := by omega
  unfold limit
  cases ph : b.phase with
  | waiting => simp [Bound.test,Entitled,Outer,ph]
  | complete => simp only [(fixed _).1,(fixed _).2,zero,Entitled,Outer,ph] <;> simp
  | short =>
    simp only [Outer,ph,Entitled,true_and]
    split
    next u =>
      have yes := unk.mp u
      split
      next h =>
        rw [← outer,h]
        simp only [(fixed _).1,(fixed _).2,zero,false_and,iff_self,true_and,and_true]
      next =>
        rw [← outer]
        simp only [(opened _).1,(opened _).2,yes]
        simp
    next k =>
      have no := mt unk.mpr k
      simp only [(fixed _).1,(fixed _).2,no,not_false_eq_true,true_and,and_false,
        iff_self,and_true]
      have part :
          n ≤ l.agreed.getD (if v == .plusFull && r == .suspend then b.remaining else b.missing) ∧
            n ≤ b.remaining ↔
          n ≤ b.remaining ∧ (∀ j, l.agreed = some j → n ≤ j) ∧
            (l.agreed = none → (v ≠ .plusFull ∨ r ≠ .suspend) → n ≤ b.missing) := by
        cases l.agreed with
        | some x => simp [and_comm]
        | none => cases v <;> cases r <;> simp [and_comm,and_left_comm,and_assoc]
      simp only [Nat.le_min,ceiling_iff]
      constructor
      · rintro ⟨pos,rest,d,m⟩
        exact ⟨⟨pos,rest,m⟩,(part.mp ⟨d,rest⟩).2⟩
      · rintro ⟨⟨pos,rest,m⟩,q⟩
        exact ⟨pos,rest,(part.mpr ⟨rest,q⟩).1,m⟩

theorem excluded_iff (b v r l n) :
    (limit b v r l).test n = .excluded ↔
      ¬Entitled b v r l n ∧ ¬(Outer b l n ∧ Unknown v r l) := by
  rw [← (bounds_iff ..).1,← (bounds_iff ..).2]
  cases (limit b v r l).test n <;> simp

structure Report where
  statement : Statement
  basis : Basis
  suspend : Bound
  abandon : Bound
  deriving Repr, DecidableEq

def report (a : Table) (z : Totals) (t : Moment) (v : Reading) : Report :=
  let b := basis a z t
  ⟨account a z,b,limit b v .suspend a.order.rules.suspend,
    limit b v .abandon a.order.rules.abandon⟩

def inspect (a : Table) (xs : Entries) (t : Moment) (v : Reading) :=
  (read a xs t).map fun z => report a z t v

def Report.bound (y : Report) : Remedy → Bound
  | .suspend => y.suspend
  | .abandon => y.abandon

def choice (a : Table) (xs : Entries) (t : Moment) (v : Reading) (r : Remedy) (n : Nat) :=
  (inspect a xs t v).map fun y => (y.bound r).test n

theorem inspect_iff (a xs t v y) :
    inspect a xs t v = some y ↔
    ∃ z, Facts a xs t z ∧ Corresponds a z y.statement ∧ y.basis = basis a z t ∧
      ∀ r, y.bound r = limit y.basis v r (cap a.order.rules r) := by
  unfold inspect
  cases e : read a xs t with
  | none => simp [← read_iff,e]
  | some z =>
    have h := (read_iff ..).mp e
    simp only [← read_iff,e,Option.some.injEq,Option.map,exists_eq_left',← account_iff h]
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,fun r => by cases r <;> rfl⟩
    · cases y with
      | mk w b s d =>
        rintro ⟨rfl,rfl,f⟩
        have x : s = limit (basis a z t) v .suspend a.order.rules.suspend := f .suspend
        have u : d = limit (basis a z t) v .abandon a.order.rules.abandon := f .abandon
        rw [x,u]
        rfl

variable {a : Table} {xs : Entries} {t : Moment} {z : Totals}

theorem selected (h : Facts a xs t z) (v r n) :
    choice a xs t v r n = some ((limit (basis a z t) v r (cap a.order.rules r)).test n) := by
  unfold choice inspect
  rw [(read_iff ..).mpr h]
  cases r <;> rfl

theorem choice_iff (a xs t v r n) :
    choice a xs t v r n = some .allowed ↔
      ∃ z, Facts a xs t z ∧ Entitled (basis a z t) v r (cap a.order.rules r) n := by
  cases e : read a xs t with
  | none => simp [choice,inspect,← read_iff,e]
  | some z =>
    rw [selected ((read_iff ..).mp e)]
    simp [← read_iff,e,(bounds_iff ..).1]

theorem effect (h : Facts a xs t z) (v r n) (k : choice a xs t v r n = some .allowed) :
    let x := exercise r (basis a z t).remaining n
    x.kept + x.postponed + x.extinguished = (basis a z t).remaining ∧
    (r = .suspend → x.postponed = n ∧ x.extinguished = 0) ∧
    (r = .abandon → x.extinguished = n ∧ x.postponed = 0) := by
  rw [selected h,Option.some.injEq,(bounds_iff ..).1] at k
  have le := k.1.2.2.1
  cases r <;> simp [exercise] <;> omega

theorem money_iff (h : Facts a xs t z) (s : a.order.sequence ≠ .advance)
    (plain : a.order.rules = {}) (r n) :
    choice a xs t .author r n = some .allowed ↔
      mature a.order z t = true ∧ z.taken < a.qty ∧ 0 < n ∧
      z.paid + n ≤ a.face ∧ n ≤ total (a.prices.drop z.taken) := by
  rw [selected h,Option.some.injEq,(bounds_iff ..).1]
  have le : z.taken ≤ a.qty := h.2.2.2.2.2.2.2.1
  have face := h.1.2.2.2.2.1
  have cutAt := (cut a.prices z.taken).2
  have paid : z.paid ≤ a.face := h.2.2.2.2.2.2.2.2
  cases r <;> cases m : mature a.order z t <;>
    simp [Entitled,Outer,Unknown,basis,timing,s,m,plain,cap] <;>
    omega

theorem goods_iff (h : Facts a xs t z) (s : a.order.sequence = .advance)
    (plain : a.order.rules = {}) (r n) :
    choice a xs t .author r n = some .allowed ↔
      a.order.due.earlier t = true ∧ a.order.awaitWhole = false ∧ z.paid < a.face ∧
      0 < n ∧ z.taken+n ≤ a.qty ∧ z.paid ≤ total (a.prices.take (a.qty-n)) := by
  rw [selected h,Option.some.injEq,(bounds_iff ..).1,← (cut _ _).1,
      ← touched_iff _ _ _ (sizes h).2.1]
  have taken : z.taken ≤ a.qty := h.2.2.2.2.2.2.2.1
  have paid : z.paid ≤ a.face := h.2.2.2.2.2.2.2.2
  cases r <;> cases d : a.order.due.earlier t <;> cases w : a.order.awaitWhole <;>
    by_cases eq : z.paid = a.face <;>
    simp [Entitled,Outer,Unknown,basis,timing,s,plain,cap,d,w,eq] <;> omega

theorem maxMoney (h : Facts a xs t z) (live : active a.order z t)
    (plain : a.order.rules = {}) (r : Remedy) :
    let y := report a z t .author
    let k := min (a.face-z.paid) y.statement.missingPrice
    y.bound r = .fixed k ∧ (exercise r y.basis.remaining k).kept = y.statement.payment.openAmount := by
  have count : z.taken ≠ a.qty := live.2.2.2
  have eq := (conserve h).2.1
  have amt : a.face-z.paid-min (a.face-z.paid) (account a z).missingPrice =
      (account a z).payment.openAmount := by omega
  cases r <;> simp [report,Report.bound,basis,timing,live.2.1,live.2.2.1,count,
    limit,plain,ceiling,exercise] <;> exact ⟨rfl,amt⟩

end Dogma.Exchange.Batch.TierPrice
