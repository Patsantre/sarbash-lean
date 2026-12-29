import Dogma.PleaContractSupply




set_option autoImplicit false
namespace Dogma.Cession.PleaContract.Story

structure Result where
  accepted : Nat
  payment : Nat
  initial : Nat
  remaining : Nat
  unopposed : Nat
  deriving Repr, DecidableEq

def window (s : Story) (v : Defence.Reading) :=
  v = .basis ∨ Before s.box s.f.sale.m s.f.submitted s.f.available

def decision (s : Story) (v : Defence.Reading) :=
  invoke v s.f.sale s.box s.point s.f.submitted s.cut

def amounts (s : Story) (yes : Bool) : Result :=
  let n := if yes then Shipment.gap s.f s.ledger else 0
  let due := (settle s.nominal s.paid).openAmount
  let left := min due n
  ⟨s.taken,s.paid,n,left,due-left⟩

def assess (s : Story) (v : Defence.Reading) : Option Result := do
  guard s.check
  let yes ← s.decision v
  return s.amounts yes




def Outcome (s : Story) (v : Defence.Reading) (r : Result) :=
  s.Facts ∧
  Received s.terms.goods.debt s.terms.deliveryDue s.ledger.goods r.accepted ∧
  Received s.demand.what s.cut s.ledger.fromDebtor r.payment ∧
  ((s.window v ∧ r.accepted + r.initial = s.nominal) ∨
    (¬s.window v ∧ r.initial = 0)) ∧
  r.payment + r.remaining + r.unopposed = s.nominal ∧
  r.remaining ≤ r.initial ∧ (r.remaining = r.initial ∨ r.unopposed = 0)

variable {s : Story} {v : Defence.Reading} {r : Result}

theorem Facts.gap (h : s.Facts) :
    s.taken + Shipment.gap s.f s.ledger = s.nominal := (h.gap_iff _).mp rfl

theorem Facts.decision_iff (h : s.Facts) (v : Defence.Reading) :
    s.decision v = some true ↔ s.taken < s.nominal ∧ s.window v := by
  obtain ⟨_,_,_,a,l,u,k,t⟩ := h.dates
  have pos : 0 < Shipment.gap s.f s.ledger ↔ s.taken < s.nominal := by
    have := h.gap
    omega
  rw [decision, rule_iff _ _ _ _ _ _ h.formed, and_iff_right h.same]
  simp [Invocable, point, Shipment.plea, Timely, h.basis, a,l,u,k,t, pos, window]

theorem Facts.run (h : s.Facts) (v : Defence.Reading) :
    ∃ y, s.decision v = some y ∧ (y = true ↔ s.taken < s.nominal ∧ s.window v) ∧
      s.assess v = some (s.amounts y) := by
  have d := invoke_eq v _ s.box _ _ s.cut h.formed h.same
  change s.decision v = some _ at d
  refine ⟨_, d, ?_, ?_⟩
  · simpa only [d, Option.some.injEq] using h.decision_iff v
  · simp [assess, (check_iff ..).mpr h, d, guard]

theorem none_iff (s : Story) (v : Defence.Reading) : s.assess v = none ↔ ¬s.Facts := by
  constructor
  · intro bad h
    obtain ⟨_,_,_,e⟩ := h.run v
    rw [bad] at e
    contradiction
  · intro h
    have c : s.check = false := by rw [← Bool.not_eq_true, check_iff]; exact h
    simp [assess, c, guard]

theorem Facts.payment_iff (h : s.Facts) (n : Nat) :
    Received s.demand.what s.cut s.ledger.fromDebtor n ↔ s.paid = n := by
  rw [← received_iff, h.2.1.2.1]
  rfl

theorem Facts.amounts_iff (h : s.Facts) (y : Bool)
    (d : y = true ↔ s.taken < s.nominal ∧ s.window v) (r : Result) :
    s.amounts y = r ↔ s.Outcome v r := by
  have gap := h.gap
  have paidLe := h.money.2.2
  cases r with
  | mk q p a m b =>
    simp only [amounts, settle, Result.mk.injEq, Outcome, h, true_and, h.payment_iff]
    rw [← received_iff]
    change (s.taken = q ∧ _) ↔ s.taken = q ∧ _
    cases y <;> by_cases w : s.window v <;>
      simp only [w, true_and, and_true, and_false, false_and, false_or, or_false, not_true_eq_false,
        not_false_eq_true, Bool.false_eq_true, if_false, if_true, iff_false, false_iff,
        true_iff] at d ⊢ <;> omega

theorem assess_iff (s : Story) (v : Defence.Reading) (r : Result) :
    s.assess v = some r ↔ s.Outcome v r := by
  by_cases h : s.Facts
  · obtain ⟨y,_,d,run⟩ := h.run v
    rw [run, Option.some.injEq, h.amounts_iff _ d]
  · simp [(none_iff s v).mpr h, Outcome, h]



theorem compatible (h : s.Facts) (v : Defence.Reading) :
    (s.assess v).map Result.initial = Shipment.defence s.f s.box s.ledger v s.cut := by
  obtain ⟨y,d,_,run⟩ := h.run v
  rw [decision, invoke, legacy _ _ _ _ _ _ _ _ h.same] at d
  change Shipment.raisePlea s.f s.box s.ledger v s.cut = some y at d
  simp [run, Shipment.defence, h.checked, guard, d, amounts]

theorem projection_iff (s : Story) (v : Defence.Reading) (n : Nat) :
    (s.assess v).map Result.initial = some n ↔
    s.Facts ∧ Shipment.defence s.f s.box s.ledger v s.cut = some n := by
  by_cases h : s.Facts
  · rw [compatible h v, and_iff_right h]
  · simp [(none_iff s v).mpr h, h]

theorem limits (e : s.assess v = some r) :
    r.accepted = s.taken ∧ r.payment = s.paid ∧
    (s.window v → r.accepted + r.initial = s.nominal) ∧
    (¬s.window v → r.initial = 0) ∧
    r.remaining = min r.initial (s.nominal - r.payment) ∧
    r.payment + r.remaining + r.unopposed = s.nominal := by
  obtain ⟨h,g,p,a,b,c,d⟩ := (assess_iff ..).mp e
  refine ⟨((received_iff ..).mpr g).symm, ((h.payment_iff _).mp p).symm, ?_, ?_, ?_, b⟩
  · intro w
    exact (a.resolve_right (fun bad => bad.1 w)).2
  · intro w
    exact (a.resolve_left (fun bad => w bad.1)).2
  · omega

theorem filing_iff (e : s.assess v = some r) (n : Nat) (pos : 0 < n) :
    n ≤ r.initial ↔ s.window v ∧ s.taken + n ≤ s.nominal := by
  obtain ⟨q,_,yes,no,_⟩ := limits e
  by_cases w : s.window v
  · have := yes w
    simp only [w, true_and]
    omega
  · simp [w, no w, Nat.ne_of_gt pos]


theorem refusal_iff (s : Story) (v : Defence.Reading) (n : Nat) (pos : 0 < n) :
    (∃ r, s.assess v = some r ∧ n ≤ r.remaining) ↔
      s.Facts ∧ s.window v ∧ s.taken + n ≤ s.nominal ∧ s.paid + n ≤ s.nominal := by
  have localBound {r} (e : s.assess v = some r) :
      n ≤ r.remaining ↔ s.window v ∧ s.taken + n ≤ s.nominal ∧ s.paid + n ≤ s.nominal := by
    obtain ⟨_,p,_,_,b,_⟩ := limits e
    rw [b, Nat.le_min, filing_iff e n pos, p, and_assoc]
    have amount : n ≤ s.nominal - s.paid ↔ s.paid + n ≤ s.nominal := by omega
    rw [amount]
  constructor
  · rintro ⟨r,e,b⟩
    exact ⟨((assess_iff ..).mp e).1,(localBound e).mp b⟩
  · rintro ⟨h,w⟩
    obtain ⟨_,_,_,e⟩ := h.run v
    exact ⟨_,e,(localBound e).mpr w⟩

theorem paid_iff (e : s.assess v = some r) :
    (r.unopposed = 0 ↔ s.nominal ≤ r.payment + r.initial) ∧
    (r.remaining = r.initial ↔ r.payment + r.initial ≤ s.nominal) ∧
    (r.remaining = r.initial ∧ r.unopposed = 0 ↔ r.payment + r.initial = s.nominal) := by
  obtain ⟨_,_,_,_,m,b⟩ := limits e
  omega

theorem Facts.noEarlierPayment (h : s.Facts) :
    Received s.demand.what s.f.submitted s.ledger.fromDebtor 0 := by
  have after : ∀ x ∈ s.ledger.fromDebtor, s.f.submitted.earlier x.time = true :=
    fun x i => (h.money.2.1 x i).1
  generalize s.ledger.fromDebtor = xs at after ⊢
  induction xs with
  | nil => exact .start
  | cons x xs ih =>
    apply Received.omitEvent (ih fun y j => after y (by simp [j]))
    intro wrong
    have a := after x (by simp)
    have b := wrong.1
    simp only [Moment.before_iff, Moment.through_iff] at a b
    omega

section
open Dogma.Exchange.Batch



theorem Facts.batch (h : s.Facts) (p : Nat) (t : Moment)
    (atCut : s.f.submitted.through t = true) :
    protect .author .abandon s.order ⟨s.taken,p⟩ t =
      .fixed (min (s.nominal - p) (s.nominal - s.taken)) := by
  have div := h.1.2.2.2.2.2.2.1
  have term := h.2.1.2.2.2.2.1
  have submit := h.2.1.2.2.2.2.2.1
  have due : s.order.due.earlier t = true := by
    change s.terms.price.terms.due.earlier t = true
    rw [h.1.1]
    simp only [Moment.before_iff, Moment.through_iff] at term submit atCut ⊢
    omega
  have seq : s.order.sequence = .calendar := rfl
  have ready : mature s.order ⟨s.taken,p⟩ t = true :=
    (ready_iff ..).mpr ⟨due,.inl (by simp [seq])⟩
  have count : s.order.lot.units = s.nominal := rfl
  have cash : s.order.cash.units = s.nominal := h.exchange.2.2.2.2.2.2.symm
  have one : s.order.unitPrice = 1 := h.1.2.2.2.2.1
  have rules : s.order.rules = {} := rfl
  by_cases full : s.taken = s.nominal
  · rw [protect, div, ready]
    simp [count, full]
  · have a : active s.order ⟨s.taken,p⟩ t :=
      ⟨div,ready,by simp [seq],by simp [count,full]⟩
    rw [author_limit _ _ _ _ a]
    simp [openPrice, deficiency, cash, one, count, rules, Dogma.Exchange.ceiling, Dogma.Exchange.cap]

theorem batch_limits (e : s.assess v = some r) (w : s.window v) :
    protect .author .abandon s.order ⟨r.accepted,0⟩ s.f.submitted = .fixed r.initial ∧
    protect .author .abandon s.order ⟨r.accepted,r.payment⟩ s.cut = .fixed r.remaining := by
  have h := ((assess_iff ..).mp e).1
  obtain ⟨q,_,yes,_,m,_⟩ := limits e
  have a := yes w
  rw [q, h.batch 0 _ (by simp [Moment.through_iff]), h.batch _ _ h.dates.2.2.2.2.2.2.2]
  simp only [Position.fixed.injEq]
  omega

end

def dated (s : Story) (u k : Moment) : Story :=
  {s with f := {s.f with available := u, learned := k}}

def learnAt (s : Story) (d : Moment) := s.dated s.f.available d

theorem Facts.dated_iff (h : s.Facts) (u k : Moment) :
    (s.dated u k).Facts ↔
      (s.f.deliveryDue.through u = true ∧ u.through s.f.submitted = true) ∧
      (s.f.deliveryDue.through k = true ∧ k.through s.f.submitted = true) := by
  constructor
  · intro q
    obtain ⟨_,_,_,a,b,c,d,_⟩ := q.dates
    exact ⟨⟨a,c⟩,b,d⟩
  · rintro ⟨⟨a₁,a₂⟩,k₁,k₂⟩
    obtain ⟨form,g⟩ := (Shipment.checked_iff ..).mp h.checked
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      (Shipment.checked_iff ..).mpr ⟨?_,g⟩,h.money.2.2⟩
    simp only [Shipment.formation, Bool.and_eq_true, and_assoc] at form ⊢
    obtain ⟨a,b,c,d,e,i,j,m,n,o,_,_,_,_,t⟩ := form
    exact ⟨a,b,c,d,e,i,j,m,n,o,a₁,k₁,a₂,k₂,t⟩

theorem Facts.learn_iff (h : s.Facts) (d : Moment) :
    (s.learnAt d).Facts ↔ s.f.deliveryDue.through d = true ∧ d.through s.f.submitted = true := by
  obtain ⟨_,_,_,a,_,b,_⟩ := h.dates
  rw [learnAt, h.dated_iff, and_iff_right ⟨a,b⟩]


theorem availability_iff (h : s.Facts) (u : Moment) (v : Defence.Reading)
    (n : Nat) (pos : 0 < n) :
    (∃ r, (s.dated u s.f.learned).assess v = some r ∧ n ≤ r.remaining) ↔
      s.f.deliveryDue.through u = true ∧ u.through s.f.submitted = true ∧
      (v = .basis ∨ Before s.box s.f.sale.m s.f.submitted u) ∧
      s.taken + n ≤ s.nominal ∧ s.paid + n ≤ s.nominal := by
  obtain ⟨_,_,_,_,a,_,b,_⟩ := h.dates
  simp only [refusal_iff _ _ _ pos, h.dated_iff, a, b, and_true, and_assoc]
  rfl

theorem knowledge (h : s.Facts) (d : Moment) (v : Defence.Reading)
    (a : s.f.deliveryDue.through d = true) (b : d.through s.f.submitted = true) :
    (s.learnAt d).assess v = s.assess v := by
  have k := (h.learn_iff d).mpr ⟨a,b⟩
  obtain ⟨_,_,_,e⟩ := h.run v
  rw [e, assess_iff]
  exact ⟨k,((assess_iff ..).mp e).2⟩



def replaceBonds (s : Story) (b : Bond) (x : Right) : Story :=
  {s with terms := {s.terms with price := x, goods := {s.terms.goods with debt := b}}}

theorem replacement_iff (h : s.Facts) (b : Bond) (x : Right) (v : Defence.Reading) (r : Result) :
    (s.replaceBonds b x).assess v = some r ↔
      b = s.terms.goods.debt ∧ x = s.terms.price ∧ s.assess v = some r := by
  constructor
  · intro e
    have k := ((assess_iff ..).mp e).1.1
    have lot : b = s.terms.goods.debt := k.2.1.trans h.1.2.1.symm
    have price : x = s.terms.price := k.1.trans h.1.1.symm
    subst b x
    exact ⟨rfl,rfl,e⟩
  · rintro ⟨rfl,rfl,e⟩
    exact e

theorem further_iff (h : s.Facts) (a : Evidence) (v : Defence.Reading) (r : Result) :
    {s with furtherPossible := a}.assess v = some r ↔
      a = .no ∧ s.assess v = some r := by
  have old := h.2.2.2.2.1
  constructor
  · intro e
    have eq : a = .no := ((assess_iff ..).mp e).1.2.2.2.2.1
    rw [eq, ← old] at e
    exact ⟨eq,e⟩
  · rintro ⟨rfl,e⟩
    rw [← old]
    exact e

end Dogma.Cession.PleaContract.Story
