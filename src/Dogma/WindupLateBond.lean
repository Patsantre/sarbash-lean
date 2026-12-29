import Dogma.WindUpDutyDocument





set_option autoImplicit false
namespace Dogma.Windup.Duty.LateBond




structure Delay where
  document : Key
  basis : Bond
  transfer : Item Delivery
  resume : Moment
  proof : Evidence




structure Packet where
  sheet : Sheet
  title : Item Bond
  target : Bond
  pay : Item Delivery
  delay : Option Delay := none

abbrev Packet.debt (x : Packet) := x.title.what

variable (x : Packet) (c s : Moment)

def applies (h : Delay) :=
  h.proof == .yes && h.document != x.pay.uid && h.basis == x.target &&
  h.transfer == x.pay && x.pay.time.earlier h.resume

def Separate (h : Delay) : Prop :=
  h.proof = .yes ∧ h.document ≠ x.pay.uid ∧ h.basis = x.target ∧
  h.transfer = x.pay ∧ x.pay.time.earlier h.resume = true

theorem applies_iff (h : Delay) : applies x h = true ↔ Separate x h := by
  simp [applies, Separate, and_assoc]

def posting : Moment :=
  match x.delay with
  | some h => if applies x h then h.resume else x.pay.time
  | none => x.pay.time

def Held : Prop :=
  ∃ h, x.delay = some h ∧ Separate x h ∧ c.earlier h.resume = true

theorem posting_iff :
    (posting x).through c = true ↔ x.pay.time.through c = true ∧ ¬ Held x c := by
  cases d : x.delay with
  | none => simp [posting, Held, d]
  | some h =>
    by_cases a : Separate x h
    · have t := a.2.2.2.2
      simp only [posting, d, if_pos ((applies_iff x h).mpr a)]
      simp [Held, d, a, Moment.through_iff, Moment.before_iff] at t ⊢
      omega
    simp [posting, d, applies_iff, a, Held]




def valid :=
  check x.sheet c s && (closing x.sheet c).isNone &&
  x.sheet.acts == [x.pay] && decide (x.debt ∈ x.sheet.debts) &&
  x.title.uid == x.debt.source && x.title.deal == x.debt.deal &&
  x.title.time.earlier x.sheet.opening.when &&
  decide (x.target ∈ x.sheet.debts) && x.target.direct x.pay

structure Admissible : Prop where
  raw : Facts x.sheet c s
  during : closing x.sheet c = none
  one : x.sheet.acts = [x.pay]
  debt : x.debt ∈ x.sheet.debts
  source : x.title.uid = x.debt.source
  deal : x.title.deal = x.debt.deal
  prior : x.title.time.earlier x.sheet.opening.when = true
  target : x.target ∈ x.sheet.debts
  direct : Qualifies x.target x.pay

theorem valid_iff : valid x c s = true ↔ Admissible x c s := by
  simp only [valid, Bool.and_eq_true, check_iff, Option.isNone_iff_eq_none,
    beq_iff_eq, decide_eq_true_eq, direct_iff, and_assoc]
  constructor
  · rintro ⟨a,b,d,e,f,g,h,i,j⟩
    exact ⟨a,b,d,e,f,g,h,i,j⟩
  intro k
  exact ⟨k.raw,k.during,k.one,k.debt,k.source,k.deal,k.prior,k.target,k.direct⟩



def posted : Sheet :=
  if (posting x).through c then x.sheet else {x.sheet with acts := []}

def Counts : Prop :=
  x.target = x.debt ∧ x.pay.time.through c = true ∧ ¬ Held x c

variable {x c s}

theorem postedFacts (k : Admissible x c s) :
    Facts (posted x c) c s ∧ x.debt ∈ (posted x c).debts ∧
    closing (posted x c) c = none := by
  unfold posted
  split
  · exact ⟨k.raw,k.debt,k.during⟩
  let f := {x.sheet with acts := []}
  have before := beforeFirst (f := f) (c := c) (s := s) k.raw.started k.during rfl x.debt k.debt
  exact ⟨((inspect_iff ..).mp before).1, k.debt, k.during⟩



theorem target_iff (k : Admissible x c s) :
    Qualifies x.debt x.pay ↔ x.target = x.debt := by
  constructor
  · intro q
    exact sameKey k.raw.started.2.2.2.2.2.2.2.1 k.target k.debt
      (k.direct.2.1.symm.trans q.2.1)
  intro h
  rw [← h]
  exact k.direct

theorem receipt_iff (k : Admissible x c s) (n : Nat) :
    Received x.debt c (posted x c).acts n ↔
    (Counts x c ∧ n = x.pay.what.units) ∨ (¬ Counts x c ∧ n = 0) := by
  rw [← received_iff]
  have eq : Counts x c ↔ x.target = x.debt ∧ (posting x).through c = true := by
    rw [posting_iff, Counts]
  unfold posted
  split
  · next h =>
    have t := ((posting_iff x c).mp h).1
    by_cases e : x.target = x.debt <;>
      simp [k.one, volume, direct_iff, target_iff k, t, eq, e, h, eq_comm (a := n)]
  next h => simp [eq, h, volume, eq_comm (a := n)]

theorem assigned_iff (k : Admissible x c s) :
    x.pay ∈ assignedActs (posted x c) c x.debt ↔ Counts x c := by
  rw [Duty.assigned_iff, target_iff k, Counts, ← posting_iff]
  unfold posted
  split
  · next h => simp [k.one, h, ((posting_iff x c).mp h).1]
  next h => simp [h]



theorem noTransfer {y : Packet} {t r : Moment}
    (k : Admissible x c s) (l : Admissible y t r) (same : x.target = y.target)
    (a : x.pay ∈ assignedActs (posted x c) c x.debt)
    (b : y.pay ∈ assignedActs (posted y t) t y.debt) : x.debt = y.debt :=
  ((assigned_iff k).mp a).1.symm.trans (same.trans ((assigned_iff l).mp b).1)

theorem noOmission (k : Admissible x c s) (right : x.target = x.debt)
    (seen : x.pay.time.through c = true) :
    x.pay ∉ assignedActs (posted x c) c x.debt ↔ Held x c := by
  rw [assigned_iff k, Counts]
  simp [right, seen, Classical.not_not]

end Dogma.Windup.Duty.LateBond
