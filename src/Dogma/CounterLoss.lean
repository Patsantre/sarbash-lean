import Dogma.Reaction



set_option autoImplicit false
namespace Dogma.Exchange

inductive Attachment where | refusal | both
  deriving Repr, DecidableEq

structure Harm where
  id : Key
  deal : Deal
  breach : Key
  victim : Person
  wrongdoer : Person
  amount : Nat
  received : Nat
  generalTests : Bool
  missed : Moment
  lossAt : Moment
  settledAt : Moment
  deriving Repr, DecidableEq

def linkedTo (a : Case) (h : Harm) :=
  pair a.p && h.id != a.p.first.key && h.id != a.p.second.key && h.deal == a.p.first.deal && h.breach == a.p.first.key &&
    h.victim == a.p.first.creditor && h.wrongdoer == a.p.first.debtor && h.generalTests

def general (a : Case) (h : Harm) :=
  if linkedTo a h then h.amount - h.received else 0




def timeTest (a : Case) (h : Harm) (t : Moment) :=
  a.due.earlier h.missed && h.missed.through h.lossAt && h.lossAt.through t &&
    (h.received==0 || h.lossAt.through h.settledAt) &&
    Trace.ordered (a.xs.filter fun x => x.time.through h.missed) &&
    decide (0 < a.p.first.units) && volume a.p.first h.missed a.xs == 0

theorem time_iff (a h t) :
    timeTest a h t = true ↔ a.due.earlier h.missed=true ∧ h.missed.through h.lossAt=true ∧
    h.lossAt.through t=true ∧ (h.received=0 ∨ h.lossAt.through h.settledAt=true) ∧
    Trace.Admissible (a.xs.filter fun x => x.time.through h.missed) ∧
    0 < a.p.first.units ∧ Received a.p.first h.missed a.xs 0 := by
  simp [timeTest,Trace.ordered_iff,← received_iff,and_assoc]

def measured (h : Harm) (t : Moment) :=
  {h with received := if h.settledAt.through t then h.received else 0}

def current (a : Case) (h : Harm) (t : Moment) :=
  if timeTest a h t then general a (measured h t) else 0

def supplemental (u : Attachment) (a : Case) (v : Choice) (t : Moment)
    (risk : Bool) (h : Harm) :=
  if effective a v t risk && (u == .both || v.action == .abandon) then
    current a h t
  else 0

def once (u : Attachment) (a : Case) (v : Choice) (t : Moment) (risk : Bool) (h : Harm) :=
  max (current a h t) (supplemental u a v t risk h)

theorem general_iff (a : Case) (h : Harm) (n : Nat) (p : 0 < n) :
    general a h = n ↔ Linked a.p ∧ h.id ≠ a.p.first.key ∧ h.id ≠ a.p.second.key ∧ h.deal = a.p.first.deal ∧ h.breach = a.p.first.key ∧
      h.victim = a.p.first.creditor ∧ h.wrongdoer = a.p.first.debtor ∧ h.generalTests = true ∧
      h.received + n = h.amount := by
  have test : linkedTo a h = true ↔ Linked a.p ∧ h.id ≠ a.p.first.key ∧ h.id ≠ a.p.second.key ∧ h.deal = a.p.first.deal ∧ h.breach = a.p.first.key ∧
      h.victim = a.p.first.creditor ∧ h.wrongdoer = a.p.first.debtor ∧ h.generalTests = true := by
    simp [linkedTo,pair_iff,and_assoc]
  have e : general a h = n ↔ linkedTo a h = true ∧ h.received + n = h.amount := by
    unfold general
    cases linkedTo a h <;> simp <;> omega
  rw [e,test]
  simp [and_assoc]

theorem fresh (a h) (p : 0 < general a h) :
    h.id ≠ a.p.first.key ∧ h.id ≠ a.p.second.key := by
  have z := (general_iff a h _ p).mp rfl
  exact ⟨z.2.1,z.2.2.1⟩

theorem extra_iff (u : Attachment) (a : Case) (v : Choice) (t : Moment) (risk : Bool)
    (h : Harm) (n : Nat) (p : 0 < n) :
    supplemental u a v t risk h = n ↔ effective a v t risk = true ∧
     (u = .both ∨ v.action = .abandon) ∧ current a h t = n := by
  simp only [supplemental,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  split
  · next w => simp [w]
  · next w =>
      constructor
      · intro z; omega
      · rintro ⟨k,b,_⟩; exact False.elim (w ⟨k,b⟩)

theorem no_duplicate (u : Attachment) (a : Case) (v : Choice) (t : Moment) (risk : Bool) (h : Harm) :
    once u a v t risk h = current a h t ∧
      once u a v t risk h + min h.amount (measured h t).received ≤ h.amount := by
  have w : once u a v t risk h = current a h t := by
    unfold once supplemental
    split <;> omega
  rw [w]
  have amt : (measured h t).amount=h.amount := rfl
  unfold current general
  repeat' first | split | omega

theorem assessed (u a v t risk h n) (p : 0 < n) :
    once u a v t risk h = n ↔ timeTest a h t = true ∧ general a (measured h t) = n := by
  rw [(no_duplicate ..).1]
  cases k : timeTest a h t <;> simp [current,k,Nat.ne_of_gt p] <;> omega



def shield (a : Case) (v : Choice) (t : Moment) (risk : Bool) (act : Key)
    (fromWhom toWhom : Person) :=
  effective a v t risk && act == v.declaration.uid &&
    fromWhom == a.p.second.debtor && toWhom == a.p.second.creditor

theorem shield_iff (a : Case) (v : Choice) (t : Moment) (risk : Bool) (act : Key)
    (fromWhom toWhom : Person) : shield a v t risk act fromWhom toWhom = true ↔
      effective a v t risk = true ∧ act = v.declaration.uid ∧
      fromWhom = a.p.second.debtor ∧ toWhom = a.p.second.creditor := by
  simp [shield,and_assoc]

end Dogma.Exchange
