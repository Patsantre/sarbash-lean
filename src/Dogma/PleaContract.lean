import Dogma.CessionShipmentMoney
import Dogma.CessionFiction




set_option autoImplicit false
namespace Dogma.Cession.PleaContract

structure Bound where
  origin : Right
  point : Defence.Plea
  deriving Repr, DecidableEq

def attached (p : Bound) (r : Right) :=
  p.origin == r && p.point.key == r.b.key && p.point.debtor == r.b.debtor &&
    p.point.against == r.b.creditor

def Same (p : Bound) (r : Right) :=
  p.origin = r ∧ p.point.key = r.b.key ∧ p.point.debtor = r.b.debtor ∧
    p.point.against = r.b.creditor

theorem attached_iff (p r) : attached p r = true ↔ Same p r := by
  simp [attached, Same, and_assoc]


def file (v : Defence.Reading) (r : Right) (b : Mail.Box) (xs : List (Item Mail.Action))
    (p : Bound) (k : Person) (submitted cut : Moment) :=
  if attached p r then Defence.file .notified v r b xs p.point k submitted cut else none

theorem legacy (v r b xs p k submitted cut) (h : Same p r) :
    file v r b xs p k submitted cut =
    Defence.file .notified v r b xs p.point k submitted cut := by
  rw [file, if_pos ((attached_iff ..).mpr h)]

theorem file_iff (v r b xs p k submitted cut z) :
    file v r b xs p k submitted cut = some z ↔ Same p r ∧
    Defence.file .notified v r b xs p.point k submitted cut = some z := by
  cases h : attached p r <;> simp [file, ← attached_iff, h]

theorem otherContract (v r b xs p k submitted cut) (h : p.origin.b.deal ≠ r.b.deal) :
    file v r b xs p k submitted cut = none := by
  have wrong : p.origin ≠ r := fun e => h (congrArg (fun a => a.b.deal) e)
  simp [file, attached_iff, Same, wrong]



def passage (x : Exchange.File) : Item Mail.Action :=
  ⟨x.m.id, x.m.deal, x.m.date, .pass x.m (.agreement x.consent) true⟩

theorem review_one (x : Exchange.File) (b t) (h : Exchange.Formed x t) :
    Mail.review x.right b t [passage x] = some (Mail.Fiction.opened x.right x.m) := by
  have hd := h.2.1.1
  have now : x.m.date.through x.m.date = true := by simp [Moment.through_iff]
  have step := Exchange.proposal_full x x.m.date ⟨now,h.2⟩
  unfold Exchange.proposal at step
  simp [Mail.review, passage, h.1, Trace.ordered, Mail.run, Mail.next, Mail.transfer,
    Mail.beginAt, hd, step, Mail.Fiction.opened, splitAt]



def Before (b : Mail.Box) (m : Move) (t a : Moment) :=
  ∀ l ∈ b.letters, Mail.Effective b.view m t l →
    ∀ d, l.reached = some d → a.through d = true

theorem before_iff (b m t a) :
    (∀ d ∈ Defence.arrivals b [m] t, a.through d = true) ↔ Before b m t a := by
  constructor
  · intro h l j e d r
    exact h d ((Defence.arrivals_iff ..).mpr ⟨m,by simp,l,j,e,r⟩)
  · intro h d j
    obtain ⟨y,i,l,k,e,r⟩ := (Defence.arrivals_iff ..).mp j
    have eq : y = m := by simpa using i
    subst y
    exact h l k e d r

def Timely (v : Defence.Reading) (b : Mail.Box) (m : Move) (s a u : Moment) :=
  Before b m s a ∧ (v = .basis ∨ Before b m s u)



def Invocable (v : Defence.Reading) (b : Mail.Box) (m : Move) (p : Defence.Plea)
    (s t : Moment) :=
  p.proved = true ∧ p.arisen.through p.available = true ∧
  p.arisen.through p.learned = true ∧ p.available.through s = true ∧
  p.learned.through s = true ∧ s.through t = true ∧ Timely v b m s p.arisen p.available

def invoke (v : Defence.Reading) (x : Exchange.File) (b : Mail.Box) (p : Bound)
    (s t : Moment) :=
  file v x.right b [passage x] p x.m.next s t

theorem invoke_eq (v x b p s t) (h : Exchange.Formed x s) (j : Same p x.right) :
    invoke v x b p s t = some (Defence.put .notified v
      (Mail.Fiction.opened x.right x.m) b p.point x.m.next s t) := by
  rw [invoke, legacy _ _ _ _ _ _ _ _ j, Defence.file, review_one _ _ _ h]
  rfl

theorem rule_iff (v x b p s t) (h : Exchange.Formed x s) :
    invoke v x b p s t = some true ↔
      Same p x.right ∧ Invocable v b x.m p.point s t := by
  by_cases j : Same p x.right
  · rw [invoke_eq _ _ _ _ _ _ h j, Option.some.injEq, Defence.put_iff]
    have old : x.right.b.creditor ≠ x.m.next :=
      h.2.1.2.2.2.1.symm ▸ h.2.1.2.2.2.2.1
    have noCarry : Defence.carried .notified v (Mail.Fiction.opened x.right x.m)
        b p.point x.m.next s = false := by simp [Defence.carried, Mail.Fiction.opened, Defence.along]
    have noReturn : Defence.returned .notified v (Mail.Fiction.opened x.right x.m)
        b p.point x.m.next s = false := by simp [Defence.returned, j.2.2.2, old]
    rw [noCarry, noReturn]
    simp only [Bool.false_eq_true, or_false, Defence.reply_iff,
      Invocable, Timely, Defence.Existing, Mail.Fiction.opened, j, j.2.1, j.2.2.1, j.2.2.2,
      old, before_iff, true_and]
    simp [h.1, old, and_assoc, and_left_comm, and_comm]
  · simp [invoke, file_iff, j]

theorem split_iff (b m s a u) (h : Before b m s a) :
    (Timely .basis b m s a u ∧ ¬Timely .held b m s a u) ↔
      ∃ l ∈ b.letters, Mail.Effective b.view m s l ∧
        ∃ d, l.reached = some d ∧ d.earlier u = true := by
  have diff (d : Moment) : ¬ u.through d = true ↔ d.earlier u = true := by
    rw [Moment.through_iff, Moment.before_iff]
    omega
  simp [Timely, h]
  unfold Before
  simp [diff]

end Dogma.Cession.PleaContract
