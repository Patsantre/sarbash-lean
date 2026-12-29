import Dogma.OffsetClockEarly
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Register Register.Audit

theorem slots (x y : Moment) (a : x.day=y.day) (b : x.pos=y.pos) : x=y := by
  cases x;cases y;simp_all

def postedAt (t : Terms) (d : Moment) :=
  if (fromLife (booking t)).through d then both t else
  if (fromLife (payment t)).through d then afterPay t else beginAt t

theorem distinguish (t) (h : Regular t) (good : Proper t)
    (late : (fromLife (booking t)).through t.receipt≠true) :
    on t t.receipt≠some (postedAt t t.receipt) := by
  have here : t.receipt.through t.receipt=true := by simp [Moment.through]
  have positive := good.2
  have also := (bigger t good).1
  unfold postedAt
  rw [if_neg late]
  by_cases before : ArrivedFirst t
  · have no : (fromLife (payment t)).through t.receipt≠true := by
      intro back
      have a := (Moment.before_iff ..).mp before
      have b := (Moment.through_iff ..).mp back
      omega
    rw [earlier _ h good before,if_neg no,if_pos here,if_neg no]
    intro eq
    have n := congrArg (fun a : Observation => a.2.2.1) (Option.some.inj eq)
    change size t 0=0 at n
    omega
  by_cases same : t.receipt=fromLife (payment t)
  · rw [tied _ same _ here];simp
  have after : MoneyFirst t := by
    unfold MoneyFirst
    unfold ArrivedFirst at before
    rw [Moment.before_iff] at before ⊢
    have ne : t.receipt.day≠(fromLife (payment t)).day ∨
        t.receipt.pos≠(fromLife (payment t)).pos := by
      by_cases a : t.receipt.day=(fromLife (payment t)).day
      · refine Or.inr (fun b => same ?_)
        exact slots _ _ a b
      · exact Or.inl a
    omega
  have already : (fromLife (payment t)).through t.receipt=true :=
    by unfold MoneyFirst at after;simp [Moment.through,after]
  rw [later _ h good after,if_pos here,if_pos already]
  intro eq
  have n := congrArg (fun a : Observation => a.2.2.1) (Option.some.inj eq)
  change t.posted=0 at n
  omega

theorem exactTime (t) (h : Regular t) (ok : Written t t.postDay) :
    (∀ d, on t d=some (postedAt t d)) ↔ Sync t := by
  obtain ⟨sizeOK,time,_⟩ := whole t h ok
  constructor
  · intro a
    have r : (fromLife (booking t)).through t.receipt=true := by
      by_cases e : (fromLife (booking t)).through t.receipt=true
      · exact e
      exact False.elim (distinguish _ h sizeOK e (a _))
    rw [Moment.through_iff] at r time
    exact slots t.receipt (fromLife (booking t)) (by omega) (by omega)
  intro eq d
  have first : MoneyFirst t := by rw [MoneyFirst,eq]; exact h.order
  rw [later _ h sizeOK first,eq]
  rfl

def readAs : Nat × Nat × Nat × Nat → Observation
  | (left,paid,net,_) => (left,paid,net,net,none)

theorem manual (t d) : postedAt t (evening t d)=readAs (priorValue t d) := by
  have p := evening_iff t d (fromLife (payment t))
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have q := evening_iff t d (fromLife (booking t))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  unfold postedAt
  simp only [q,p]
  simp only [priorValue,booking,payment,fromLife]
  split <;> try rfl
  split <;> rfl

theorem synchronized (t) (h : Regular t) (ok : Written t t.postDay) (eq : Sync t) (d v)
    (took : oldDay t d=some v) :
    on t (evening t d)=some (readAs v) ∧ v.2.2.2=0 := by
  obtain ⟨_,rfl⟩ := (projection t h (whole t h ok).1 d v).mp took
  rw [(exactTime _ h ok).mpr eq,manual]
  constructor
  · rfl
  simp only [priorValue]
  split <;> try rfl
  split <;> rfl
end Dogma.Offset.Clock
