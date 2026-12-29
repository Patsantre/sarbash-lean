import Dogma.StayHistory
import Dogma.Liquidated
import Dogma.Substitute
import Dogma.Mercy


set_option autoImplicit false
namespace Dogma.Personal.End.Other
open Stop
inductive Document where
  | instead (e : Substitute.Episode)
  | pardon (p : Mercy.Pact) (xs : List Mercy.Interest)
  | setoff (p : Offset.Pair)
def cause : Document → Cause
  | .instead _ => .substitute
  | .pardon .. => .release
  | .setoff _ => .offset

def linked (b : Dogma.Bond) (q : Bond) (t : Moment) :=
  b.key=q.debt ∧ b.creditor=q.lender ∧ b.debtor≠q.lender ∧ q.debt≠q.warranty ∧
    q.guarantor≠q.lender ∧ q.guarantor≠b.debtor ∧ 0<b.units ∧ 0<q.cap ∧
    q.opens.earlier t=true ∧ t.through q.closes=true
instance (b q t) : Decidable (linked b q t) := by unfold linked; infer_instance

def certified (b : Dogma.Bond) (t : Moment) : Document → Bool
  | .instead e => e.terms.intent==.substitute && !e.terms.title &&
    e.sending.time==t && Substitute.ends b e t
  | .pardon p xs => p.signed==t && Mercy.amount .contract p b t xs==b.units
  | .setoff p => p.active.b==b && p.notice.what.received==some t &&
    posted {} p t (byNotice p)==b.units

def Complete (b : Dogma.Bond) (t : Moment) : Document → Prop
  | .instead e => e.terms.intent=.substitute ∧ e.terms.title=false ∧ e.sending.time=t ∧
    Substitute.Mutual b e.terms t ∧ Substitute.Given b e t
  | .pardon p xs => p.signed=t ∧ Mercy.Agreement .contract p b t xs ∧ b.units≤p.remission
  | .setoff p => p.active.b=b ∧ p.notice.what.received=some t ∧
    Offset.Eligible {} (order p (byNotice p)) t ∧
      b.units=min (min p.active.b.units p.passive.b.units) p.notice.what.amount

theorem certificate (b t d) (n : 0<b.units) : certified b t d=true ↔ Complete b t d := by
  cases d with
  | instead e =>
    simp only [Complete,certified,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',and_assoc]
    apply and_congr_right
    intro h
    rw [Substitute.by_substitute _ _ _ h]
  | pardon p xs => simp [Complete,certified,Mercy.positive _ _ _ _ _ _ n]
  | setoff p => simp [Complete,certified,posted_history _ _ _ _ _ n,and_assoc]

def remaining (b : Dogma.Bond) (q : Bond) (t : Moment) (d : Document)
    (v : Reading) (ds : List Demand) :=
  if linked b q t ∧ certified b t d=true then
    some (count (keeps v q t ds (fun i => decide (i<b.units)) (cause d)) q.cap)
  else none

theorem outcome (b q t d v ds n) :
    remaining b q t d v ds=some n ↔ linked b q t ∧ Complete b t d ∧ n=0 := by
  have z (k : Nat) : count (keeps v q t ds (fun i => decide (i<b.units)) (cause d)) k=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [count,ih,terminated _ _ _ _ _ _ (by cases d <;> simp [cause]) (by cases d <;> simp [cause])]
      rfl
  by_cases h : linked b q t
  · have pos := h.2.2.2.2.2.2.1
    by_cases a : Complete b t d <;> simp [remaining,h,certificate _ _ _ pos,z,a] <;> exact eq_comm
  simp [remaining,h]
end Dogma.Personal.End.Other
