import Dogma.DepositMatter
set_option autoImplicit false
namespace Dogma.Deposit.Returned
open Directions.Matter

def strict (f : File) (d : Contribution) (xs : Tape) (t : Moment) (s : Sale) (blocked : Bool) :=
  if distinctTime d xs t s then balanceOnSale f d xs t s blocked else none

theorem out (f d xs t s) :
    strict f d xs t s false=some ⟨.left,0,false⟩ ↔
    Separate d xs t s ∧ EventKeys.Unique (currentKeys d xs t s) ∧
      Accounted f d xs t (.out .buyer) ∧ Left f xs t s := by
  rw [← distinctTime_iff,← refusal_iff]
  cases h : distinctTime d xs t s <;> simp [strict,h,apartmentBalance]

theorem again (f d xs t s o) :
    (∃ z, strict f d xs t s o=some z ∧ z.canDemand=true) ↔
    Separate d xs t s ∧ EventKeys.Unique (currentKeys d xs t s) ∧ sameSale f s=true ∧
    Accounted f d xs t (.out .buyer) ∧ left f xs t s=false ∧
    (∃ e ∈ payments (part xs t), ∃ a ∈ part xs t,
      a.time.earlier e.time=true ∧ a.what.move=.title s.land) ∧ o=false := by
  rw [← distinctTime_iff,← priceDemand]
  cases h : distinctTime d xs t s <;> simp [strict,h]



def beforeRequest (xs : Tape) (t : Moment) (s : Sale) (l : ReturnLink) (key : Key) :=
  s.refusal.any fun r => (payments (part xs t)).any fun e =>
    e.uid==l.withdrawal && (part xs t).any fun a =>
      a.uid==key && asked a.what.move && r.time.earlier a.time && a.time.earlier e.time

def linked (f : File) (d : Contribution) (xs : Tape) (t : Moment) (s : Sale) (l : ReturnLink)
    (arrival : Option Key) :=
  distinctTime d xs t s && following f d xs t s l &&
    arrival.all (beforeRequest xs t s l)

theorem connected (f d xs t s l a) :
    linked f d xs t s l a=true ↔
    Separate d xs t s ∧ EventKeys.Unique (currentKeys d xs t s) ∧
    Accounted f d xs t (.out .buyer) ∧ Left f xs t s ∧ l.sameBasis=true ∧
    (∃ r, s.refusal=some r ∧ r.uid=l.refusal ∧
      ∃ e ∈ payments (part xs t), e.uid=l.withdrawal ∧ r.time.earlier e.time=true) ∧
    (∀ k, a=some k → ∃ r, s.refusal=some r ∧ ∃ e ∈ payments (part xs t), e.uid=l.withdrawal ∧
      ∃ m ∈ part xs t, m.uid=k ∧ asked m.what.move=true ∧ r.time.earlier m.time=true ∧
        m.time.earlier e.time=true) := by
  cases a <;> cases h : s.refusal <;>
    simp [linked,Option.all,distinctTime_iff,following_iff,beforeRequest,h,
      Option.any,List.any_eq_true,and_assoc]
end Dogma.Deposit.Returned
