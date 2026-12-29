import Dogma.AgencyRemedy


set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Replacement.Repair.Postings
open Agency Agency.Posted Agency.Ledger

def amounts (u v f xs x) :=
  if gate v f xs x=none then Rights.amounts u (scenario v f xs x) else []

theorem amounts_iff (u v f xs x b n) : (b,n)∈amounts u v f xs x ↔
    Ready v f xs x ∧ x.liable.allows b=true ∧
    Shares.total (Rights.portions u (scenario v f xs x) b)=n := by
  rw [amounts]
  split
  · next k =>
    have h := (gate_iff ..).mp k
    rw [Rights.values]
    have a := h.2.2.2.2
    simp only [a,h,true_and]
    rfl
  · next k => simp [←gate_iff,k]

def second (v f xs x ys t) :=
  match gate v f xs x with
  | some a => some a
  | none =>
    if x.asOf.through t ≠ true then some Issue.earlier
    else if marked x ys t ≠ true then some .duplicate
    else if total v f xs t ≠ 0 then some .reassess
    else if Pay.steady (scenario v f xs x) t ys ≠ true then some .reassess
    else none

def Stable (v f xs x ys t) :=
  Ready v f xs x ∧ Separate x ys t ∧ total v f xs t=0 ∧
    Pay.Stable (scenario v f xs x) t ys

theorem second_iff (v f xs x ys t) : second v f xs x ys t=none ↔ Stable v f xs x ys t := by
  rw [second,Stable,←gate_iff,←marked_iff]
  cases gate v f xs x with
  | some a => simp
  | none =>
    have k : Pay.steady (scenario v f xs x) t ys=true → x.asOf.through t=true :=
      fun m => ((Pay.current ..).mp m).1
    simp only [←Pay.current]
    repeat' split
    all_goals simp_all

def settle (u v f xs x ys t) :=
  if second v f xs x ys t=none then Pay.answers u (scenario v f xs x) ys t else []

def issue (u v f xs x ys t) :=
  match second v f xs x ys t with
  | some a => some a
  | none => if (settle u v f xs x ys t).isEmpty then some Issue.incompatible else none

theorem settlement (u v f xs x ys t b r) : (b,r)∈settle u v f xs x ys t ↔
    Stable v f xs x ys t ∧ x.liable.allows b=true ∧
    Pay.Journal u (scenario v f xs x) b (Pay.before ys t) ∧
    Pay.statement (Rights.portions u (scenario v f xs x) b) (Pay.before ys t)=r := by
  rw [settle]
  split
  · next k =>
    have h := (second_iff ..).mp k
    have d := h.2.2.2
    have a := h.1.2.2.2.2
    rw [Pay.rights]
    simp only [d,a,h,true_and]
    rfl
  · next k => simp [←second_iff,k]
end Dogma.Redress.Replacement.Repair.Postings
