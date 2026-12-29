import Dogma.GuaranteePauseNotice



set_option autoImplicit false
namespace Dogma.Guarantee.Ledger
open Obligations.IndependentGuarantee
structure Payment where
  call : Key
  guarantor : Person
  beneficiary : Person
  asset : Asset
  units : Nat
  received : Bool
abbrev History := List (Item Payment)
def allowed (g : Undertaking) (t : Moment) (e : Item Payment) :=
  e.deal==g.id && e.what.guarantor==g.parties.guarantor && e.what.beneficiary==g.parties.named &&
    e.what.asset==g.object && e.what.received && g.issued.through e.time && e.time.through t && decide (0<e.what.units)
def applyTo (g : Undertaking) (k : Key) (t : Moment) (e : Item Payment) :=
  allowed g t e && e.what.call==k

theorem post_iff (g k t e) : applyTo g k t e=true ↔
    e.deal=g.id ∧ e.what.guarantor=g.parties.guarantor ∧ e.what.beneficiary=g.parties.named ∧
    e.what.asset=g.object ∧ e.what.received=true ∧ g.issued.through e.time=true ∧
    e.time.through t=true ∧ e.what.call=k ∧ 0<e.what.units := by
  simp only [applyTo,allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]
  rw [and_comm (a:=0<e.what.units)]

theorem empty (g t) (e : Item Payment) (h : e.what.units=0) : allowed g t e=false := by
  simp [allowed,h]

def total (p : Item Payment → Bool) : History → Nat
  | [] => 0
  | e::es => (if p e then e.what.units else 0)+total p es
theorem counts (g k t es) :
    total (applyTo g k t) es ≤ total (allowed g t) es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases a : allowed g t e <;> by_cases h : e.what.call=k <;>
      simp [total,applyTo,a,h] at * <;> omega
theorem one (p : Item Payment → Bool) (es : History) (e : Item Payment) :
    total p (e::es)=total p es + (if p e then e.what.units else 0) := Nat.add_comm _ _



def balance (g : Undertaking) (k cap amount : Nat) (t : Moment) (es : History) :=
  if Trace.ordered es && Settlement.resolve silent t.day g.quantity == some cap then some (netExposure cap (total (allowed g t) es)
    (total (applyTo g k t) es) amount) else none
theorem report_iff (g k cap amount t es z) : balance g k cap amount t es=some z ↔
    Trace.Admissible es ∧ Settlement.Calculates silent t.day g.quantity cap ∧ z.grossLimit=cap ∧ z.remainingLimit=cap-total (allowed g t) es ∧
      z.onDemand=min z.remainingLimit (amount-total (applyTo g k t) es) := by
  cases z
  simp [balance,Trace.ordered_iff,Settlement.calculates,netExposure,and_assoc]
  intros
  omega
theorem upper (g k cap amount t es z) (h : balance g k cap amount t es=some z) :
    z.onDemand+min cap (total (allowed g t) es)≤cap ∧
    z.onDemand+min amount (total (applyTo g k t) es)≤amount := by
  obtain ⟨_,_,_,u,r⟩ := (report_iff _ _ _ _ _ _ _).mp h
  omega

def money (uid d i call n : Nat) : Item Payment :=
  ⟨uid,5,⟨d,i⟩,⟨call,3,1,.money 1,n,true⟩⟩
def other := money 1 14 2 7 150
def part := money 2 16 1 8 40
def run (e : Item Payment) (t : Moment := ⟨17,1⟩) := balance bank400 8 400 200 t [other,e]
theorem receipts :
    balance bank 8 400 200 ⟨17,1⟩ [other,part]=none ∧
    run part=some ⟨400,210,160⟩ ∧ run part ⟨16,0⟩=some ⟨400,250,200⟩ ∧
    run {part with deal:=9}=some ⟨400,250,200⟩ ∧
    run {part with what:={part.what with call:=9}}=some ⟨400,210,200⟩ ∧
    run {part with what:={part.what with received:=false}}=some ⟨400,250,200⟩ ∧
    run {part with what:={part.what with guarantor:=9}}=some ⟨400,250,200⟩ ∧
    run {part with what:={part.what with beneficiary:=9}}=some ⟨400,250,200⟩ ∧
    run {part with uid:=1}=none ∧ run {part with time:=⟨14,1⟩}=none := by
  repeat' first | apply And.intro | rfl

def prior (ask paid consumed correct : Nat) : Option (List Nat) := do
  let es := [money 1 14 2 7 consumed,{money 2 16 1 8 paid with deal:=if correct=1 then 5 else 6}]
  let u ← balance bank400 8 400 ask ⟨17,1⟩ es
  return [u.remainingLimit,ask-total (applyTo bank400 8 ⟨17,1⟩) es,u.onDemand,u.remainingLimit-u.onDemand]
end Dogma.Guarantee.Ledger
