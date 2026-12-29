import Dogma.Cooperate




set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Portion
open DefaultTime



structure Tender where
  debt : Bond
  place : List Standard.Rule
  paid : List (Item Delivery)
  offer : Quality.Event
  correctTime : Bool
  refusal : Moment
  cut : Moment
  cured : Option Moment
  ready : Bool
  prevented : Bool
  policy : Instalments.Policy
  deriving Repr, DecidableEq

def paidFirst (a : Tender) := volume a.debt a.offer.act.time a.paid
def rest (a : Tender) : Bond := {a.debt with units:=a.debt.units-paidFirst a}
def rangeOf (a : Tender) : Delay.Part :=
  ⟨paidFirst a,paidFirst a + a.offer.act.what.units⟩

def block (a : Tender) : Block :=
  ⟨a.debt.key,a.debt.deal,a.debt.creditor,a.debt.debtor,a.refusal,a.cured,
    .refusal a.offer a.correctTime⟩

def subjectPart (a : Tender) : DefaultTime.Case :=
  ⟨{a.debt with units:=a.offer.act.what.units},a.place,a.cut,[],[block a],a.ready,a.prevented⟩

def clear (a : Tender) :=
  Trace.ordered (a.paid ++ [a.offer.act]) &&
    a.paid.all (Instalments.admissible (a.policy.forDebt a.debt) ·) &&
    Instalments.mustTake a.policy (rest a) a.offer.act

def Related (a : Tender) :=
  Trace.Admissible (a.paid ++ [a.offer.act]) ∧
    (∀ x ∈ a.paid, (Qualifies a.debt x ∧ x.what.units = a.debt.units) ∨
       Instalments.Divisible (a.policy.forDebt a.debt) x) ∧ Instalments.Due a.policy (rest a) a.offer.act

theorem clear_iff (a) : clear a = true ↔ Related a := by
  simp [clear,Related,Trace.ordered_iff,List.all_eq_true,Instalments.admissible_iff,
    Instalments.must_iff,Instalments.Policy.forDebt,and_assoc]

def mora (a : Tender) := clear a && creditorLate (subjectPart a)
def refusal (a : Tender) := clear a && ordinary false (subjectPart a)

theorem same (a : Tender) : refusal a = mora a := by
  simp only [refusal,mora,ordinary,current,creditorLate,subjectPart,List.any_cons,List.any_nil,
    block,eligible,Bool.and_true,Bool.or_false,Bool.and_assoc]

theorem refusal_iff (a : Tender) : refusal a = true ↔ Related a ∧ Mora (subjectPart a) := by
  rw [same,mora,Bool.and_eq_true,clear_iff,creditor_iff]

theorem bounds (a : Tender) (ok : clear a = true) :
    (rangeOf a).fits a.debt.units = true ∧
    (rangeOf a).hi - (rangeOf a).lo = a.offer.act.what.units := by
  have q := ((clear_iff ..).mp ok).2.2
  have n : 0 < a.offer.act.what.units ∧ a.offer.act.what.units ≤ (rest a).units := by
    rcases q with ⟨k,g⟩|⟨⟨k,g,_⟩,_⟩
    · exact ⟨k.2.2.2,Nat.le_of_eq g⟩
    · exact ⟨k.2.2.2,Nat.le_of_lt g⟩
  simp only [rangeOf,rest,Delay.Part.fits,decide_eq_true_eq] at *
  omega



def certify (a : Tender) (stop : Moment) :=
  if refusal a && a.cut.earlier stop && a.cured.all (stop.through ·)
    then some (Delay.Span.mk a.debt (rangeOf a) a.cut stop a.prevented false) else none

theorem certify_iff (a stop s) :
    certify a stop = some s ↔ Related a ∧ Mora (subjectPart a) ∧
      a.cut.earlier stop = true ∧ (∀ m, a.cured = some m → stop.through m = true) ∧
      s = ⟨a.debt,rangeOf a,a.cut,stop,a.prevented,false⟩ := by
  cases c : a.cured <;> simp [certify,refusal_iff,c,Option.all,and_assoc,eq_comm (a:=s)]

theorem exactPart (a stop s) (ok : certify a stop = some s) (n : Nat) :
    Delay.affects a.debt n s = true ↔
      paidFirst a ≤ n ∧ n < paidFirst a + a.offer.act.what.units := by
  obtain ⟨related,_,earlier,_,rfl⟩ := (certify_iff ..).mp ok
  have fits := (bounds a ((clear_iff ..).mpr related)).1
  simp only [Delay.affects,fits,earlier,Bool.and_true,Bool.and_eq_true,beq_self_eq_true,true_and]
  simp [rangeOf,Delay.Part.covers]

def documents (a : Tender) (ask : Option Receipt.Address)
    (paper : Option Receipt.DebtPaper) (available : Bool)
    (denial : Option Receipt.Denial) (reply : Option Receipt.Reply) : Receipt.Facts :=
  ⟨⟨rest a,a.offer.act,a.offer.received,a.cut,ask,paper,available,a.policy⟩,
    a.ready,denial,reply,⟨a.debt,a.paid,a.place,a.offer.place,a.correctTime,a.cured⟩⟩

theorem sameOffer (a ask paper av d r) (h : a.offer.received = false) :
    Receipt.scope (documents a ask paper av d r) = Instalments.mustTake a.policy (rest a) a.offer.act := by
  simp [documents,Receipt.scope,Receipt.Facts.policy,h]

theorem rightToReject (a ask paper av d r m)
    (h : a.offer.received = false) (outside : ¬ Instalments.Due a.policy (rest a) a.offer.act) :
    refusal a = false ∧ Receipt.hold (documents a ask paper av d r) m = none := by
  rw [← Instalments.must_iff] at outside
  have k : Instalments.mustTake a.policy (rest a) a.offer.act = false := by
    cases v : Instalments.mustTake a.policy (rest a) a.offer.act
    · rfl
    · contradiction
  simp [refusal,clear,k,Receipt.hold,Receipt.refused,sameOffer a ask paper av d r h]



def presented (a : Tender) :=
  clear a && a.correctTime && a.offer.act.time.through a.cut &&
    Standard.response .alternative a.place a.offer.place == .yes

def hold (a : Tender) (ask paper av d r) (m : Receipt.Mode) :=
  if presented a then Receipt.hold (documents a ask paper av d r) m else none

theorem delay_iff (a ask paper av d r m n) :
    hold a ask paper av d r m = some n ↔
    Related a ∧ a.correctTime = true ∧ a.offer.act.time.through a.cut = true ∧
    Standard.Allowed .alternative a.place a.offer.place ∧
    Receipt.Denied (documents a ask paper av d r) m ∧ a.ready = true ∧ a.offer.received = false ∧
    a.offer.act.what.units = n := by
  rw [hold,Defects.if_result]
  simp only [presented,Bool.and_eq_true,clear_iff,beq_iff_eq,Standard.correct_iff,
    Receipt.hold_iff,and_assoc]
  rfl

end Dogma.Redress.Cooperate.Portion
