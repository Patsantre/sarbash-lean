import Dogma.Early
import Dogma.CashObligation
import Dogma.ThirdOffset



set_option autoImplicit false
namespace Dogma.Accelerate
open DemandTime

structure Loan where
  terms : Early.Setting
  due : Moment
  obligationToSecure : Bool
  securityNotProvided : Bool
  lost : Bool
  worse : Bool
  lenderResponsible : Bool
  contractExcludes : Bool
  deriving DecidableEq, Repr



def principal (b : Bond) :=
  Foreign.cashBond b && b.basis == Ground.agreement && b.debtor != b.creditor && decide (0 < b.units)

def Principal (b : Bond) :=
  b.conduct=.doAct ∧ (∃ k, b.object=.money k) ∧ b.basis=.agreement ∧
    b.debtor≠b.creditor ∧ 0 < b.units

theorem principal_iff (b) : principal b=true ↔ Principal b := by
  simp [principal,Principal,Foreign.cashBond_iff,and_assoc]

def lender (l : Loan) :=
  principal l.terms.claim &&
  !l.contractExcludes && ((l.obligationToSecure && l.securityNotProvided) ||
    ((l.lost || l.worse) && !l.lenderResponsible))

def Can (l : Loan) :=
  Principal l.terms.claim ∧
  l.contractExcludes = false ∧ ((l.obligationToSecure = true ∧ l.securityNotProvided = true) ∨
    ((l.lost = true ∨ l.worse = true) ∧ l.lenderResponsible = false))

theorem can_iff (l : Loan) : lender l = true ↔ Can l := by
  simp [lender,Can,principal_iff,and_assoc]

def invoked (l : Loan) (m : Item Call) (cut : Moment) :=
  lender l && directed l.terms.claim m && m.time.earlier l.due && m.time.through cut

theorem invoked_iff (l : Loan) (m : Item Call) (cut : Moment) :
    invoked l m cut = true ↔ Can l ∧ Directed l.terms.claim m ∧
      m.time.earlier l.due = true ∧ m.time.through cut = true := by
  simp [invoked,can_iff,directed_iff,and_assoc]

structure Dates where
  passed : Bool
  original : Moment
  guaranteeLast : Nat
  deriving Repr, DecidableEq



def termsAfter (l : Loan) (m : Item Call) (cut : Moment) (plusYear : Nat → Nat) :=
  Dates.mk (invoked l m cut) l.due (plusYear l.due.day)

theorem unchanged (l : Loan) (m n : Item Call) (cut cut' : Moment) (plusYear : Nat → Nat) :
    (termsAfter l m cut plusYear).guaranteeLast = (termsAfter l n cut' plusYear).guaranteeLast ∧
    (termsAfter l m cut plusYear).original = l.due := by exact ⟨rfl,rfl⟩

def exampleLoan : Loan := ⟨Early.loan,⟨8,1⟩,false,false,true,false,false,false⟩

theorem independent :
    Early.right .both .illustration exampleLoan.terms = .no ∧
    lender exampleLoan = true ∧
    lender {exampleLoan with lost:=false,worse:=true,lenderResponsible:=true} = false ∧
    lender {exampleLoan with contractExcludes:=true} = false ∧
    lender {exampleLoan with lost:=false,obligationToSecure:=true,securityNotProvided:=true} = true ∧
    invoked exampleLoan (sent 7 3 10 none) ⟨4,1⟩ = true ∧
    invoked exampleLoan (sent 7 3 11 none) ⟨4,1⟩ = false ∧
    termsAfter exampleLoan (sent 7 3 10 none) ⟨4,1⟩ (·+365) =
      ⟨true,⟨8,1⟩,373⟩ := by decide

end Dogma.Accelerate

namespace Dogma.EarlyOffset
open Offset



def pair (s : Early.Scope) (x : Early.Setting) (statutory : Bool)
    (p : Pair) : Option Pair :=
  let r := Early.right s .illustration x
  if p.passive.b == x.claim && r != .clash then
    some {p with
      passive:={p.passive with permittedEarly:=r == .yes}
      active:={p.active with permittedEarly:=statutory}}
  else none

theorem independent {s : Early.Scope} {x : Early.Setting} {e : Bool}
    {p r : Pair} (h : pair s x e p = some r) :
    r.passive.b = x.claim ∧ r.active.permittedEarly = e ∧
    (r.passive.permittedEarly = true ↔ Early.right s .illustration x = .yes) := by
  unfold pair at h
  dsimp only at h
  split at h
  · next ok =>
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      cases Option.some.inj h
      simp [ok.1]
  · cases h

def linked (s : Early.Scope) (x : Early.Setting) (law : Bool)
    (p : Pair) (v : Reading) (cut : Moment) := do
  let q ← pair s x law p
  single v q cut

theorem linked_iff (s : Early.Scope) (x : Early.Setting) (law : Bool)
    (p : Pair) (v : Reading) (cut : Moment) (z : Bal) :
    linked s x law p v cut = some z ↔ ∃ q, pair s x law p = some q ∧ Eligible v q cut ∧
      Consumed (sheet q).start z q.notice.what.amount := by
  cases h : pair s x law p <;> simp [linked,h,one_iff]

def statement (day : Nat) (ban : Bool) : Pair :=
  {ordinary with
    active:={ordinary.active with term:=.on ⟨4,0⟩}
    passive:={ordinary.passive with term:=.on ⟨8,0⟩,bars:=if ban then [.agreement] else []}
    notice:={ordinary.notice with time:=⟨4,0⟩,what:={ordinary.notice.what with received:=some ⟨day,1⟩}}}

def setting (permit : Bool) : Early.Setting :=
  ⟨ordinary.passive.b,true,true,if permit then [⟨7,.terms,true⟩] else [],false⟩

def test (v : Offset.Timing) (cut received : Nat) (permit ban : Bool) :=
  linked .both (setting permit) false (statement received ban) {early:=v} ⟨cut,9⟩

def legacy (cut : Nat) (permit ban : Bool) :=
  ((test .carryForward cut 4 permit ban).map Bal.net).getD 0

def stillFuture : Pair :=
  let p := statement 4 false
  {p with active:={p.active with term:=.on ⟨10,0⟩}}

theorem firstClaim :
    linked .both (setting true) false stillFuture {} ⟨4,9⟩ = none ∧
    linked .both (setting true) true stillFuture {} ⟨4,9⟩ = some ⟨40,0,0,60⟩ ∧
    linked .both (setting false) true stillFuture {} ⟨4,9⟩ = none := by decide

theorem histories :
    test .whenReceived 7 4 true false = some ⟨40,0,0,60⟩ ∧
    test .whenReceived 8 4 false false = none ∧
    test .carryForward 8 4 false false = some ⟨40,0,0,60⟩ ∧
    test .whenReceived 8 8 false false = some ⟨40,0,0,60⟩ ∧
    test .carryForward 7 4 false false = none ∧
    test .carryForward 10 4 true true = none ∧
    linked .both (setting true) false ordinary {} ⟨10,0⟩ = none ∧
    linked .both (setting true) false (statement 4 false) {} ⟨4,0⟩ = none := by decide
end Dogma.EarlyOffset
