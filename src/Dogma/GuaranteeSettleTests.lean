import Dogma.GuaranteeSettle
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement
open Guarantee.Call Guarantee.Review Guarantee.Ledger
open Obligations.IndependentGuarantee (Quantity)

namespace Trial
def main (q : Price) (a : Asset := .money 1) :=
  let p := collect {Unified.audit with base:={bank with quantity:=q,object:=a},stamps:=[old,Unified.eight]}
  {p with dispatched:=some ⟨p.original,p.terms,Sent.send .dispatched 1,.prohibited,p.since⟩}
def test (q : Price) (data : Feed := silent) (e:=Recourse.order) (f:=amended) :=
  run (main q) f e Recourse.time data (fun _ => false)
def constant : Price := .add (.fixed 60) (.fixed 40)
def cancelled : Price := .subtract (.add fixed (.observed 7)) (.observed 7)
def move (n : Nat) : Price := .fromDay 14 fixed (.fixed n)
def partialPay := money 3 14 2 8 40
def left : Price := .subtract fixed (.observed 7)
def right : Price := .subtract fixed (.observed 8)
def need : Price := .subtract (.add fixed (.observed 7)) (.observed 8)

theorem always (d : Nat) (f : Feed) :
    resolve f d constant=some 100 ∧ resolve f d cancelled=some 100 ∧
    Determined f d cancelled 100 := by
  have c : resolve f d cancelled=some 100 := by
    cases h : f 7 d <;> simp [resolve,cancelled,simplify,minusSums,minus,fixed,Quantity.eval,h]
  exact ⟨rfl,c,sound c⟩

theorem two (d : Nat) :
    ¬(∃ n, Determined silent d left n) ∧
    ¬(∃ n, Determined silent d need n) := by
  constructor
  · exact (undecided_iff ..).mpr ⟨fun _ => 0,fun _ => 1,by change (100:Nat)≠99; decide⟩
  · exact (undecided_iff ..).mpr ⟨fun _ => 0,fun k => if k=8 then 1 else 0,by change (100:Nat)≠99; decide⟩


def obscure : Price := .subtract (.fixed 0) (.observed 7)
def positive : Price := .add fixed obscure
theorem nonnegative (d k : Nat) (f : Feed) :
    resolve f d (.subtract (.fixed 0) (.observed k))=some 0 ∧
    resolve f d (.add (.fixed 100) (.subtract (.fixed 0) (.observed k)))=some 100 := by
  cases e : f k d <;> simp [resolve,Quantity.eval,simplify,minusSums,minus,e]

theorem receiptPositive :
    test positive=.ok (0,0,100) ∧ test left=.error .noCalculation := ⟨rfl,rfl⟩



def capped : Price := .add fixed (.subtract (.atMost 1 (.observed 7)) (.atMost 2 (.observed 7)))
theorem openCase (d : Nat) :
    resolve silent d capped=none ∧ Determined silent d capped 100 ∧
      test capped=.error .noCalculation := by
  refine ⟨rfl,?_,rfl⟩
  intro u
  simp only [capped,fixed,amount]
  omega

theorem example169 :
    test fixed=.ok (0,0,100) ∧ test constant=.ok (0,0,100) ∧
    test cancelled=.ok (0,0,100) ∧ test need=.error .noCalculation ∧
    test (move 120)=.ok (20,0,100) ∧
    test (move 120) silent partialPay=.ok (80,60,40) ∧
    test (move 120) silent (money 1 13 2 8 100)=.ok (0,0,100) ∧
    test (move 80)=.error .rejected ∧
    test left (record true 9 0)=.error .noCalculation ∧
    test left (record true 14 0)=.ok (0,0,100) ∧
    test left (record true 14 20)=.error .rejected ∧
    test left (record true 14 20) (money 1 14 2 8 80) {amended with requested:=80}=.ok (0,0,80) ∧
    test constant silent (money 1 11 1 8 100)=.error .rejected ∧
    test constant silent (money 1 11 2 8 100)=.ok (0,0,100) := by
  repeat' first | apply And.intro | rfl

def security (a : Asset) (m : Aspect → Bool) :=
  run (main constant a) {amended with subject:=a}
    {Recourse.order with what:={Recourse.order.what with asset:=a}} Recourse.time silent m

theorem example175 :
    security (.shares 1) (fun _ => true)=.error .adapt ∧
    security (.shares 1) (· != .supply)=.error .adapt ∧
    security (.shares 1) (· != .interest)=.error .adapt ∧
    security (.money 1) (fun _ => false)=.ok (0,0,100) ∧
    test fixed silent Recourse.order {amended with subject:=.shares 1}=.error .otherSubject ∧
    test fixed silent {Recourse.order with what:={Recourse.order.what with beneficiary:=4}}
      =.error .notRecorded ∧
    (report (main (move 80)) amended Recourse.order Recourse.time silent (fun _ => false)).1
      =some Recourse.order ∧
    (report (main fixed) amended Recourse.order ⟨14,1⟩ silent (fun _ => false)).1=none := by
  repeat' first | apply And.intro | rfl
end Trial

end Dogma.Guarantee.Settlement
