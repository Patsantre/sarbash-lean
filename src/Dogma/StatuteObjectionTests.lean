import Dogma.StatuteObjectionLaw
import Dogma.InterestShareTests
set_option maxHeartbeats 3600000
set_option autoImplicit false
namespace Dogma.Cession.InterestShare.Law
open Mail Defence

namespace Checks
open Dogma.Cession.Mail.Trials (inbox letter payAt)
open Dogma.Cession.InterestShare.Tests (pay)


def debt : Right := ⟨⟨7,17,21,.agreement,2,3,.doAct,.money 1,100⟩,
  .ordinary,⟨⟨3,0⟩,some 51,none⟩⟩
def mv : Move := ⟨11,17,7,2,3,6,⟨6,0⟩⟩
def notice := letter mv 3 7 0
def prior := payAt 27 3 20 1 0
def fileFor (n : Nat) : File :=
  ⟨debt, inbox [notice], [prior], mv, ⟨3,6,true,true,n⟩, {}, Votes.Trials.plain, []⟩
def f := fileFor 30
def ask : Query :=
  ⟨.basis,.interest,⟨3,⟨3,0⟩,some ⟨5,0⟩,true,true,true⟩,⟨4,0⟩,⟨4,0⟩,⟨4,0⟩,
    ⟨8,0⟩,⟨8,1⟩,true,none⟩
def sanction := {ask with kind:=.damagesInterest}
def cut : Right := {debt with b:={debt.b with units:=80}}
def parts : Share := ⟨{debt with b:={debt.b with units:=50}},
    {debt with b:={debt.b with units:=30,creditor:=6}},11,⟨6,0⟩⟩
def balance : Base := ⟨50,30,0,20⟩
def splitPair : Pair := ⟨50,30⟩
def allOld : Pair := ⟨80,0⟩
def neither : Pair := ⟨0,0⟩
def expected : Answer := ⟨parts,balance,balance,6,false,80,splitPair,splitPair,splitPair,splitPair⟩
def subrogation (n : Nat) : Basis := .expense (.surety debt.b 6)
  ⟨11,⟨29,17,mv.date,⟨7,6,3,.money 1,n⟩⟩,n⟩
def passByLaw (n : Nat) : Item Mail.Action :=
  ⟨mv.id,mv.deal,mv.date,.pass mv (subrogation n) true⟩
def byLaw (n : Nat) := [prior,passByLaw n]
def eventByLaw (n : Nat) : Event := ⟨mv,subrogation n,some mv.date⟩

def dossier (n : Nat) : Docket :=
  ⟨debt,inbox [notice],[prior],mv,debt.b,6,⟨11,⟨29,17,mv.date,⟨7,6,3,.money 1,n⟩⟩,n⟩,.yes,[]⟩

def paid := dossier 30
def outcome (d : Docket) (q := ask) := decideFor d {} q
def size (d : Docket) (q := ask) := (outcome d q).map Answer.objection

theorem statutoryPart :
    journal paid=byLaw 30 ∧
    review debt f.box ask.submitted (journal paid)=none ∧
    record (calendar paid) ≠ journal paid ∧
    title paid=some parts ∧
    outcome paid=some expected ∧ outcome paid sanction=some expected ∧
    InterestShare.evaluate f {} ask=some expected ∧
    InterestShare.evaluate (calendar paid) {} ask=none ∧
    size (dossier 80) = some ⟨0,80⟩ ∧
    size paid {ask with kind:=.principal}=some neither := by
  repeat' first | apply And.intro | rfl | decide

theorem witness :
    Opinion paid {} ask expected ∧
    (∀ a, Opinion paid {} ask a → a=expected) := by
  have e : decideFor paid {} ask=some expected := rfl
  exact ⟨(decideFor_iff ..).mp e,fun _ k => Option.some.inj (((decideFor_iff ..).mpr k).symm.trans e)⟩

def changed (e : Item Delivery) :=
  {paid with receipt:={paid.receipt with delivery:=e}}
def wire := paid.receipt.delivery
def later := {paid with later:=[pay 33 .sold 6 17 ⟨7,1⟩]}

theorem balanceAfter :
    outcome later=some {expected with now:=⟨50,13,0,37⟩} ∧
    size {paid with later:=[pay 29 .sold 6 17 ⟨7,1⟩]}=none ∧
    size paid {ask with available:=⟨7,1⟩}=some splitPair ∧
    size paid {ask with available:=⟨7,1⟩,mode:=.held}=some ⟨50,0⟩ ∧
    size paid {ask with barrier:={ask.barrier with ready:=false}}=some neither := by
  repeat' first | apply And.intro | rfl

theorem wrong :
    size (dossier 0)=none ∧ size (dossier 81)=none ∧
    size {paid with allowed:=.unknown}=none ∧
    size {paid with person:=8}=none ∧
    size {paid with security:={debt.b with creditor:=8}}=none ∧
    size (changed {wire with uid:=27})=none ∧
    size (changed {wire with uid:=11})=none ∧
    size (changed {wire with deal:=18})=none ∧
    size (changed {wire with time:=⟨6,1⟩})=none ∧
    size (changed {wire with what:={wire.what with units:=31}})=none ∧
    size (changed {wire with what:={wire.what with giver:=2}})=none ∧
    size (changed {wire with what:={wire.what with recipient:=4}})=none := by
  repeat' first | apply And.intro | rfl

end Checks
end Dogma.Cession.InterestShare.Law
