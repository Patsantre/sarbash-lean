import Dogma.SingleWindow
import Dogma.GuaranteeCopyTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace Dogma.Guarantee.BankLeaves.Single.Trials
open Certificate (Paper Attestation)
open Obligations.IndependentGuarantee (Start Expiry)
open Obligations.IndependentGuarantee.Commencement (Entry)
def base : Paper :=
  ⟨{bankDoc with id:=51,guarantor:=some 1,beneficiary:=some 3,writing:=⟨.paper,true,some 1⟩,quantity:=some (.fixed 100)},none⟩
def credit := {base with text:={base.text with issuerKind:=.otherCreditInstitution}}
def firm := {base with text:={base.text with issuerKind:=.commercialOrganization}}
def cert (p : Paper) : Attestation := ⟨p,1,.pact 1 3,true⟩
def send : Entry Key Person := ⟨51,1,7,⟨4,2⟩,.dispatched,true⟩
def acceptance : Entry Key Person := ⟨51,3,1,⟨5,3⟩,.acceptanceDelivered true,true⟩
def act (d : Paper) : Act := ⟨⟨1,2⟩,send,[7],[d],[cert d],.yes,.yes⟩
def cut : Moment := ⟨4,2⟩
def regular : Setting := ⟨none,none,.unknown,.unknown,.yes,.yes,none⟩
def data (xs : List (Entry Key Person)) : Act.TimeData :=
  ⟨{sentOn:=none,observed:=silent},xs,22,fun _ _ => true⟩
def closed := data []
def mark (n i : Nat) := {closed with facts:={closed.facts with handedToPrincipal:=some ⟨n,i⟩}}
def money (d : Paper) : Option (Paper × Intake.Duration.Reply) :=
  some (d,.measured (.nominal 100))
def timed (s : Start Key) : Paper :=
  {base with text:={base.text with validity:=some ⟨s,.daysFromStart 2 (by decide)⟩}}
def short := timed .dispatch
def usual (x : Act) (c := closed) (t := cut) := report .whole x .appointed t c
def primaryView (x : Act) (c := closed) (t := cut) := report .primaryOnly x .appointed t c

theorem bankKind :
    (act credit).conclude .appointed cut regular=none ∧
    conclude (act base) .appointed cut regular=some ⟨[1],base,some 3⟩ ∧
    conclude (act credit) .appointed cut regular=some ⟨[1],credit,some 3⟩ ∧
    conclude (act credit) .appointed cut {regular with assent:=.no}=some ⟨[1],credit,some 3⟩ ∧
    conclude (act firm) .appointed cut regular=none ∧
    usual (act credit)=money credit ∧ usual (act firm)=money firm := by
  repeat' first | apply And.intro | rfl

theorem split :
    (act short).rely .appointed cut (mark 1 1)=some (short,.measured .outside) ∧
    usual (act short) closed ⟨4,1⟩=none ∧ usual (act short)=money short ∧
    usual (act short) (mark 1 1)=none ∧ primaryView (act short) (mark 1 1)=money short ∧
    primaryView (act short) (mark 1 1) ⟨6,3⟩=money short ∧
    primaryView (act short) (mark 1 1) ⟨7,0⟩=some (short,.measured .outside) ∧
    usual (act short) (mark 4 2)=none ∧
    usual (act short) {closed with untilDay:=3}=none := by
  repeat' first | apply And.intro | rfl

def toPrincipal := {act short with step:={send with recipient:=2,action:=.handedOver}}
def fake : Entry Key Person := ⟨51,1,3,⟨1,1⟩,.received,true⟩
def agree := timed .writtenAcceptance
theorem control :
    usual toPrincipal (mark 4 2)=money short ∧ usual toPrincipal (mark 4 1)=none ∧
    usual (act short) (data [fake])=none ∧ primaryView (act short) (data [fake])=none ∧
    usual (act short) (data [send])=none ∧
    usual (act short) {closed with facts:={closed.facts with sentOn:=some 1}}=none ∧
    usual (act agree) (data [acceptance]) ⟨5,2⟩≠money agree ∧
    usual (act agree) (data [acceptance]) ⟨5,3⟩=money agree ∧
    usual (act (timed (.dated 6))) closed ⟨6,0⟩=money (timed (.dated 6)) := by
  repeat' first | apply And.intro | rfl | (intro h; cases h)

end Dogma.Guarantee.BankLeaves.Single.Trials
