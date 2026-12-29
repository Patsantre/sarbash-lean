import Dogma.WireAttributionLaw
import Dogma.ClaimByWireTests
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 22000
namespace Dogma.Cession.Policy.ClaimByWire.Coherent.Tests
open Insurance Insurance.Batch Insurance.Batch.Payee
open ClaimByWire.Tests (q91 all74 agreement day5 day6 day8 note6 note8 deny8 open8 y43 d31)
def demand := {agreement with basis:=.statute}
def ledger := facts q91
def legal := {ledger with file:={ledger.file with proof:={ledger.file.proof with against:=demand}}}
def rule := Origin.legal 91 62
def deal := Origin.previous q91.title
def underLaw := {all74 with
  original:={all74.original with b:={all74.original.b with basis:=.statute}},
  insurer:={all74.insurer with b:={all74.insurer.b with basis:=.statute}}}
def dated (v : Standard) (ns : List Finding) (t := day8) :=
  values v {ledger with notes:=ns,asOf:=t} deal

theorem grounds :
    values .each ledger deal=[all74] ∧ values .joint ledger deal=[all74] ∧
    values .joint legal deal=[] ∧ values .joint ledger rule=[] ∧
    values .each legal rule=[underLaw] ∧ values .joint legal rule=[underLaw] ∧
    values .joint legal (.legal 92 62)=[] ∧ values .joint legal (.legal 91 61)=[] ∧
    values .joint {legal with file:={legal.file with disbursements:=[d31,y43,y43]}} rule=[] ∧
    values .joint {legal with file:={legal.file with proof:={legal.file.proof with
      against:={demand with debtor:=15}}}} rule=[] := by
  repeat' first | apply And.intro | rfl

theorem notes :
    dated .each [note6,open8]=[] ∧ dated .joint [note6,open8]=[all74] ∧
    dated .joint [open8,note6]=[all74] ∧ dated .joint [note6,note6]=[all74] ∧
    dated .joint [open8]=[] ∧ dated .joint []=[] ∧
    dated .joint [note6,deny8]=[] ∧ dated .joint [note6,deny8] ⟨8,0⟩=[all74] ∧
    dated .joint [note6,{open8 with beneficiary:=14}]=[] ∧
    dated .joint [note6,{open8 with wire:={y43.receipt with time:=day6}}]=[] ∧
    dated .joint [note6,open8] day5=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Policy.ClaimByWire.Coherent.Tests
