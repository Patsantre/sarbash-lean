import Dogma.NoticeAwareness
import Dogma.ChoiceEvidenceTests
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 26000
namespace Dogma.RefundDoubt.NoticeLog.Tests
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Inbox.Bases.SecondLook.Trials (pay build demand packet askQ msg debit)
open Inbox.Bases.Separate.Trials (modifyOwn)

def raw (told : Option Bool := none) (knows : Option Bool := some false) :=
  modifyOwn none (build [pay 10 2 1 109,pay 20 4 1 39,pay 25 4 1 61,pay 40 2 4 17]
    [debit 40] [demand 39] (told:=told) (knows:=knows))

def q := IndependentFacts.Probe.parts .literal
def s := packet []
def first := pay 20 4 1 39
def next := pay 25 4 1 61
def paid (told : Option Bool := none) (knows : Option Bool := some false) :=
  RefundDoubt.insert (raw told knows) q ⟨3,pay 15 1 2 9,.yes⟩
def unknown9 (n := 9) : Option Gap := some ⟨3,pay 15 1 2 n,.unknown⟩
def free : Position := ⟨25,61,none,0,61,true,true⟩
def used : Position := ⟨20,39,some .repeatRegress,17,22,false,true⟩
def old (i : Request) := IndependentFacts.check .separate i s q none 25
def now (i : Request) (j := 25) (letters := s) :=
  check .separate i letters q none j

theorem early9paid17 :
    old (paid none) = none ∧ old (paid (some false)) = some free ∧
    now (paid none) 20 = some used ∧ now (paid none) = some free := by
  repeat' first | apply And.intro | rfl

theorem openNine :
    check .separate (raw none) s q (unknown9 9) 25 = some free ∧
    check .separate (raw none) s q (unknown9 10) 25 = none := by
  repeat' first | apply And.intro | rfl

def incomplete := {s with delivered:=⟨.yes,.unknown⟩}
def middle := packet [msg 13 24]
def tied := packet [msg 13 25]
def wrong := packet [msg 13 24 (addressee:=7)]
def firstSeen (p : Packet) (e : Life.Event) :=
  notice (complete (paid none) p q) e

def byAwareness := IndependentFacts.Probe.parts .unaware




theorem firstOrSecond :
    s.outcome .delivery = .missed ∧ middle.outcome .delivery = .missed ∧
    (firstSeen middle first).notifiedBefore = some false ∧
    (firstSeen middle next).notifiedBefore = some true ∧
    (firstSeen s next).notifiedBefore = some false ∧
    (complete (paid none) middle q).input.evidence.status first .repeatRegress = .supported ∧
    (complete (paid none) middle q).input.evidence.status next .repeatRegress = .excluded ∧
    now (paid none) 25 middle = some free ∧
    check .separate (paid none) middle byAwareness none 20 = some used ∧
    check .separate (paid none) middle byAwareness none 25 = some ⟨25,61,none,0,61,true,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem stops :
    now (paid none) 25 incomplete = none ∧
    now (paid (some true)) = none ∧ now (paid (some false)) 25 middle = none ∧
    now (paid none) 25 tied = none ∧ now (paid none) 25 wrong = none ∧
    now (paid none none) = none ∧
    (firstSeen middle first).knewOtherwise = some false ∧
    (notice (complete (paid none none) s q) next).knewOtherwise = none := by
  repeat' first | apply And.intro | rfl

end Dogma.RefundDoubt.NoticeLog.Tests
