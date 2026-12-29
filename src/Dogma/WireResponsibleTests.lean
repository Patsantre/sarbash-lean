import Dogma.WireResponsible
import Dogma.WireAttributionTests
set_option autoImplicit false
set_option maxHeartbeats 8100000
set_option maxRecDepth 24000
namespace Dogma.Cession.Policy.ClaimByWire.Coherent.Responsible.Tests
open Insurance Insurance.Batch Insurance.Batch.Payee
open ClaimByWire.Tests (q91 all74 agreement day5 day6 day8 note6 note8 deny8 open8 y43 d31)
open Coherent.Tests (deal rule ledger legal underLaw)

def byOther (x : Facts) :=
  {x with file:={x.file with event:={x.file.event with what:={x.file.event.what with actor:=15}}}}
def work := byOther ledger
def statute := byOther legal
def proof (x : Facts) : FindingOfDebt := ⟨x.file.event,x.file.proof.against,day6,.yes⟩
def doc := proof work
def grant := answers .joint work deal
def conditional (ns : List Finding) (t := day8) :=
  answers .joint {work with notes:=ns,asOf:=t} deal doc
def rejected := {deny8 with onEntry:=351}
def elsewhere := {rejected with wire:={rejected.wire with uid:=751}}

theorem party :
    work.file.event.what.actor=15 ∧ work.file.proof.against.debtor=14 ∧
    all74.insurer.b.debtor=14 ∧ all74.original.b.debtor=14 ∧
    all74.insurer.b.units=74 ∧ all74.original.b.units=26 ∧
    values .joint work deal=[] ∧ grant doc=[all74] ∧
    answers .joint statute rule (proof statute)=[underLaw] ∧
    answers .joint work rule doc=[] ∧ answers .joint statute deal (proof statute)=[] ∧
    answers .joint work (.previous .injury) doc=[] := by
  repeat' first | apply And.intro | rfl

theorem independent :
    grant (proof ledger)=[] ∧ grant {doc with liable:=.unknown}=[] ∧
    grant {doc with liable:=.conflict}=[] ∧
    grant {doc with known:=⟨8,2⟩}=[] ∧ grant {doc with known:=⟨8,1⟩}=[all74] ∧
    grant {doc with against:={agreement with debtor:=15}}=[] ∧
    grant {doc with against:={agreement with source:=92}}=[] ∧
    grant {doc with event:={doc.event with uid:=63}}=[] ∧
    answers .joint {work with file:={work.file with proof:={work.file.proof with
      responsible:=.no}}} deal doc=[] := by
  repeat' first | apply And.intro | rfl

theorem receiptLink :
    y43.receipt.uid=750 ∧ y43.uid=350 ∧
    values .joint {ledger with notes:=[note6,rejected]} deal=[all74] ∧
    conditional [note6,rejected] ⟨8,0⟩=[all74] ∧ conditional [note6,rejected]=[] ∧
    conditional [note6,elsewhere]=[all74] ∧ conditional [note6,deny8]=[] ∧
    conditional [note6,open8]=[all74] ∧ conditional [open8]=[] ∧
    conditional [note6,{note8 with wire:=elsewhere.wire}]=[] ∧
    conditional [note6,{open8 with beneficiary:=38}]=[] := by
  repeat' first | apply And.intro | rfl

def transition := {work with file:={work.file with
  disbursements:=[d31,{y43 with known:=⟨8,2⟩}]}}
def evidenceAt (t : Moment) := (answers .joint {transition with asOf:=t} deal doc).map
  fun r => (r.insurer.b.units,r.original.b.units,r.received,r.proved,r.supported.credited)
theorem receiptClock :
    evidenceAt ⟨8,1⟩=[(74,26,74,31,31)] ∧ evidenceAt ⟨8,2⟩=[(74,26,74,74,74)] := by
  exact ⟨rfl,rfl⟩
end Dogma.Cession.Policy.ClaimByWire.Coherent.Responsible.Tests
