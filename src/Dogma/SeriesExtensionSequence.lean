import Dogma.SeriesExtensionTrials
import Dogma.SeriesExtensionDocuments
set_option autoImplicit false
set_option maxHeartbeats 36000000
namespace Dogma.Repeat.Slice.Resolution.Next.Check
open Life Life.Ledger Revision Integrated Common Series Series.Dates

set_option maxRecDepth 56000

def claimAt (n : Nat) (day := 1) (key := 110) :=
  let w := one 2 none .repeatRegress
  let src := w.atDays.source
  let paper : Document := ⟨key,⟨4,day,7,4,2,n⟩⟩
  {w with atDays:={w.atDays with source:={src with documents:=[paper]}}}

def afterPaid (day := 1) :=
  let w := appended (two false .repeatRegress) ⟨1,[cash 6 4 .repeatRegress]⟩
  let src := w.atDays.source
  let payment : DerivedReturn.Payout := ⟨8,17,day,8,4,6,1,2,1⟩
  {w with atDays:={w.atDays with source:={src with payouts:=[payment]}}}

def extra (order : Nat) (day := 1) : Batch := ⟨day,[{regres with order:=order}]⟩

def lastPart (order : Nat) (day := 1) : Batch :=
  ⟨day,[{cash 7 5 .repeatRegress with order:=order}]⟩

def auditAt (q : Resolution.Request) :=
  (Integrated.evaluate q.atDays.source strict).toOption.map fun z =>
    (z.history.map Event.id,z.documents.map fun d => (d.key,d.row.spent,d.row.available))

def paperCheck (n ord : Nat) :=
  let w := claimAt n
  let b := extra ord
  (step w b,auditAt (appended w b))

def paymentCheck (ord : Nat) :=
  let w := afterPaid 1
  let b := lastPart ord
  (step w b,auditAt (appended w b))

theorem documentsStay :
    auditAt (claimAt 1)=some ([1,2,3,4],[(110,0,some 2)]) ∧
    paperCheck 1 5=(.bad,some ([1,2,3,4,5],[(110,1,some 1)])) ∧
    paperCheck 1 7=(.bad,none) ∧
    paperCheck 1 8=(.yes 1,some ([1,2,3,4,5],[(110,0,some 2)])) ∧
    paperCheck 2 5=(.bad,none) ∧ paperCheck 2 7=(.bad,none) ∧
    paperCheck 2 8=(.yes 1,some ([1,2,3,4,5],[(110,0,some 2)])) ∧
    step (claimAt 1 1 5) (extra 8)=.yes 1 ∧
    step (claimAt 1 1) (extra 5 3)=.yes 1 ∧ step (claimAt 1 2) (extra 8 3)=.bad :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem returnsStay :
    auditAt (afterPaid 1)=some ([1,2,3,4,5,6,8],[]) ∧
    paymentCheck 7=(.bad,some ([1,2,3,4,5,6,7,8],[])) ∧
    paymentCheck 8=(.bad,none) ∧
    paymentCheck 9=(.yes 1,some ([1,2,3,4,5,6,8,7],[])) ∧
    step (afterPaid 2) (lastPart 9 3)=.bad ∧
    step (afterPaid 1) (lastPart 9 3)=.yes 1 ∧
    step (afterPaid 1) ⟨1,[{cash 8 5 .repeatRegress with order:=9}]⟩=.bad :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Repeat.Slice.Resolution.Next.Check
