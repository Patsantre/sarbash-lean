import Dogma.EstateResidualTests
import Dogma.EstateEvidenceTrials
import Dogma.PromiseCreditTests
import Dogma.OriginationNoticeTests
import Dogma.RankLocalTests
import Dogma.OffsetMatureTests



set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

namespace Dogma.CounterCases
open Dogma.Personal

namespace B1182
open Transfer Transfer.Heirs Transfer.Heirs.Residual
open Transfer.Heirs.Tests (x c file)
open Transfer.Heirs.Residual.Tests (request first small collect)
open Transfer.Single.Tests (atStart atEnd rates cash)
def used := {c with spent:=1,guaranty:={c.guaranty with covers:=Volume.debt}}
def previousSpend (n : Nat) :=
  (Residual.payment used x rates atStart atEnd (cash n) small []).map fun y =>
    (y.2.held,y.2.successor.units,y.1.excessP)

theorem unmatchedSpend :
    used.guaranty.scope=.specified 7 ∧ used.spent=1 ∧
    Heirs.openCase used x atStart small=none ∧
    request small [] 50 used=some 50 ∧
    request small [] 49 used=none ∧
    previousSpend 49=some (1,49,0) ∧ previousSpend 50=some (0,50,0) ∧
    50 < used.spent + 50 := by
  repeat' first | apply And.intro | rfl | decide

end B1182
namespace Common
open Papers.Listing.Bundle.Tests (c j prior)
def cover (limit : Nat) : Transfer.SuretyOutcome.Cover :=
  {c with i:={c.i with totalPaymentLimit:=some limit}}
def pact (limit : Nat) : Promise.Cover :=
  ⟨(cover limit).i,.series true true,[],[],⟨1,0⟩,0⟩
def bill : Promise.DebtBalance :=
  ⟨⟨c.original,j.birth,some ⟨1,1⟩⟩,c.original,1,c.original.units-volume c.original ⟨2,0⟩ j.previous,.principal⟩
def pack : Routes.Choice.Packet := ⟨bill,⟨1,1⟩,⟨2,0⟩,none,none⟩
def real (n : Nat) :=
  {j.actual with what:={j.actual.what with forKey:=c.i.id,units:=n}}
def paid (n : Nat) := {j with actual:={j.actual with what:={j.actual.what with units:=n}}}
def issued := Routes.Choice.Settled.Credit.contractCase
  (pact 40) pack .uncovered .no c.terms j.cut (real 41)
def ledger := Transfer.SuretyOutcome.fund (cover 40) (paid 41).actual bill.due
def attributed := {ledger with paid:=Transfer.Single.record bill (real 41) 40}
def title := Papers.convey .literal attributed (Transfer.SuretyOutcome.items bill.due)
  ⟨40,0,0,0,0⟩ [] j.cut
theorem retained :
    ledger.paid.attributed=41 ∧ attributed.paid.attributed=40 ∧
    ledger.paid.delivery=attributed.paid.delivery ∧
    (title.map (fun z => (z.successor,z.held)))=some (Alert.Against.called,59) ∧
    (issued.bind List.head?).bind (fun x => x.effect.map (fun y => y.title))=title ∧
    Transfer.SuretyOutcome.joint (cover 40) (paid 41)=none := by
  repeat' first | apply And.intro | rfl
end Common
namespace B1215
open Papers.Listing Papers.Listing.Bundle
open Papers.Listing.Tests (first second all)
open Papers.Listing.Bundle.Tests (ask box packet left right j c prior)
open Transfer.SuretyOutcome
theorem originalVsNet :
    (dossier {Papers.Listing.Bundle.Tests.net with payment:=Common.attributed}
      .quotation all []).map (fun x => (x.1.held,x.1.successor.units,x.2))=
        some (59,40,.openFacts) ∧
    ask [] .quotation all (Common.paid 41) (Common.cover 40)=none := by
  exact ⟨rfl,rfl⟩
end B1215
namespace B1224b
open Alert Alert.Arrangement Alert.Arrangement.Source
open Alert.Arrangement.Source.Tests (quiet heard later protest priorDay)
open Alert.Against (called lack)
open Papers.Listing.Bundle.Tests (j c prior)

def early := {j with previous:=[priorDay]}
def claim (n : Nat) := {quiet with p:={quiet.p with amount:=n}}
def oldNet := Papers.Listing.Bundle.account c early (Papers.Listing.Bundle.unpaid c early)
def oldMode (f : Alert.File) :=
  oppose .objection .claim .each f lack oldNet.payment oldNet.claim oldNet.paid
    oldNet.reading oldNet.clauses called oldNet.cut

theorem excessive :
    Omission.Absent (claim 100) ∧
    (Transfer.SuretyOutcome.joint c early).map (fun z => (z.held,z.successor))=some (59,called) ∧
    ceiling c early.previous (claim 100)=99 ∧
    protest (claim 99) lack called early=some false ∧
    protest (claim 100) lack called early=none ∧
    oldMode (claim 100)=none ∧
    protest (claim 100) lack called j=some false := by
  refine ⟨by simp [Omission.Absent,claim,quiet,Against.book,atPayment],?_⟩
  repeat' first | apply And.intro | rfl

end B1224b
namespace B1229
open Alert Alert.Arrangement Alert.Arrangement.Source
open Alert.Arrangement.Source.Tests (quiet heard joined sent beforePay later priorDay)
open Alert.Against (called lack)
open Papers.Listing.Bundle.Tests (j c prior)
def letterOnly := {heard with p:={heard.p with suit:=none}}
def demand (n : Nat) := {letterOnly with p:={letterOnly.p with amount:=n},stop:=⟨1,4⟩}
def validNotice (n : Nat) :=
  let f := demand n
  notice .claim (atPayment f).p f.stop f.letters f.joined
def laterReceipt := {priorDay with time:=⟨1,2⟩}

theorem overclaim :
    validNotice 100=true ∧ validNotice 99=true ∧
    ceiling c [priorDay] (demand 100)=99 ∧
    beforePay (demand 99) ⟨1,4⟩ [priorDay]=some ([1],[1],[]) ∧
    beforePay (demand 100) ⟨1,4⟩ [priorDay]=none ∧
    beforePay (demand 100) ⟨1,4⟩ [laterReceipt]=some ([1],[1],[]) ∧
    beforePay (demand 100) ⟨1,4⟩ [{priorDay with time:=heard.p.called}]=none ∧
    beforePay (demand 100) ⟨1,4⟩ []=some ([1],[1],[]) := by
  repeat' first | apply And.intro | rfl
end B1229
end Dogma.CounterCases

namespace Dogma.Rank.Local.CounterCases
open Series (Entry Measure Report)
open Series.Banks (deposit transfer)
open Local.Tests (eight signs title8)


def equal10 : Pact :=
  {eight with senior := {eight.senior with units := 10},
              junior := {eight.junior with units := 10}, terms := .priority 10}
def check44 (c : Pact) (xs : List Row) (pos := 9)
    (a : Option (Item Pursuit) := none) (v := Measure.account) :=
  run v c (signs c) xs ⟨5,pos⟩ a
def via4 : Row := ⟨deposit 42 3 4,true⟩
def seniorCash (id k n : Nat) : Item Delivery := ⟨id,3,⟨5,k⟩,⟨8,10,20,.money 1,n⟩⟩
def direct44 (id k n : Nat) (got := true) : Row := ⟨⟨seniorCash id k n,none⟩,got⟩

def prev8 := seniorCash 45 1 8
def combined44 := [prev8,via4.entry.cash]
theorem prior44 :
    Trace.ordered combined44 = true ∧
    Dogma.balance equal10.senior ⟨5,3⟩ combined44 = ⟨8,2,0⟩ ∧
    Dogma.balance equal10.junior ⟨5,3⟩ combined44 = ⟨4,6,0⟩ ∧
    check44 equal10 [direct44 45 1 8,via4] = none ∧
    transferRequired equal10 via4.entry.cash = true  := by
  repeat' first | apply And.intro | rfl
end Dogma.Rank.Local.CounterCases

namespace Dogma.Offset.CounterCases
open Dogma Dogma.Offset Dogma.Offset.Register Dogma.Offset.Register.Audit
open Dogma.Offset.Register.Audit.Catalog
open Trial (debt act source lot received answered several)

def point (n : Nat) : Moment := ⟨5,n⟩
def deadline (n : Nat) := Term.on (point n)
def accounts := [(201,7),(202,7)]
def viewAt (s : Source) (es : List Event) (i : Nat) (p : Policy := {}) :=
  Maturity.balances s p .either es (point i) accounts
def sentRule : Policy := {law:={checkAt:=.sent}}
def left43 := {Trial.a with term:=deadline 2}
def right37 (n : Nat) := {Trial.b with term:=deadline n}
def earlier (n : Nat) := act left43 (right37 n) 11 32
def post (f : Hearing.File) (n : Nat) :=
  {f with d:={f.d with notice:={f.d.notice with time:=point n}}}
def fresh (n : Nat) (amount := 16) := post (act left43 (right37 n) amount 33) n
def reg (n : Nat) (amount := 16) :=
  {several (earlier n) (fresh n amount) with entries:=(Trial.papersFor (earlier n)).entries}
def history (n : Nat) (amount := 16) :=
  [received (earlier n) 45 1,received (fresh n amount) 47 n 133]
def again (n : Nat) := [received (earlier n) 45 1,received (earlier n) 46 2]
def balances16 := answered (0,16,27) (0,16,21)
def insertion (n : Nat) (amount := 16) := again n ++ [received (fresh n amount) 47 n 133]
def supplemented (yes : Bool) (n : Nat) (amount := 16) :=
  several (toggle (earlier n) yes) (toggle (fresh n amount) yes)
def exhausted37 := answered (0,37,6) (0,37,0)
def blocked : Except Fault (List Report) := .error (.earlyData [46])

theorem repeatBlocksFresh :
    Maturity.Checked (reg 3 37) (insertion 3 37) (point 3) ∧
    viewAt (reg 3 37) (history 3 37) 3 = exhausted37 ∧
    viewAt (reg 3 37) (insertion 3 37) 3 = blocked ∧
    viewAt (reg 3 37) (insertion 3 37) 3 sentRule = exhausted37 ∧
    viewAt (reg 3) (history 3) 3 = balances16 ∧
    viewAt (reg 3) (insertion 3) 3 = blocked ∧
    viewAt (reg 3) (insertion 3) 1 = Trial.no ∧
    viewAt (reg 3) (insertion 3) 2 = blocked ∧
    (∀ yes : Bool, viewAt (supplemented yes 3 37) (insertion 3 37) 3 = exhausted37 ∧
      viewAt (supplemented yes 3) (insertion 3) 3 = balances16) := by
  unfold Maturity.Checked
  repeat' first | apply And.intro | rfl | intro x; cases x
end Dogma.Offset.CounterCases
