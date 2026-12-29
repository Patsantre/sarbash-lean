import Dogma.LossRationalOffset
import Dogma.OffsetExpenseTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
namespace Dogma.Plural.ShareBack.Fraction.Insolvent.Rational.Tests
open Trial (book endAt)
open Pair (wire)
open ShareBack.Trials (charge contract)
open Against.Timeline
open Against.Timeline.Tests (query closure contributionBy)

def sample (n : Nat) (xs : List Passive.Step := []) (u : Terms := .ordinary) : Case :=
  let d := book []
  {d with origin:={d.origin with b:=charge n 0,terms:=u,steps:=wire 1 10 20 n::xs}}

def amounts (o : Outcome) := (o.gone,o.whole,remains o,o.parts.extra)
def view (d : Case) (p:=11) (c:=endAt) (s:=endAt) :=
  (check d c s p).map amounts
def seven := sample 7
def sevenOne := sample 7 [wire 4 12 10 1,wire 5 11 10 2]
def after6 (t : Moment) := sample 6 [] (contract (.price [(10,600),(11,300),(12,300)]) t)

theorem initialRisk :
    Trial.many (.money 1) 7 [11,12] 0=none ∧ net seven endAt endAt 11=none ∧
    view seven=some (⟨7,3⟩,⟨7,2⟩,⟨7,2⟩,0) ∧
    view (sample 7 [wire 4 12 10 0])=view seven ∧
    view seven 10=none ∧ view seven 12=none ∧ view seven 13=none ∧
    view sevenOne=some (⟨4,3⟩,⟨6,2⟩,⟨2,2⟩,0) ∧
    view (sample 7 [wire 4 12 10 3])=none ∧
    view (sample 7 [wire 4 11 10 3])=none ∧
    view (sample 7 [wire 7 11 10 3])=some (⟨7,3⟩,⟨7,2⟩,⟨1,2⟩,0) ∧
    view (sample 7 [wire 7 11 10 4])=some (⟨7,3⟩,⟨7,2⟩,⟨0,2⟩,1) ∧
    view (sample 7 [wire 6 12 10 1])=none ∧
    view (sample 7 [wire 4 12 11 1])=view seven ∧
    view (sample 7 [wire 4 12 10 1,wire 4 12 10 1])=none := by
  repeat' first | apply And.intro | rfl

theorem clock :
    view seven 11 ⟨2,5⟩=none ∧ view seven 11 ⟨2,6⟩ ⟨2,6⟩=none ∧
    view seven 11 ⟨2,6⟩ ⟨2,7⟩=view seven ∧
    view {seven with registry:=18}=none ∧ view {seven with bankruptcy:=.unknown}=none ∧
    view {seven with fullLedger:=.unknown}=none ∧ view {seven with noOtherTerms:=.unknown}=none ∧
    view {seven with noSpecial:=.no}=none ∧ view (sample 7 [] .unknown)=none ∧
    net (after6 ⟨9,0⟩) endAt endAt 11=none ∧
    view (after6 ⟨9,0⟩)=some (⟨6,3⟩,⟨6,2⟩,⟨6,2⟩,0) ∧
    view (after6 ⟨2,9⟩)=view (sample 6) ∧ view (after6 ⟨2,8⟩)=none ∧
    view (after6 ⟨2,3⟩)=none ∧
    view (sample 6 [wire 4 12 10 2])=some (⟨0,3⟩,⟨4,2⟩,⟨4,2⟩,0) := by
  repeat' first | apply And.intro | rfl

def submission (n : Nat) (xs : List Passive.Step := []) (speaker:=Against.Speaker.borrower) :=
  let q := query (Against.Trials.claim (charge n 0) n (some Against.Trials.cut) speaker) xs ⟨3,8⟩
  {q with work:={q.work with agreedPrice:=n}}
def paidByOffset (q : Inquiry) (own:=Evidence.yes) :=
  (Later.after q own closure ⟨3,8⟩ 11).map amounts

theorem offset :
    Later.collect (submission 7) .yes closure ⟨3,8⟩ 11=none ∧
    paidByOffset (submission 7)=view seven ∧
    paidByOffset (submission 7 [] .lender)=view seven ∧
    paidByOffset (submission 7 [contributionBy 5 12 1, contributionBy 7 11 2])=view sevenOne ∧
    paidByOffset (submission 7 [contributionBy 6 12 1])=none ∧
    paidByOffset (submission 7) .unknown=none ∧
    paidByOffset (submission 7 [Against.Timeline.Tests.loan 2 1 11])=none ∧
    paidByOffset (submission 7 [Against.Timeline.Tests.loan 2 1 10])=view seven ∧
    paidByOffset {submission 7 with work:={Against.Trials.hired with agreedPrice:=7, accepted:=.unknown}}=none ∧
    paidByOffset (submission 1200)=view (book []) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Fraction.Insolvent.Rational.Tests
