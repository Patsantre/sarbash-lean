import Dogma.OffsetRecourse
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Plural.Against.Timeline.Tests
open Passive ShareBack
open Against.Trials (work)
def distribute (es : List Step) (s : Speaker := .borrower)
    (expense : Evidence := .yes) (u : Terms := .ordinary) :=
  redistribution (query (work 1200 s) es) expense u

theorem ifPaid :
    distribute []=some (.costs [(11,400),(12,400)]) ∧ distribute [] .lender=distribute [] ∧
    distribute [loan 2 400]=distribute [] ∧
    distribute [loan 2 400 11]=some .outsideSingle ∧
    distribute [fee 2 400]=some .outsideSingle ∧
    distribute [fee 2 400,loan 4 400]=some .outsideSingle ∧
    distribute ShareBack.Trials.paid=none ∧
    distribute [] .borrower .unknown=some .missing ∧
    distribute [] .lender .no=some .otherExpense ∧
    distribute [] .lender .yes .unknown=some .termsUnknown ∧
    distribute [] .borrower .yes ShareBack.Trials.next=some (.costs [(11,310),(12,290)]) ∧
    distribute [] .borrower .yes (ShareBack.Trials.contract (.personal ShareBack.Trials.basket))=
      some (.duties ShareBack.Trials.basket) ∧
    redistribution (query (motion none)) .yes .ordinary=none := by
  repeat' first | apply And.intro | rfl

def closure : Later.End :=
  ⟨12,⟨3,4⟩,.yes,51,⟨51,12,⟨3,6⟩,.liquidation,.yes,⟨3,7⟩,.unknown⟩,.yes,.yes,.yes⟩
def contributionBy (i p n : Nat) : Step :=
  {ShareBack.Pair.wire (i+20) p 10 n with time:=⟨3,i⟩}
def press (es : List Step) (s := Speaker.borrower) (d := closure) :=
  (Later.collect (query (work 1200 s) es ⟨3,8⟩) .yes d ⟨3,8⟩ 11).map fun l =>
    (l.gone.extinguished,l.whole.integer,(Fraction.Insolvent.openPart l).integer)

theorem risk :
    press []=some (400,some 600,some 600) ∧ press [] .lender=press [] ∧
    press [loan 2 400]=press [] ∧ press [loan 2 400 11]=none ∧
    press [fee 2 400]=none ∧ press [fee 2 400,loan 4 400]=none ∧
    press [contributionBy 5 11 100]=some (400,some 600,some 500) ∧
    press [contributionBy 7 11 100]=press [contributionBy 5 11 100] ∧
    press [contributionBy 5 12 100,contributionBy 7 11 100]=some (300,some 550,some 450) ∧
    press [contributionBy 6 12 100]=none ∧
    press [] .borrower {closure with noOtherTerms:=.unknown}=none ∧
    press [] .borrower {closure with closing:={closure.closing with kind:=.starting}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.Timeline.Tests
