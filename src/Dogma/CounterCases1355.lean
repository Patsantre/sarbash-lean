import Dogma.PublicReply
import Dogma.WarningTrials
import Dogma.MeansDate
import Dogma.SecondDemandTests
import Dogma.SecondaryPartTests
import Dogma.SecondaryPaperIndexTests
import Dogma.ReplyWritTests
import Dogma.PluralOneTests
import Dogma.LossFractionTests
import Dogma.LossRationalTests
import Dogma.NetQuestions
import Dogma.OffsetContextTests
import Dogma.OffsetHistoryTests
import Dogma.CounterCases1344

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 10000000

namespace Dogma.CounterCases.History
open Dogma.Offset.CounterCases
open Dogma.Offset.Register.Audit.Catalog

def balances (s es p) := Dogma.Offset.Register.Audit.Catalog.History.balances s p .either es (point 3) accounts

theorem replay37 :
    viewAt (reg 3 37) (insertion 3 37) 3 = blocked ∧
    balances (reg 3 37) (insertion 3 37) {} = exhausted37 ∧
    balances (reg 3 37) (history 3 37) {} = exhausted37 ∧
    balances (reg 3 37) (insertion 3 37) sentRule = exhausted37 ∧
    balances (reg 3 16) (insertion 3 16) {} = balances16 ∧
    (∀ answer : Bool, balances (supplemented answer 3 37) (insertion 3 37) {} = exhausted37 ∧
      balances (supplemented answer 3 16) (insertion 3 16) {} = balances16) := by
  repeat' first | apply And.intro | rfl | intro x; cases x

end Dogma.CounterCases.History




namespace Dogma.CounterCases.SecondCall
open Dogma.Secondary Dogma.Secondary.Triangle Dogma.Secondary.Correspondence
open Dogma.Secondary.Correspondence.Settlement
theorem afterCut {x w v h p es a xs q ok m k b}
    (run : Writ.oppose x w v h p es a xs q ok m=some (k,b)) :
    ∀ e∈xs, p.cut.earlier e.time=true ∧ e.time.earlier q.time=true := by
  obtain ⟨_,_,filed,_⟩ := (Writ.answer ..).mp run
  obtain ⟨_,_,_,_,_,_,_,_,_,steps⟩ := filed
  intro e he
  obtain ⟨_,_,left,right,_⟩ := steps e he
  exact ⟨left,right⟩

theorem notVisibleAfterFirst {x w v h p es a xs q ok m k b}
    (run : Writ.oppose x w v h p es a xs q ok m=some (k,b))
    (e : Writ.Step) (mem : e∈xs) (j : Warning.DeliveryRecord)
    (late : e.time.earlier j.time=true) : j∉(Notice.seen a p.cut).joins := by
  have before := Moment.trans (afterCut run e mem).1 late
  intro inside
  have through := (List.mem_filter.mp inside).2
  simp only [Moment.before_iff] at before
  simp only [Moment.through_iff] at through
  omega
end Dogma.CounterCases.SecondCall

namespace Dogma.CounterCases.Lost
open Dogma Dogma.Plural
open Dogma.Plural.ShareBack
open Dogma.Plural.External.Schedule
open Dogma.Plural.ShareBack.Fraction.Insolvent
open Dogma.Plural.Against.Timeline


theorem oneCreditorNecessary {d : Case} {c s : Moment}
    (h : Rational.Closed d c s) : d.origin.b.file.group.holders.others=[] := by
  have g := (Rational.clear _ _ _ h).2.2.1
  have a : Passive.Ready d.origin.b := g.1.2.1
  exact a.2.2.2.1

theorem noBridge {r : Expense.Request} {p : Person} {q : Ratio}
    (h : Expense.initial r p=some q) (d : Case) (same : d.origin.b.file=Expense.duty r)
    (c s : Moment) : ¬ Rational.Closed d c s := by
  intro k
  have singleHolder := oneCreditorNecessary k
  rw [same] at singleHolder
  have paid := ((Expense.eligible ..).mp h).1.1.1
  obtain ⟨x,m,y,n,diff⟩ := ((JointDuty.determined_iff ..).mp paid.2.1).2.1
  change x ∈ (Expense.duty r).group.holders.ids at m
  change y ∈ (Expense.duty r).group.holders.ids at n
  simp [Parties.Side.ids,singleHolder] at m n
  exact diff (m.trans n.symm)

theorem noNewLine {r : Expense.Request} {p : Person} {q : Ratio}
    (h : Expense.initial r p=some q) (d : Case) (same : d.origin.b.file=Expense.duty r)
    (c s : Moment) (j : Person) : Rational.check d c s j=none := by
  cases a : Rational.check d c s j with
  | none => rfl
  | some l => exact (noBridge h d same c s ((Rational.due ..).mp a).1.1).elim

end Dogma.CounterCases.Lost
