import Dogma.PromiseChoice
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace Dogma.Personal.Routes.Choice.Tests
open Promise.PublicPrice (file)
open Secondary (Call Answer)
open Secondary.Trials (last cut)
def call : Call := ⟨3,11,⟨3,2⟩,⟨0,1,7,70,some last⟩⟩
def answer : Answer := ⟨5,11,⟨4,1⟩,⟨3,0,1,30,some last⟩⟩
def ask (n : Nat) (t := cut) : Packet :=
  ⟨bill purchase file,⟨3,1⟩,t,some ⟨call,some answer⟩,some ⟨3,t,70,⟨n,0,0⟩⟩⟩
def go (e : Evidence) (q := ask 10) (v := Secondary.Means.Reading.uncovered) (o := purchase) :=
  legal o 41 q v e

theorem public :
    go .no=some [(.regular,some 70)] ∧
    go .yes=some [(.statute,some 20)] ∧
    go .unknown=some [(.regular,some 70),(.statute,some 20)] ∧ go .conflict=some [] ∧
    go .unknown {ask 10 with prior:=none}=some [(.regular,some 70),(.statute,some 0)] ∧
    go .unknown {ask 10 with means:=none}=some [(.regular,some 70),(.statute,none)] ∧
    go .yes (ask 10) .exhaust=some [(.statute,some 0)] ∧
    go .yes (ask 10) .complete=some [(.statute,some 30)] ∧
    go .yes (ask 30)=some [(.statute,some 0)] ∧
    go .yes (ask 0 last)=some [(.statute,some 0)] ∧
    go .yes (ask 0 ⟨5,10⟩)=some [(.statute,some 30)] ∧
    go .yes {ask 0 with prior:=some ⟨call,none⟩}=some [(.statute,some 70)] ∧
    go .yes {ask 10 with prior:=some ⟨{call with deal:=12},some answer⟩}=some [(.statute,none)] ∧
    go .yes {ask 10 with prior:=some ⟨call,some {answer with what:={answer.what with fromParty:=2}}⟩}=
      some [(.statute,none)] ∧
    go .yes (ask 10) .uncovered {purchase with authority:=0}=none ∧
    go .no (ask 10) .uncovered {purchase with benefit:=.no}=go .no ∧
    go .no (ask 10) .uncovered {purchase with publicUse:=false}=none := by
  repeat' first | apply And.intro | rfl

def fact : Packet := ⟨Parts.accrued,Secondary.Trials.due,cut,
    some ⟨Secondary.Trials.call,Parts.part⟩,some ⟨3,cut,100,⟨10,0,0⟩⟩⟩
def rule (e : Evidence) (s := Obligations.Surety.Route.subsidiary) :=
  written {Parts.deal with guaranty:={Parts.deal.guaranty with route:=s}} fact .uncovered e
theorem agreed :
    rule .no=some [(.pact,some 20)] ∧
    rule .no .solidary=some [(.regular,some 100)] ∧
    rule .yes .solidary=some [(.statute,some 20)] ∧
    rule .unknown=some [(.pact,some 20),(.statute,some 20)] ∧
    rule .no .agreedOrder=none ∧
    written {Parts.deal with guaranty:={Parts.deal.guaranty with formation:=.byLaw true}}
      fact .uncovered .no=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.Choice.Tests
