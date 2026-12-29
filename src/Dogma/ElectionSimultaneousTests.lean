import Dogma.ElectionSimultaneousLaw
import Dogma.MixedElectionTrials
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

namespace Dogma.MixedElection.History.Simultaneous.Tests
open Alternative MixedElection.Trials

def bystander := oral 68 77 10 sum 8 2
def openBook := beforeDeadline [bystander]
def byFormer := oral 68 10 20 work 8 2
def byNew := oral 68 10 30 work 8 2

theorem atTransfer :
    openBook.review = none ∧
    Simultaneous.review openBook = some (.openChoice d) ∧
    Simultaneous.may openBook d work = true ∧
    Simultaneous.may openBook d sum = true ∧
    Simultaneous.may openBook k work = false ∧
    Simultaneous.review (run [bystander]) = some (.openChoice k) ∧
    Simultaneous.review (run [pickWork,bystander]) = dueWork ∧
    Simultaneous.review (run [bystander,pickMoney]) = dueMoney ∧
    Simultaneous.review (run [pickWork,bystander,demand,job]) =
      some (.bound pickWork d ⟨8,2⟩ none) := by
  repeat' first | apply And.intro | rfl

theorem reserved :
    gate (run [byFormer]) = .orderOpen ∧
    gate (run [byNew]) = .orderOpen ∧
    gate (run [give 68 2 30 work 1]) = .orderOpen ∧
    gate (run [letter 68 77 30 sum ⟨8,2⟩ (some ⟨8,2⟩)]) = .orderOpen ∧
    gate (run [{bystander with uid:=12}]) = .invalid ∧
    gate (run [bystander,{pickMoney with uid:=68}]) = .invalid ∧
    gate (run [pickWork,bystander,byNew]) = .invalid ∧
    gate (run [bystander,pickWork]) = .invalid := by
  repeat' first | apply And.intro | rfl

theorem bothSides :
    can openBook.v openBook.old openBook.m.date byFormer = true ∧
    can openBook.v openBook.now openBook.t byFormer = false ∧
    can openBook.v openBook.old openBook.m.date byNew = false ∧
    can openBook.v openBook.now openBook.t byNew = true ∧
    can openBook.v openBook.old openBook.m.date bystander = false ∧
    can openBook.v openBook.now openBook.t bystander = false := by
  repeat' first | apply And.intro | rfl
end Dogma.MixedElection.History.Simultaneous.Tests
