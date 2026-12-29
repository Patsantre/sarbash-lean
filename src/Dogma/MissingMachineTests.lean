import Dogma.MissingMachine
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000
namespace Dogma.Injury.Production.Supply.Tests
open Redress.Fault.Trials (day)
open Production.Trials (job business lathe ally)
def order (k : Key) : Bond := ⟨7,4,6,.agreement,2,5,.doAct,.thing k,1⟩
def machine : File :=
  ⟨job,order 11,day 3,.machine,[],true,true,[],[],[],true,business,day 7,day 7⟩
def material := {machine with missing:=.material 12,duty:=order 12}
def both := {material with pact:=[ally],equipment:=[lathe]}
def delivered (k p t : Nat) : Item Delivery := ⟨19,4,⟨3,t⟩,⟨7,2,p,.thing k,1⟩⟩
theorem missed :
    loss machine=some 30 ∧ loss {machine with duty:=order 12}=none ∧
    loss {machine with duty:={order 11 with creditor:=4}}=none ∧
    loss {machine with due:=⟨3,1⟩}=none ∧
    loss {machine with delivery:=[delivered 11 5 0]}=none ∧
    loss {machine with delivery:=[delivered 11 5 1]}=some 30 ∧
    loss {machine with delivery:=[delivered 11 4 0]}=some 30 ∧
    loss {machine with delivery:=[delivered 12 5 0]}=some 30 ∧
    loss {machine with equipment:=[lathe],pact:=[ally]}=none ∧
    loss {machine with equipment:=[lathe],pact:=[{ally with known:=day 8}]}=none ∧
    loss {machine with complete:=false}=none ∧ loss {machine with exhaustive:=false}=none ∧
    loss {machine with ordinary:=⟨100,30,90,10⟩}=some 0 ∧
    loss {machine with tradeKnown:=⟨7,1⟩}=none := by decide

theorem supplied :
    loss material=none ∧ lacks material=true ∧ lacks {material with complete:=false}=false ∧
    loss {material with pact:=[ally]}=none ∧ loss {material with equipment:=[lathe]}=none ∧
    loss both=some 30 ∧ loss {both with inputs:=false}=none ∧
    loss {both with delivery:=[delivered 12 5 0]}=none ∧
    loss {both with delivery:=[delivered 12 5 1]}=some 30 ∧
    loss {both with pact:=[{ally with signed:=⟨3,1⟩}]}=none ∧
    loss {both with pact:=[{ally with partner:=9}]}=none ∧
    loss {both with pact:=[{ally with known:=day 8}]}=none ∧
    loss {both with equipment:=[{lathe with operable:=false}]}=none ∧
    loss {material with equipment:=[{lathe with holder:=5}]}=some 30 := by decide
def relying (p : Pact) := {machine with equipment:=[lathe],pact:=[p]}
def impossible := relying {ally with known:=day 1}
def access := relying {ally with known:=day 2}
def delay := delivered 11 5 1
def future := {delay with time:=day 8}
def later := {machine with delivery:=[delay,future]}
theorem chronology :
    full impossible=false ∧ lacks impossible=false ∧ loss impossible=none ∧
    full access=true ∧ lacks access=false ∧ loss access=none ∧
    loss (relying {ally with expires:=day 2})=none ∧
    loss {machine with equipment:=[{lathe with untilTime:=day 3}]}=none ∧
    loss {machine with seen:=day 5}=none ∧
    loss later=none ∧ atDate later=some 30 ∧
    atDate {later with seen:=day 8}=none ∧
    atDate {later with delivery:=[delivered 11 5 0,future]}=none ∧
    atDate {later with delivery:=[delay,delay]}=none := by decide
end Dogma.Injury.Production.Supply.Tests
