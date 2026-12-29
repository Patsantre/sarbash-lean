import Dogma.WorkOrThing
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Action.Tests
open Chattel
open Chattel.Trials (f a req)

def contract (x : Claim) (make : Bool) : Supply :=
  ⟨x.thing,x.title,x.individual,make,x.debt,x.terms⟩
def ready : Item Completion :=
  ⟨90,4,⟨9,1⟩,⟨6,6,2,81,true⟩⟩
def hire := {a with title:=Title.rent}
def review (m : Mode) (x : Claim) (make := false)
    (e : Option (Item Completion) := none) :=
  get m (contract x make) f [x] x (req x) .pending .debtor e

theorem fixed :
    review .generalBan hire=none ∧
    review .makeBan hire=some .creation ∧ review .property hire=some .creation ∧
    review .property {hire with title:=.loan}=none ∧
    review .property {hire with individual:=false}=none ∧
    review .property {hire with filed:=none}=none ∧
    review .generalBan a=some .creation ∧
    review .makeBan a true (some ready)=none ∧
    review .property a true=none ∧
    review .property a true (some ready)=some .creation ∧
    review .property {a with title:=.economic} true (some ready)=some .creation ∧
    review .property {a with title:=.operational} true (some ready)=some .creation := by
  repeat' first | apply And.intro | rfl

def test (e : Item Completion) := review .property a true (some e)
theorem item :
    test {ready with deal:=5}=none ∧
    test {ready with what:={ready.what with finished:=false}}=none ∧
    test {ready with what:={ready.what with source:=8}}=none ∧
    test {ready with what:={ready.what with supplier:=5}}=none ∧
    test {ready with what:={ready.what with product:=82}}=none ∧
    test {ready with time:=⟨5,8⟩}=none ∧
    test {ready with time:=⟨10,1⟩}=none ∧
    get .property (contract hire false) f [a] a (req a) .pending .debtor none=none ∧
    get .property (contract a false) f [a] a {req a with terms:=31} .pending .debtor none=none ∧
    get .property (contract a false) f [a] a (req a) .pending (.acquired 9 .owner true) none=none := by
  repeat' first | apply And.intro | rfl

def testAct (s : Subject) (x : Bond) (other := false) (w := Nature.Labor.lastResort)
    (m := Nature.Means.money) :=
  pressure w s {Nature.Trials.claim x with alternative:=other} f.cut m
def made := subject (contract a true)
theorem limited :
    testAct made a.debt false .barred=false ∧
    testAct made a.debt=true ∧
    testAct made a.debt true=false ∧
    testAct made a.debt false .lastResort .force=false ∧
    testAct (subject (contract hire false)) a.debt true=false ∧
    testAct (.task 13) {a.debt with object:=.work 13}=true ∧
    testAct (.service 11) {a.debt with object:=.service 11}=true ∧
    testAct (.task 13) {a.debt with object:=.work 12}=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Action.Tests
