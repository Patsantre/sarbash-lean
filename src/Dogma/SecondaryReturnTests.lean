import Dogma.SecondaryReturn
import Dogma.SecondaryPrefixTests
import Dogma.SecondaryTriedTests
set_option autoImplicit false
set_option maxHeartbeats 6300000
namespace Dogma.Secondary.Triangle.Tests
open Means.Instant Means.Instant.Presentation
open Prefix.Tests (book first)
open Tried.Tests (path)
open Test

def claim (a : Docket) (n : Nat) (other := false) : Claim :=
  ⟨a,send n,{},path other,.yes⟩
def cash (uid fromParty amount day pos : Nat) : Money :=
  ⟨uid,17,⟨day,pos⟩,⟨7,fromParty,1,.money 1,amount⟩⟩
def money (n : Nat) := cash 42 3 n 9 5
def paidMain (n : Nat) := cash 34 2 n 9 2
def full : Payment := ⟨claim (item 0 noOther) 100,[],money 100,⟨10,1⟩,.yes⟩
def priorForty : Payment := {full with x:=claim (book [first]) 60,before:=[paidMain 15],actual:=money 60}
def result (p : Payment) := (consequence p,ledger p 100)

theorem order :
    result priorForty=(some (.recourse ⟨3,2,17,7,42,⟨9,5⟩,45⟩),some ⟨100,40,15,60,45,0,15⟩) ∧
    result {priorForty with actual:=money 10}=
      (some (.recourse (title priorForty 10)),some ⟨100,40,15,10,10,35,0⟩) ∧
    consequence {priorForty with before:=[paidMain 60]}=some .exhausted ∧
    consequence {priorForty with before:=[paidMain 62]}=some .exhausted ∧
    consequence {priorForty with before:=[paidMain 10,cash 35 2 5 9 3]}=consequence priorForty ∧
    consequence {priorForty with cut:=⟨9,4⟩}=none ∧
    consequence {priorForty with cut:=⟨9,5⟩}=consequence priorForty ∧
    consequence {priorForty with actual:=cash 42 3 60 9 2}=none ∧
    consequence {priorForty with actual:=cash 42 3 60 9 1}=none ∧
    consequence {priorForty with actual:=cash 10 3 60 9 5}=none ∧
    consequence {priorForty with actual:=cash 34 3 60 9 5}=none ∧
    consequence {priorForty with actual:=cash 42 4 60 9 5}=none ∧
    consequence {priorForty with before:=[cash 34 3 15 9 2]}=none ∧
    consequence {priorForty with complete:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

def alternate (a : Docket) := {full with x:=claim a 100 true}
def sure : Payment :=
  let a := item 0 noOther
  {full with x:=claim {a with relation:={a.relation with basis:=.security true}} 100}

theorem separate :
    paidToCreditor full=true ∧ paidToCreditor (alternate (item 0))=true ∧
    paidToCreditor sure=true ∧ consequence full=some (.recourse (title full 100)) ∧
    consequence {full with actual:=money 80}=some (.recourse (title full 80)) ∧
    consequence {full with actual:=money 105}=some (.recourse (title full 100)) ∧
    consequence (alternate (item 0))=none ∧
    consequence (alternate (item 0 {facts with otherRight:=.unknown}))=none ∧
    consequence {full with x:=claim (item 100 noOther) 100}=none ∧
    consequence sure=some (.security 100) ∧
    consequence {sure with actual:=money 40}=some (.security 40) := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Triangle.Tests
