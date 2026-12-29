import Dogma.PartialDestinationDatePost
import Dogma.PartialDestinationTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6200000
namespace Dogma.Personal.Cash.PartialDestination.Dates.Tests
open Destination

def seven : Entry := ⟨loan 7 70,0,some 4,true⟩
def eight (d : Nat) : Entry := ⟨{loan 8 40 with deal:=12},d,some 10,false⟩
def credit (n d : Nat) : Promise.Cover :=
  ⟨{bank with totalPaymentLimit:=some n,scope:=.allExistingAndFuture},
    .series true false,[seven.bond,(eight d).bond],[11,12],⟨2,1⟩,0⟩
def trial (n : Nat) (d := 3) : Input :=
  ⟨credit n d,Promise.Window.owed ⟨seven.bond,⟨0,1⟩,none⟩,
    ⟨32,⟨8,3⟩,0,1,.money 1,10⟩,[seven,{eight d with due:=some 7}],seven,.no,.no⟩
def direct := Signal.only (document (trial 69).cash seven)
def see (i : Input) (s : Signal) (v := Reading.article) :=
  (postAt i v s).map PartialDestination.Tests.read
def third : Entry := ⟨{loan 9 10 with deal:=13},3,some 7,false⟩
def group := {trial 70 with debts:=third::(trial 70).debts}

theorem original :
    post (trial 69) .article direct=none ∧ post (trial 70) .article .absent=none ∧
    Designation.possible (credit 70 3) (eight 3).bond=true ∧
    period (credit 70 3) (eight 3)=false ∧
    see (trial 69) direct=some ((10,0,0,0,none),60,0) ∧
    see (trial 69) .absent=some ((0,10,0,0,none),69,1) ∧
    see (trial 69) .absent .fullPriority=some ((10,0,0,0,none),60,0) ∧
    see (trial 70) direct=some ((10,0,0,0,none),60,0) ∧
    see (trial 70) .absent=some ((0,10,0,0,none),70,0) ∧
    see (trial 70) .unknown=some ((0,0,0,10,some .missingDirection),70,0) ∧
    chooseAt group .article .absent=some (.stop .partialTie) := by
  repeat' first | apply And.intro | rfl

def seesBoth (i : Input) := checkDate i && checkDate {i with debts:=i.debts.reverse}

theorem dates :
    see (trial 70 2) .absent=none ∧
    see (trial 70 1) .absent=none ∧
    see {trial 70 9 with debts:=[seven,eight 9]} .absent=none ∧
    see {trial 70 with otherSecurity:=.unknown} .absent=none ∧
    see {trial 70 with cover:={credit 70 3 with words:=.series true true}} .absent=none ∧
    see {trial 70 with cover:={credit 70 3 with words:=.series false true}} direct=none ∧
    seesBoth (trial 70)=true := by
  repeat' first | apply And.intro | rfl

theorem undecided :
    Designation.attaches (credit 70 2)
      (Promise.Window.owed ⟨(eight 2).bond,⟨2,1⟩,none⟩) ⟨8,3⟩=true ∧
    Designation.attaches (credit 70 2)
      (Promise.Window.owed ⟨(eight 2).bond,⟨2,2⟩,none⟩) ⟨8,3⟩=false := by
  exact ⟨rfl,rfl⟩
end Dogma.Personal.Cash.PartialDestination.Dates.Tests
