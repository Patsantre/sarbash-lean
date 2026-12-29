import Dogma.ActiveLetters
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Plural.Active.Mail.Tests
open Trials

def ask (p i sent : Nat) (got : Option Nat) (proof : Evidence := .yes) : Packet :=
  ⟨⟨i,17,⟨10,sent⟩,⟨7,p,10,got.map (fun j => ⟨10,j⟩)⟩⟩,proof,day 10⟩

def receipt := ask 20 1 4 (some 6)
def missing := ask 20 1 4 none .unknown
def test (ps : List Packet) (v := DemandTime.Clock.receipt) (u := Effect.fixed)
    (w := Priority.all) (a := base) :=
  consider v u w a (day 10) ps [wire 3 21 100 10 5]

theorem time :
    test [receipt] = some ⟨0,[(21,100)],0⟩ ∧
    test [receipt] .presentation=some ⟨100,[],100⟩ ∧
    test [receipt] .presentation .acceptance=some ⟨0,[(21,100)],0⟩ ∧
    test [ask 20 1 4 (some 5)]=none ∧
    test [ask 20 1 4 (some 4)]=some ⟨100,[],100⟩ ∧
    test [ask 20 1 4 (some 3)]=none ∧
    test [ask 20 1 4 (some 3)] .presentation=none ∧
    test [ask 21 1 4 (some 4)]=some ⟨0,[(21,100)],0⟩ ∧
    test [ask 21 1 4 (some 4),ask 20 2 4 (some 4)]=none ∧
    test [ask 21 1 3 (some 3),ask 20 2 4 (some 4)] .receipt .fixed .first=
      some ⟨0,[(21,100)],0⟩ ∧
    test [ask 21 1 3 (some 3),ask 20 2 4 (some 4)]=none := by
  repeat' first | apply And.intro | rfl

theorem proof :
    test [missing]=none ∧ test [missing] .presentation=some ⟨100,[],100⟩ ∧
    test [{missing with delivery:=.conflict}]=none ∧
    test [{missing with delivery:=.no}]=some ⟨0,[(21,100)],0⟩ ∧
    test [{missing with delivery:=.no,untilDate:=⟨10,4⟩}]=none ∧
    test [ask 20 3 4 none .no]=none ∧
    test [ask 20 1 10 none .unknown]=test [] ∧
    test [ask 22 1 4 none .unknown]=test [] ∧
    test [{missing with notice:={missing.notice with deal:=18}}]=test [] ∧
    test [{missing with notice:={missing.notice with what:=⟨8,20,10,none⟩}}]=test [] ∧
    test [{missing with notice:={missing.notice with what:=⟨7,20,11,none⟩}}]=test [] ∧
    test [receipt,receipt]=none ∧
    test [ask 20 1 4 (some 4)] .receipt .fixed .first (delay [20])=test [] ∧
    test [ask 20 1 4 (some 4)] .receipt .fixed .first (delay [21])=some ⟨100,[],100⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Active.Mail.Tests
