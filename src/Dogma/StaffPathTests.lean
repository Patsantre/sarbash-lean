import Dogma.StaffPath
set_option autoImplicit false
namespace Dogma.Redress.Actors.Tasks.Tests
open Fault.Trials (day)
def debt := {Actors.Trials.debt with object:=.thing 85}
def orders (b : Bond) (x : Person) (pack : Key := 13) (cut : Option Moment := none) :
    Key → Option Job
  | 11 => some ⟨10,30,day 1,none,.perform b⟩
  | 12 => some ⟨10,x,day 2,none,.assist pack⟩
  | 13 => some ⟨10,32,day 2,cut,.assist 11⟩
  | 14 => some ⟨10,31,day 1,none,.perform {debt with key:=2}⟩
  | _ => none

def kind (p : Person) := if p=10 then PersonKind.company else .human
def roll : Register := ⟨kind,orders debt 31⟩
def action (id p k : Key) (ls : List Key) (d : Moment) : Entry :=
  ⟨id,0,d,⟨p,⟨p,10,1,0,true,day 1,none⟩,k,ls,.yes,.yes⟩⟩
def ship := action 41 30 11 [] (day 5)
def pack := action 42 31 12 [13,11] (day 3)
def owner := action 43 20 12 [13,11] (day 3)
def check (e : Entry) (a := roll) (v := Scope.separate) (d := day 5) :=
  accept v a debt d e
def byWhom (p : Person) (v : Scope) :=
  check (action 43 p 12 [13,11] (day 3)) {roll with jobs:=orders debt p} v

theorem tasks :
    check ship=some .yes ∧ check pack=some .yes ∧
    check pack roll .separate (day 3)=some .yes ∧
    check ship roll .separate (day 3)=none ∧
    check {pack with what:={pack.what with help:=[11]}}=none ∧
    check {pack with what:={pack.what with help:=[12,13,11]}}=none ∧
    check pack {roll with jobs:=orders debt 31 12}=none ∧
    check pack {roll with jobs:=orders debt 31 17}=none ∧
    check pack {roll with jobs:=orders debt 31 13 (some (day 3))}=none ∧
    check pack {roll with jobs:=orders debt 31 13 (some ⟨3,1⟩)}=some .yes ∧
    check pack {roll with jobs:=orders {debt with creditor:=21} 31}=none ∧
    check pack {roll with jobs:=orders {debt with object:=.thing 86} 31}=none ∧
    check (action 42 31 14 [] (day 3))=none := by
  repeat' first | apply And.intro | rfl

theorem persons :
    check owner=none ∧ byWhom 20 .jobRole=some .yes ∧
    byWhom 20 .separate=some .no ∧ byWhom 10 .jobRole=none ∧
    check pack {roll with kind:=fun p => if p=31 then .company else kind p}=none ∧
    check pack {roll with kind:=fun p => if p=31 then .unclear else kind p}=none ∧
    check {pack with what:={pack.what with staff:=.unknown}}=some .unknown ∧
    check {pack with what:={pack.what with atWork:=.no}}=some .no ∧
    check {pack with what:={pack.what with atWork:=.conflict}}=some .conflict ∧
    check {pack with what:={pack.what with office:={pack.what.office with employer:=11}}}=some .no ∧
    check {pack with what:={pack.what with office:={pack.what.office with untilTime:=some (day 3)}}}=some .no := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors.Tasks.Tests
