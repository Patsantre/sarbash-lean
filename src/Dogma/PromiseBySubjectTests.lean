import Dogma.PromiseSameBook
import Dogma.PromiseDisagreementTests
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 13000
namespace Dogma.Personal.Promise.Selection.Disagreement.Identified.Tests
open Disagreement.Tests (c size70 size80)
open Selection.Tests (left right twice sooner)
open Window (owed)



def bank (k : Key) : File := {fresh with debt:={fresh.debt with key:=k,deal:=12}}
def other (k : Key) : Record := {right with bond:=(bank k).debt}
def pair (k : Key) : Case :=
  {c with debts:=⟨.yes,[left,other k]⟩,books:=[owed old,{owed (bank k) with due:=70}]}
def suit70 := Disagreement.Tests.a
def two := [size70,size80]
def one := [size70,sooner]
def cut := {owed old with due:=50}
def clash := {c with books:=[owed old,cut,owed fresh]}
def less := {suit70 with qty:=50}

theorem twoDeals :
    certain (pair 8) two suit70 = false ∧
    certain (pair 7) two suit70 = true ∧
    alternatives (pair 7) two = [⟨left,suit70⟩,⟨other 7,suit70⟩] ∧
    stable (pair 7) two = none ∧
    stable (pair 8) two = none ∧
    stable (pair 7) one = some ⟨left,suit70⟩ ∧
    stable (pair 7) [size80] = some ⟨other 7,suit70⟩ ∧
    stable (pair 7) [] = none := by
  repeat' first | apply And.intro | rfl

theorem twoBalances :
    certain clash one suit70 = true ∧ certain clash one less = true ∧
    stable clash one = none ∧ alternatives clash one = [] ∧
    stable {c with books:=[cut,owed fresh]} one = some ⟨left,less⟩ ∧
    stable c one = some ⟨left,suit70⟩ ∧
    stable {c with books:=[owed old,owed old]} one = none ∧
    stable {c with debts:={twice with complete:=.unknown}} one = none := by
  repeat' first | apply And.intro | rfl

def usingFile (f : File) (u := 1) : Case :=
  {c with books:=[{owed f with currency:=u},owed fresh]}

theorem membership :
    stable (usingFile {old with debt:={old.debt with creditor:=5}}) one = none ∧
    stable (usingFile {old with debt:={old.debt with source:=90}}) one = none ∧
    stable (usingFile {old with debt:={old.debt with deal:=12}}) one = none ∧
    stable (usingFile {old with debt:={old.debt with units:=71}}) one = none ∧
    stable (usingFile old 2) one = none ∧
    stable (usingFile old 1) one = some ⟨left,suit70⟩ ∧
    stable c [size70,{sooner with creditor:=5}] = none ∧
    stable c [size70,{sooner with kind:=some (.money 2)}] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Promise.Selection.Disagreement.Identified.Tests
