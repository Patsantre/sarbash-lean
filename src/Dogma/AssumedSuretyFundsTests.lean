import Dogma.AssumedSuretyFunds
import Dogma.AssumedShieldNil
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 17000000
namespace Dogma.Assumption.Protection.Backup.Funding.Cases
open Obligations.DebtAssumption
open Backup.Tests
open Life.Surety

def promise (sum : Option Nat := some 70) : Promise :=
  {id:=9,debtor:=6,creditor:=1,surety:=10,formation:=.writtenAgreement,
   scope:=.specified 21,effectiveFrom:=0,totalPaymentLimit:=sum}
def standard : Terms := ⟨.fixed,promise,0,0,.yes⟩
def basic (q:=standard) : Context :=
  ⟨Backup.Tests.third personal 0 early,papers [msg 5 0],q,.fixed,.dispatch,.byPerson⟩
abbrev Row := Obligations.ClaimTransfer.Entry Key (Posting Key Person Key)

def pay (n : Nat) (key:=18) (day:=7) (id:=9) (payer:=10) (party:=6) (pos:=1) : Row :=
  ⟨21,key,⟨day,pos⟩,.external ⟨payer,1,8,n,.priorSurety id party⟩⟩
def byDebtor (n : Nat) : Row := ⟨21,29,⟨8,2⟩,.external ⟨7,1,8,n,.principal⟩⟩
def book (x : File) (ls : List Row) :=
  {x with record:={x.record with journal:=ls}}
def rows (ls : List Row) (c:=basic) := {c with file:=book c.file ls}
def short (ls : List Row) :=
  let c := rows ls
  surety c.membership c.timing c.rule c.file c.notice

theorem oneUnit :
    short [pay 1]=none ∧ short [pay 70]=none ∧ short [byDebtor 1]=both 70 ∧
    assess (rows [pay 1])=both 69 ∧ assess (rows [pay 70])=both 0 ∧
    assess (rows [pay 70] {basic with notice:=papers []})=some ⟨some true,some false,some 0⟩ ∧
    assess (rows [byDebtor 1])=both 70 ∧ assess (rows [byDebtor 40])=both 60 ∧
    assess (rows [pay 1 18 7 8 11])=both 70 ∧
    assess (rows [pay 1 18 7 8])=both 70 ∧
    assess (rows [pay 1 18 7 9 11])=none ∧ short [pay 1 18 7 9 11]=none := by
  repeat' first | apply And.intro | rfl

def forNew (n := 19) (d:=6) := pay n 19 d 9 10 7
def smaller (k : Cap) :=
  let x := basic {standard with kind:=k}
  let b := {personal with instrument:={personal.instrument with principalLimit:=some 40}}
  {x with file:=Backup.Tests.third b 0 early}
def prior := basic {standard with principalBefore:=12,paidElsewhere:=8}
def unknown : Row := ⟨21,18,⟨7,1⟩,.external ⟨10,1,8,1,.carried⟩⟩

theorem instruments :
    assess (rows [pay 1] (smaller .outstanding))=both 40 ∧
    assess (rows [pay 1] (smaller .fixed))=both 39 ∧
    assess (rows [pay 11] prior)=both 39 ∧
    assess (rows [pay 11] (basic {standard with contract:=promise none}))=both 59 ∧
    assess (rows [pay 11] {basic with text:={standard with contract:={promise with id:=12}}})=none ∧
    assess (rows [pay 11] {basic with text:={standard with verified:=.unknown}})=none ∧
    assess (rows [unknown])=none ∧ short [unknown]=none := by
  repeat' first | apply And.intro | rfl

theorem chronology :
    assess (rows [pay 23,forNew])=both 28 ∧ assess (rows [forNew,pay 23])=both 28 ∧
    assess (rows [pay 23,forNew,byDebtor 35])=both 23 ∧
    assess (rows [forNew 19 4])=none ∧ assess (rows [forNew 19 5])=both 51 ∧
    assess (rows [pay 13 18 1])=both 57 ∧ assess (rows [pay 3 18 10])=both 70 ∧
    assess (rows [pay 1,pay 1])=both 69 ∧ assess (rows [pay 1,pay 2])=none ∧
    assess (rows [pay 1,pay 1 19])=none ∧
    assess (rows [pay 1,pay 1 19 7 9 10 6 2])=both 68 ∧
    assess (rows [pay 1 18 7 9 10 8])=none ∧
    assess (rows [forNew] {basic with notice:=papers []})=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Protection.Backup.Funding.Cases
