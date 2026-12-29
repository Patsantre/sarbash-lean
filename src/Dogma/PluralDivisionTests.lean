import Dogma.PluralCommonDivision
import Dogma.PluralRoutesTests
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 26000
namespace Dogma.Plural.External.Schedule.Trial
open Active Active.Trials External.Tests Sharing

def trio (c : Case) : Case :=
  let f := c.atDebt.debt.file
  let h := {f.group.holders with others:=[21,22]}
  let g := {f.group with holders:=h}
  let b := {c.atDebt.debt with file:={f with group:=g}}
  {c with atDebt:={c.atDebt with debt:=b}}

def inBetween (n := 2) (before := 2) (later := 8) :=
  let early := wire 4 22 1 10 before 11
  let last := wire 8 22 1 10 later 11
  let ws := if later<5 then [early,last]++sentCash else early::(sentCash++[last])
  hist (trio (sides n)) ws sent
def actual22 := request (inBetween 2) 22
def third := reimburse .divisible actual22

theorem commonThird :
    Inside.basis actual22=none ∧ basis actual22=some 1 ∧
    balance actual22.x 11 21=some 0 ∧ third 20=some ⟨1,3⟩ ∧
    third 21=some ⟨1,3⟩ ∧ third 22=none ∧ third 23=none ∧
    part .divisible actual22 22=some ⟨1,3⟩ ∧
    reimburse .divisible {actual22 with d:=11} 21=some ⟨1,3⟩ ∧
    reimburse .divisible {actual22 with x:={actual22.x with letters:=sent.reverse}} 20=some ⟨1,3⟩ ∧
    reimburse .divisible (request (inBetween 2 2 4) 22) 21=some ⟨2,3⟩ ∧
    reimburse .divisible (request (inBetween 2) 20) 21=none ∧
    reimburse .divisible (request (inBetween 2) 21) 20=none := by decide

theorem insideOutside :
    balance (inBetween 3) 11 21=some 0 ∧ basis (request (inBetween 3) 22)=none ∧
    reimburse .divisible (request (inBetween 3) 22) 21=none ∧
    balance (inBetween 4) 11 21=none ∧ basis (request (inBetween 4) 22)=some 2 ∧
    reimburse .divisible (request (inBetween 4) 22) 21=none ∧
    reimburse .divisible (request (inBetween 4) 22 11 .soFar) 21=some ⟨2,3⟩ ∧
    reimburse .divisible (request partialReceipt 21 11 .soFar) 20=some ⟨3,2⟩ ∧
    reimburse .divisible (request partialReceipt 21 10) 20=none := by decide

theorem scope :
    reimburse .ideal External.Tests.given 21=some ⟨1,2⟩ ∧
    reimburse .ideal (stillOne 20) 21=some ⟨1,2⟩ ∧
    reimburse .ideal (stillOne 21) 21=none ∧
    reimburse .divisible External.Tests.given 21=none ∧ reimburse .ideal actual22 21=none ∧
    reimburse .divisible {actual22 with agreement:=.written [(20,1),(22,0),(21,0)]} 20=some ⟨1,1⟩ ∧
    reimburse .divisible {actual22 with agreement:=.written [(20,1),(22,0),(21,0)]} 21=some ⟨0,1⟩ ∧
    reimburse .divisible {actual22 with agreement:=.unknown} 21=none ∧
    reimburse .divisible {actual22 with agreement:=.written [(20,1),(22,0),(21,1)]} 21=none := by decide
end Dogma.Plural.External.Schedule.Trial
