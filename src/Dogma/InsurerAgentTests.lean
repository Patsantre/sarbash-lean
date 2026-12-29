import Dogma.InsurerAgentLaw
import Dogma.InsurerPayeeTests

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee.Agent
open Liability
open Dogma.One.Injury.Title

namespace Cases
open Batch.Payee.Examples (otherCert)
def base := Batch.Payee.Examples.original
def paid : Moment := ⟨2,1⟩
def shownAt : Moment := ⟨2,2⟩
def nextPay : Moment := ⟨4,1⟩
def finalDay : Moment := ⟨10,1⟩
def figures (rs : List Batch.Result) :=
  rs.map fun r => (r.received,r.proved,r.insurer.b.units,r.original.b.units,
    r.supported.credited,r.actual.extra)

def entry (i n : Nat) (u t : Moment) (who := 26) : Tranche :=
  ⟨i,62,⟨i+400,82,u,⟨63,38,who,.money 7,n⟩⟩,t⟩
def a := entry 101 31 paid finalDay
def b := entry 102 43 paid shownAt
def out := entry 102 43 paid shownAt 29
def outside := entry 102 43 nextPay ⟨4,2⟩ 29
def file (xs : List Tranche) := {base with disbursements:=xs}
def fact (x : Tranche) (state : Evidence) (date : Moment) : Batch.Payee.Finding :=
  ⟨x.uid,62,x.receipt,26,date,state⟩

def mandate (start : Moment) : Recipient.File :=
  ⟨base.contract,[⟨29,26,63,82,.period start nextPay⟩],[],false⟩


def yes := fact out .yes shownAt
def no := fact out .no shownAt
def receivedBy (f : Recipient.File) (ns : List Finding)
    (t := finalDay) (xs := [a,out]) :=
  Agent.read (file xs) otherCert f ns paid t
def run (f : Recipient.File) (ns : List Finding)
    (t := finalDay) (xs := [a,out]) := figures (receivedBy f ns t xs).values
def current := mandate paid
def later := mandate shownAt
def revoked : Recipient.File :=
  ⟨base.contract,[⟨29,26,63,82,.revoked false false false⟩],[],false⟩

theorem represented :
    Recipient.routed .author current out.receipt [] paid=some ⟨43,68,0⟩ ∧
    (receivedBy current [yes]).previous.answers=[] ∧
    (receivedBy current [yes]).previous.damage.payments=[a.receipt,out.receipt] ∧
    (receivedBy current [yes]).recognized.map Tranche.receipt=[a.receipt,out.receipt] ∧
    run current [yes] shownAt=[(74,43,74,23,43,0)] ∧
    run current [yes]=[(74,74,74,23,74,0)] ∧
    run current [yes] finalDay [a,out,entry 103 37 paid shownAt]=[(111,111,97,0,97,14)] := by
  repeat' first | apply And.intro | rfl

theorem sides :
    run later [no]=[(31,31,31,66,31,0)] ∧
    (receivedBy later [no]).separate.map Tranche.receipt=[out.receipt] ∧
    run current [yes] paid=[] ∧ run current [no]=[] ∧
    run current [no,yes]=[] ∧ run current []=[] ∧
    run current [fact out .unknown shownAt]=[] ∧
    run later [yes]=[] ∧ run later []=[] ∧ run revoked [yes]=[] ∧
    run current [yes] finalDay [a,out,out]=[] ∧
    run current [fact b .yes shownAt]=[] ∧
    run {current with bond:={base.contract with creditor:=72}} [yes]=[] := by
  repeat' first | apply And.intro | rfl

theorem falseActor :
    let bad := {out with receipt:={out.receipt with what:={out.receipt.what with giver:=14}}}
    let certified := fact bad .yes shownAt
    run current [certified] finalDay [a,bad]=[] ∧
    run current [yes] finalDay [a,bad]=[] ∧
    run current [{yes with loss:=63}]=[] := by
  repeat' first | apply And.intro | rfl

end Cases
end Dogma.Cession.Policy.Insurance.Batch.Payee.Agent
