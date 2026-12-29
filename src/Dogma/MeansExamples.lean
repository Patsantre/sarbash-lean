import Dogma.MeansCourse
import Dogma.PublicMeans
set_option autoImplicit false

namespace Dogma.Secondary.Means.Trials
open Dogma.Secondary.Trials

def docket (n : Nat) : History :=
  ⟨{call with time:=⟨10,1⟩,what:={call.what with deadline:=some ⟨20,8⟩}},
    some (reply n (some ⟨12,1⟩) 11)⟩

def sheet (day refused direct special : Nat) :=
  let t : Moment := ⟨day,3⟩
  let a := {basic 100 with bound:=if special = 1 then 25 else 100}
  let bank : Account := ⟨2,1,7,17,1,t,true,direct⟩
  (assess .uncovered a due t (docket refused)
    (some ⟨3,t,100,⟨0,withdraw a bank,0⟩⟩)).map (fun r =>
     [r.debt,r.eligible,r.accessible,r.maySeek,(0 < r.maySeek : Bool).toNat])

def line (a b shared : Nat) :=
  let low := access .uncovered 300000 (union ⟨a,b,0⟩)
  let high := access .uncovered 300000 (union ⟨a,b,min a b⟩)
  let n := if shared = 1 then high else low
  [low,high,n,300000-n]

def active : Offset.Claim := {b:=debt 100,term:=.on due}
def passive (n : Nat) : Offset.Claim :=
  {b:={debt n with key:=8,deal:=18,debtor:=1,creditor:=2},term:=.missing}
def other (x : Offset.Claim) : Offset.Pair :=
  {active:=active,passive:=x,notice:=⟨22,18,cut,⟨1,2,7,8,40,none⟩⟩}
def account (n : Nat) : Account := ⟨2,1,7,17,1,cut,true,n⟩
def fromFacts (v : Reading) (p : Offset.Claim) (b : Account) (k := 0) :=
  assess v (basic 100) due cut ⟨call,some (reply 100 (some last))⟩
    (quote (basic 100) {} (other p) b cut k 3 100)

theorem real :
    could (basic 100) {} (other (passive 40)) cut = true ∧
    Offset.qualifies {} (other (passive 40)) cut = false ∧
    could (basic 100) {} (other {passive 40 with term:=.on ⟨7,0⟩}) cut = false ∧
    could (basic 100) {} (other {passive 40 with bars:=[.alimony]}) cut = false ∧
    could (basic 100) {} (other {passive 40 with b:={(passive 40).b with creditor:=4}}) cut = false ∧
    could (basic 100) {} (other {passive 40 with b:={(passive 40).b with object:=.money 2}}) cut = false ∧
    fromFacts .uncovered (passive 40) (account 0) = some ⟨100,100,40,60⟩ ∧
    fromFacts .exhaust (passive 40) (account 0) = some ⟨100,100,40,0⟩ ∧
    fromFacts .complete (passive 40) (account 0) = some ⟨100,100,40,100⟩ ∧
    fromFacts .uncovered (passive 40) (account 70) 10 = some ⟨100,100,100,0⟩ ∧
    fromFacts .uncovered (passive 40) (account 70) 20 = some ⟨100,100,90,10⟩ ∧
    fromFacts .uncovered (passive 40) (account 70) 41 = none ∧
    fromFacts .uncovered (passive 0) {account 100 with asOf:=⟨6,4⟩}=none ∧
    fromFacts .uncovered (passive 0) {account 0 with asOf:=⟨6,6⟩}=none := by decide

theorem controls :
    fromFacts .uncovered (passive 100) (account 0) = some ⟨100,100,100,0⟩ ∧
    fromFacts .uncovered (passive 0) (account 100) = some ⟨100,100,100,0⟩ ∧
    fromFacts .uncovered (passive 0) (account 0) = some ⟨100,100,0,100⟩ ∧
    fromFacts .uncovered (passive 0) {account 100 with permitted:=false} = some ⟨100,100,0,100⟩ ∧
    fromFacts .uncovered (passive 0) {account 100 with owner:=3} = some ⟨100,100,0,100⟩ ∧
    fromFacts .uncovered (passive 0) {account 100 with debtKey:=8} = some ⟨100,100,0,100⟩ ∧
    sheet 11 80 30 0 = some [100,0,0,0,0] ∧
    sheet 12 80 30 0 = some [100,80,30,50,1] ∧
    sheet 12 80 30 1 = some [100,80,30,25,1] ∧
    sheet 12 80 90 1 = some [100,80,80,0,0] ∧
    line 30000 50000 1 = [220000,250000,250000,50000] ∧
    access .uncovered 300000 (union ⟨30000,50000,10000⟩) = 230000 := by decide

def first : Snapshot := ⟨3,⟨2,5⟩,8,⟨0,0,0⟩⟩
def second : Snapshot := ⟨3,⟨3,5⟩,7,⟨2,0,0⟩⟩
def audit (x y : Nat) (b := some second) :=
  pair .uncovered 3 10 6 2 1 x y 10 first.asOf second.asOf (some first) b

theorem dated :
    audit 4 3 = some (⟨8,4,0,4⟩,⟨7,3,2,1⟩) ∧
    audit 6 6 = some (⟨8,6,0,6⟩,⟨7,6,2,4⟩) ∧
    audit 4 6 = none ∧ audit 6 3 = none ∧
    audit 4 3 (some first) = none ∧ audit 4 3 none = none ∧
    audit 4 3 (some {second with asOf:=first.asOf}) = none ∧
    audit 4 3 (some {second with balance:=8}) = none ∧
    audit 4 3 (some {second with requestId:=9}) = none := by decide
end Dogma.Secondary.Means.Trials
