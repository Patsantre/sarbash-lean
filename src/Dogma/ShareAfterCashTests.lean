import Dogma.ShareAfterCashProof
import Dogma.ActualRankTrials

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 4000000
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash.Tests
open Series
open Series.Trials (file back bankOf atCut row)
open Account.Tests (line)
open Refund.Test (transfer)



def form120 : Form := ⟨⟨loan 7 120,[2,3,4],79⟩,[⟨2,30⟩,⟨3,30⟩,⟨4,60⟩],false,.silent⟩
def schedule (a b : Nat) := file form120
  [line 1 0 2 30,line 2 a 3 30,line 3 b 4 60] (fun i => i-1)
def paidBy (i n : Nat) := back (schedule 2 2) [transfer 1 i n]
def between := bankOf (paidBy 4 10)
  [line 1 2 3 30,line 2 0 2 30,line 3 2 4 60]

theorem b1144_between :
    ask between [0]=some 0 ∧ checkBook between .all=true ∧
    expense between.c=90 ∧ prior between.c=30 ∧ Refund.separate between.c=true ∧
    series between.c=false ∧ assess between=none ∧ row between 4=none ∧
    query between .author .ordinary 4=none ∧
    Refund.portion between.c (.allocated none between.sheet) 4=none := by
  repeat' first | apply And.intro | rfl

def twoNames : Form := ⟨⟨loan 7 120,[2,3],78⟩,[⟨2,60⟩,⟨3,60⟩],false,.silent⟩
def duo (a n : Nat) := back (file twoNames
    [line 1 a 3 30,line 2 3 3 30,line 3 2 2 60] (fun i => if i=2 then 1 else 5))
    [transfer 1 3 n]
def viaPair (x : File) := Pair.calculate x.c 3 x.force x.sheet

theorem b1145c_pair :
    ask (duo 0 9) [0]=some 0 ∧ ask (duo 0 10) [0]=some 0 ∧
    viaPair (duo 0 9)=none ∧ viaPair (duo 0 10)=none ∧ assess (duo 0 10)=none ∧
    viaPair (duo 3 10)=some ⟨30,0⟩ ∧ viaPair (duo 3 9)=some ⟨31,0⟩ := by
  repeat' first | apply And.intro | rfl



theorem between_now :
    creditor between=some 0 ∧ account between 2=some ⟨90,15,0,10,65,0⟩ ∧
    account between 3=some ⟨0,30,0,0,0,30⟩ ∧ account between 4=some ⟨0,45,10,0,0,35⟩ ∧
    account (back between [transfer 1 4 9]) 4=some ⟨0,45,9,0,0,36⟩ ∧
    account (back between [transfer 1 3 10]) 3=some ⟨0,30,10,0,0,20⟩ ∧
    account (back between [transfer 1 3 10]) 4=some ⟨0,45,0,0,0,45⟩ := by
  repeat' first | apply And.intro | rfl


theorem pair_now :
    account (duo 0 9) 2=some ⟨60,15,0,9,36,0⟩ ∧
    account (duo 0 10) 2=some ⟨60,15,0,10,35,0⟩ ∧
    account (duo 0 10) 3=some ⟨30,75,10,0,0,35⟩ ∧
    account (duo 0 11) 2=some ⟨60,15,0,11,34,0⟩ ∧
    account (duo 3 10) 2=some ⟨60,20,0,10,30,0⟩ ∧
    account (duo 3 9) 3=some ⟨60,100,9,0,0,31⟩ ∧
    room (duo 0 45) 3 2=some 0 ∧ account (duo 0 46) 2=none := by
  repeat' first | apply And.intro | rfl

inductive Turn where | first | middle | last

def orderedBank (t : Turn) (a b : Person) :=
  match t with
  | .first => schedule a b
  | .middle => bankOf (schedule a b) [line 1 a 3 30,line 2 0 2 30,line 3 b 4 60]
  | .last =>
    let x := schedule a b
    {x with c:={x.c with settled:=⟨4,2⟩, bank:=[line 1 a 3 30,line 2 b 4 60,line 3 0 2 30]}}

def equal (x : File) := {x with c:={x.c with weight:=fun _ => 1}}

def threeRows (x : File) : Option (Nat × Entry × Entry × Entry) := do
  return (← creditor x, ← account x 2, ← account x 3, ← account x 4)

theorem one (t : Turn) :
    threeRows (orderedBank t 2 2) =
      some (0,⟨90,15,0,0,75,0⟩,⟨0,30,0,0,0,30⟩,⟨0,45,0,0,0,45⟩) ∧
    threeRows (equal (orderedBank t 2 2)) =
      some (0,⟨90,30,0,0,60,0⟩,⟨0,30,0,0,0,30⟩,⟨0,30,0,0,0,30⟩) := by
  cases t <;> exact ⟨rfl,rfl⟩

theorem two (t : Turn) :
    threeRows (orderedBank t 2 3) =
      some (0,⟨30,15,0,0,15,0⟩,⟨60,30,0,0,30,0⟩,⟨0,45,0,0,0,45⟩) ∧
    threeRows (equal (orderedBank t 2 3)) =
      some (0,⟨30,30,0,0,0,0⟩,⟨60,30,0,0,30,0⟩,⟨0,30,0,0,0,30⟩) := by
  cases t <;> exact ⟨rfl,rfl⟩


theorem reverse (t : Turn) :
    threeRows (back (orderedBank t 3 2) [transfer 1 4 9]) =
      some (0,⟨60,15,0,9,36,0⟩,⟨30,30,0,0,0,0⟩,⟨0,45,9,0,0,36⟩) ∧
    threeRows (back (equal (orderedBank t 3 2)) [transfer 1 4 9]) =
      some (0,⟨60,30,0,9,21,0⟩,⟨30,30,0,0,0,0⟩,⟨0,30,9,0,0,21⟩) := by
  cases t <;> exact ⟨rfl,rfl⟩

def cuts (x : File) :=
  (creditor (atCut x ⟨4,1⟩),creditor (atCut x ⟨4,2⟩),creditor (atCut x ⟨4,3⟩))

theorem creditorSteps :
    cuts (orderedBank .first 2 2)=(some 90,some 60,some 0) ∧
    cuts (orderedBank .middle 2 2)=(some 90,some 60,some 0) ∧
    cuts (orderedBank .last 2 2)=(some 90,some 30,some 0) ∧
    cuts (orderedBank .first 2 3)=(some 90,some 60,some 0) ∧
    cuts (orderedBank .middle 2 3)=(some 90,some 60,some 0) ∧
    cuts (orderedBank .last 2 3)=(some 90,some 30,some 0) ∧
    account (atCut (orderedBank .last 2 3) ⟨4,2⟩) 2=none ∧
    account (atCut between ⟨5,0⟩) 2=some ⟨90,15,0,0,75,0⟩ ∧
    account (atCut between ⟨5,1⟩) 2=some ⟨90,15,0,10,65,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem afterCash (t : Turn) :
    threeRows (back (orderedBank t 2 3) [transfer 1 4 9])=
      some (0,⟨30,15,0,9,6,0⟩,⟨60,30,0,0,30,0⟩,⟨0,45,9,0,0,36⟩) ∧
    threeRows (back (equal (orderedBank t 2 3)) [transfer 1 4 9 3])=
      some (0,⟨30,30,0,0,0,0⟩,⟨60,30,0,9,21,0⟩,⟨0,30,9,0,0,21⟩) ∧
    threeRows (back (equal (orderedBank t 2 2)) [transfer 1 4 9])=
      some (0,⟨90,30,0,9,51,0⟩,⟨0,30,0,0,0,30⟩,⟨0,30,9,0,0,21⟩) := by
  cases t <;> exact ⟨rfl,rfl,rfl⟩



theorem ten (t : Turn) :
    threeRows (back (orderedBank t 2 2) [transfer 1 4 10]) =
      some (0,⟨90,15,0,10,65,0⟩,⟨0,30,0,0,0,30⟩,⟨0,45,10,0,0,35⟩) ∧
    threeRows (back (orderedBank t 3 2) [transfer 1 4 10]) =
      some (0,⟨60,15,0,10,35,0⟩,⟨30,30,0,0,0,0⟩,⟨0,45,10,0,0,35⟩) ∧
    threeRows (back (equal (orderedBank t 2 2)) [transfer 1 4 10]) =
      some (0,⟨90,30,0,10,50,0⟩,⟨0,30,0,0,0,30⟩,⟨0,30,10,0,0,20⟩) ∧
    threeRows (back (equal (orderedBank t 3 2)) [transfer 1 4 10]) =
      some (0,⟨60,30,0,10,20,0⟩,⟨30,30,0,0,0,0⟩,⟨0,30,10,0,0,20⟩) := by
  cases t <;> exact ⟨rfl,rfl,rfl,rfl⟩



def post (xs : List Line) := back (orderedBank .middle 2 3) xs

theorem tryToBreak :
    room (post [transfer 1 4 9]) 4 2=some 6 ∧
    room (post [transfer 1 4 9]) 4 3=some 30 ∧
    check (post [transfer 1 4 9,transfer 2 4 7])=false ∧
    check (post [transfer 1 4 9,transfer 2 4 7,transfer 3 4 29 3])=false ∧
    threeRows (post [transfer 1 4 9,transfer 2 4 6,transfer 3 4 30 3])=
      some (0,⟨30,15,0,15,0,0⟩,⟨60,30,0,30,0,0⟩,⟨0,45,45,0,0,0⟩) ∧
    check (equal (post [transfer 1 4 9]))=false ∧
    check (equal (post [transfer 1 4 9 3]))=true ∧
    check (post [transfer 1 3 1])=false ∧
    check (post [transfer 1 4 1 4])=false ∧
    check (post [transfer 1 8 1])=false ∧
    check (post [transfer 1 4 9,transfer 1 4 9])=false ∧
    check (post [{transfer 1 4 9 with uid:=102}])=false ∧
    account (post []) 0=none ∧ account (post []) 1=none ∧ account (post []) 7=none ∧
    room (orderedBank .last 2 4) 3 2=some 15 ∧ room (orderedBank .last 2 4) 3 4=some 15 := by
  repeat' first | apply And.intro | rfl

def pair30 (w : Person → Nat) :=
  file twoNames [line 1 0 3 30,line 2 2 3 30,line 3 3 2 60] w

theorem pair30_60 :
    account (pair30 (fun i => i-1)) 2=some ⟨30,30,0,0,0,0⟩ ∧
    account (pair30 (fun i => i-1)) 3=some ⟨60,60,0,0,0,0⟩ ∧
    room (pair30 (fun _ => 1)) 2 3=some 15 ∧
    account (pair30 (fun _ => 1)) 3=some ⟨60,45,0,0,15,0⟩ := by
  repeat' first | apply And.intro | rfl


namespace R62
def contract120 : Form := {form120 with header:={form120.header with clause:=83}}
def w123 (i : Person) := if i=2 then 1 else if i=3 then 2 else 3
def journal (bank : List Line) (sh : Allocation.Sheet := Allocation.single) :=
  atCut (file contract120 bank w123 sh) ⟨5,4⟩
def payerSplit := journal [line 1 0 2 30,line 2 2 3 30,line 3 2 4 60]
def close90 := journal [line 1 0 2 30,line 3 2 3 90]
  (fun u => if u=103 then some [⟨3,30⟩,⟨4,60⟩] else none)
def after9 := back close90 [transfer 1 4 9]
def dueFrom (x : File) (i : Person) :=
  (query x .author .ordinary i).map fun p => p.2.2.2


def another := bankOf payerSplit [line 1 0 2 30,line 2 3 3 30,line 3 2 4 60]
theorem split1144_changed :
    ask payerSplit [0]=some 0 ∧ external payerSplit=none ∧
    dueFrom payerSplit 3=none ∧ row payerSplit 3=some (0,180,6) ∧
    account payerSplit 3=some ⟨0,30,0,0,0,30⟩ ∧
    ask another [0]=some 0 ∧ row another 3=none ∧
    account another 3=some ⟨30,30,0,0,0,0⟩ ∧
    account another 2=some ⟨60,15,0,0,45,0⟩ := by
  repeat' first | apply And.intro | rfl


def after11 := back close90 [transfer 1 4 11]
theorem recipient1145c_changed :
    dueFrom after9 4=some (0,216,6) ∧ dueFrom after11 4=some (0,204,6) ∧
    account after9 4=some ⟨0,45,9,0,0,36⟩ ∧
    account after11 4=some ⟨0,45,11,0,0,34⟩ ∧
    received after11.c=11 ∧ account after11 2=some ⟨90,15,0,11,64,0⟩ ∧
    account (back close90 [{transfer 1 4 11 with what:={(transfer 1 4 11).what with
      received:=false}}]) 2=some ⟨90,15,0,0,75,0⟩ ∧
    account (back close90 [transfer 1 4 11 3]) 2=none := by
  repeat' first | apply And.intro | rfl

end R62

def uneven := {between with c:={between.c with weight:=
  fun i => if i=2 then 2 else if i=3 then 3 else 7}}
def lateD := orderedBank .last 2 3
def unposted := bankOf lateD [line 1 2 3 30,line 2 3 4 60,line 3 0 2 30 false]

theorem limits :
    creditor uneven=some 0 ∧ fraction uneven.c 2=(15,0) ∧
    fraction uneven.c 3=(22,6) ∧ fraction uneven.c 4=(52,6) ∧
    Refund.denominator uneven.c=12 ∧ account uneven 2=none ∧
    account {between with c:={between.c with weight:=fun i => if i=3 then 0 else 1}} 2=none ∧
    creditor unposted=some 30 ∧ account unposted 2=none ∧
    check {lateD with c:={lateD.c with settled:=⟨4,3⟩}}=false ∧
    check (back lateD [{transfer 1 4 9 with time:=⟨4,3⟩}])=false ∧
    check (back lateD [{transfer 1 4 9 with time:=⟨4,4⟩}])=true ∧
    creditor (bankOf lateD [line 1 2 3 30,line 2 3 4 60,line 3 0 2 31])=none ∧
    creditor {lateD with c:={lateD.c with signatures:=lateD.c.signatures.take 2}}=none ∧
    creditor Series.Trials.pieces90=none ∧ check Series.Trials.pieces90=false := by
  repeat' first | apply And.intro | rfl


theorem examples :
    Admissible between ∧ Admissible (duo 0 10) ∧ Admissible (post [transfer 1 4 9]) ∧
    (Admissible R62.after9 ∧ Series.Stream R62.after9.c) ∧
    (Admissible (duo 3 10) ∧ Pair.EvidenceOfPayment (duo 3 10).c 3
      (duo 3 10).force (duo 3 10).sheet) := by
  exact ⟨(check_iff _).mp rfl,(check_iff _).mp rfl,(check_iff _).mp rfl,
    ⟨(check_iff _).mp rfl,(Series.series_iff _).mp rfl⟩,
    ⟨(check_iff _).mp rfl,(Pair.complete_iff ..).mp rfl⟩⟩

end Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash.Tests
