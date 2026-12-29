import Dogma.CessionPriority
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Cession.Priority.Trials
open Cession.Trials

def offered (id who signed : Nat) (r : Bargains.Rule) : Option Move := do
  let d ← Bargains.day ⟨some signed,some signed⟩ r none
  return {m with id:=id,next:=who,date:=⟨d,0⟩}
def seniorAt (r : Bargains.Rule) :=
  (first ([offered 11 6 1 r,offered 12 7 3 .atAgreement].filterMap id)).map Move.next
def x := {m with date:=⟨7,0⟩}
def y := {m with id:=12,next:=7,date:=⟨8,0⟩}

theorem legal :
    seniorAt (.atPrice (some 5)) = [7] ∧ seniorAt .atAgreement = [6] ∧
    seniorAt (.atPrice (some 3)) = [] ∧
    first [y,x] = [x] ∧ first [x,y] = [x] ∧
    first [x,{y with date:=⟨7,1⟩}] = [x] ∧ first [x,{y with date:=⟨7,0⟩}] = [] ∧
    first [x,{y with old:=8}] = [] ∧ first [x,{y with key:=8}] = [] := by
  repeat' first | apply And.intro | rfl

def payment (value := 100) : Paid := ⟨32,7,2,7,false,value,⟨12,0⟩,y⟩
def seller : Notice := ⟨7,11,x,3,.actual,⟨9,0⟩,⟨13,0⟩⟩
def taker (k : Key) (d : Nat) : Notice := ⟨k,11,x,7,.should,⟨d,0⟩,⟨15,0⟩⟩
def branch (xs : List Notice) (p := payment) (complete := true) (v := Voice.author) :=
  assessedRisk v [x,y] p ⟨15,0⟩ xs complete
theorem both :
    branch [seller] = some [(true,false)] ∧
    branch [seller,taker 7 12] = some [(true,true)] ∧
    branch [seller,taker 7 12] payment true .alternative = some [(true,false),(false,true)] ∧
    branch [taker 7 12] = some [(false,true)] ∧
    branch [seller,taker 7 13] = some [(true,false)] ∧
    branch [seller] payment false = some [(true,false),(true,true)] ∧
    branch [] = some [(false,false)] ∧ branch [taker 7 6] = some [] := by
  repeat' first | apply And.intro | rfl

theorem links :
    branch [seller] {payment with payer:=9} = none ∧ branch [seller] {payment with toParty:=6} = none ∧
    branch [seller] {payment with key:=8} = none ∧ branch [seller] {payment with units:=0} = none ∧
    branch [seller] {payment with onBehalfOfFirst:=true} = none ∧
    branch [seller] {payment with time:=⟨7,2⟩} = none ∧
    branch [{seller with firstTransfer:=12}] = some [(false,false)] ∧
    branch [taker 8 11] = some [(false,false)] := by
  repeat' first | apply And.intro | rfl

def again (who : Person) := {x with id:=13,next:=who,date:=⟨9,0⟩}

theorem continued :
    first [x,y,again 6]=[x] ∧ first [again 6,y,x]=[x] ∧
    first [x,y,again 7]=[x] ∧ first [x,y,again 8]=[x] ∧
    first [x,y,{again 8 with id:=12}]=[] ∧ first [x,x,y]=[] ∧
    first [x,y,{again 6 with deal:=18}]=[] ∧
    risk .author x (again 6) {payment with forLater:=again 6,toParty:=6}
      ⟨15,0⟩ [seller] true=none ∧
    risk .author {x with deal:=18} {y with deal:=18} payment
      ⟨15,0⟩ [seller,taker 7 12] true=none ∧
    risk .author {x with deal:=18} {y with deal:=18} {payment with forLater:={y with deal:=18}}
      ⟨15,0⟩ [seller,taker 7 12] true=some [(false,false)] ∧
    branch [{seller with about:={x with date:=⟨6,1⟩}}]=some [(false,false)] := by
  repeat' first | apply And.intro | rfl

def toSix := {payment with forLater:=again 6,toParty:=6}
def ySeller := {seller with about:=y, firstTransfer:=y.id}
def tiedSix := {again 6 with date:=x.date}
def atIssue (ms : List Move) (p := payment) (ds := [seller]) :=
  assessedRisk .author ms p ⟨15,0⟩ ds true

theorem checkHistory :
    risk .author y (again 6) toSix ⟨15,0⟩ [ySeller] true = some [(true,false)] ∧
    atIssue [x,y,again 6] toSix [ySeller] = none ∧
    atIssue [x,y,again 6] = some [(true,false)] ∧
    atIssue [y,again 6,x] = some [(true,false)] ∧
    atIssue [x,y] {payment with id:=11} = none ∧
    atIssue [x,again 7] payment = none ∧
    atIssue [x,y,{again 6 with id:=11,date:=⟨15,1⟩}] = some [(true,false)] ∧
    first [x,tiedSix,y]=[] ∧ (holders [x,tiedSix,y]).eraseDups=[6] ∧
    holders [x,{tiedSix with next:=8},y]=[] ∧ atIssue [x,tiedSix,y]=none := by
  repeat' first | apply And.intro | rfl

def answer (seen bank aware own cash : Nat) :=
  let p := if bank=1 then payment cash else {payment cash with toParty:=6}
  let findings := [seller,taker (if own=1 then 7 else 8) aware]
  let order := decide (x ∈ first [x,y])
  match assessedRisk .author [x,y] p ⟨seen,0⟩ findings true with
  | none => some [0,0,0,order.toNat]
  | some [(k,n)] => some [p.units,k.toNat,n.toNat,order.toNat]
  | _ => none

theorem proofTime :
    answer 12 1 12 1 300 = some [300,0,0,1] ∧
    answer 14 1 12 1 300 = some [300,1,0,1] ∧
    answer 15 1 12 1 300 = some [300,1,1,1] ∧
    answer 15 1 13 1 300 = some [300,1,0,1] ∧
    answer 15 0 12 1 300 = some [0,0,0,1] ∧
    risk .author x y payment ⟨14,0⟩ [seller,taker 7 12] false = some [(true,false),(true,true)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Priority.Trials
