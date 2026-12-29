import Dogma.BurdenPortionsSource
import Dogma.BurdenSeveralTests


set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 17000000
namespace Dogma.Plural.BurdenSeveral.Portions.Tests
open External.Schedule ShareBack Fraction Insolvent
open Active.Trials (wire)
open BurdenSeveral.Tests (trial twelve rows x y proof move)
def fileOf (n scale : Nat) (jointRights explicit : Bool) :=
  let c := Expense.Tests.tri n scale
  let b := {c.atDebt.debt with holders:={agreed:=jointRights}}
  {c with atDebt:={c.atDebt with debt:=b},owners:=if explicit then some ⟨7,17,.holders,[(20,5),(21,7)],.law,true⟩ else none}

def request (a b : Nat) (specific := false) (d := 10) (n:=12) (scale:=1)
    (reverseOrder:=false) (together:=false) : Expense.Request :=
  ⟨External.Tests.hist (fileOf n scale together specific)
    (if reverseOrder then [wire 201 21 b 10 2 d,wire 202 20 a 10 6]
     else [wire 201 20 a 10 2,wire 202 21 b 10 6 d]),10,20,.yes,.yes,[],[]⟩
def even := trial (request 6 6)
def record (r : Expense.Request) (es : List Passive.Step) :=
  rows es (es.map (fun e => proof e r)) r
def pair := request 5 7 true
def uneven := record pair [x,y]
def repaid12 : Sheet := ⟨[10,11],⟨12,3⟩,⟨9,3⟩,⟨9,6⟩,⟨11,2⟩⟩

theorem bothClosed :
    divide even=none ∧ Expense.initial even.r 11=none ∧
    fully even.r=true ∧ initial even.r 11=some ⟨12,3⟩ ∧
    splitLoss even=some twelve ∧ share even 10=some ⟨12,2⟩ ∧
    collect even 11=some ⟨12,2⟩ ∧ collect even 10=none ∧ collect even 12=none ∧
    splitLoss (trial {even.r with holder:=21})=some twelve ∧
    splitLoss (trial {even.r with holder:=22})=none ∧
    splitLoss (trial (request 6 6 (together:=true)))=some twelve := by
  repeat' first | apply And.intro | rfl

theorem precise :
    divide uneven=none ∧
    due pair 20=5 ∧ due pair 21=7 ∧
    splitLoss uneven=some repaid12 ∧
    share uneven 10=some ⟨11,2⟩ ∧ share uneven 11=some ⟨11,2⟩ ∧
    collect uneven 11=some ⟨7,2⟩ ∧ collect uneven 10=none ∧ collect uneven 12=none ∧
    collect (record (request 5 7 true (reverseOrder:=true)) [x,y]) 11=some ⟨7,2⟩ ∧
    collect (record (request 5 7 true (together:=true)) [x,y]) 11=some ⟨7,2⟩ := by
  repeat' first | apply And.intro | rfl

theorem variations :
    collect (record pair [x]) 11=some ⟨11,2⟩ ∧
    collect (record pair [y]) 11=some ⟨8,2⟩ ∧
    collect (record pair [move 2 12 2,move 4 11 1]) 11=some ⟨8,2⟩ ∧
    collect (record pair [x,move 4 11 6]) 11=none ∧
    (account (record pair [x,move 4 11 6]) 11).map (fun l => l.parts.extra)=some 1 ∧
    splitLoss (record pair [x,x])=none ∧
    splitLoss (record pair [{x with uid:=201}])=none ∧
    splitLoss (record pair [move 4 12 1])=none ∧
    splitLoss (rows [y] [proof x pair] pair)=none ∧
    splitLoss (rows [x] [proof x pair,proof x pair] pair)=none ∧
    splitLoss (rows [x] [] pair)=none := by
  repeat' first | apply And.intro | rfl

theorem sumAlone :
    splitLoss (trial (request 5 7))=none ∧
    splitLoss (trial (request 6 6 true))=none ∧
    splitLoss (trial (request 4 8 true))=none ∧
    splitLoss (trial (request 5 6 true))=none ∧
    splitLoss (trial (request 5 7 true 11))=none ∧
    splitLoss (trial (request 5 8 true))=some twelve ∧
    splitLoss (trial {pair with signatures:=Expense.Tests.sign Expense.Tests.early})=none ∧
    splitLoss {uneven with endOf:={uneven.endOf with noOtherTerms:=.unknown}}=none ∧
    splitLoss {uneven with seen:=⟨11,2⟩}=none ∧
    splitLoss (trial {pair with full:=.unknown})=none ∧
    splitLoss (trial {pair with expense:=.unknown})=none := by
  repeat' first | apply And.intro | rfl

theorem odd :
    splitLoss (trial (request 3 4 false 10 7 1))=none ∧
    share (trial (request 7 7 false 10 7 2)) 10=some ⟨7,2⟩ ∧
    collect (record (request 7 7 false 10 7 2) [x,y]) 11=some ⟨2,2⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.BurdenSeveral.Portions.Tests
