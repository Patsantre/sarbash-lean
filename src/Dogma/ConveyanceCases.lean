import Dogma.Conveyance
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
namespace Dogma.Cession.Bargains.Trials
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain Prospect.Archive
open Mail.Archive Cession.Trials

def exampleBook (mode : Closing Key) (stat : Nat) (second := 4000) (version := 1) :
    Book Key Person Object :=
  {contract:={id:=11,version:=1,document:=21,assignor:=3,assignee:=6,description:=description 7,
               basis:=.sale (.money 1) (.fixed 7000),closing:=mode,
               statute:=if stat=1 then some (41,some (.notBefore ⟨9,0⟩)) else none}
   facts:={completeThrough:=⟨25,0⟩,declarations:=[⟨11,1,21,.contract,3,6,⟨4,0⟩⟩,⟨11,1,21,.contract,6,3,⟨4,0⟩⟩],payments:=[⟨11,31,⟨5,0⟩,⟨1,6,3,.money 1,3000,false⟩⟩,
                  ⟨11,32,⟨7,0⟩,⟨version,6,3,.money 1,second,false⟩⟩]}
   rights:=[asset 7 3 10000 1]
   history:={register:={completeThrough:=⟨25,0⟩}}
   limits:=fun _ => {terms:={edition:=.book2016}}}

def see (b : Book Key Person Object) (d : Nat) :
    Option (Consideration Object × Position Key Person Object) := do
  let .ok s := b.atTime ⟨d,0⟩ ⟨25,0⟩ | none
  let p ← s.consideration
  let [r] := s.positions | none
  return (p,r)

def price (d second version : Nat) : Option (List Nat) := do
  let (p,r) ← see (exampleBook .onFullPrice 0 second version) d
  return [p.received,← p.balance,← p.excess,r.assigned,r.original]

def special (d start stat : Nat) : Option (List Nat) := do
  let (p,r) ← see (exampleBook (.underContract (.notBefore ⟨start,0⟩)) stat) d
  let k ← match r.instrument with
    | some .contract => some 1
    | some .statute => some 2
    | _ => none
  return [k,r.original,r.assigned,← p.balance]

def sale (mode : Closing Key) (v := 1) (gift := false) :=
  let b := exampleBook mode 0
  {b with contract:={b.contract with basis:=if gift then .gift else b.contract.basis},
          facts:={b.facts with
             declarations:=[⟨11,1,21,.contract,3,6,⟨1,0⟩⟩,⟨11,1,21,.contract,6,3,⟨1,0⟩⟩,
               ⟨11,1,22,.convey 7,3,6,⟨10,0⟩⟩,⟨11,v,22,.convey 7,6,3,⟨10,0⟩⟩],
             payments:=if gift then [] else [⟨11,32,⟨10,0⟩,⟨1,6,3,.money 1,7000,false⟩⟩]}}

def result (b : Book Key Person Object) (d : Nat) : Option (List Nat) := do
  let (p,r) ← see b d
  return [r.original,r.assigned,← p.balance]

def remit (id ref n d : Nat) (who := 6) : Entry Key (Posting Key Person Object) :=
  ⟨7,id,⟨d,0⟩,.forward ref ⟨3,who,.money 1,n,false⟩⟩

def view (f : File Key Person Object) (seen cut : Nat) (xs : List (Attribution Key Person)) :
    Option (List Nat) := do
  guard (dated f.proposal.id f.claim.id f.claim.creditor f.proposal.move.toParty
    ⟨cut,0⟩ ⟨seen,0⟩ xs f.payments)
  let .ok a := f.atTime ⟨cut,0⟩ | none
  let .ok b := turnover a f xs ⟨seen,0⟩ | none
  return [b.least,b.most,b.handed,a.remaining,(b.least==b.most).toNat]

def steps := ledger 10000 [Mail.Trials.letter m 3 8 0]
   [toRow 1 3 1000 3 0,toRow 2 6 1000 6 0,toRow 3 3 2000 7 0,toRow 4 3 1500 9 0,
    remit 5 3 800 10,remit 6 4 1000 11]

def both (seen confirmed lot part : Nat) :=
  view {steps with collectionRule:=if part=0 then .all else .fraction 1 2 (by decide) (by decide)}
    seen 11 [⟨11,7,if lot=1 then 4 else 14,3,6,confirmed,⟨12,0⟩⟩]

def single (notified : Nat) (xs : List (Entry Key (Posting Key Person Object))) (part := CollectionRule.all)
    (conf := 100) (beneficiary := 6) :=
  let f := ledger 100 [Mail.Trials.letter m 3 notified 0] (toRow 1 3 100 9 0 :: xs)
  view {f with collectionRule:=part} 12 12
    (if notified ≤ 9 then [⟨11,7,1,3,beneficiary,conf,⟨10,0⟩⟩] else [])

theorem agreement :
    result (sale (.underContract .onAvailability)) 5 = some [0,10000,7000] ∧
    result (sale (.underContract .onAvailability) 1 true) 5 = some [0,10000,0] ∧
    result (sale .onFullPrice) 5 = some [10000,0,7000] ∧
    result (sale (.separateAct 22)) 5 = some [10000,0,7000] ∧
    result (sale .onFullPrice) 10 = some [0,10000,0] ∧
    result (sale (.separateAct 22)) 10 = some [0,10000,0] ∧
    result (sale (.separateAct 22) 2) 10 = some [10000,0,0] := by
  repeat' first | apply And.intro | rfl

theorem timing :
    price 7 3999 1 = some [6999,1,0,0,10000] ∧
    price 7 4000 1 = some [7000,0,0,10000,0] ∧
    price 7 4000 2 = some [3000,4000,0,0,10000] ∧
    special 6 6 0 = some [1,0,10000,4000] ∧ special 6 6 1 = some [2,10000,0,4000] ∧
    special 9 12 0 = some [1,10000,0,0] ∧ special 9 12 1 = some [2,0,10000,0] := by
  repeat' first | apply And.intro | rfl

theorem notices :
    single 10 [] = some [100,100,0,0,1] ∧ single 8 [] = some [100,100,0,100,1] ∧
    single 8 [] .retain = some [0,0,0,100,1] ∧
    single 8 [] .all 100 5 = some [0,100,0,100,0] ∧ single 8 [] .all 101 = none ∧
    single 8 [remit 2 1 100 11] = some [0,0,100,0,1] ∧
    single 10 [remit 2 1 100 11] = some [0,0,100,0,1] ∧
    single 8 [remit 2 1 100 11,remit 3 1 1 12] = none ∧
    single 10 [remit 2 1 101 11] = none ∧ single 10 [remit 2 1 100 11 8] = none := by
  repeat' first | apply And.intro | rfl

theorem notPooled :
    both 11 1500 1 0 = some [1200,1700,1800,5000,0] ∧
    both 12 1500 2 0 = some [1200,1700,1800,5000,0] ∧
    both 12 1500 1 0 = some [1700,1700,1800,5000,1] ∧
    both 12 1500 1 1 = some [200,200,1800,5000,1] ∧ (2000+1500)/2-1800 = (0:Nat) := by
  repeat' first | apply And.intro | rfl

def witness (known : Nat) (pos := 0) (id := 1) : Attribution Key Person :=
  ⟨11,7,id,3,6,100,⟨known,pos⟩⟩

def originalBook (known pos recorded lot : Nat) :=
  let b := exampleBook (.underContract .onAvailability) 0
  let h := {b.history with notices:=[toNote (Mail.Trials.letter m 3 8 0)],payments:=[toRow 1 3 100 9 recorded]}
  {b with evidence:=[witness known pos lot],history:=h}

def snapshot (legacy : Bool) (known : Nat) (pos := 0) (received := 0) (lot := 1) :
    Option (Nat × Nat) := do
  let b := originalBook known pos received lot
  let .ok r := if legacy then b.rightAt 7 ⟨12,0⟩ ⟨12,0⟩
                else checkedRight b 7 ⟨12,0⟩ ⟨12,0⟩ | none
  let .ok a := r.collected | none
  return (a.least,a.most)

def simple (seen known : Nat) :=
  view (ledger 100 [Mail.Trials.letter m 3 8 0] [toRow 1 3 100 9 0]) seen 12 [witness known]

theorem realTime :
    snapshot true 7 = some (100,100) ∧
    snapshot false 7 = none ∧
    snapshot false 9 0 1 = none ∧
    snapshot false 9 1 1 = some (100,100) ∧
    snapshot false 10 = some (100,100) ∧
    snapshot false 13 = some (0,100) ∧
    snapshot false 7 0 0 88 = some (0,100) ∧
    simple 12 7 = none ∧ simple 12 9 = some [100,100,0,100,1] ∧
    simple 12 13 = some [0,100,0,100,0] ∧ simple 11 10 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Bargains.Trials
