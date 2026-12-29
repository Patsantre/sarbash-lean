import Dogma.CessionWarranty
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Cession.Warranty.Trials
open Cession.Trials

def receipt (cap : Nat) : Cover := ⟨3,2,6,7,17,11,1,21,.agreement,cap,true⟩
def backed (cap : Nat) := if cap=0 then none else some (receipt cap)
def finding (c : Concern) (d := 3) (known := 7) : Finding := ⟨17,7,3,d,known,c,true,true,m⟩
def broken := finding (.foundational 87) 3 8
def observed (facts : List Finding) (d seen : Nat) := defects m facts d seen [] true
def adverse (facts : List Finding) (d seen : Nat) := decide (.foundational 87 ∈ observed facts d seen)



def collect (day face paid cost cap : Nat) (facts : List Finding) :=
  let bad := adverse facts day 25
  let ans := secure m (backed cap) face paid 20 day bad
  [bad.toNat,if bad then cost else 0,0,ans.isNone.toNat,ans.getD 0]

def tender (d paid : Nat) := if 19 ≤ d then paid else 0

def contract (existsNow promised : Nat) : Inventory :=
  ⟨7,.existing,25,if existsNow=1 then some 1 else none,promised,10000-(if (6:Nat)<7 then 1000 else 0)-(if (7:Nat)<7 then 1000 else 0)⟩

def quantities (a : Inventory) (d : Nat) : Option (List Nat) :=
  match inspectOn .explanation a d with
  | .notYet => some [0,0,0,0]
  | .absent => some [1,1,0,a.promised]
  | .short x => some [1,0,1,x]
  | .fits => some [1,0,0,0]
  | _ => none

def anticipated (born : Option Nat) (complete:=15) : Inventory := ⟨7,.future 10,complete,born,100,100⟩

theorem timing :
    inspectOn .enumerated (anticipated none) 10 = .excepted ∧
    inspectOn .explanation (anticipated none) 7 = .pending ∧
    inspectOn .explanation (anticipated (some 9)) 10 = .fits ∧
    inspectOn .explanation (anticipated none) 10 = .absent ∧
    inspectOn .explanation (anticipated (some 11)) 14 = .absent ∧
    inspectOn .explanation (anticipated none 9) 10 = .evidence ∧
    inspectOn .enumerated (contract 0 9000) 7 = .absent ∧
    inspectOn .explanation (contract 1 9001) 20 = .short 1 := by
  repeat' first | apply And.intro | rfl

theorem separate :
    respondent .printed m = 2 ∧ respondent .context m = 3 ∧
    collect 21 100 0 80 0 [] = [0,0,0,0,0] ∧
    collect 21 100 0 80 100 [] = [0,0,0,0,100] ∧
    collect 21 100 0 80 0 [broken] = [1,80,0,0,0] ∧
    collect 21 100 0 80 100 [broken] = [1,80,0,1,0] ∧
    secure m (some {receipt 100 with owedTo:=9}) 100 0 20 21 false = none ∧
    collect 21 100 60 80 100 [] = [0,0,0,0,40] := by
  repeat' first | apply And.intro | rfl


def shipment (n : Nat) (agreed : List Key) (allowed : Bool) :=
  let ground := Defence.Trials.succeeds .held (Defence.Trials.plea 1)
  let dispute := if n < 100 then [{finding (.objection 13) 1 2 with assignment:=Defence.Trials.early}] else []
  (if ground then 100-n else 0,defects Defence.Trials.early dispute 4 4 agreed allowed)

theorem sameDefence (n : Nat) (xs ys : List Key) (a b : Bool) :
    (shipment n xs a).1 = (shipment n ys b).1 := rfl

theorem defence :
    shipment 60 [] true = (40,[.objection 13]) ∧
    shipment 60 [13] true = (40,[]) ∧
    shipment 60 [14] true = (40,[.objection 13]) ∧
    shipment 60 [13] false = (40,[.objection 13]) ∧
    shipment 100 [] true = (0,[]) := by repeat' first | apply And.intro | rfl

def priorTo (k day pos : Nat) : Concern :=
  .prior {m with id:=8,next:=k,date:=⟨day,pos⟩}

theorem oneDay :
    observed [finding (priorTo 9 5 0) 5] 5 7 = [priorTo 9 5 0] ∧
    observed [finding (priorTo 9 5 1) 5] 5 7 = [] ∧
    observed [finding (priorTo 9 5 2) 5] 5 7 = [] ∧
    observed [finding (.prior {m with id:=8,next:=9,key:=77,date:=⟨5,0⟩}) 5] 5 7=[] := by
  repeat' first | apply And.intro | rfl

theorem independent :
    observed [finding .authority] 5 7 = [.authority] ∧
    observed [finding (priorTo 6 2 0)] 5 7 = [] ∧
    observed [finding (priorTo 9 2 0)] 5 7 = [priorTo 9 2 0] ∧
    observed [finding (priorTo 9 6 0)] 7 7 = [] ∧
    observed [finding (.objection 3) 6 7] 5 7 = [] ∧
    observed [finding (.objection 3) 6 7] 6 6 = [] ∧
    observed [finding (.objection 3) 6 7] 6 7 = [.objection 3] ∧
    observed [finding (.furtherPact 4),finding (.furtherLaw 5)] 7 7 =
      [.furtherPact 4,.furtherLaw 5] ∧
    observed [{finding .authority with actor:=2}] 7 7 = [] := by
  repeat' first | apply And.intro | rfl

def fromBuyer : Item Delivery := ⟨12,17,⟨13,1⟩,⟨7,2,6,.money 1,60⟩⟩
def defaultAt (ps : List (Item Delivery)) (qty := 100) (t : Moment := ⟨21,0⟩)
    (assent := true) (known := some m.date) (cap := 50) :=
  (afterSale (claim 100) m ⟨3,6,assent,true,qty⟩ known true (backed cap) ps t false).map Prod.snd

theorem moves :
    secure m (some (receipt 50)) 100 0 1 4 false = none ∧
    defaultAt [] 100 ⟨5,0⟩ = none ∧ defaultAt [] 100 ⟨5,1⟩ = some 0 ∧
    defaultAt [] 100 ⟨21,0⟩ false = none ∧ defaultAt [] 100 ⟨21,0⟩ true none = none ∧
    defaultAt [] 100 ⟨21,0⟩ true (some m.date) 0 = some 0 ∧
    defaultAt [] = some 50 ∧ defaultAt [] 30 = some 30 ∧
    defaultAt [fromBuyer] = some 40 ∧ defaultAt [fromBuyer] 80 = some 20 ∧
    defaultAt [fromBuyer,fromBuyer] = none ∧
    defaultAt [{fromBuyer with time:=⟨5,0⟩}] = none ∧
    defaultAt [{fromBuyer with what:={fromBuyer.what with recipient:=3}}] = none ∧
    defaultAt [{fromBuyer with uid:=m.id}] = none := by decide
def bySale (deal currency : Nat) (c : Option Cover := some (receipt 50)) (id := 11) :=
  let r := claim 100
  (afterSale {r with b:={r.b with deal:=deal,object:=.money currency}}
    {m with deal:=deal,id:=id} ⟨3,6,true,true,100⟩ (some m.date) true c [] ⟨21,0⟩ false).map Prod.snd

theorem scope :
    bySale 17 1=some 50 ∧ bySale 18 1=none ∧ bySale 17 2=none ∧
    bySale 17 1 (some (receipt 50)) 15=none ∧
    bySale 18 1 (some {receipt 50 with deal:=18})=some 50 ∧
    bySale 17 2 (some {receipt 50 with currency:=2})=some 50 ∧
    bySale 17 2 none=some 0 := by decide

def withSource (src : Key) (why : Ground) (p : Cover) :=
  let r := claim 100
  (afterSale {r with b:={r.b with source:=src,basis:=why}} m
    ⟨3,6,true,true,100⟩ (some m.date) true (some p) [] ⟨21,0⟩ false).map Prod.snd

theorem separateGround :
    withSource 21 .agreement (receipt 50)=some 50 ∧
    withSource 22 .agreement (receipt 50)=none ∧
    withSource 21 .injury (receipt 50)=none ∧
    withSource 22 .agreement {receipt 50 with source:=22}=some 50 ∧
    withSource 21 .injury {receipt 50 with basis:=.injury}=some 50 := by decide

def fundedBy (deal currency : Nat) (s : Funding) :=
  let r := claim 90
  let p := pay 60
  let wired := {p with delivery:={p.delivery with deal:=deal,what:={p.delivery.what with object:=.money currency}}}
  who {r with b:={r.b with deal:=deal,object:=.money currency}}
    {event (.expense s wired) with move:={m with deal:=deal}} cut

theorem suretyOrPledge :
    let a := (claim 100).b
    fundedBy 17 1 (.surety a 6)=(6,60,30) ∧
    fundedBy 17 1 (.pledger a 6)=(6,60,30) ∧
    fundedBy 18 1 (.surety a 6)=(3,0,90) ∧
    fundedBy 17 2 (.pledger a 6)=(3,0,90) ∧
    fundedBy 17 2 (.pledger {a with object:=.money 2} 6)=(6,60,30) ∧
    fundedBy 18 1 (.surety {a with deal:=18} 6)=(6,60,30) := by decide

end Dogma.Cession.Warranty.Trials
