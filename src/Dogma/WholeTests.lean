import Dogma.WholePosition
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
namespace Dogma.Whole.Tests
open Obligations.ContractTransfer

def p : Bond := ⟨21,17,8,.agreement,1,6,.doAct,.money 9,100⟩
def w : Bond := ⟨22,17,8,.agreement,6,1,.doAct,.work 10,10⟩
def change : PartyChange := ⟨17,6,1,7,⟨10,0⟩⟩
def dp : Done := ⟨p,7,change.moment⟩
def dw : Done := ⟨w,7,change.moment⟩
theorem paired :
    position change [p,w] [dp,dw] = some [{p with creditor:=7},{w with debtor:=7}] ∧
    position change [p,w] [dp]=none ∧ position change [p,w] [dw]=none ∧
    position change [p,w] [dp,{dw with successor:=8}]=none ∧
    position change [p,w] [dp,{dw with whenAt:=⟨10,1⟩}]=none ∧
    position change [p,w] [dp,dw,dp]=none ∧
    position change [p,w,{w with key:=23}] [dp,dw]=none ∧
    position change [] []=none ∧
    Cession.portfolio [p,w] p .creditor 7=some [{p with creditor:=7},w] ∧
    Cession.portfolio [p,w] w .debtor 7=some [p,{w with debtor:=7}] := by
  repeat' first | apply And.intro | rfl

abbrev C := Case String String String
def t (day : Nat) : Assumption.Defence.Time := ⟨day,12⟩
def old := "Д"
def fresh := "Н"
def k := "К"
def ref : Obligations.DebtAssumption.Ref String String :=
  ⟨"подряд","подряд","акт","4",k,old,fresh⟩
def due : Obligations.ClaimTransfer.ExerciseTerms := {maturity:=.fixed ⟨20,20,by decide⟩}
def price (n : Nat) : Credit String String String :=
  {origin:={claim:=⟨"цена",k,old,"рубль",n,true,.ordinary⟩,contract:=ref.contract,category:="оплата работ",arose:=t 1,available:=t 1,exercise:=due}}
def work : Duty String String String :=
  {source:={contract:=ref.contract,claim:=⟨"работы",old,k,"секция",10,false,.ordinary⟩,exercise:=due,time:=t 1,through:=t 30}}
def transfer (n : Nat) (customer : Bool) : C :=
  {source:=⟨ref.contract,old,k,t 30,[price n],[work],[]⟩,
   agreement:=⟨ref,.three,⟨true,true,true⟩,.ordinary,none⟩,
   facts:={completeThrough:=t 30,assents:=[⟨ref,old,t 8⟩,⟨ref,fresh,t 9⟩] ++
      if customer then [⟨ref,k,t 10⟩] else []},
   history:={register:=⟨t 30,[],[]⟩}}
def paid (n : Nat) :=
  let c := transfer (100*n) true
  let m : Obligations.ClaimTransfer.Notice String String :=
    {deal:=ref.agreement,right:="цена",sender:=old,addressedTo:=k,namedCreditor:=fresh,
      identifiesScope:=true,form:=.authenticatedElectronic,sent:=t 10,delivery:=.received (t 10)}
  let f := {c.history with notices:=[m],payments:=[⟨"цена","аванс",t 7,.pay ⟨k,old,"рубль",30*n,false⟩⟩]}
  {c with history:=f,performance:=[⟨"работы","сдано",t 6,.external ⟨old,k,"секция",4,.principal⟩⟩]}

def divided (bad sep : Nat) : C :=
  let terms := match bad with
    | 1 => ["работы"] | 2 => ["цена"] | 3 => ["цена","работы"] | _ => []
  let witness := if sep=1 then some (Severability.mk ref terms (.decided true ⟨22,0⟩)) else none
  {paid 100 with invalid:=terms.map fun x => ⟨ref,x,⟨18,0⟩⟩,severability:=witness}

def compare (cut seen bad sep : Nat) : Option (List Nat) :=
  match (divided bad sep).statement (t cut) (t seen) with
  | .ok s => do
    let x ← s.credits.head?
    let y ← s.duties.head?
    let d := s.decision
    return [(d.moves "цена").toNat,(d.moves "работы").toNat,
      (d.voidFor "цена").toNat,(d.voidFor "работы").toNat,0,
      if x.holder=some fresh then x.remaining else 0,if y.mode=some .replacement then y.remaining else 0]
  | .error .severabilityEvidence => some [0,0,0,0,1,0,0]
  | _ => none

def flags (c : C) (cut : Nat) :=
  ((c.assess (t cut) (t 24)).toOption.map fun d =>
    (d.moves "цена",d.moves "работы",d.moves "поставка"))
def net (c : C) :=
  match c.statement (t 20) (t 24) with
  | .ok s => do
    let x ← s.credits.head?
    let y ← s.duties.head?
    return (x.holder,x.remaining,y.mode,y.remaining)
  | _ => none

def pairOnly : C :=
  let x:=transfer 100 false
  {x with agreement:={x.agreement with signers:=.debtors}}

def decision (x : C) := ((x.assess (t 20) (t 24)).toOption.map (fun z => z.status))
theorem signatures :
    decision (transfer 100 false) = some (.pending .notAgreed) ∧
    decision pairOnly = some .invalid ∧
    net pairOnly=some (some old,100,some .originalOnly,10) ∧
    decision (transfer 100 true) = some .replaced := by
  repeat' first | apply And.intro | rfl

theorem checked :
    net (transfer 100 true)=some (some fresh,100,some .replacement,10) ∧
    net (transfer 100 false)=some (some old,100,some .originalOnly,10) ∧
    net (paid 1)=some (some fresh,70,some .replacement,6) ∧
    flags (transfer 100 true) 9=some (false,false,false) ∧
    flags (transfer 100 true) 10=some (true,true,true) ∧
    transferred (transfer 100 true) "поставка" (t 10) (t 24)=none ∧
    transferred (transfer 100 true) "работы" (t 10) (t 24)=some true ∧
    compare 20 20 1 1=some [0,0,0,0,1,0,0] ∧
    compare 20 24 1 1=some [1,0,0,1,0,7000,0] ∧
    compare 20 24 1 0=some [0,0,1,1,0,0,0] := by
  repeat' first | apply And.intro | rfl

theorem exchange :
    (paid 1).priceUnder328 "цена" "работы" 10 10 (t 19) (t 24)=.ok .notYetDue ∧
    (paid 1).priceUnder328 "цена" "работы" 10 10 (t 20) (t 24)=
      .ok (.passes328 ⟨k,fresh,.perform ("рубль",10)⟩) ∧
    (paid 1).priceUnder328 "цена" "работы" 10 11 (t 20) (t 24)=.ok .ownPerformanceMissing := by
  repeat' first | apply And.intro | rfl
end Dogma.Whole.Tests
