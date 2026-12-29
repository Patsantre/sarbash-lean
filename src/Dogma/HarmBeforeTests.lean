import Dogma.HarmBeforeBook
import Dogma.GuaranteeInjuryTests



set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
namespace Dogma.Guarantee.Harm.Before.Trial
open Injury.Trial (x r a falseDoc)

def file (n : Nat) : Injury.File :=
  {x with money:=Ledger.money 11 14 2 8 n,baseless:=.no,findings:=[falseDoc]}
def covered (n m : Nat) := {file n with back:=some (r m)}
def split := covered 15 3

theorem replay :
    Injury.reason (file 0) falseDoc=true ∧ Injury.award (file 0) 0=none ∧
    Injury.award (file 1) 0=some ⟨1,0,0⟩ ∧
    Injury.award split 3=some ⟨12,3,0⟩ ∧
    Injury.award {split with findings:=[a],baseless:=.yes} 3=some ⟨12,3,0⟩ ∧
    Injury.award {split with findings:=[a,falseDoc],baseless:=.yes} 3=some ⟨12,3,0⟩ ∧
    Injury.award {split with findings:=[{falseDoc with caused:=.no}]} 3=none ∧
    Injury.award {split with findings:=[{falseDoc with caused:=.unknown}]} 3=none ∧
    Injury.award {split with findings:=[{falseDoc with byWhom:=2}]} 3=none ∧
    Injury.award {split with back:=some {r 3 with time:=⟨14,2⟩}} 3=none ∧
    Injury.award {split with back:=some {r 3 with time:=⟨14,3⟩}} 3=some ⟨12,3,0⟩ ∧
    Injury.award {split with anyway:=15} 0=some zero ∧
    run (.paid split 90) 3 []=some ⟨12,3,0⟩ := by
  repeat' first | apply And.intro | rfl

def seven (i : Nat) :=
  {split with marks:=[{Review.old with actual:=some false,slot:=i},Unified.eight],findings:=[{falseDoc with source:=.leaf 7}]}

theorem instance_number :
    Review.Numbered.allPapers (Injury.packet (seven 0)) (seven 0).f=true ∧
    Review.Numbered.allPapers (Injury.packet (seven 1)) (seven 1).f=false ∧
    Injury.award (seven 0) 3=some ⟨12,3,0⟩ ∧ Injury.award (seven 1) 3=some ⟨12,3,0⟩ ∧
    payment (.paid (seven 0) 90) 3=some ⟨12,3,0⟩ ∧ payment (.paid (seven 1) 90) 3=none ∧
    paper (ofFile (seven 0)) 7=.yes ∧ paper (ofFile (seven 1)) 7=.conflict := by
  repeat' first | apply And.intro | rfl




def bad := Call.attach {Call.act with conforms:=some false}
def stamp := {Review.old with form:=false,actual:=some false}
def denied : Packet :=
  ⟨Call.Bundle.Trial.send Call.prescribed,100,bad,[stamp],⟨18,1⟩,.yes,.no⟩
def notice : Pause.Letter := ⟨5,8,3,1,true,none,⟨13,2⟩,false⟩
def refusal (p : Packet) : History := .denied p notice
def check : Expense :=
  { loss:=71, outlay:=⟨21,51,⟨12,1⟩,⟨13,1⟩,7⟩, currency:=1, who:=3,
    restores:=.yes, ordinary:=0, link:=⟨5,8,1,21,3,7,.no,.yes⟩ }
def atRefusal (e : Expense) := run (refusal denied) 0 [e]

theorem before_payment :
    Call.paperwork (text denied) denied.copy.sent.filing denied.f=false ∧
    refused denied notice=true ∧ paper denied 7=.yes ∧
    payment (refusal denied) 0=some zero ∧ principalLoss (refusal denied)=0 ∧
    Dogma.Injury.Value.cost [real check] denied.cut=some 7 ∧
    grounds denied check.link=⟨false,true⟩ ∧ causes denied check.link=⟨false,true⟩ ∧
    establish denied check=some 7 ∧ award denied check=some ⟨7,0,0⟩ ∧
    atRefusal check=some ⟨7,0,0⟩ ∧ fits denied check 7 0=true ∧
    fits denied check 8 0=false ∧ fits denied check 0 7=false := by
  repeat' first | apply And.intro | rfl

def unlinked := {check with link:={check.link with paperCause:=.no}}


theorem single_change :
    real unlinked=real check ∧ grounds denied unlinked.link=grounds denied check.link ∧
    causes denied unlinked.link=⟨false,false⟩ ∧
    Dogma.Injury.Value.cost [real unlinked] denied.cut=some 7 ∧
    establish denied unlinked=some 0 ∧ atRefusal unlinked=some zero ∧
    atRefusal {check with link:={check.link with paperCause:=.unknown}}=none := by
  repeat' first | apply And.intro | rfl

def truthful := {denied with marks:=[{stamp with actual:=some true}]}
def demandOnly := {truthful with baseless:=.yes}
def both := {denied with baseless:=.yes}
def forDemand := {unlinked with link:={unlinked.link with demandCause:=.yes}}
def forBoth := {check with link:={check.link with demandCause:=.yes}}

theorem crossing :
    refused truthful notice=true ∧ paper truthful 7=.no ∧
    run (refusal truthful) 0 [check]=some zero ∧
    run (refusal denied) 0 [forDemand]=some zero ∧
    run (refusal demandOnly) 0 [check]=some zero ∧
    run (refusal demandOnly) 0 [forDemand]=some ⟨7,0,0⟩ ∧
    causes both forBoth.link=⟨true,true⟩ ∧
    run (refusal both) 0 [forBoth]=some ⟨7,0,0⟩ ∧
    run (refusal both) 0 [forDemand,check]=none ∧
    run (refusal {denied with marks:=[{stamp with actual:=none}]}) 0 [check]=none ∧
    run (refusal {denied with marks:=[{stamp with actual:=none}],baseless:=.yes}) 0
      [forBoth]=some ⟨7,0,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem wrong_file :
    atRefusal {check with link:={check.link with claim:=9}}=none ∧
    atRefusal {check with link:={check.link with doc:=6}}=none ∧
    atRefusal {check with link:={check.link with byWhom:=2}}=none ∧
    atRefusal {check with link:={check.link with payer:=2}}=none ∧
    atRefusal {check with link:={check.link with event:=22}}=none ∧
    atRefusal {check with link:={check.link with kind:=8}}=none ∧
    atRefusal {check with outlay:={check.outlay with spent:=⟨11,1⟩}}=none ∧
    atRefusal {check with outlay:={check.outlay with known:=⟨18,2⟩}}=none ∧
    atRefusal {check with currency:=2}=none ∧
    run (.denied denied {notice with hold:=true}) 0 [check]=none ∧
    run (refusal {denied with closed:=.unknown}) 0 [check]=none ∧
    run (refusal {denied with marks:=[stamp,stamp]}) 0 [check]=none ∧
    run (refusal {denied with marks:=[{stamp with slot:=1}]}) 0 [check]=none := by
  repeat' first | apply And.intro | rfl

theorem different_amounts :
    atRefusal {check with ordinary:=7}=some zero ∧
    atRefusal {check with ordinary:=2}=some ⟨5,0,0⟩ ∧
    atRefusal {check with outlay:={check.outlay with money:=0}}=some zero ∧
    atRefusal {check with restores:=.no}=some zero ∧
    atRefusal {check with restores:=.unknown}=none ∧
    atRefusal {check with priorBank:=3}=some ⟨4,0,0⟩ ∧
    atRefusal {check with priorBank:=7}=some zero ∧
    atRefusal {check with priorBank:=8}=none ∧
    atRefusal {check with priorPrincipal:=1}=none := by
  repeat' first | apply And.intro | rfl

def paid := covered 100 40
def history := History.paid paid 90
def pack := dossier history
def bill : Expense :=
  {check with outlay:={check.outlay with spent:=⟨17,1⟩,known:=⟨17,2⟩},link:={check.link with kind:=8}}
def second : Expense :=
  {bill with loss:=72,who:=2,outlay:={bill.outlay with event:=22,document:=52},link:={bill.link with event:=22,payer:=2}}
def move (n : Nat) : Item Main.Refund := ⟨23,5,⟨17,3⟩,⟨21,2,3,.money 1,n,true⟩⟩
def shared := {bill with shift:=some (move 3)}

theorem same_or_two :
    payment history 40=some ⟨60,40,0⟩ ∧ payment history 39=none ∧ payment history 41=none ∧
    Injury.coverage paid=some (40,0) ∧ run history 40 []=some ⟨60,40,0⟩ ∧
    run history 40 [bill]=some ⟨67,40,0⟩ ∧ run history 40 [second]=some ⟨60,47,0⟩ ∧
    establish pack shared=some 7 ∧ fits pack shared 4 3=true ∧ fits pack shared 7 7=false ∧
    fits pack shared 5 2=false ∧ fits pack shared 3 4=false ∧
    run history 40 [shared]=some ⟨64,43,0⟩ ∧
    run history 40 [bill,{second with loss:=71}]=none ∧
    run history 40 [bill,second]=some ⟨67,47,0⟩ ∧
    run history 40 [second,bill]=some ⟨67,47,0⟩ ∧
    damage pack [shared]=7 ∧ damage pack [bill,second]=14 := by
  repeat' first | apply And.intro | rfl

theorem try_twice :
    run history 40 [shared,shared]=none ∧
    run history 40 [bill,{bill with loss:=72,outlay:={bill.outlay with document:=52}}]=none ∧
    run history 40 [{bill with loss:=90}]=none ∧
    run history 40 [{bill with outlay:={bill.outlay with event:=11},link:={bill.link with event:=11}}]=none ∧
    run history 40 [{bill with shift:=some (r 40)}]=none ∧
    run history 40 [{bill with shift:=some (move 8)}]=none ∧
    run history 40 [{bill with shift:=some (move 7)}]=some ⟨60,47,0⟩ ∧
    run history 40 [{shared with priorPrincipal:=3,priorBank:=1}]=some ⟨63,40,0⟩ ∧
    run history 40 [{shared with priorPrincipal:=4}]=none ∧
    run (.paid {paid with anyway:=100} 90) 0 [bill]=some ⟨7,0,0⟩ ∧
    run (.paid {paid with findings:=[]} 90) 40 [bill]=none ∧
    award (ofFile {paid with findings:=[]}) bill=some ⟨7,0,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem direct_or_document :
    fromPaper denied check=some 7 ∧ fromPaper denied unlinked=some 0 ∧
    fromPaper demandOnly forDemand=some 0 ∧ establish demandOnly forDemand=some 7 ∧
    fromPaper both forBoth=some 7 ∧ establish both forBoth=some 7 ∧
    fromPaper denied {check with ordinary:=2}=some 5 ∧
    fromPaper denied {check with link:={check.link with byWhom:=2}}=none ∧
    establish pack {shared with shift:=some (move 8)}=some 7 ∧
    award pack {shared with shift:=some (move 8)}=none := by
  repeat' first | apply And.intro | rfl

theorem after_credit :
    (credit denied check 7 0).bind (award denied)=some zero ∧
    (credit denied check 7 0).bind (fun e => credit denied e 1 0)=none ∧
    (credit pack shared 3 1).bind (award pack)=some ⟨1,2,0⟩ ∧
    (credit pack shared 3 1).bind (fun e => credit pack e 2 1)=none ∧
    (credit pack shared 4 3).bind (award pack)=some zero ∧
    (credit both forDemand 7 0).bind
      (fun e => award both {e with link:=check.link})=some zero := by
  repeat' first | apply And.intro | rfl


theorem payment_controls :
    run (.paid {paid with back:=some {r 40 with what:={(r 40).what with fromParty:=1}}} 90)
      40 [bill]=none ∧
    run (.paid {paid with back:=some {r 40 with time:=⟨14,2⟩}} 90) 40 [bill]=none ∧
    Injury.award (Injury.Trial.y 40) 40=some ⟨60,40,3⟩ ∧
    payment (.paid (Injury.Trial.y 40) 90) 40=none ∧
    run (.paid Injury.Trial.bridge 90) 30 [bill]=none ∧
    run (.paid {Injury.Trial.bridge with charge:=none} 90) 30 [bill]=some ⟨37,30,0⟩ ∧
    run (.paid {Injury.Trial.bridge with charge:=none} 90) 60 [bill]=some ⟨7,60,0⟩ ∧
    run (.paid {Injury.Trial.bridge with charge:=none,known:=[⟨40,0⟩]} 90) 60 [bill]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Harm.Before.Trial
