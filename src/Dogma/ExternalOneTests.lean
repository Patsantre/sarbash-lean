import Dogma.ExternalOneDebt
import Dogma.ExternalThreePoint
import Dogma.GuaranteeTimeline
import Dogma.GuaranteeOwnTests



set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 28000
namespace Dogma.Guarantee.ExternalThree.OnePaper.Examples
def firstCall : Call.Request := {Call.attach Call.act with requested:=35}
def laterCall (n : Nat) : Call.Request :=
  {firstCall with requested:=n, main:={firstCall.main with demand:=9, sent:=⟨16,6⟩, delivery:=.received ⟨17,1⟩}}
def issued (p : Price) : Reliance.Delivery :=
  Reliance.Trial.make {Reliance.Trial.sent with text:={bank with quantity:=p},filing:=Call.prescribed}
def makeFile (p : Price) (xs : Ledger.History) (t : Moment) : File :=
  {current:=⟨issued p,60,firstCall,11,[Review.old],xs,⟨11,3⟩,0,none,[]⟩
   currency:=1, cut:=t}
def state (xs : Ledger.History) (t : Moment := ⟨16,4⟩) := makeFile (.fixed 60) xs t
def receipt (n : Nat) := Ledger.money 101 16 4 8 n
def topUp := Ledger.money 102 16 5 8 1
def lastPay (n : Nat) := Ledger.money 103 19 4 9 n
def paid35 := [receipt 34,topUp]
def follow (n : Nat) (xs : Ledger.History := paid35) (t : Moment := ⟨19,3⟩) : File :=
  let i := state xs t
  {i with others:=[firstCall],current:={i.current with request:=laterCall n, stamps:=[Review.old,{Review.old with demand:=9}],start:=⟨17,2⟩}}
def before := state paid35 ⟨16,3⟩
def partial34 := state paid35
def cleared := state paid35 ⟨16,5⟩
def exhausted := follow 25 (paid35 ++ [lastPay 25]) ⟨19,4⟩


def fee := Autonomy.Monthly.fee bank.parties 2
def third : Bond := ⟨87,91,87,.agreement,6,4,.doAct,.money 1,30⟩
def payOutside (b : Bond) (id pos : Nat) : Item Dogma.Delivery :=
  ⟨id,b.deal,⟨8,pos⟩,⟨b.key,b.debtor,b.creditor,b.object,b.units⟩⟩
def clean : World :=
  {principal:=⟨builder,Guarantee.order,[],.yes,.yes,.no,.no,⟨8,4⟩⟩
   performance:=19, invalidity:=21, acceptance:=22
   issueFee:=⟨20,fee,⟨8,4⟩,[payOutside fee 201 1]⟩
   others:=[⟨30,third,⟨8,4⟩,[payOutside third 202 2]⟩]
   statements:=[⟨42,.own,5,.no,false⟩]}
def mainPaid : World :=
  {clean with principal:={clean.principal with receipts:=[payOutside builder 203 3]}}
def noFee : World := {clean with issueFee:={clean.issueFee with receipts:=[]}}
def noThird : World := {clean with others:=[⟨30,third,⟨8,4⟩,[]⟩]}
def triple : World := {mainPaid with issueFee:=noFee.issueFee,others:=noThird.others}
def refs : List Deal := [7,8,91]
def bond (n : Nat) : Bond := ⟨5,5,5,.guarantee,3,1,.doAct,.money 1,n⟩
def pay (rest amount : Nat) : Finding :=
  ⟨some (bond rest),[],false,false,.pay (bond amount)⟩
def done (rest : Nat) : Finding := ⟨some (bond rest),[],false,false,.satisfied⟩
def blocked (rest : Nat) : Finding := ⟨some (bond rest),[],false,true,.unmet⟩

def only : Terms := ⟨[91],[]⟩
def own : Terms := ⟨[91],[20]⟩
def seal (i : File) (u := only) : File :=
  let mark := Issuance.sealed (sheet i u)
  {i with current:={i.current with copy:={i.current.copy with signed:=[mark]}}}
def run (i : File) (w := triple) (u := only) := (report (seal i u) u w).2
def sum60 : Price := .add (.fixed 35) (.fixed 25)
def at34 := makeFile sum60 paid35 ⟨16,4⟩

theorem reference :
    (ExternalThree.report (seal before) (extra (seal before) only) clean).2=[] ∧
    run before clean=[pay 60 35] ∧ run before triple=[pay 60 35] ∧
    run (state []) clean=[pay 60 35] ∧ run (state []) triple=[pay 60 35] ∧
    run (makeFile sum60 [] ⟨16,4⟩)=[pay 60 35] ∧
    run partial34 clean=[pay 26 1] ∧ run partial34 triple=[pay 26 1] ∧
    run at34=[pay 26 1] ∧ run cleared=[done 25] ∧
    run (follow 25)=[pay 25 25] ∧ run exhausted=[⟨none,[],false,false,.ceased⟩] := by
  repeat' first | apply And.intro | rfl

theorem exposure :
    Live (seal at34) only ∧
    received (seal at34)=34 ∧ onCall (seal at34)=34 ∧
    (∀ w, (report (seal at34) only w).2=[pay 26 1]) ∧
    (report partial34 only clean).2=[] ∧
    (report (seal partial34) own clean).2=[] ∧
    (report (seal partial34) ⟨[92],[]⟩ triple).2=[] ∧
    run partial34 clean own=[pay 26 1] ∧ run partial34 triple own=[blocked 26] := by
  have live := (stock_iff (seal at34) only (some (bond 26))).mp rfl
  exact ⟨live.1,rfl,rfl,fun w => (bareReference _ [91] w clean).trans rfl,rfl,rfl,rfl,rfl,rfl⟩

def transplant : File :=
  {at34 with current:={at34.current with copy:=
    {at34.current.copy with signed:=(seal partial34).current.copy.signed}}}
theorem exclusions :
    (report transplant only clean).2=[] ∧
    run (state [receipt 36])=[] ∧
    run (makeFile (.observed 91) [] ⟨16,4⟩)=[] ∧
    run (makeFile (.fromDay 15 (.fixed 60) (.fixed 61)) [] ⟨16,4⟩)=[] ∧
    run (state [] ⟨21,1⟩)=[⟨none,[],false,false,.ceased⟩] := by
  repeat' first | apply And.intro | rfl
def payment := receipt 35
def withEntry (x : Item Ledger.Payment) := run (makeFile sum60 [x] ⟨16,4⟩)
theorem actors :
    withEntry payment=[done 25] ∧
    withEntry {payment with what:={payment.what with guarantor:=2}}=[pay 60 35] ∧
    withEntry {payment with what:={payment.what with beneficiary:=2}}=[pay 60 35] ∧
    withEntry {payment with what:={payment.what with received:=false}}=[pay 60 35] ∧
    withEntry {payment with deal:=91}=[pay 60 35] ∧
    withEntry {payment with time:=⟨16,5⟩}=[pay 60 35] ∧
    withEntry {payment with time:=⟨11,1⟩}=[] ∧
    withEntry {payment with time:=⟨11,2⟩}=[done 25] ∧
    withEntry {payment with what:={payment.what with call:=9}}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.ExternalThree.OnePaper.Examples
