import Dogma.SetoffMandatesPosting
import Dogma.SetoffLaneTests

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

namespace Dogma.Offset.Mandates.Tests
open Delegated Delegated.Terms Delegated.Terms.Prospect
open Delegated.Terms.Prospect.Draft Delegated.Terms.Prospect.Draft.Apart

def prior := Actor.instruction true false
def fresh : Paper := {prior with uid:=16,time:=⟨9,0⟩}
def receipt : Moment := ⟨10,1⟩
def packet (xs : List Paper) : Public.Packet :=
  let d := Public.proper.pair
  let ts := d.delegated.map fun t => {t with frame:={t.frame with directions:=xs}}
  {Public.proper with pair:={d with delegated:=ts,passive:={d.passive with term:=.missing}}}

def file := packet [prior,fresh]
def z60 : Answer := ⟨.order,receipt,⟨40,0,0,60⟩⟩

def modes (w : Window) (a : Acts) (s : Size) (b : Book) (cut : Moment) :=
  let f := fun m => post w a m {} s b cut (opening b)
  (f .strict,f .same,f .enough)

def allOf (z : Answer) := (some z,some z,some z)
def refused : Option Answer × Option Answer × Option Answer := (none,none,none)
def both (z : Answer) : Option Answer × Option Answer × Option Answer := (none,some z,some z)
def lastOnly (z : Answer) : Option Answer × Option Answer × Option Answer := (none,none,some z)
def inspect (a : Acts) (xs : List Paper) :=
  modes .sendReceipt a .whole (book (packet xs)) receipt




theorem oneFile :
    Public.strip file=true ∧ Public.evidence file=true ∧
    file.pair.notice.time=⟨8,1⟩ ∧ file.pair.notice.what.received=some receipt ∧
    prior.what=fresh.what ∧ prior.uid≠fresh.uid ∧
    (Mandates.compare file {} .strict {} .whole).1 =
      .error (.history (.primary (.offset (.rejected 2 .signer)))) ∧
    Lane.records {} .whole (book file) receipt=[z60] ∧
    report {} (trial (book file)) .served .whole receipt=[z60] ∧
    file.pair.delegated.any (fun t => Lane.stable {} [] receipt .missing t .order)=false ∧
    (Mandates.compare file {} .strict {} .whole).2=none ∧
    (Mandates.compare file {} .same {} .whole).2=some z60 ∧
    (Mandates.compare file {} .enough {} .whole).2=some z60 := by
  repeat' first | apply And.intro | rfl | decide

def endOf (n : Key) (k : Moment) : Acts :=
  {revoked:=fun i => if i=n then some k else none}

def cancel := endOf prior.uid ⟨9,1⟩
def copies (a : Acts) : Acts :=
  {a with key:=fun n => if n=fresh.uid then prior.uid else n}



theorem identityAndCancellation :
    inspect {} [prior]=allOf z60 ∧
    inspect {} [prior,fresh]=both z60 ∧
    inspect cancel [prior]=refused ∧
    inspect cancel [prior,fresh]=lastOnly z60 ∧
    inspect cancel [prior,{fresh with time:=⟨7,1⟩}]=both z60 ∧
    inspect (copies {}) [prior,fresh]=both z60 ∧
    inspect (copies cancel) [prior,fresh]=refused ∧
    inspect (endOf fresh.uid ⟨9,1⟩) [prior,fresh]=allOf z60 ∧
    inspect (endOf prior.uid receipt) [prior,fresh]=lastOnly z60 ∧
    inspect (endOf prior.uid ⟨10,2⟩) [prior,fresh]=both z60 ∧
    inspect (endOf prior.uid ⟨8,1⟩) [prior,fresh]=refused ∧
    inspect (endOf prior.uid ⟨8,2⟩) [prior,fresh]=lastOnly z60 ∧
    inspect (copies (endOf prior.uid ⟨8,2⟩)) [prior,fresh]=refused ∧
    inspect {} [fresh]=refused := by
  repeat' first | apply And.intro | rfl

def otherDebt : Paper := {fresh with what:={fresh.what with debt:=77}}
def replacement : Paper := {fresh with what:={fresh.what with performer:=31}}
def stranger : Paper := {fresh with what:={fresh.what with toWhom:=21}}

theorem distinctions :
    inspect {} [prior,otherDebt]=allOf z60 ∧
    inspect cancel [prior,otherDebt]=refused ∧
    inspect {} [prior,replacement]=allOf z60 ∧
    inspect cancel [prior,replacement]=refused ∧
    inspect cancel [prior,stranger]=refused ∧
    inspect cancel [prior,{fresh with deal:=18}]=refused ∧
    inspect cancel [prior,{fresh with what:={fresh.what with giver:=11}}]=refused ∧
    inspect (copies {}) [prior,replacement]=refused ∧
    inspect (copies {}) [prior,otherDebt]=refused ∧
    inspect (copies {}) [prior,{fresh with what:={fresh.what with internalKey:=19}}]=refused ∧
    inspect {} [prior,{fresh with uid:=prior.uid}]=refused ∧
    inspect cancel [prior,{fresh with uid:=prior.uid}]=refused ∧
    inspect {} [prior,{fresh with time:=receipt}]=refused ∧
    inspect {} [prior,{fresh with time:=⟨10,2⟩}]=allOf z60 := by
  repeat' first | apply And.intro | rfl

def altered (d : Pair) := modes .sendReceipt {} .whole ⟨d.passive.b,[],d⟩ receipt

theorem challenge :
    let d := file.pair
    altered d=both z60 ∧
    altered (changeNotice d {d.notice.what with fromParty:=31})=refused ∧
    altered (changeNotice d {d.notice.what with toParty:=21})=refused ∧
    altered (changeNotice d {d.notice.what with passive:=77})=refused ∧
    altered (changeNotice d {d.notice.what with received:=none})=refused ∧
    altered (changeActive d {d.active.b with creditor:=31})=refused ∧
    altered (changeActive d {d.active.b with object:=.money 2})=refused ∧
    altered {d with active:={d.active with term:=.on ⟨10,2⟩}}=refused ∧
    altered {d with active:={d.active with bars:=[.lifeHealth]}}=refused ∧
    altered {d with passive:={d.passive with bars:=[.agreement]}}=refused ∧
    modes .sendReceipt {} .whole (book file) ⟨10,0⟩=refused ∧
    (Mandates.compare {file with posted:=59} {} .enough {} .whole).2=none := by
  intro d
  repeat' first | apply And.intro | rfl



def hired (onset : Moment) : Book :=
  let d := file.pair
  let j : Actor.Employment := ⟨30,10,7,17,true,onset,none⟩
  let ts := d.delegated.map fun t => {t with frame:={t.frame with jobs:=[j]}}
  ⟨d.passive.b,[],{d with delegated:=ts}⟩

theorem attribution :
    let b := hired ⟨9,1⟩
    gate .sendReceipt {} .same b=true ∧
    report {} (trial b) .sent .whole receipt=[z60] ∧
    report {} (trial b) .served .whole receipt=[] ∧
    modes .sendReceipt {} .whole b receipt=refused ∧
    modes .sendReceipt {} .whole (hired ⟨10,2⟩) receipt=both z60 := by
  intro b
  repeat' first | apply And.intro | rfl



theorem exhausted :
    let b := book file
    let again := {b.claims with notice:={b.claims.notice with uid:=20,what:={b.claims.notice.what with received:=some ⟨10,2⟩}}}
    post .sendReceipt {} .same {} .whole b receipt (opening b)=some z60 ∧
    post .sendReceipt {} .enough {} .whole b receipt z60.balance=none ∧
    post .sendReceipt {} .enough {} .whole {b with claims:=again} ⟨10,2⟩ z60.balance=none ∧
    close z60.balance 60=none ∧
    Offset.run {} (sheet b.claims) ⟨10,2⟩ [.offset b.claims]=some z60.balance ∧
    Offset.run {} (sheet b.claims) ⟨10,2⟩ [.offset b.claims,.offset again]=none := by
  intro b again
  repeat' first | apply And.intro | rfl




def command : Paper := {Lane.Examples.proper with
  what:={Lane.Examples.proper.what with internalDeal:=180,internalKey:=81}}
def laterCmd : Paper := {command with time:=⟨8,3⟩}
def hand := Lane.Examples.hand
def wire (p : Paper) : Book := delivered (text (Lane.Examples.add p) 58) hand
def z58 : Answer := ⟨.order,hand,⟨1,2,41,58⟩⟩

theorem wireChange :
    command=⟨62,170,⟨8,1⟩,⟨11,33,22,71,180,81,true,false⟩⟩ ∧
    (wire command).claims.notice=⟨171,170,⟨8,2⟩,⟨33,22,91,71,58,some hand⟩⟩ ∧
    Lane.records {} .part (wire command) hand=[] ∧
    Lane.records {} .part (wire laterCmd) hand=[z58] ∧
    modes .offerSend {} .part (wire command) hand=both z58 ∧
    modes .offerSend {} .part (wire laterCmd) hand=allOf z58 ∧
    gate .sendReceipt {} .enough (wire laterCmd)=true ∧
    report {} (trial (wire laterCmd)) .served .part hand=[] ∧
    modes .sendReceipt {} .part (wire laterCmd) hand=refused := by
  repeat' first | apply And.intro | rfl




theorem wireBoundary :
    let sent := text (Lane.Examples.add laterCmd) 58
    delivered sent hand=wire laterCmd ∧
    modes .sendReceipt {} .part sent hand=refused ∧
    modes .sendReceipt {} .part (delivered sent ⟨8,3⟩) hand=refused ∧
    modes .sendReceipt {} .part (delivered sent ⟨8,4⟩) hand=both {z58 with atDate:=⟨8,4⟩} ∧
    modes .sendReceipt {} .part (delivered sent ⟨9,0⟩) hand=refused := by
  intro sent
  repeat' first | apply And.intro | rfl



def bothDays (p : Paper) : Book :=
  let b := wire p
  let ts := b.claims.delegated.map fun t =>
    {t with partRules:=t.partRules.map (fun r => {r with day:=none})}
  {b with claims:={b.claims with delegated:=ts}}

theorem wireReceipt :
    let b := bothDays laterCmd
    b.original.units=100 ∧ b.cash=41 ∧ b.claims.passive.b.units=59 ∧
    b.claims.active.b.units=60 ∧
    modes .sendReceipt {} .part b hand=both z58 ∧
    modes .sendReceipt (endOf 61 ⟨9,0⟩) .part b hand=lastOnly z58 ∧
    modes .sendReceipt {} .part (bothDays {laterCmd with uid:=51}) hand=refused ∧
    modes .sendReceipt {} .part (bothDays {laterCmd with uid:=81}) hand=refused ∧
    modes .sendReceipt {} .part (bothDays {laterCmd with uid:=171}) hand=refused ∧
    modes .sendReceipt {} .part (bothDays {laterCmd with uid:=61}) hand=refused ∧
    modes .sendReceipt {} .part {b with paid:=b.paid++b.paid} hand=refused ∧
    post .sendReceipt {} .enough {} .part b hand z58.balance=none ∧
    close z58.balance 58=some ⟨0,1,41,59⟩ := by
  intro b
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Mandates.Tests
