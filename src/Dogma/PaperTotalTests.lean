import Dogma.PaperTotalPlan
import Dogma.ReturnBeforeExpenseTests

set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 45000
namespace Dogma.Repeat.ReturnBeforeExpense.PaperTotal
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense)

namespace Trials
open ReturnBeforeExpense.Tests (file put reg doc note results paid ask)
abbrev V := FilingReview.Reading

def payments := [reg 104 18 37,reg 105 19 63]
def left := doc 803 102 13 37
def second (n := 63) := doc 804 102 14 n
def pair (n := 63) (r := Relation.addition 37) (m := Measure.combined) : Pairing :=
  ⟨102,left,second n,r,m⟩
def byKey (k : Nat) : Pairing := {pair with measure:=.withinOne k}
def base (n := 63) (rs : List ReimbursementCost.Payment := [])
    (v := FilingReview.Reading.filing1239) (ps : List Cash := []) (g := some true) :=
  file ps rs v [left,second n] g
def mode (d : Dossier) (m : Mode) (ns : List Note := []) (v := Numbering.reservedKey) :=
  (run d ns m v).answers.map fun u =>
    u.items.map (fun y => (y.event.elected,y.event.decision))
def query (d : Dossier) (b : Pairing := pair) (ns : List Note := [])
    (v := Numbering.reservedKey) :=
  (run d ns (.paired b) v).answers.map fun u => u.items.map (fun y => y.event.decision)
def detail (d : Dossier) (b : Pairing := pair) (ns : List Note := [])
    (v := Numbering.reservedKey) := (run d ns (.paired b) v).accounts
def info (d : Dossier) (b : Pairing := pair) := (run d [] (.paired b)).readings
def firstBack := put 116 14 30
def secondBack (n := 20) := put 117 15 n
def two := [firstBack,secondBack]
def twoRefs := two.map fun r => note r
def same (v : V) := file two payments v
def damaged := [firstBack,{secondBack with settledBy:=999}]
def backA := put 116 15 30
def backB (n := 20) := put 117 16 n
def rows (n := 20) := [backA,backB n]
def refs (n := 20) (k := 804) := (rows n).map (fun r => note r k)
def double (v := FilingReview.Reading.filing1239) (n := 20) (rs := payments) := base 63 rs v (rows n)
def cut (d : Dossier) (pos : Nat) :=
  ReimbursementCost.snapshot {d with packet:={d.packet with asOf:=⟨6,pos⟩}}

def panel (v : V) (n := 37) := base 63 [reg 104 18 n] v
def between (v : V) (n := 37) (atKey := 104) :=
  let r := put 116 19 n
  let d := base 63 [reg 104 18 37,reg 105 20 63] v [r]
  query d pair [⟨r,.receipt atKey⟩]
def later (v : V) (n := 37) (atKey := 105) :=
  base 63 payments v [put 116 20 n 102 atKey]
def modified (r : Cash) (v := Numbering.reservedKey) :=
  query (base 63 payments .filing1239 [backA,r]) pair [note backA 804,note r 804] v
def change (b : Pairing) :=
  query (file [] [] .filing1239 [b.first,b.second]) b
def timing := {pair with second:=doc 804 102 16 63}
def premature := file [backA] payments .filing1239 [left,timing.second]
def reservedCase (key : Nat) := file [{firstBack with settledBy:=key}] payments .filing1239
def legacy (d : Dossier) (v := Numbering.reservedKey) :=
  let pins := d.prior.payouts.map fun r => note r
  (run d pins .single v).answers.map fun u => u.items.map (fun y => y.event.decision)
def noRight := {base with question:={base.question with costs:=[⟨102,.yes,true⟩]}}
def electOnly (e : ElectionRule) :=
  {base with question:={base.question with plan:={base.question.plan with election:=e}}}
def denied (d : Dossier) := {d with book:={d.book with lots:=[⟨301,⟨6,3⟩,22,22,99⟩]}}
def seriesPair : Pairing := ⟨102,doc 803 102 13 17,doc 805 102 14 18,.addition 17,.combined⟩
open ReturnBeforeExpense.Tests (cashA cashB)
def series (r := cashB) (withPaper := true) :=
  let d := Tests.both .filing1239 [cashA,r] [reg 111 29 35,reg 112 30 65 109]
  let docs := [seriesPair.first,seriesPair.second] ++ if withPaper then [doc 804 109 25 65] else []
  {d with prior:={d.prior with documents:=docs}}
def iseries (r := cashB) := [note cashA 805,note r 804]
def cross := {cashB with settledBy:=111}
def limit (ps : List Inbox.Only.Part) :=
  (run double refs (.paired pair)).answers.map fun y => Inbox.Only.together .exclusive y ps



theorem oneOrTwoPapers :
    mode base .single=[[(none,.unchosen)]] ∧
    mode base (.paired pair)=[[(some .repeatRegress,.due 22 11 100 100)]] ∧
    query base (byKey 803)=[[.due 22 11 37 37]] ∧
    query base (byKey 804)=[[.due 22 11 63 63]] ∧
    mode (base 63 payments) .single=[[(some .repeatRegress,.partialFiling)]] ∧
    query (base 63 payments)=[[.due 22 11 100 100]] ∧
    results (base 63 payments .receipt1238)=[[.due 22 11 100 100]] ∧
    query (base 63 payments .receipt1238) (byKey 803)=[[.due 22 11 100 100]] ∧
    detail base=[[⟨102,100,0,0,0,0,.due 22 11 100 100,some ⟨22,11,some ⟨100,100,100⟩⟩⟩]] ∧
    (run base [] (.paired pair)).answers.map (fun z =>
      (z.common,z.items.map (·.event.document)))=[([.repeatRegress],[false])] ∧
    (run base [] (.paired pair)).original.events=(run base [] .single).original.events := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    info (base 62) (pair 62)=[.shortBy 1] ∧ query (base 62) (pair 62)=[] ∧
    info base=[.admitted ⟨102,second,some left,100⟩] ∧
    info (base 64) (pair 64)=[.excess 1] ∧ query (base 64) (pair 64)=[] ∧
    info base (pair 63 .unknown)=[.uncertain] ∧
    query base (pair 63 .unknown)=[] ∧ query base (pair 63 .conflict)=[] ∧
    info base (pair 63 .conflict)=[.collision] ∧
    info base (pair 63 .correction)=[.changed 63] ∧
    query base (pair 63 .correction)=[] ∧
    query base (pair 63 .correction (.withinOne 803))=[] ∧
    query base (pair 63 .correction (.withinOne 804))=[[.due 22 11 63 63]] ∧
    change (pair 63 (.addition 36))=[] ∧ change (pair 63 (.addition 38))=[] ∧
    change (byKey 999)=[] := by
  repeat' first | apply And.intro | rfl

def twins (r : Relation) : Pairing :=
  ⟨102,doc 803 102 13 50,second 50,r,.combined⟩

theorem repeated :
    change (twins (.addition 50))=[[.due 22 11 100 100]] ∧
    change (twins .duplicate)=[] ∧
    change {twins .duplicate with measure:=.withinOne 803}=[[.due 22 11 50 50]] ∧
    change {twins .duplicate with measure:=.withinOne 804}=[] ∧
    change {pair with second:=doc 803 102 14 63}=[] ∧
    change {pair with second:=doc 804 102 13 63}=[] ∧
    change {pair with second:=doc 804 101 14 63}=[] ∧
    change {pair with second:=doc 804 102 11 63}=[] ∧
    change {pair with second:=doc 101 102 14 63}=[] ∧
    change {pair with second:=⟨804,⟨102,6,14,44,33,63⟩⟩}=[] ∧
    change {pair with second:=⟨804,⟨102,6,14,33,22,63⟩⟩}=[] ∧
    query (file [] [] .filing1239 [left,second,doc 805 102 15 10])=[] ∧
    query (base 62) pair=[] ∧
    query (file [] [] .filing1239 [second,left])=[[.due 22 11 100 100]] := by
  repeat' first | apply And.intro | rfl

def oneReturn := put 116 15 35
def at35 := base 63 [] .filing1239 [oneReturn]

theorem atDelivery :
    query (cut base 13)=[] ∧ query (cut base 14)=[[.due 22 11 100 100]] ∧
    query premature timing [note backA 804]=[] ∧
    query premature {timing with measure:=.withinOne 803} [note backA]=[[.due 22 11 37 7]] ∧
    query at35 pair [note oneReturn 804]=[[.due 22 11 100 65]] ∧
    query at35 (byKey 803) [note oneReturn]=[[.due 22 11 37 2]] ∧
    query at35 (byKey 804) [note oneReturn 804]=[[.due 22 11 63 28]] ∧
    query at35 (byKey 803) [note oneReturn 804]=[] ∧
    query double (byKey 803) (refs 20 803)=[] ∧
    query double (byKey 804) refs=[[.due 22 11 63 13]] ∧
    query double (byKey 803) [note backA,note backB 804]=[] ∧
    query double (byKey 804) [note backA,note backB 804]=[] := by
  repeat' first | apply And.intro | rfl

theorem fiveReadings :
    query (base 63 [] .receipt1238)=[[.pending]] ∧
    detail (panel .receipt1238)=[[⟨102,63,37,37,0,0,.partialReceipt 37 100,some ⟨22,11,none⟩⟩]] ∧
    query (panel .filing1239)=[[.due 22 11 100 100]] ∧
    query (panel .proportional)=[[.due 22 11 37 37]] ∧
    query (panel .firstReceipt)=[[.due 22 11 100 100]] ∧
    query (panel .fullReceipt)=[[.pending]] ∧
    query (panel .receipt1238 40)=[[.partialReceipt 40 100]] ∧
    query (panel .proportional 40)=[[.due 22 11 40 40]] ∧
    query (panel .proportional 40) (byKey 803)=[[.due 22 11 40 40]] ∧
    query (panel .filing1239 40) (byKey 803)=[[.due 22 11 37 37]] ∧
    query (base 63 [reg 104 18 40,reg 105 19 60] .receipt1238)=[[.due 22 11 100 100]] := by
  repeat' first | apply And.intro | rfl



theorem twoBefore :
    legacy (same .filing1239)=[[.due 22 11 100 50]] ∧
    results (same .receipt1238) twoRefs=[] ∧
    (run (same .filing1239) twoRefs .single).original.strictResult=
      .error (.history (.payment ⟨116,102,.noReceipt⟩)) ∧
    (run (same .filing1239) twoRefs .single).original.events.map Life.Event.id=
      [91,92,101,102,116,117,104,105] ∧
    (run (cut (same .filing1239) 15) twoRefs .single).accounts=
      [[⟨102,100,0,0,50,50,.due 22 11 100 50,some ⟨22,11,some ⟨100,50,100⟩⟩⟩]] ∧
    (run double refs (.paired pair)).original.strictResult=
      .error (.history (.payment ⟨116,102,.noReceipt⟩)) ∧
    (run double refs (.paired pair)).original.events.map Life.Event.id=
      [91,92,101,102,116,117,104,105] ∧
    results double refs=[] ∧
    detail double pair refs=[[⟨102,0,100,100,50,0,.due 22 11 100 50,some ⟨22,11,some ⟨100,50,0⟩⟩⟩]] ∧
    detail (cut double 16) pair refs=
      [[⟨102,100,0,0,50,50,.due 22 11 100 50,some ⟨22,11,some ⟨100,50,100⟩⟩⟩]] ∧
    query (cut double 16) pair refs .actualClosing=[] ∧
    query double pair refs .actualClosing=[[.due 22 11 100 50]] ∧
    query (double .receipt1238) pair refs=[] ∧
    query (double .filing1239 70) pair (refs 70)=[[.due 22 11 100 0]] ∧
    query (double .filing1239 71) pair (refs 71)=[] := by
  repeat' first | apply And.intro | rfl

theorem oldNumber :
    (review (file damaged payments)).events=(review (same .filing1239)).events ∧
    reserved (file damaged payments) {secondBack with settledBy:=999}=true ∧
    legacy (file damaged payments)=[[.due 22 11 100 50]] ∧
    legacy (file damaged payments) .actualClosing=[] ∧
    legacy (reservedCase 999)=[[.due 22 11 100 70]] ∧
    legacy (reservedCase 999) .actualClosing=[] ∧
    legacy (reservedCase 105) .actualClosing=[[.due 22 11 100 70]] ∧
    legacy (reservedCase 104)=[] ∧
    results (reservedCase 999) [note firstBack]=[] ∧
    modified {backB with settledBy:=999}=[[.due 22 11 100 50]] ∧
    modified {backB with settledBy:=999} .actualClosing=[] ∧
    modified {backB with settledBy:=104}=[] ∧ modified {backB with settledBy:=804}=[] ∧
    query (later .receipt1238 37 999)=[] ∧
    query (later .receipt1238 37 104)=[] ∧
    query (later .receipt1238) pair [] .actualClosing=[[.due 22 11 100 63]] := by
  repeat' first | apply And.intro | rfl

open ReturnBeforeExpense.Tests (piece)
theorem challenge :
    query noRight=[] ∧ query (electOnly .paymentsOnly)=[] ∧ query (electOnly .recorded)=[] ∧
    query (base 63 [] .filing1239 [] (some false))=[] ∧
    query (base 63 [] .filing1239 [] none)=[[.due 22 11 100 100]] ∧
    query (denied double) pair refs=[] ∧
    modified {backB with id:=116}=[] ∧ modified {backB with source:=101}=[] ∧
    modified {backB with amount:=0}=[] ∧ modified {backB with payee:=44}=[] ∧
    modified {backB with order:=14}=[] ∧ modified {backB with debt:=74}=[] ∧
    query double pair [note backA 804]=[] ∧
    query double pair [note backA 804,note backB 804,note backB 804]=[] ∧
    query double pair [note backA 804,note {backB with amount:=21} 804]=[] ∧
    limit [piece 23,piece 27]=[true] ∧ limit [piece 23,piece 28]=[false] ∧
    limit [piece 50 101]=[false] ∧ limit [{piece 50 with what:=.substituteLosses}]=[false] := by
  repeat' first | apply And.intro | rfl

theorem wrongTrigger :
    between .proportional 37=[[.due 22 11 100 63]] ∧
    between .proportional 38=[] ∧ between .proportional 37 105=[] ∧
    between .receipt1238 37=[] ∧ between .fullReceipt 37=[] ∧
    between .firstReceipt 38=[[.due 22 11 100 62]] ∧
    between .filing1239 37=[] ∧
    query (base 63 [reg 104 18 37,reg 105 20 63] .proportional [put 116 19 37])
      pair [note (put 116 19 37) 804]=[] ∧
    query (base 63 [reg 104 18 37,reg 105 20 63] .filing1239 [put 116 19 37])
      pair [note (put 116 19 37) 804]=[[.due 22 11 100 63]] ∧
    query (base 63 [reg 104 18 37] .proportional [put 116 19 37])
      pair [⟨put 116 19 37,.receipt 104⟩]=[[.due 22 11 37 0]] := by
  repeat' first | apply And.intro | rfl

theorem entireSeries :
    mode series (.paired seriesPair) iseries .actualClosing=
      [[(some .repeatRegress,.due 22 11 35 0),(some .repeatRegress,.due 22 11 65 30)]] ∧
    (run series iseries (.paired seriesPair)).answers.map (·.common)=[[.repeatRegress]] ∧
    query (series cross) seriesPair (iseries cross)=[] ∧
    query (series cashB false) seriesPair iseries=[] ∧
    query series seriesPair [note cashA 804,note cashB 805]=[] ∧
    query series {seriesPair with second:=doc 804 109 25 65} iseries=[] ∧
    query (series {cashB with amount:=66}) seriesPair (iseries {cashB with amount:=66})=[] := by
  repeat' first | apply And.intro | rfl

def laterPair : Pairing := ⟨102,doc 803 102 15 37,doc 804 102 17 63,.addition 37,.combined⟩
def timed (pos : Nat) (n := 37) := file [] [reg 104 pos n] .filing1239 [laterPair.first,laterPair.second]
def t99 := file [] payments .receipt1238 [left,second 62]
def tUnknown := base 63 payments .receipt1238
def existing (d : Dossier) := (run d [] .single).answers.map fun t => t.items.map (·.event.decision)

theorem priorPayment :
    query (timed 14) laterPair=[] ∧
    detail (timed 16) laterPair=
      [[⟨102,63,37,37,0,0,.due 22 11 100 100,some ⟨22,11,some ⟨100,100,63⟩⟩⟩]] ∧
    query (timed 16 38) laterPair=[] ∧
    query (timed 18 38) laterPair=[[.due 22 11 100 100]] ∧
    existing t99=[[.due 22 11 100 100]] ∧
    query t99 (pair 62)=[] ∧
    existing tUnknown=[[.due 22 11 100 100]] ∧
    query tUnknown (pair 63 .unknown)=[] ∧
    existing (file [] payments .receipt1238 [])=[[.due 22 11 100 100]] ∧
    existing (file [] [])=[[.due 22 11 100 100]] ∧
    query (file [] []) pair=[] := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Repeat.ReturnBeforeExpense.PaperTotal
