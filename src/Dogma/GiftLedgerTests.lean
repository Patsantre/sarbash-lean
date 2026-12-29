import Dogma.GiftLedgerRights
import Dogma.ReturnBeforeExpenseTests

set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
namespace Dogma.Repeat.GiftLedger.Tests
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual documented ready)
open ReimbursementCost.Tests (splitFile hundred first latter mandate file employee giftBook
  bothBooks pay short drain splitBook)
open Inbox.Only.Cases (piece restore)
open ReturnBeforeExpense (Note Cash)
open ReturnBeforeExpense.Tests (results)



def giftB : ReimbursementCost.Payment := {latter with lot:=92}
def base := splitFile
def otherGift := {base with book:=
  ⟨[{hundred with amount:=40},{hundred with id:=92,owner:=9,amount:=60}],
    [mandate first,{mandate giftB with issuer:=9,kind:=.donation}],[],[first,giftB]⟩}
def bothOwn := {otherGift with book:={otherGift.book with
  lots:=[{hundred with amount:=40},{hundred with id:=92,amount:=60}],
  papers:=[mandate first,mandate giftB]}}
def chargeAt (d : Dossier) := (ReimbursementCost.review d).accounts
def as40 (d : Dossier) :=
  ReimbursementCost.snapshot {d with packet:={d.packet with asOf:=⟨1,40⟩}}

def credit : GiftLedger.Facts := {gift := fun _ => .onAccount}
def separate : GiftLedger.Facts := {gift := fun _ => .separate}
def later (t : Nat) : GiftLedger.Facts :=
  {credit with confirmed:=fun id => if id=40 then some ⟨1,t⟩ else none}

def ids (d : Dossier) (f : GiftLedger.Facts) := (review d f).events.map Life.Event.id
def answers (d : Dossier) (f : GiftLedger.Facts := credit) (ns : List Note := []) :=
  (review d f ns).accounts
def allow (d : Dossier) (f : GiftLedger.Facts) (ps : List Inbox.Only.Part)
    (ns : List Note := []) :=
  (review d f ns).rolePlans.any fun w => permits d f w ps

def face (n l : Nat) (over := 0) : Option ReimbursementCost.Title := some ⟨2,1,some ⟨n,l,over⟩⟩
def paid40 : Account := ⟨20,40,40,40,40,40,0,face 40 40⟩
def paid60 : Account := ⟨22,60,60,60,60,60,0,face 60 60⟩
def gifted (n : Nat) : Account := ⟨22,60,60,n,0,0,0,none⟩

theorem giftElsewhere :
    otherGift.question.unit=.each ∧ actual otherGift=actual bothOwn ∧
    documented otherGift=true ∧ ready otherGift=false ∧ ready bothOwn=true ∧
    chargeAt bothOwn=[⟨20,40,some 40⟩,⟨22,60,some 60⟩] ∧
    chargeAt otherGift=[⟨20,40,some 40⟩,⟨22,60,some 0⟩] ∧
    (ReimbursementCost.review otherGift).attributed=none ∧
    (ReimbursementCost.review bothOwn).attributed.isSome=true ∧
    results bothOwn=[[.due 2 1 40 40,.due 2 1 60 60]] ∧ results otherGift=[] ∧
    results (as40 otherGift)=[[.due 2 1 40 40,.pending]] ∧
    results (as40 bothOwn)=results (as40 otherGift) := by
  repeat' first | apply And.intro | rfl

theorem sameStatement :
    ids otherGift credit=[1,2,10,20,22,40,50] ∧ ids otherGift separate=ids otherGift credit ∧
    ids otherGift {}=ids otherGift credit ∧
    routing otherGift credit=otherGift ∧
    (review otherGift credit).legacy.strictResult=.error (.history (.primary (.recovery 40 .wrongPersons))) ∧
    (review otherGift credit).outcome=.admitted ∧
    (review otherGift separate).outcome=.admitted ∧
    (review otherGift {}).outcome=.unresolvedGift ∧
    answers otherGift {}=[] ∧ answers bothOwn {}=[[paid40,paid60]] ∧
    answers otherGift credit=[[paid40,gifted 60]] ∧
    answers otherGift separate=[[paid40,gifted 0]] ∧
    allow otherGift credit [piece 40]=true ∧
    allow otherGift separate [piece 40]=true ∧
    allow otherGift credit [piece 41]=false ∧
    allow otherGift credit [{piece 1 with origin:=22}]=false ∧
    allow otherGift credit [piece 40 .substituteLosses]=false := by
  repeat' first | apply And.intro | rfl

theorem witness : ∃ w, Law otherGift credit [] w ∧
    (ReturnBeforeExpense.table otherGift w).items.map (account otherGift credit)=[paid40,gifted 60] := by
  apply (public_iff ..).mp
  have e : answers otherGift credit=[[paid40,gifted 60]] := by rfl
  change _ ∈ answers otherGift credit
  rw [e]; exact .head _





def sameLotGift : ReimbursementCost.Book :=
  ⟨[{hundred with owner:=9}],[{mandate first with issuer:=9,kind:=.donation},
    {mandate latter with issuer:=9,kind:=.donation}],[],[first,latter]⟩
def conflict := {splitBook with
  lots:=[hundred,{hundred with owner:=9}],
  papers:=[mandate first,{mandate latter with issuer:=9,kind:=.donation}]}
def repeatedWire := {giftB with wire:={giftB.wire with id:=40}}
def repeatedBook := {otherGift.book with
  rows:=[first,repeatedWire],papers:=[mandate first,
    {mandate repeatedWire with id:=150,issuer:=9,kind:=.donation}]}
def shared99 := {splitBook with lots:=[{hundred with amount:=99}]}
def extraDebit := {drain 1 with lot:=92}
def onGift := {otherGift with book:={otherGift.book with other:=[extraDebit]}}
def noPlan := {otherGift with packet:={otherGift.packet with mail:=[Inbox.Only.Cases.slow 12 13]}}
def noPaper := {otherGift with book:={otherGift.book with papers:=[mandate first]}}
def badBoth := {otherGift with book:={otherGift.book with
  lots:=[{hundred with amount:=40},{hundred with id:=92,amount:=60}]}}
def return20 (n : Nat) := {restore 60 n with settledBy:=40}
def withReturns (d : Dossier) (xs : List Cash) := {d with prior:={d.prior with payouts:=xs}}
def back35 := restore 45 35
def ref35 : Note := ⟨back35,.receipt 40⟩
def byDoc (p : Cash) : Note := ⟨p,.document 130⟩
def mid (v := FilingReview.Reading.proportional) (n := 35) :=
  file bothBooks 80 v [restore 45 n]
def middle (t : Nat) (n := 35) :=
  answers (mid .proportional n) (later t) [byDoc (restore 45 n)]
def after (n : Nat) := file bothBooks 80 .proportional [restore 60 n]
def withEarly (v : FilingReview.Reading) := file bothBooks 80 v [restore 36 35]
def noCharge (v : FilingReview.Reading) := file giftBook 80 v
def twoBack (n : Nat) := file bothBooks 80 .proportional [back35,restore 46 n]
def indexTwo (n : Nat) := [ref35,byDoc (restore 46 n)]
def held : Dossier :=
  let b := otherGift.prior.base
  let g : E.Facts := {b.facts with
    grounds:=fun j => if j=22 then some ⟨1,20,{refund:=some false}⟩ else b.facts.grounds j}
  {otherGift with prior:={otherGift.prior with base:={b with facts:=g}}}
def heldNoClaim := {held with prior:={held.prior with documents:=[Inbox.Only.Cases.applyFor 40]}}

theorem allocationMatters :
    chargeAt held=chargeAt otherGift ∧ chargeAt noPlan=chargeAt otherGift ∧
    status noPlan credit []=.noPlan ∧
    status held credit []=.noPlan ∧ status held separate []=.noPlan ∧
    status heldNoClaim credit []=.noPlan ∧
    answers heldNoClaim separate=[[paid40,gifted 0]] ∧
    (review heldNoClaim separate).events=(review heldNoClaim credit).events ∧
    allow heldNoClaim credit [piece 40]=false ∧
    allow heldNoClaim separate [piece 40]=true := by
  repeat' first | apply And.intro | rfl

theorem assetTests :
    actual base=actual (splitFile sameLotGift) ∧
    answers base=[[paid40,paid60]] ∧
    answers (splitFile sameLotGift)=[[⟨20,40,40,40,0,0,0,none⟩,gifted 60]] ∧
    status (splitFile conflict) credit []=.invalidBook ∧
    status (splitFile repeatedBook) credit []=.invalidBook ∧
    status (splitFile {splitBook with rows:=[first,first]}) credit []=.invalidBook ∧
    status (splitFile {shared99 with rows:=[first]}) credit []=.admitted ∧
    status (splitFile {shared99 with rows:=[latter]}) credit []=.admitted ∧
    status (splitFile shared99) credit []=.invalidBook ∧
    status badBoth credit []=.invalidBook ∧ status noPaper separate []=.invalidBook ∧
    status onGift separate []=.invalidBook ∧
    status (withReturns otherGift [{return20 35 with id:=50}]) separate []=.invalidBook ∧
    status (withReturns otherGift [{return20 35 with order:=50}]) separate []=.invalidBook := by
  repeat' first | apply And.intro | rfl

def left5 : Account := ⟨20,40,40,40,40,40,35,face 40 5⟩
def mix (back : Nat) (t : Option ReimbursementCost.Title) (used := 100) : Account :=
  ⟨20,100,100,used,40,40,back,t⟩

theorem afterReturn :
    answers (withReturns otherGift [return20 35]) credit=[[left5,gifted 60]] ∧
    answers (withReturns otherGift [return20 35]) separate=[[left5,gifted 0]] ∧
    answers (withReturns otherGift [return20 41]) credit=[] ∧
    answers (withReturns otherGift [{return20 35 with settledBy:=50}]) credit=[] ∧
    answers (withReturns otherGift [{return20 1 with settledBy:=50,source:=22}]) credit=[] ∧
    allow (withReturns otherGift [return20 35]) credit [piece 3]=true ∧
    allow (withReturns otherGift [return20 35]) credit [piece 3,piece 2]=true ∧
    allow (withReturns otherGift [return20 35]) credit [piece 3,piece 3]=false := by
  repeat' first | apply And.intro | rfl

theorem fiveReadings :
    answers (file bothBooks)=[[mix 0 (some ⟨2,1,none⟩)]] ∧
    answers (file bothBooks) separate=[[mix 0 (some ⟨2,1,none⟩) 40]] ∧
    answers (file bothBooks 80 .proportional)=[[mix 0 (face 40 40)]] ∧
    answers (file bothBooks 80 .firstReceipt)=[[mix 0 (face 100 100 60)]] ∧
    answers (file bothBooks 80 .fullReceipt)=[[mix 0 none]] ∧
    answers (file bothBooks 80 .filing1239)=[[mix 0 (face 100 100 60)]] ∧
    answers (noCharge .receipt1238)=[[⟨20,100,100,100,0,0,0,none⟩]] ∧
    answers (noCharge .filing1239)=[[⟨20,100,100,100,0,0,0,face 100 100 100⟩]] ∧
    answers (withEarly .filing1239) credit [byDoc (restore 36 35)]=[[mix 35 (face 100 65 60)]] ∧
    answers (withEarly .receipt1238) credit [byDoc (restore 36 35)]=[] ∧
    answers (withEarly .proportional) credit [byDoc (restore 36 35)]=[] := by
  repeat' first | apply And.intro | rfl

def uncreditedBack := {restore 60 35 with settledBy:=55}
def whole := file employee 80 .proportional [back35]

theorem partialTime :
    answers (mid) credit [ref35]=[[mix 35 (face 40 5)]] ∧
    allow (mid) credit [piece 5] [ref35]=true ∧
    allow (mid) credit [piece 6] [ref35]=false ∧
    answers (mid .receipt1238) credit [ref35]=[] ∧
    answers (mid) credit [⟨back35,.receipt 50⟩]=[] ∧
    answers (mid) credit [ref35,ref35]=[] ∧
    answers (twoBack 5) credit (indexTwo 5)=[[mix 40 (face 40 0)]] ∧
    answers (twoBack 6) credit (indexTwo 6)=[] ∧
    answers (after 35)=[[mix 35 (face 40 5)]] ∧ answers (after 41)=[] ∧
    status (after 35) separate []=.invalidReference ∧
    answers (file bothBooks 80 .proportional [uncreditedBack]) separate [byDoc uncreditedBack]=
      [[mix 35 (face 40 5) 40]] := by
  repeat' first | apply And.intro | rfl

theorem cutAndClock :
    answers otherGift (later 80)=[[paid40,gifted 60]] ∧
    answers otherGift (later 81)=[[⟨20,40,40,40,40,0,0,none⟩,gifted 60]] ∧
    answers otherGift (later 39)=[] ∧
    middle 44=[[mix 35 (face 40 5)]] ∧
    middle 45=[] ∧ middle 46=[] ∧ middle 44 41=[] ∧
    status (mid) (later 45) [byDoc back35]=.incompatibleReturn ∧
    ready whole=true ∧
    answers whole (later 44) [byDoc back35]=[[⟨20,100,100,100,100,100,35,face 100 65⟩]] ∧
    answers whole (later 45) [byDoc back35]=[] ∧
    answers whole (later 46) [byDoc back35]=[] ∧
    now whole (later 44) 20=now whole (later 46) 20 ∧
    beforeCharge whole (later 44) back35=40 ∧ beforeCharge whole (later 45) back35=0 := by
  repeat' first | apply And.intro | rfl

open ReturnBeforeExpense.Tests (mismatch cashA onB note)
def tryBoth (v : FilingReview.Reading) (xs : List Cash) (ns : List Note) :=
  status (mismatch v xs) credit ns


theorem noSplicing :
    tryBoth .filing1239 [cashA] [note cashA]=.admitted ∧
    tryBoth .receipt1238 [onB] []=.admitted ∧
    tryBoth .filing1239 [cashA,onB] [note cashA]=.incompatibleReturn ∧
    tryBoth .receipt1238 [cashA,onB] [note cashA]=.incompatibleReturn ∧
    (mismatch .filing1239 [cashA,onB]).prior=(mismatch .receipt1238 [cashA,onB]).prior := by
  repeat' first | apply And.intro | rfl




def external (id : Nat) :=
  {base with book:={splitBook with
    lots:=[{hundred with amount:=101}],
    other:=[{drain 1 with id:=id}]}}
theorem externalId :
    ready (external 20)=true ∧ intact (external 20)=false ∧
    ready (external 43)=true ∧ intact (external 43)=true ∧
    answers (external 43)=[[paid40,paid60]] ∧ answers (external 20)=[] := by
  repeat' first | apply And.intro | rfl



theorem notFromWires :
    ¬ ∃ decide22 : Integrated.Request → Bool, ∀ d : Dossier, status d credit []=.admitted →
      decide22 (actual d)=allow d credit [{piece 60 with origin:=22}] := by
  rintro ⟨decide22,z⟩
  have a : decide22 (actual bothOwn)=true :=
    (z bothOwn (by rfl)).trans (by rfl)
  have b : decide22 (actual otherGift)=false :=
    (z otherGift (by rfl)).trans (by rfl)
  rw [giftElsewhere.2.1,a] at b
  contradiction

end Dogma.Repeat.GiftLedger.Tests
