import Dogma.SecurityInKindMoney
import Dogma.SecurityInKindSeries
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000
namespace Dogma.SecurityInKind.Tests
open Cession
open Cession.Trials (claim m event pay)

def goods (n : Nat) : Right := asRight (claim n) (.thing 75)
def delivered : Receipt := ⟨m.id,⟨55,m.deal,m.date,⟨m.key,6,3,.thing 75,83⟩⟩,83⟩

def paper : Personal.Instrument :=
  {Personal.bank with id:=11,debtor:=2,creditor:=3,surety:=6,scope:=.specified 7,totalPaymentLimit:=none}

def lien (who : Person := 6) : Deed := .lien ⟨11,7,who⟩ .yes ⟨1,0⟩ ⟨10,1⟩

def cover (p : Bool) (face cap : Nat) : Cover :=
  ⟨if p then lien else .surety paper .inKind,(goods face).b,.thing 75,cap,{divisible:=true}⟩

def reading (p : Bool) := if p then Reading.direct else Reading.material
def role (p : Bool) := if p then Use.pledger else Use.surety

def decision (uid ref : Key) (d : Moment) : Item Accepted.Decision :=
  ⟨uid,m.deal,d,⟨3,7,ref,.yes⟩⟩

def first (p : Bool) : Act :=
  ⟨m,delivered,⟨4,0⟩,.accepted (decision 56 55 m.date) 83,
    ⟨55,11,2,role p,if p then .yes else .unknown⟩,.yes,.yes,some m.date⟩





theorem object (p : Bool) :
    let r := goods 83
    let c := cover p 83 83
    let f := c.deed.funding r.b
    payment r m delivered = true ∧ supports m f = true ∧ inspect r m m.date = .pass ∧
    kindOK r.b delivered f = false ∧
    change r (event (.expense f delivered)) m.date true = none ∧
    assess (reading p) c r 0 {first p with triggered:=.unknown} m.date = none ∧
    assess (reading p) c r 0 {first p with stage:=.handed} m.date = none ∧
    assess (reading p) c r 0 (first p) m.date =
      some ⟨.expense f delivered,Cession.splitAt r m 83,0⟩ := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl



def debt (n : Nat := 100) : Right :=
  {goods n with terms:=⟨⟨3,1⟩,none,some 12⟩}
def lot (p : Bool) (uid n day : Nat) : Act :=
  let d : Moment := ⟨day,1⟩
  {first p with
    move:={m with date:=d}
    raw:=⟨11,⟨uid,17,⟨day-1,2⟩,⟨7,6,3,.thing 75,n⟩⟩,n⟩
    offeredAt:=⟨day-1,1⟩
    stage:=.accepted (decision (uid+1) uid d) n
    purpose:={(first p).purpose with event:=uid}
    known:=some ⟨day,2⟩}
def x (p : Bool) := lot p 55 83 5
def cut : Moment := ⟨8,2⟩
def file (p : Bool) := cover p 100 90

def run (p : Bool) (a : Act) (c := file p) (r := debt) (t := cut) :=
  assess (reading p) c r 0 a t

def fields (z : Award) :=
  let s := z.share
  (s.acquired.b.creditor,s.acquired.b.debtor,s.acquired.b.object,s.acquired.b.units,
    s.acquired.b.basis,s.acquired.b.source,s.source,s.atDate,
    s.prior.b.creditor,s.prior.b.units,z.free)

theorem actual (p : Bool) :
    (run p (x p)).map fields = some (6,2,.thing 75,83,.agreement,21,11,⟨5,1⟩,3,17,7) ∧
    (run p (x p)).map Award.cause =
      some (.expense (if p then .pledger (debt 100).b 6 else .surety (debt 100).b 6) delivered) ∧
    run p (x p) (file p) debt ⟨5,1⟩ = none ∧
    run p (x p) (file p) debt ⟨5,2⟩ = run p (x p) ∧
    parallel (file p) debt (x p) cut 1 true =
      some (Cession.splitAt (asRight debt (.money 1)) m 83) ∧
    parallel (file p) debt (x p) cut 1 false = none := by
  cases p <;> repeat' first | apply And.intro | rfl

def stageTest (p : Bool) (s : Stage) := run p {x p with stage:=s}
def d := decision 56 55 m.date

theorem stages (p : Bool) :
    stageTest p .offered = none ∧ stageTest p .handed = none ∧
    stageTest p (.accepted {d with what:={d.what with finalReceipt:=.no}} 83) = none ∧
    stageTest p (.accepted {d with what:={d.what with finalReceipt:=.unknown}} 83) = none ∧
    stageTest p (.accepted {d with what:={d.what with finalReceipt:=.conflict}} 83) = none ∧
    stageTest p (.accepted {d with what:={d.what with byWhom:=4}} 83) = none ∧
    stageTest p (.accepted {d with what:={d.what with debt:=9}} 83) = none ∧
    stageTest p (.accepted {d with what:={d.what with forEvent:=54}} 83) = none ∧
    stageTest p (.accepted {d with time:=⟨5,0⟩} 83) = none ∧
    stageTest p (.accepted d 82) = none ∧ stageTest p (.accepted d 84) = none ∧
    run p {x p with offeredAt:=⟨4,3⟩} = none ∧
    run p {x p with raw:={(x p).raw with delivery:={delivered.delivery with time:=⟨5,2⟩}}} = none ∧
    run p {x p with known:=none} = none ∧ run p {x p with known:=some ⟨4,3⟩} = none ∧
    run p {x p with conforming:=.no} = none := by
  cases p <;> repeat' first | apply And.intro | rfl

def withUse (p : Bool) (u : Use) := {(x p) with purpose:={(x p).purpose with role:=u}}
def withSpecial (p : Bool) (e : Evidence) :=
  {(x p) with purpose:={(x p).purpose with special:=e}}

def ordinary : Cover := {file false with deed:=.surety paper .ordinary}

theorem alternatives :
    assess .money ordinary debt 0 (x false) cut = none ∧
    assess .material ordinary debt 0 (x false) cut = none ∧
    assess .direct ordinary debt 0 (x false) cut = none ∧
    assess .direct ordinary debt 0 (withSpecial false .yes) cut =
      some ⟨.expense (.surety debt.b 6) delivered,Cession.splitAt debt m 83,7⟩ ∧
    assess .direct (file false) debt 0 (withSpecial false .yes) cut = none ∧
    assess .material (file true) debt 0 (x true) cut = none ∧
    run true (withSpecial true .unknown) = none ∧
    run true (withUse true .realization) = none ∧
    run true (withUse true .surety) = none ∧ run false (withUse false .pledger) = none ∧
    run true (x true) {file true with deed:=.lien ⟨11,7,6⟩ .no ⟨1,0⟩ ⟨10,1⟩} = none ∧
    run true (x true) {file true with deed:=.lien ⟨11,7,6⟩ .yes ⟨1,0⟩ ⟨5,0⟩} = none ∧
    run true (x true) {file true with deed:=.lien ⟨11,9,6⟩ .yes ⟨1,0⟩ ⟨10,1⟩} = none ∧
    run false (x false) {file false with
      deed:=.surety {paper with formation:=.oralAgreement} .inKind} = none ∧
    run false (x false) {file false with
      deed:=.surety {paper with covers:=fun _ => false} .inKind} = none ∧
    run false (x false) {file false with
      deed:=.surety {paper with totalPaymentLimit:=some 90} .inKind} = none ∧
    run false (x false) {file false with
      deed:=.surety {paper with effectiveFrom:=6} .inKind} = none := by
  repeat' first | apply And.intro | rfl

def byPerson (p : Bool) (who : Person) : Act :=
  let a := x p
  let b := a.raw.delivery
  {a with move:={m with next:=who},raw:={a.raw with delivery:={b with what:={b.what with giver:=who}}}}

def testBond (p : Bool) (b : Bond) := run p (x p) {file p with secured:=b}
def testDelivery (p : Bool) (w : Delivery) :=
  let a := x p
  run p {a with raw:={a.raw with delivery:={a.raw.delivery with what:=w}}}

theorem identity (p : Bool) :
    run p (withUse p .own) = none ∧ run p (withUse p .unresolved) = none ∧
    run p {x p with purpose:={(x p).purpose with instrument:=12}} = none ∧
    run p {x p with purpose:={(x p).purpose with event:=57}} = none ∧
    run p {x p with purpose:={(x p).purpose with debtor:=9}} = none ∧
    run p {x p with raw:={(x p).raw with basis:=12}} = none ∧
    run p {x p with triggered:=.no} = none ∧ run p (byPerson p 8) = none ∧
    run p (byPerson p 2) {file p with
      deed:=if p then lien 2 else .surety {paper with surety:=2} .inKind} = none ∧
    testBond p {debt.b with source:=34} = none ∧ testBond p {debt.b with basis:=.injury} = none ∧
    testBond p {debt.b with deal:=18} = none ∧ testBond p {debt.b with units:=99} = none ∧
    testBond p {debt.b with object:=.thing 76} = none ∧
    testDelivery p {delivered.delivery.what with forKey:=8} = none ∧
    testDelivery p {delivered.delivery.what with giver:=4} = none ∧
    testDelivery p {delivered.delivery.what with recipient:=4} = none ∧
    testDelivery p {delivered.delivery.what with object:=.thing 76} = none ∧
    testDelivery p {delivered.delivery.what with object:=.money 1} = none ∧
    run p (x p) (file p) {debt with char:=.otherInseparable} = none := by
  cases p <;> repeat' first | apply And.intro | rfl

def limited (p : Bool) (l : Replacement.Limits) (n : Nat := 100) :=
  run p (x p) {file p with limits:=l} (debt n)

def allocated (p : Bool) (n : Nat) := {x p with raw:={(x p).raw with attributed:=n}}

theorem quantities (p : Bool) :
    run p (x p) {file p with unit:=.money 1} = none ∧
    run p (x p) {file p with cap:=82} = none ∧
    (run p (x p) {file p with cap:=83}).map Award.free = some 0 ∧
    run p (x p) (file p) (debt 82) = none ∧
    run p (allocated p 0) = none ∧ run p (allocated p 84) = none ∧
    (run p (allocated p 80)).map fields = some (6,2,.thing 75,80,.agreement,21,11,⟨5,1⟩,3,20,10) ∧
    limited p {} = none ∧
    limited p {divisible:=true,greaterBurden:=true} = none ∧
    limited p {divisible:=true,nonCashRestriction:=true} = none ∧
    limited p {divisible:=true,conditionsDisplaced:=true} = none ∧
    (limited p {} 83).map fields = some (6,2,.thing 75,83,.agreement,21,11,⟨5,1⟩,3,0,7) ∧
    limited p {statutoryBan:=true} 83 = none := by
  cases p <;> repeat' first | apply And.intro | rfl



def monetaryDeed : Personal.Instrument := {paper with totalPaymentLimit:=some 90}
def cash (p : Bool) : Cover :=
  {asCover (file p) (.money 1) with deed:=if p then lien else .surety monetaryDeed .ordinary}
def cashRight := asRight debt (.money 1)
def paid (p : Bool) := asAct (x p) (.money 1)

theorem money (p : Bool) :
    (assess .money (cash p) cashRight 0 (paid p) cut).map fields =
       some (6,2,.money 1,83,.agreement,21,11,⟨5,1⟩,3,17,7) ∧
    change cashRight (entry (cash p) (paid p)) cut true =
       some (Cession.splitAt cashRight m 83) ∧
    change cashRight (original (cash p) (paid p)) cut true = none ∧
    change cashRight (original (cash p) (asAct (first p) (.money 1))) cut true =
       some (Cession.splitAt cashRight m 83) ∧
    assess .money (cash p) debt 0 (paid p) cut = none ∧
    assess .money (cash p) cashRight 0 (x p) cut = none ∧
    assess (reading p) (file p) debt 0 (paid p) cut = none := by
  cases p <;> repeat' first | apply And.intro | rfl

theorem monetaryDuty :
    Personal.Promise.demand .ordinary ⟨monetaryDeed,debt.b,true,some 83,1,0⟩ =
      some ⟨3,6,11,7,.money 1,83⟩ ∧
    Personal.Promise.demand .inKind ⟨monetaryDeed,debt.b,true,some 83,1,0⟩ = none ∧
    Personal.Transfer.result (fund monetaryDeed (cash false) cashRight 0 (paid false)) cut =
      some ⟨17,{cashRight.b with creditor:=6,units:=83},cashRight.terms,m.date⟩ ∧
    Personal.Transfer.result (fund paper (file false) debt 0 (x false)) cut = none ∧
    Personal.Transfer.Trial.two (Personal.Transfer.credit 102) = (none,some (100,0)) ∧
    Personal.Transfer.Trial.two (Personal.Transfer.credit 99) = (some (99,1),some (99,1)) := by
  repeat' first | apply And.intro | rfl

def logFields (b : Book) :=
  (b.balance.b.units,b.room,b.awards.map fun z =>
    (z.share.acquired.b.creditor,z.share.acquired.b.units,z.share.atDate,z.share.prior.b.units,z.free))
def history (p : Bool) (cap : Nat) (ys : List Act) :=
  (series (reading p) (cover p 100 cap) debt cut (x p :: ys)).map logFields

theorem sequences (p : Bool) :
    history p 90 [lot p 57 7 6] =
      some (10,0,[(6,83,⟨5,1⟩,17,7),(6,7,⟨6,1⟩,10,0)]) ∧
    history p 90 [lot p 57 7 6,lot p 59 1 7] = none ∧
    history p 90 [lot p 57 8 6] = none ∧
    history p 110 [lot p 57 7 6,lot p 59 10 7] =
      some (0,10,[(6,83,⟨5,1⟩,17,27),(6,7,⟨6,1⟩,10,20),(6,10,⟨7,1⟩,0,10)]) ∧
    history p 110 [lot p 57 7 6,lot p 59 10 7,lot p 61 1 8] = none ∧
    history p 100 [lot p 57 17 6] =
      some (0,0,[(6,83,⟨5,1⟩,17,17),(6,17,⟨6,1⟩,0,0)]) ∧
    history p 110 [lot p 57 18 6] = none := by
  cases p <;> repeat' first | apply And.intro | rfl



theorem attack (p : Bool) :
    (run p (lot p 55 1 6)).isSome = true ∧
    history p 90 [lot p 55 1 6] = none ∧
    history p 90 [{lot p 55 1 6 with stage:=.accepted (decision 58 55 ⟨6,1⟩) 1}] = none ∧
    history p 90 [{lot p 57 1 6 with stage:=.accepted (decision 56 57 ⟨6,1⟩) 1}] = none ∧
    history p 90 [lot p 56 1 6] = none ∧
    history p 90 [lot p 57 1 5] = none ∧
    history p 90 [lot p 57 1 7,lot p 59 1 6] = none ∧
    history p 90 [lot p 57 1 6,lot p 55 1 7] = none ∧
    history p 90 [lot p 57 1 6] =
      some (16,6,[(6,83,⟨5,1⟩,17,7),(6,1,⟨6,1⟩,16,6)]) := by
  cases p <;> repeat' first | apply And.intro | rfl


theorem projectionTrap (p : Bool) :
    let other := asAct (x p) (.thing 76)
    let excess := lot p 55 102 5
    run p other = none ∧ parallel (file p) debt other cut 1 true =
      some (Cession.splitAt cashRight m 83) ∧
    run p excess (cover p 100 110) = none ∧
    parallel (cover p 100 110) debt excess cut 1 true =
      some (Cession.splitAt cashRight m 100) := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl


theorem publicEntry :
    Cession.Public.publicEntry (Cession.Public.paid 100 83) =
      .ok (.title ⟨3,.suretyRight,4,2,83,0⟩ .missingTerm) :=
  (Cession.Public.surety 100 83 83 (by decide) (by decide)).mpr (by decide)

def prior (n : Nat) : Item Delivery := ⟨41,17,⟨2,0⟩,⟨7,2,3,.thing 75,n⟩⟩
def record (n : Nat) : FromPromise.Record :=
  ⟨⟨paper,.event 21,[debt.b],[17],⟨1,1⟩,0⟩,⟨debt.b,⟨1,0⟩,some ⟨3,2⟩⟩,
    .ordinary,debt.terms,{divisible:=true},⟨.yes,.yes⟩,[prior n],1,some 40,[]⟩
def under (f : FromPromise.Record) (a := x false) :=
  (FromPromise.evaluate f a cut).map fun w =>
    (w.1.account.openAmount,w.1.usual,w.1.special,fields w.2)

theorem priorPerformance :
    under (record 10) =
      some (90,.known (some ⟨3,6,11,7,.money 1,40⟩),some ⟨3,6,11,7,.thing 75,90⟩,
        (6,2,.thing 75,83,.agreement,21,11,⟨5,1⟩,3,7,7)) ∧
    under {record 17 with damages:=none} =
      some (83,.unknown,some ⟨3,6,11,7,.thing 75,83⟩,
        (6,2,.thing 75,83,.agreement,21,11,⟨5,1⟩,3,0,0)) ∧
    under (record 18) = none ∧ under (record 100) = none ∧
    under {record 10 with prior:=[prior 10,prior 10]} = none ∧
    under {record 10 with prior:=[{prior 10 with uid:=55}]} = none ∧
    under {record 10 with prior:=[{prior 10 with uid:=56}]} = none ∧
    under {record 10 with special:=⟨.no,.yes⟩} = none ∧
    under {record 10 with special:=⟨.yes,.unknown⟩} = none ∧
    under {record 10 with principal:={(record 10).principal with defaultAt:=none}} = none ∧
    under {record 10 with document:={(record 10).document with words:=.event 22}} = none ∧
    under {record 10 with exceptions:=[⟨11,.contract 2 6,.title,true,.yes⟩]} = none ∧
    under {record 10 with exceptions:=[⟨11,.statute,.title,true,.unknown⟩]} = none ∧
    under (record 10) {x false with stage:=.offered} = none := by
  repeat' first | apply And.intro | rfl



def objects (o : Object) :=
  (assess .material (asCover (file false) o) (asRight debt o) 0 (asAct (x false) o) cut).map
    (fun z => (z.share.acquired.b.object,z.share.acquired.b.units))

theorem otherObjects :
    objects (.work 9) = some (.work 9,83) ∧ objects (.service 6) = some (.service 6,83) ∧
    objects (.money 1) = none ∧ objects (.other 75) = none ∧
    (let r := {debt with b:={debt.b with conduct:=.abstain}}
     run false (x false) {file false with secured:=r.b} r = none) := by
  repeat' first | apply And.intro | rfl

theorem effectiveDates :
    run true (x true) {file true with deed:=.lien ⟨11,7,6⟩ .yes ⟨5,0⟩ ⟨10,1⟩} = none ∧
    (run true (x true) {file true with deed:=.lien ⟨11,7,6⟩ .yes ⟨4,2⟩ ⟨5,1⟩}).isSome = true ∧
    run false (x false) {file false with
      deed:=.surety {paper with effectiveFrom:=5} .inKind} = none ∧
    run false (x false) {file false with
      deed:=.surety {paper with activeOn:=fun n => n != 4} .inKind} = none ∧
    run false (x false) {file false with
      deed:=.surety {paper with activeOn:=fun n => n != 5} .inKind} = none ∧
    limited false {divisible:=true,lawKeepsSecurity:=true} = none ∧
    limited true {divisible:=true,agreementKeepsSecurity:=true} = none ∧
    run true (x true) (file true) {debt with terms:={debt.terms with security:=some 7}} = none := by
  repeat' first | apply And.intro | rfl



def oldMoney (p : Bool) (n : Nat) (who := 6) (b := (claim 83).b) (e := pay n) :=
  let f := if p then Funding.pledger b who else Funding.surety b who
  (change (claim 83) (event (.expense f e)) m.date true).map fun s =>
    (s.acquired.b.creditor,s.acquired.b.debtor,s.acquired.b.units,s.prior.b.units,s.atDate)

theorem providers (p : Bool) :
    oldMoney p 82 = some (6,2,82,1,m.date) ∧ oldMoney p 83 = some (6,2,83,0,m.date) ∧
    oldMoney p 84 = some (6,2,83,0,m.date) ∧ oldMoney p 0 = none ∧ oldMoney p 83 2 = none ∧
    oldMoney p 83 6 {(claim 83).b with source:=34} = none ∧
    oldMoney p 83 6 (claim 83).b {pay 83 with delivery:={(pay 83).delivery with time:=⟨5,2⟩}} =
      none ∧
    assess .money (cash p) (claim 83) 0 (asAct (lot p 55 84 5) (.money 1)) cut = none ∧
    (assess .money (cash p) (claim 83) 0 (paid p) cut).isSome = true := by
  cases p <;> repeat' first | apply And.intro | rfl

end Dogma.SecurityInKind.Tests
