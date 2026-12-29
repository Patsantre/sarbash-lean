import Dogma.SecuritiesPerformanceRepro
import Dogma.SecuritiesPerformanceBooks
import Dogma.SecurityInKindMoney

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

namespace Dogma.SecuritiesPerformance.Tests
open Cession SecurityInKind Goods34

def stock : Holding := ⟨72,.yes,⟨401,66⟩,⟨402,33⟩,⟨6,0⟩,13,.yes,.yes⟩
def dossier (p : Bool) (cap := 13) : Case :=
  ⟨mode p, doc p shares cap, claimOf shares 13, ⟨1,0⟩, some ⟨5,2⟩,
   ⟨31,29,⟨2,0⟩,⟨(claimOf shares 13).b,66,if p then .pledger else .surety,
     .contract .yes,cap,⟨.yes,.yes⟩,[],.yes⟩⟩,stock,[]⟩

def lot (p : Bool) (n : Nat) (id := 81) (day := 7) : Lot :=
  ⟨act p shares n id day,
   ⟨id+100,29,⟨day,1⟩,⟨id,72,.pay 15,⟨401,66⟩,⟨402,33⟩,n,.yes,.yes⟩⟩⟩

def trial (f : Case) (us : List Lot) (t := cut) :=
  evaluate ⟨t,[.securities f us],[]⟩



def wanted (p : Bool) (o : Object) (n left free : Nat) : Award :=
  ⟨.expense (if p then .pledger (claimOf o 13).b 66 else .surety (claimOf o 13).b 66)
     ⟨31,⟨81,29,⟨7,2⟩,⟨15,66,33,o,n⟩⟩,n⟩,
   ⟨claimOf o left,claimOf o n 66,31,⟨7,2⟩⟩,free⟩

def result (p : Bool) (o : Object) (n left free : Nat) : List Book :=
  [⟨claimOf o left,free,[wanted p o n left free]⟩]

theorem thirteen (p : Bool) :
    whole p shares = none ∧
    trial (dossier p) [lot p 13] = some (result p shares 13 0 0) ∧
    trial (dossier p 6) [lot p 4] = some (result p shares 4 9 2) := by
  cases p <;> repeat' first | apply And.intro | rfl

theorem bothWays (p : Bool) (bs : List Book) :
    Answer cut [] [.securities (dossier p) [lot p 13]] bs ↔
      bs = result p shares 13 0 0 := by
  have e := evaluate_iff ⟨cut,[.securities (dossier p) [lot p 13]],[]⟩ bs
  rw [←show trial (dossier p) [lot p 13] = some bs ↔ _ from e,
      (thirteen p).2.1, Option.some.injEq]
  exact eq_comm

def moneyCover (p : Bool) : Cover :=
  {doc p cash with deed:=if p then pledge else .surety {instrument with totalPaymentLimit:=some 6} .ordinary}

def old (p : Bool) (o : Object) (v : Reading) (c : Cover) :=
  evaluate ⟨cut,[.standard v c (claimOf o 13) [act p o 4]],[]⟩

theorem oldCases (p : Bool) :
    old p boxes (mode p) (doc p boxes) = some (result p boxes 4 9 2) ∧
    old p cash .money (moneyCover p) = some (result p cash 4 9 2) ∧
    old p shares (mode p) (doc p shares) = none ∧
    old p shares .money (moneyCover p) = none := by
  cases p <;> repeat' first | apply And.intro | rfl

def withGrant (f : Case) (g : Grant) : Case := {f with grant:={f.grant with what:=g}}
def withOrigin (f : Case) (o : Origin) : Case := withGrant f {f.grant.what with origin:=o}
def withDeed (f : Case) (d : Deed) : Case := {f with cover:={f.cover with deed:=d}}
def statutory (p : Bool) : Case :=
  let f := withOrigin (dossier p) (.law .yes .yes)
  if p then f else
    {withDeed f (.surety {instrument with formation:=.byLaw true} .ordinary) with view:=.direct}

def directLot (p : Bool) : Lot :=
  let u := lot p 13
  {u with act:={u.act with purpose:={u.act.purpose with special:=.yes}}}

theorem sources (p : Bool) :
    let f := statutory p
    let u := directLot p
    trial f [u] = some (result p shares 13 0 0) ∧
    trial (withOrigin f (.law .yes .unknown)) [u] = none ∧
    trial (withOrigin f (.law .no .yes)) [u] = none ∧
    trial (withOrigin (dossier p) (.contract .conflict)) [lot p 13] = none ∧
    trial {f with grant:={f.grant with uid:=32}} [u] = none ∧
    trial {f with defaultAt:=none} [u] = none ∧
    trial {f with grant:={f.grant with time:=⟨7,2⟩}} [u] = none ∧
    trial f [{u with act:={u.act with purpose:={u.act.purpose with special:=.unknown}}}] = none ∧
    trial (withGrant f {f.grant.what with ordinaryRules:=.unknown}) [u] = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

def excluded (g : Grant) (e : Evidence) :=
  {g with exceptions:=[⟨31,.contract 66 22,.title,true,e⟩]}

theorem promise :
    let f := dossier false
    let g := f.grant.what
    let u := lot false 13
    trial (withDeed f (.surety {instrument with formation:=.oralAgreement} .inKind)) [u] = none ∧
    trial (withDeed f (.surety {instrument with formation:=.writtenOfferAccepted} .inKind))
      [u] = some (result false shares 13 0 0) ∧
    trial (withOrigin f (.law .yes .yes)) [u] = none ∧
    trial (withDeed f (.surety instrument .ordinary)) [u] = none ∧
    trial (statutory false) [u] = none ∧
    trial (withGrant f {g with natural:=⟨.unknown,.yes⟩}) [u] = none ∧
    trial (withGrant f {g with natural:=⟨.yes,.no⟩}) [u] = none ∧
    trial (withGrant f (excluded g .yes)) [u] = none ∧
    trial (withGrant f (excluded g .unknown)) [u] = none ∧
    trial (withGrant f (excluded g .no)) [u] = some (result false shares 13 0 0) ∧
    trial (withDeed f (.surety {instrument with totalPaymentLimit:=some 13} .inKind)) [u] = none ∧
    trial (withDeed (dossier true) (.lien ⟨31,15,66⟩ .yes ⟨2,0⟩ ⟨7,1⟩)) [lot true 13] = none := by
  dsimp only
  repeat' first | apply And.intro | rfl

def setRecord (u : Lot) (w : Posting) : Lot := {u with record:={u.record with what:=w}}

def check (f : Case) (u : Lot) := firstChecks cut f u

theorem separateChecks (p : Bool) :
    let f := dossier p
    let u := lot p 13
    let w := u.record.what
    let yes : Checks := ⟨true,true,true,true,true,true⟩
    check f u = yes ∧
    check (withOrigin f (.contract .no)) u = {yes with source:=false} ∧
    check (withGrant f {f.grant.what with provider:=77}) u = {yes with persons:=false} ∧
    check {f with stock:={stock with ownership:=.unknown}} u = {yes with holding:=false} ∧
    check f (setRecord u {w with finalEntry:=.no}) = {yes with registered:=false} ∧
    check f {u with act:={u.act with stage:=.handed}} = {yes with accepted:=false} ∧
    check {f with stock:={stock with available:=12}} u = {yes with capacity:=false} := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl




def substitute (p : Bool) (who : Person) :=
  let f := dossier p
  let d := if p then pledge who else Deed.surety {instrument with surety:=who} .inKind
  let w := {stock.debit with holder:=who}
  let h := withGrant (withDeed f d) {f.grant.what with provider:=who}
  let u := lot p 13
  let x := u.act
  let y := {x with move:={x.move with next:=who}
                   raw:={x.raw with delivery:={x.raw.delivery with
                      what:={x.raw.delivery.what with giver:=who}}}}
  trial {h with stock:={stock with debit:=w}}
    [{setRecord u {u.record.what with debit:=w} with act:=y}]

theorem people (p : Bool) :
    let f := dossier p
    let u := lot p 13
    let x := u.act
    (substitute p 77).isSome = true ∧ substitute p 22 = none ∧ substitute p 33 = none ∧
    trial (withGrant f {f.grant.what with role:=if p then .surety else .pledger}) [u] = none ∧
    trial (withGrant f {f.grant.what with debt:={f.original.b with source:=25}}) [u] = none ∧
    trial (withGrant f {f.grant.what with debt:={f.original.b with deal:=30}}) [u] = none ∧
    trial f [{u with act:={x with purpose:={x.purpose with role:=.realization}}}] = none ∧
    trial f [{u with act:={x with purpose:={x.purpose with debtor:=66}}}] = none ∧
    trial f [{u with act:={x with triggered:=.conflict}}] = none ∧
    trial f [{u with act:={x with known:=none}}] = none ∧
    trial f [u] ⟨7,2⟩ = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

def retag (p : Bool) (k : Key) :=
  let f := dossier p
  let o := Object.right k
  let g := withGrant f {f.grant.what with debt:=(claimOf o 13).b}
  let u := lot p 13
  trial {g with original:=claimOf o 13,cover:=doc p o 13,stock:={stock with issue:=k}}
    [{setRecord u {u.record.what with issue:=k} with act:=act p o 13}]



def assignment : Event :=
  ⟨⟨90,29,15,22,33,66,⟨7,2⟩⟩,.agreement ⟨33,66,true,true,13⟩,some cut⟩

theorem twoRights (p : Bool) :
    let f := dossier p
    let u := lot p 13
    let w := u.record.what
    change f.original assignment cut true =
      some ⟨claimOf shares 0,claimOf shares 13 66,90,⟨7,2⟩⟩ ∧
    trial f [setRecord u {w with purpose:=.cede 15}] = none ∧
    trial f [setRecord u {w with purpose:=.pay 72}] = none ∧
    trial f [setRecord u {w with purpose:=.unresolved}] = none ∧
    trial f [setRecord u {w with issue:=73}] = none ∧
    retag p 15 = none ∧ (retag p 73).isSome = true ∧
    trial f [u] = some (result p shares 13 0 0) := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

theorem delivery (p : Bool) :
    let f := dossier p
    let u := lot p 13
    let w := u.record.what
    let x := u.act
    trial {f with stock:={stock with bookEntrySecurity:=.unknown}} [u] = none ∧
    trial {f with stock:={stock with ownership:=.no}} [u] = none ∧
    trial {f with stock:={stock with disposal:=.conflict}} [u] = none ∧
    trial {f with stock:={stock with asOf:=⟨7,2⟩}} [u] = none ∧
    trial f [setRecord u {w with credit:=⟨402,77⟩}] = none ∧
    trial f [setRecord u {w with credit:=⟨403,33⟩}] = none ∧
    trial f [setRecord u {w with debit:=w.credit,credit:=w.debit}] = none ∧
    trial f [setRecord u {w with finalEntry:=.unknown}] = none ∧
    trial f [setRecord u {w with effective:=.no}] = none ∧
    trial f [setRecord u {w with forEvent:=80}] = none ∧
    trial f [{u with record:={u.record with time:=⟨7,3⟩}}] = none ∧
    trial f [{u with act:={x with stage:=.offered}}] = none ∧
    trial f [{u with act:={x with stage:=.handed}}] = none ∧
    trial f [{u with act:={x with stage:=.accepted (proofOfReceipt 81 7 .unknown) 13}}] = none ∧
    trial f [{u with act:={x with conforming:=.no}}] = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

def earlier (uid n : Nat) : Item Delivery := ⟨uid,29,⟨4,1⟩,⟨15,22,33,shares,n⟩⟩
def after (p : Bool) (uid n : Nat) := {dossier p with prior:=[earlier uid n]}

def restrict (f : Case) (l : Replacement.Limits) := {f with cover:={f.cover with limits:=l}}

theorem boundaries (p : Bool) :
    let f := dossier p
    let u := lot p 4
    let x := u.act
    trial (after p 80 9) [u] = some (result p shares 4 0 9) ∧
    trial (after p 80 9) [lot p 5] = none ∧
    trial (after p 80 13) [lot p 1] = none ∧
    trial (after p 80 14) [lot p 1] = none ∧
    trial f [lot p 0] = none ∧ trial (dossier p 3) [u] = none ∧
    trial {f with stock:={stock with available:=3}} [u] = none ∧
    trial (restrict f {}) [u] = none ∧
    trial (restrict f {}) [lot p 13] = some (result p shares 13 0 0) ∧
    trial (restrict f {divisible:=true,greaterBurden:=true}) [u] = none ∧
    trial f [setRecord u {u.record.what with units:=5}] = none ∧
    trial f [{u with act:={x with raw:={x.raw with attributed:=3}}}] = none ∧
    trial f [{u with act:={x with stage:=.accepted (proofOfReceipt 81 7) 3}}] = none ∧
    trial f [{u with act:={x with stage:=.accepted (proofOfReceipt 81 7) 5}}] = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl


def endDate : Moment := ⟨9,3⟩
def summary (bs : List Book) :=
  bs.map fun b => (b.balance.b.units,b.room,b.awards.map fun z =>
    (z.share.acquired.b.creditor,z.share.acquired.b.units,z.share.atDate))

def repeatAct (p : Bool) : Lot :=
  let u := lot p 2 81 8
  {u with record:={u.record with uid:=183}
          act:={u.act with stage:=.accepted {proofOfReceipt 81 8 with uid:=84} 2}}

theorem seriesAttack (p : Bool) :
    let f := dossier p 6
    let a := lot p 4
    let b := lot p 2 83 8
    let c := repeatAct p
    (trial f [a,b] endDate).map summary =
      some [(7,0,[(66,4,⟨7,2⟩),(66,2,⟨8,2⟩)])] ∧
    (trial f [c] endDate).isSome = true ∧
    trial f [a,c] endDate = none ∧
    trial f [a,{b with record:={b.record with uid:=181}}] endDate = none ∧
    trial f [a,{b with record:={b.record with uid:=82}}] endDate = none ∧
    trial f [a,{b with act:={b.act with stage:=.accepted {proofOfReceipt 83 8 with uid:=181} 2}}]
      endDate = none ∧
    trial f [{a with record:={a.record with uid:=81}}] = none ∧
    trial f [b,a] endDate = none ∧
    trial f [a,b,lot p 1 85 9] endDate = none ∧
    trial f [a,lot p 3 83 8] endDate = none ∧
    trial {f with stock:={stock with available:=5}} [a,b] endDate = none ∧
    trial (after p 81 9) [a] = none ∧
    trial (after p 82 9) [a] = none ∧
    trial (after p 181 9) [a] = none ∧
    trial (after p 80 8) [a,b] endDate = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl



def other (id : Key) : Request :=
  let r := claimOf boxes 13
  let debt := {r.b with key:=19,deal:=39,source:=34}
  let d := Deed.lien ⟨41,19,66⟩ .yes ⟨2,0⟩ ⟨9,3⟩
  let x : Act := ⟨⟨41,39,19,22,33,66,⟨7,2⟩⟩,
    ⟨41,⟨id,39,⟨7,1⟩,⟨19,66,33,boxes,4⟩⟩,4⟩,⟨6,1⟩,
    .accepted ⟨id+1,39,⟨7,2⟩,⟨33,19,id,.yes⟩⟩ 4,
    ⟨id,41,22,.pledger,.yes⟩,.yes,.yes,some cut⟩
  .standard .direct ⟨d,debt,boxes,6,{divisible:=true}⟩ {r with b:=debt} [x]

theorem sharedNumbers (p : Bool) :
    let q := Request.securities (dossier p 6) [lot p 4]
    (evaluate ⟨cut,[q,other 85],[]⟩).map summary =
      some [(9,2,[(66,4,⟨7,2⟩)]),(9,2,[(66,4,⟨7,2⟩)])] ∧
    (evaluate ⟨cut,[other 181],[]⟩).isSome = true ∧
    evaluate ⟨cut,[q,other 181],[]⟩ = none ∧
    evaluate ⟨cut,[other 181,q],[]⟩ = none ∧
    evaluate ⟨cut,[q,other 80],[]⟩ = none ∧
    evaluate ⟨cut,[q,other 82],[]⟩ = none ∧
    evaluate ⟨cut,[q],[81]⟩ = none ∧
    evaluate ⟨cut,[q],[181]⟩ = none ∧
    evaluate ⟨cut,[q],[84]⟩ = some (result p shares 4 9 2) := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl



def secondAccount (account : Key) : Request :=
  let f := dossier true
  let d := {f.original.b with key:=16,deal:=30,source:=25}
  let w := {stock.debit with account}
  let proof := {f.grant.what with debt:=d}
  let g := {f with original:={f.original with b:=d}
                   cover:={f.cover with secured:=d,deed:=.lien ⟨32,16,66⟩ .yes ⟨2,0⟩ ⟨9,3⟩}
                   grant:=⟨32,30,⟨2,0⟩,proof⟩
                   stock:={stock with debit:=w}}
  let x : Act := ⟨⟨32,30,16,22,33,66,⟨7,2⟩⟩,
    ⟨32,⟨91,30,⟨7,1⟩,⟨16,66,33,shares,13⟩⟩,13⟩,⟨6,1⟩,
    .accepted ⟨92,30,⟨7,2⟩,⟨33,16,91,.yes⟩⟩ 13,
    ⟨91,32,22,.pledger,.yes⟩,.yes,.yes,some cut⟩
  .securities g [⟨x,⟨191,30,⟨7,1⟩,⟨91,72,.pay 16,w,stock.credit,13,.yes,.yes⟩⟩⟩]

theorem freshActsSameStock :
    let q := Request.securities (dossier false) [lot false 13]
    (evaluate ⟨cut,[secondAccount 401],[]⟩).isSome = true ∧
    evaluate ⟨cut,[q,secondAccount 401],[]⟩ = none ∧
    (evaluate ⟨cut,[q,secondAccount 403],[]⟩).isSome = true := by
  dsimp only
  repeat' first | apply And.intro | rfl



theorem oldGap {f t r n u z} (h : step f t r n u = some z) (v : Reading) :
    assess v f.cover r n u.act t = none ∧ change r (entry f.cover u.act) t true = none := by
  have obj := ((step_iff ..).mp h).1.2.2.1.1
  refine ⟨Goods34.excludedRight _ _ _ _ _ _ _ obj,?_⟩
  cases g : change r (entry f.cover u.act) t true with
  | none => rfl
  | some s =>
    obtain ⟨_,⟨_,money⟩,_⟩ := (legacy_iff ..).mp g
    simp [obj] at money

theorem initialVolume (p : Bool) :
    let ok : Checks := ⟨true,true,true,true,true,true⟩
    let u := lot p 4
    check (after p 80 9) u = ok ∧
    check (after p 80 10) u = {ok with capacity:=false} ∧
    check (after p 81 9) u = ok ∧ trial (after p 81 9) [u] = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

end Dogma.SecuritiesPerformance.Tests
