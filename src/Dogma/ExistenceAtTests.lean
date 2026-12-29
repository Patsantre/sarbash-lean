import Dogma.ExistenceAtBridge
import Dogma.CessionPresenceTests

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
namespace Dogma.Cession.ExistenceAt.Tests
open Prospect
open Prospect.Live.Tests (agreed old sale pay endDay)
open Mail.Trials (changeOf)

def at7 : Moment := ⟨7,2⟩
def after7 : Moment := ⟨7,3⟩
def before7 : Moment := ⟨7,1⟩
def q := query agreed old at7 endDay
def empty : Book := direct old endDay []
def w : AuthorityThen.Window := {since := at7, last := some after7}



def grant (a : Query) (periods : List AuthorityThen.Window := [w]) : Grant :=
  let r := named a old
  let m := move a.terms old a.point
  let offer : Holder.Exchange :=
    ⟨⟨10,22,22,.agreement,m.old,m.next,.doAct,.right 7,100⟩,
     ⟨11,22,22,.agreement,m.next,m.old,.doAct,.money 1,60⟩⟩
  ⟨⟨m,1,r,offer⟩,⟨r,a.terms.seller,periods,endDay,endDay,true⟩⟩

def g := grant q
def result (a : Query) (b : Book) (v : Grant) :=
  match transfer a b v with
  | .sent z => some (z.current.b.creditor,z.current.b.units,z.current.b.source)
  | _ => none

def withBirth (pos : Nat) := {empty with births := [sale ⟨7,pos⟩]}
def daily (born : Moment) (n := 100) : Warranty.Inventory :=
  ⟨at7.day,.existing,endDay.day,some born.day,100,n⟩

theorem clock :
    Warranty.inspectOn .enumerated (daily at7) 11 = .fits ∧
    Warranty.inspectOn .enumerated (daily after7) 11 = .fits ∧
    result q (withBirth 1) g = some (6,100,21) ∧
    result q (withBirth 2) g = some (6,100,21) ∧
    observe q (withBirth 3) = some .unborn ∧
    transfer q (withBirth 3) g = .absent ∧
    condition q (withBirth 3) 100 = .absent := by
  repeat' first | apply And.intro | rfl



theorem lostClock :
    ¬ ∃ recover : Warranty.Inventory → Option Nat, ∀ p : Nat,
      recover (daily ⟨7,p⟩) = amount q (withBirth p) := by
  rintro ⟨recover,h⟩
  have wrong : some 100 = (some 0 : Option Nat) := (h 2).symm.trans (h 3)
  cases wrong

def later := {q with point := after7}
def wait := {later with terms := {agreed with waitUntil := some after7}}
def second := {q with terms := {agreed with agreed := ⟨6,1⟩,waitUntil := some at7}}
def bornLater : Book := withBirth 3

theorem futureRight :
    observe (signing later) bornLater = some .unborn ∧
    result later bornLater (grant later) = some (6,100,21) ∧
    transfer later bornLater g = .unknown ∧
    transfer later (withBirth 2) (grant later) = .outside at7 ∧
    result wait (withBirth 2) (grant wait) = some (6,100,21) ∧
    result second (withBirth 1) (grant second) = some (6,100,21) ∧
    transfer {q with terms := {agreed with special := .unspecified}} empty g = .unknown ∧
    transfer {q with terms := {agreed with special := .overrideAt after7}} empty g =
      .outside after7 := by
  repeat' first | apply And.intro | rfl

def paid (pos n : Nat) := direct old endDay [pay 7 pos n]
def atBalance (pos n : Nat) :=
  (condition q (paid pos n) 80, result q (paid pos n) g)

theorem lastUnit :
    atBalance 1 99 = (.short 79,some (6,1,21)) ∧
    atBalance 1 100 = (.absent,none) ∧
    atBalance 1 101 = (.absent,none) ∧
    atBalance 2 100 = (.evidence,none) ∧
    atBalance 3 100 = (.fits,some (6,100,21)) ∧
    atBalance 1 20 = (.fits,some (6,80,21)) ∧
    atBalance 1 21 = (.short 1,some (6,79,21)) ∧
    Warranty.inspectOn .enumerated (daily old.born 0) 11 = .short 100 ∧
    condition q (paid 1 100) 100 = .absent ∧ condition q (paid 1 100) 0 = .absent := by
  repeat' first | apply And.intro | rfl

def debited (n : Nat) := {withBirth 1 with journal := [(21,cash (pay 7 2 n))]}
def delayed := {wait with terms := {wait.terms with agreed := ⟨6,1⟩}}

theorem futureBalance :
    observe (signing delayed) (debited 99) = some .unborn ∧
    result delayed (debited 99) (grant delayed) = some (6,1,21) ∧
    transfer delayed (debited 100) (grant delayed) = .absent ∧
    transfer delayed (debited 99) (grant delayed []) = .denied ∧
    transfer delayed (debited 99) (grant delayed [{w with withdrawn := some after7}]) =
      .denied := by
  repeat' first | apply And.intro | rfl

def wire (source deal key : Nat) : Row :=
  (source,⟨18,deal,before7,.pay ⟨key,2,3,.money 1,100⟩⟩)
def tryWire (src deal key : Nat) :=
  result q {empty with journal := [wire src deal key]} g

theorem separation :
    tryWire 21 17 7 = none ∧ tryWire 22 17 7 = some (6,100,21) ∧
    tryWire 21 18 7 = some (6,100,21) ∧ tryWire 21 17 8 = some (6,100,21) ∧
    result q {paid 1 99 with journal := wire 22 17 7 :: (paid 1 99).journal} g =
      some (6,1,21) ∧
    transfer q {empty with births := [old,old]} g = .unknown ∧
    transfer q {empty with births := [old,sale after7]} g = transfer q empty g := by
  repeat' first | apply And.intro | rfl

def stop (d : Moment) (target := q.target) := {empty with ends := [(target,d)]}
def other := {q.target with source := 22}
def gone (d : Moment) (src := 21) :=
  {empty with journal := [(src,changeOf ⟨55,17,7,2,3,8,d⟩)]}
def byEight := {q with terms := {q.terms with seller := 8}}

theorem endOrHolder :
    observe q (stop before7) = some (.ended before7) ∧
    transfer q (stop at7) g = .absent ∧
    result q (stop after7) g = some (6,100,21) ∧
    result q (stop before7 other) g = some (6,100,21) ∧
    amount q (gone before7) = some 100 ∧
    transfer q (gone before7) g = .holder 8 ∧
    result byEight (gone before7) (grant byEight) = some (6,100,21) ∧
    result q (gone after7) g = some (6,100,21) ∧
    result q (gone before7 22) g = some (6,100,21) ∧
    transfer q (gone at7) g = .unknown := by
  repeat' first | apply And.intro | rfl

def wrongRight := {old.right with b := {old.right.b with source := 22}}
def powerAt (ws : List AuthorityThen.Window) := transfer q empty (grant q ws)

theorem authority :
    powerAt [] = .denied ∧ powerAt [{w with since := after7}] = .denied ∧
    powerAt [{w with last := some at7}] = transfer q empty g ∧
    powerAt [{w with withdrawn := some at7}] = .denied ∧
    powerAt [{w with withdrawn := some after7}] = transfer q empty g ∧
    transfer q empty {g with roll := {g.roll with who := 8}} = .unknown ∧
    transfer q empty {g with roll := {g.roll with right := wrongRight}} = .unknown ∧
    transfer q empty {g with roll := {g.roll with closed := before7}} = .unknown ∧
    transfer q empty {g with roll := {g.roll with complete := false}} = .unknown ∧
    transfer q empty {g with roll := {g.roll with known := ⟨11,1⟩}} = .unknown := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    transfer q {empty with closed := none} g = .unknown ∧
    transfer q {empty with closed := some (q.target,before7)} g = .unknown ∧
    transfer q {empty with closed := some (other,endDay)} g = .unknown ∧
    condition q {empty with closed := none} 80 = .evidence ∧
    transfer q {empty with births := []} g = .absent ∧
    transfer q {paid 1 99 with births := []} g = .unknown ∧
    transfer q {paid 1 99 with ends := [(q.target,before7)]} g = .unknown ∧
    transfer q {empty with journal := [(21,changeOf ⟨55,17,7,2,3,8,before7⟩ 40)]} g = .unknown ∧
    transfer q {empty with journal := [wire 21 17 7,wire 21 17 7]} g = .unknown ∧
    transfer q {paid 1 100 with closed := none} g = .unknown ∧
    transfer q (paid 2 100) g = .unknown := by
  repeat' first | apply And.intro | rfl

def beforeChange := {gone ⟨6,1⟩ with journal :=
    (gone ⟨6,1⟩).journal ++ [(21,Mail.Trials.payAt 56 8 99 7 1)]}

theorem linked :
    amount q beforeChange = some 1 ∧ transfer q beforeChange g = .holder 8 ∧
    result byEight beforeChange (grant byEight) = some (6,1,21) ∧
    result q {empty with journal := [(21,changeOf ⟨55,17,7,9,3,8,before7⟩)]} g =
      some (6,100,21) ∧
    result q {empty with births := [old,{old with right := wrongRight}]} g = some (6,100,21) ∧
    transfer {q with target := other} (direct {old with right := wrongRight} endDay []) g =
      .unknown ∧
    transfer q {empty with journal := [(21,Mail.Trials.payAt 13 3 99 7 2)]} g =
      .unknown ∧
    result q {empty with journal := [(21,⟨13,17,at7,.pay ⟨7,9,3,.money 1,99⟩⟩)]} g =
      some (6,100,21) := by
  repeat' first | apply And.intro | rfl

theorem realized :
    ∃ x s z, Ready delayed (debited 99) (grant delayed) x s ∧ Active delayed (grant delayed) ∧
      delayed.terms.agreed.earlier x.born = true ∧
      observe (signing delayed) (debited 99) = some .unborn ∧
      transfer delayed (debited 99) (grant delayed) = .sent z ∧ z.current.b.units = 1 := by
  let m := move delayed.terms (sale before7) after7
  let s := Mail.consume empty.box (Mail.beginAt old.right) (pay 7 2 99)
  let z := TermsAt.successor s m
  have yes : transfer delayed (debited 99) (grant delayed) = .sent z := rfl
  obtain ⟨x,u,h,w,_⟩ := (sent_iff ..).mp yes
  have born := h.1.1.1.2.1
  have eq : x = sale before7 := (List.cons.inj
    ((show births delayed (debited 99) = [sale before7] from rfl).symm.trans born)).1.symm
  subst x
  exact ⟨_,_,z,h,w,rfl,futureBalance.1,yes,rfl⟩

theorem guarantee :
    Warranty.inspectOn .enumerated ⟨7,.future 10,11,some 7,100,100⟩ 7 = .excepted ∧
    Warranty.inspectOn .explanation ⟨7,.future 10,11,some 7,100,100⟩ 7 = .pending ∧
    transfer q bornLater g = .absent ∧
    result later bornLater (grant later) = some (6,100,21) ∧
    condition q (paid 1 99) 1 = .fits ∧
    condition q (paid 1 99) 2 = .short 1 := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.ExistenceAt.Tests
