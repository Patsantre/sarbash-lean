import Dogma.AssumedThirdSurety
import Dogma.AssumedThirdPledge
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 27000
namespace Dogma.Assumption.Protection.Backup.Tests
open Obligations.DebtAssumption
open Protection.Tests (collateral)
open Personal.NewParty
open Life.Surety
open Defence (Time)
def debt (paid : Nat) (deny : Option Time) : Defence.File :=
  let f := Defence.Tests.file .release
  let m := deny.toList.map fun t =>
    Message.mk f.agreement.ref .declineRelease 6 1 t (.received t) t
  {f with facts:={f.facts with messages:=m},
          journal:=if paid=0 then [] else [⟨21,38,⟨3,0⟩,.external ⟨7,1,8,paid,.principal⟩⟩]}

def third (c : Security) (paid:=0) (deny : Option Time:=none) (cut:=9) : File :=
  ⟨debt paid deny,c,⟨cut,0⟩,⟨10,0⟩⟩
def personal : Security :=
  let b := collateral false
  {b with asset:=none,instrument:={b.instrument with method:=.surety}}
def agreed (ds:=some [7]) (provider:=10) (onDay:=1) (known:=1) (byK:=true) : Grant :=
  ⟨9,personal.ref,provider,1,ds,⟨onDay,0⟩,⟨known,0⟩,byK⟩
def recorded (xs : List Grant) :=
  {personal with permissions:=xs,suretyNotice:=some ⟨3,5,by decide⟩}
def announced : Exact.Course := ⟨⟨9,91,10,7,3,4,2⟩,⟨2,0⟩,1,2⟩
def msg (day pos : Nat) (explicit:=true) (ds:=some [7]) : Exact.Answer :=
  ⟨⟨9,91,10,explicit,ds,day⟩,pos⟩
def linked (joined:=true) : Exact.Before :=
  ⟨⟨some [8],some [7,8],joined,9,91,10,1⟩,2⟩
def papers (rs : List Exact.Answer) (qs : List Exact.Before:=[]) : Papers :=
  ⟨personal.ref,announced,qs,rs,.yes⟩
def take (p : Papers) (m:=Membership.fixed) (v:=Clock.dispatch) (u:=OldReading.byPerson)
    (x:=third personal) := surety m v u x p

def yes (n:=70) : Option Backup.Answer := some ⟨some false,some true,some n⟩
def no : Option Backup.Answer := some ⟨some false,some false,some 0⟩
def before : Option Backup.Answer := some ⟨some true,some false,some 70⟩
def both (n:=70) : Option Backup.Answer := some ⟨some true,some true,some n⟩
def waiting : Option Backup.Answer := some ⟨some false,none,none⟩

theorem group :
    take (papers [] [linked])=no ∧ take (papers [] [linked]) .moving=yes ∧
    take (papers [] [linked false]) .moving=no ∧ take (papers [msg 4 3])=yes ∧
    take (papers [msg 4 2])=no ∧ take (papers [msg 5 0])=yes ∧
    take (papers [msg 5 0 false])=no ∧ take (papers [msg 5 0 true none])=no ∧
    take (papers [msg 5 0 true (some [8])])=no ∧
    take (papers [msg 6 0])=no ∧ take (papers [msg 6 0]) .fixed .receipt=yes ∧
    take {papers [msg 5 0] with ref:={personal.ref with version:=5}}=none ∧
    take {papers [] with complete:=.unknown}=none ∧
    take (papers []) .fixed .dispatch .byPerson (third personal 0 none 5)=waiting ∧
    take (papers []) .fixed .dispatch .byPerson (third (recorded [agreed]))=none := by
  repeat' first | apply And.intro | rfl

def answer (d : Option Time) (v : OldReading) (rs : List Exact.Answer:=[])
    (u:=LateRefusal.unresolved) (n:=0) :=
  take (papers rs) .fixed .dispatch v (third {personal with lateRefusal:=u} n d)
def early : Option Time := some ⟨2,0⟩
def late : Option Time := some ⟨4,1⟩
def returned (rs : List Grant) (paid:=0) (deny : Option Time:=none) (u:=LateRefusal.unresolved) :=
  original (third {recorded rs with lateRefusal:=u} paid deny)

theorem one :
    answer none .byPerson=no ∧ answer none .whole=no ∧
    point (third personal)=some ⟨⟨2,0⟩,false,false,100,70⟩ ∧
    answer none .byPerson [msg 5 0] .unresolved 40=yes 60 ∧
    point (third personal 40)=some ⟨⟨2,0⟩,false,false,60,60⟩ ∧
    answer early .byPerson=before ∧ answer early .whole=no ∧
    answer early .whole [msg 5 0]=both ∧ answer early .byPerson [msg 5 0] .unresolved 40=both 60 ∧
    answer late .byPerson=none ∧ answer late .byPerson [] .priorReleaseEffective=no ∧
    answer late .byPerson [] .noInterruption=before ∧
    returned []=.ok ⟨.ended,10,0⟩ ∧
    returned [agreed] 40=.ok ⟨.incoming,10,60⟩ ∧
    returned [] 0 early=.ok ⟨.original,10,70⟩ ∧
    returned [agreed] 40 early=.ok ⟨.both,10,60⟩ ∧
    returned [] 0 late=.error .qualification ∧
    returned [] 0 late .noInterruption=.ok ⟨.original,10,70⟩ ∧
    returned [] 0 late .priorReleaseEffective=.ok ⟨.ended,10,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Protection.Backup.Tests
