import Dogma.FutureIdentityFactory
import Dogma.FutureLiveTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 5000
namespace Dogma.Cession.Prospect.Individual.Tests
open Named.General.Sums
open Prospect.Trials (injury ex now wait8)
open Factory (Contract bill)
open Named.General.Sums.Tests (file other paid coin also face net live agreed twoDebits)

def atPos (i : Nat) : Moment := ⟨11,i⟩
def a := {wait8 with agreed:=atPos 8,waitUntil:=some (atPos 10)}
def textOnly : Description := {seller:=3}
def car := {Factory.Tests.car 63 with time:=atPos 6}
def nextCar (i : Nat) : Contract :=
  {Factory.Tests.other with time:=atPos i,what:={Factory.Tests.other.what with price:=63}}
def registry (i) := [car,nextCar i]
def w := sale .existing a textOnly (.range 63 63) (atPos 10)
def report (o : Option Outcome) := o.map fun u => (u.part.acquired.b.deal,u.part.acquired.b.units)
def f (i : Nat) := report (Factory.acquireIn .existing a textOnly (registry i) car
    (.range 63 63) .one (atPos 10) (atPos 11) true true)
def g (i : Nat) := report (run w (ledger (registry i) true) (bill car)
    (atPos 10) (atPos 11) true .money 63)
def output (b : Boundary) (m : Method) (z : Clause) (j : Book) (n:=63) :=
  (choose b m z j (atPos 10) (atPos 11) true n).map fun e =>
    (e.1.right.b.deal,e.2.acquired.date.pos,e.2.part.acquired.b.units,e.2.part.prior.b.units)
def compare (b : Boundary) (i : Nat) := output b .described w (ledger (registry i) true)

theorem edges :
    f 7 = none ∧ g 7 = none ∧ f 8 = none ∧ g 8 = some (17,63) ∧
    f 9 = some (17,63) ∧ g 9 = some (17,63) ∧
    compare .inclusive 7 = none ∧ compare .strict 7 = none ∧
    compare .inclusive 8 = none ∧ compare .strict 8 = some (17,10,63,0) ∧
    compare .inclusive 9 = some (17,10,63,0) ∧ compare .strict 9 = some (17,10,63,0) := by
  repeat' first | apply And.intro | rfl

def tie := ledger [nextCar 8] true
def tiedToFuture := {w with scope:=.future}
def specific := {w with wording:={w.wording with deal:=some 17}}

theorem target :
    output .inclusive .described w tie = some (18,10,63,0) ∧
    output .strict .described w tie = none ∧
    output .inclusive .described tiedToFuture tie = none ∧
    output .strict .described tiedToFuture tie = none ∧
    output .inclusive .described specific (ledger (registry 8) true) = some (17,10,63,0) ∧
    output .strict .described specific (ledger (registry 8) true) = some (17,10,63,0) ∧
    output .inclusive .described w (ledger [nextCar 8,car] true) = none ∧
    output .inclusive .described {w with scope:=.both} (ledger (registry 9) true) = none := by
  repeat' first | apply And.intro | rfl



def foreignPrice := {nextCar 7 with what:={(nextCar 7).what with currency:=2,price:=64}}
def foreignBook := [car,foreignPrice]

theorem currencyMatters :
    Factory.sameCurrency a .existing textOnly (.range 63 63) foreignBook (atPos 10) car = false ∧
    Factory.acquireIn .existing a textOnly foreignBook car (.range 63 63) .one
      (atPos 10) (atPos 11) true true = none ∧
    report (run w (ledger foreignBook true) (bill car) (atPos 10) (atPos 11) true .money 63)
      = some (17,63) := by
  repeat' first | apply And.intro | rfl

def bare := {live face with wording:=textOnly}
def band := {bare with wording:={textOnly with bands:=[(1,150)]}}
def earlier := earlierCash bare paid
def present (z : Clause) (j : Book) := Prospect.unique z.wording (catalog z j) (showAs z j injury)
def sole (j : Book) := output .strict .soleLive bare j
def got := some (17,8,51,0)

theorem emptyDescription :
    (catalog bare earlier).length = 1 ∧ (catalog bare paid).length = 1 ∧
    present bare earlier = true ∧ present bare paid = true ∧
    chosen bare earlier injury (atPos 11) = .indeterminate ∧
    chosen bare paid injury (atPos 11) = .indeterminate ∧
    finalists .strict bare paid = finalists .strict band paid ∧
    finalists .strict bare earlier = finalists .strict band (earlierCash band paid) ∧
    output .strict .described bare paid = none ∧ sole paid = got ∧
    output .strict .described band paid = got ∧
    output .strict .soleLive band paid = none ∧
    output .strict .soleLive {bare with circle:=.original} paid = none ∧
    output .strict .described {band with circle:=.original} paid = none ∧
    output .strict .described band (paid 62) = none ∧ sole (paid 62) = none ∧
    sole (paid 64) = got ∧ sole {paid with claims:=paid.claims.reverse} = got := by
  repeat' first | apply And.intro | rfl

def tieBook (i : Nat) := file [also 7 12,coin i 63] [other]
def swapped := file [also 8 12,coin 8 51] [other 51]
def sum51 := live (agreed 51 true)
def onSigning := {sum51 with wording:=textOnly}
def limits := {onSigning with wording:=band.wording}
def exactDay := file [ex 8 12]

theorem cuts :
    sole (tieBook 8) = none ∧ sole (tieBook 9) = none ∧
    posted bare (tieBook 8) (atPos 8) = true ∧
    finalists .strict bare (tieBook 8) = [injury] ∧
    (finalists .strict bare (earlierCash bare (tieBook 8))).length = 2 ∧
    finalists .strict sum51 (earlierCash sum51 swapped) = [other 51] ∧
    finalists .strict sum51 swapped = [injury] ∧
    identifies .strict .described sum51 swapped injury = false ∧
    identifies .strict .described sum51 swapped (other 51) = false ∧
    posted sum51 swapped (atPos 10) = false ∧
    output .strict .described sum51 swapped = none ∧
    output .strict .described sum51 exactDay = none ∧
    output .strict .described limits exactDay = some (17,10,51,0) ∧
    output .strict .soleLive onSigning exactDay = some (17,10,51,0) ∧
    output .strict .soleLive onSigning twoDebits 23 = some (17,10,23,16) := by
  repeat' first | apply And.intro | rfl

def atBirth := {bare with stage:=.birth,date:=atPos 6}
def later := file [ex 7 12] [{other with born:=atPos 7}]
def defaultTerm := {atBirth with terms:=now}
def wrongReceiver := {coin 6 63 with what:={(coin 6 63).what with recipient:=6}}
def incompatible := {coin 6 63 with what:={(coin 6 63).what with giver:=2}}

theorem separateDates :
    sole later = none ∧ output .strict .soleLive atBirth later = got ∧
    output .strict .soleLive defaultTerm later = some (17,6,63,0) ∧
    output .strict .soleLive {defaultTerm with terms:={now with special:=.unspecified}} later = none ∧
    output .strict .soleLive atBirth (file [ex 7 63]) = none ∧
    output .strict .soleLive atBirth (file [ex 8 12]) = none ∧
    output .strict .soleLive atBirth (file [ex 9 12]) = some (17,8,63,0) ∧
    output .strict .soleLive atBirth (file [ex 7 12]) 0 = none ∧
    output .strict .soleLive atBirth (file [ex 7 12]) 20 = some (17,8,20,31) := by
  repeat' first | apply And.intro | rfl

theorem integrity :
    sole {paid with complete:=false} = none ∧
    sole {paid with claims:=[injury,other,other]} = none ∧
    sole (file [wrongReceiver,also 7 12] [other]) = none ∧
    sole (file [incompatible,also 7 12] [other]) = none ∧
    sole (file [coin 6 63,{also 7 12 with uid:=(coin 6 63).uid}] [other]) = none ∧
    sole (file [also 7 12,coin 6 63] [other]) = none ∧
    output .strict .soleLive {bare with terms:={wait8 with buyer:=2}} paid = none ∧
    output .strict .soleLive {bare with wording:={seller:=4}} paid = none ∧
    output .strict .soleLive {bare with choice:=.each} paid = none ∧
    output .strict .soleLive {bare with terms:={wait8 with buyer:=9}} paid = got := by
  repeat' first | apply And.intro | rfl

def holders (dest : Person) :=
  (choose .strict .soleLive {bare with terms:={wait8 with buyer:=dest}} paid (atPos 10)
    (atPos 11) true 20).map fun e =>
    (e.2.atStart.party,e.2.acquired.party,e.2.part.acquired.b.creditor,e.2.part.acquired.b.debtor,
      e.2.part.prior.b.creditor,e.2.part.prior.b.units,e.2.part.acquired.b.units)

theorem changeOfCreditor :
    holders 6 = some (3,6,6,2,3,31,20) ∧ holders 9 = some (3,9,9,2,3,31,20) ∧
    holders 2 = none ∧ holders 3 = none ∧
    choose .strict .soleLive bare paid (atPos 7) (atPos 11) true 63 = none ∧
    choose .strict .soleLive bare paid (atPos 9) (atPos 11) false 63 = none := by
  repeat' first | apply And.intro | rfl

def buyer (p id dest : Nat) :=
  {atBirth with terms:={now with id:=id,buyer:=dest,waitUntil:=some (atPos p)}}
def race (p q : Nat) := do
  let l := buyer p 1 6
  let r := buyer q 2 9
  let (x,u) ← choose .strict .soleLive l file (atPos 10) (atPos 11) true 63
  let (y,z) ← choose .strict .soleLive r file (atPos 10) (atPos 11) true 63
  let v ← Priority.winner [move r.terms y z.acquired.date,move l.terms x u.acquired.date]
  return v.next

theorem earlierMove :
    race 8 9 = some 6 ∧ race 9 8 = some 9 ∧ race 8 8 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Prospect.Individual.Tests
