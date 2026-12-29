import Dogma.DelayClaim
import Dogma.OrderMissedTests
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Dogma.Redress.Delay.Edge



theorem adjacent (c : Calendar) (p : Part) (n) (i : p.covers n=true)
    (entry : (p,Interval.next c.due) ∈ c.stops) (t : Moment) : lateDebt c n t=false := by
  rw [← Bool.not_eq_true,debtor_iff]
  rintro ⟨j,d,_⟩
  have k := (List.all_eq_true ..).mp ((Bool.and_eq_true ..).mp j).2 _ entry
  have u : t.earlier (Interval.next c.due)=true := by simpa [i] using k
  exact noSlot _ _ d u

namespace Tests
open Actors.Work.Missed (review)
open Actors.Work.Missed.Tests (late ref offerAt)
open Actors.Dated (appointment)
open Fault.Trials (day)
def p := Actors.Work.Missed.Tests.first 10
def whole : Part := ⟨0,100⟩
def left : Part := ⟨0,60⟩
def right : Part := ⟨60,100⟩
def atDue := Moment.mk 8 9
def one := Moment.mk 8 10
def calendar : Calendar := ⟨ref.frame.principal,atDue,[(whole,one)],[]⟩
def obstacle (q : Part) (t := atDue) : Span := ⟨calendar.debt,q,t,day 9,true,false⟩
def partly := {calendar with stops:=[(left,atDue),(right,one)]}
def unable := {calendar with barriers:=[obstacle left]}
def appeal (q := whole) : Record := ⟨p.file.file.breach,q,p.loss,day 10⟩
def claimFor (c := calendar) (q := whole) (d := appeal whole) (a := p.file.file) :=
  (calculate c q a Actors.Work.Missed.Tests.late.asOf d).map Bond.units

theorem onBorder :
    lateDebt calendar 0 atDue=false ∧ lateDebt calendar 0 one=false ∧
    lateDebt calendar 0 (day 9)=false ∧
    first calendar whole atDue=false ∧ first calendar whole one=true ∧
    first {calendar with stops:=[(whole,atDue)]} whole one=false ∧
    first partly left one=false ∧ first partly right one=true ∧
    first partly whole one=false ∧
    first unable left one=false ∧ first unable right one=true ∧
    first {calendar with barriers:=[obstacle left one]} left one=true ∧
    first {calendar with barriers:=[{obstacle left with finish:=atDue,start:=day 8}]} left one=true ∧
    first {calendar with barriers:=[{obstacle left with prevents:=false}]} left one=true ∧
    first {calendar with barriers:=[{obstacle left with debt:={calendar.debt with debtor:=11}}]} left one=true := by
  repeat' first | apply And.intro | rfl

theorem amount :
    (review (offerAt one) true appointment p).map Bond.units=some 40 ∧
    (review (offerAt atDue) true appointment p).map Bond.units=none ∧
    calculate calendar whole p.file.file Actors.Work.Missed.Tests.late.asOf (appeal whole)=
      review (offerAt one) true appointment p ∧
    claimFor calendar=some 40 ∧ claimFor partly=none ∧ claimFor partly right=none ∧
    claimFor partly right (appeal right)=some 40 ∧
    claimFor unable left (appeal left)=none ∧ claimFor unable right (appeal right)=some 40 ∧
    claimFor calendar whole {appeal whole with shown:=day 9}=none ∧
    claimFor calendar whole {appeal whole with shown:=day 12}=none ∧
    claimFor calendar whole {appeal whole with damage:={p.loss with linked:=false}}=none ∧
    claimFor calendar whole {appeal whole with damage:={p.loss with atTime:=atDue}}=none ∧
    claimFor calendar whole {appeal whole with damage:={p.loss with victim:=21}}=none := by
  repeat' first | apply And.intro | rfl

def direct (o : Object) (g : Option Fault.Degree) (careful : Bool) :=
  let b := {calendar.debt with object:=o}
  let c := {calendar with debt:=b}
  let f := if careful then Evidence.yes else Evidence.no
  let a := {p.file.file with
    breach:={p.file.file.breach with debt:=b}
    grade:=g.map (fun z => (day 9,z))
    review:=⟨⟨day 9,f⟩,⟨day 9,f⟩⟩}
  let d := {appeal whole with breach:=a.breach}
  (Fault.resolve .business .text a Actors.Work.Missed.Tests.late.asOf,claimFor c whole d a)

theorem types :
    direct (.money 2) (some .simple) false=(.culpable,some 40) ∧
    direct (.thing 3) (some .gross) false=(.culpable,some 40) ∧
    direct (.work 1) (some .deliberate) false=(.culpable,some 40) ∧
    direct (.money 2) none false=(.burden,some 40) ∧
    direct (.money 2) none true=(.diligent,none) ∧
    direct (.work 1) none true=(.diligent,none) ∧
    direct (.work 1) (some .simple) true=(.inconsistent,none) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Redress.Delay.Edge
