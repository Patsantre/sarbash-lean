import Dogma.RetainedRightMoves
import Dogma.BackingFlows

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
namespace Dogma.Backing.Return.RetainedRight.Tests
open Dogma.Backing.Forms (advance namedEntry)
open Dogma.Backing.Return.Tests (transfer asOf collect give giveBack)
open Obligations.Security

def side (b : Bond) (who cap : Nat) : Side :=
  ⟨⟨b,.surety,who,b.creditor,b.key,b.deal⟩,collect,some true,some true,some true,
    ⟨b,namedEntry 3 b.key cap⟩⟩

def price := {advance with key := 8, debtor := 20, creditor := 10}
def file (o : Object) (xs : List Entry) (cap := 60) : File :=
  ⟨.yes,side {advance with object := o} 33 cap,side price 34 60,xs,asOf 9⟩

def other := transfer 7 20 10 7 2 1 (.money 1) 18
def original (o : Object) := transfer 7 20 10 30 1 1 o
def lot (o : Object) := file o [accept (original o),accept other]
def first (f : File) := request f f.first
def old (f : File) :=
  let r := first f
  collateral .relative r.lane r.note r.cut false 80 r.deadline r.lane.terms

def inspect (f : File) (v := Reading.relative) :=
  (evaluate v f).map fun (x,y) => (x.subject,x.taken,x.back,x.rights,x.cover,y.rights,y.cover)

def rest (n : Nat) : Cover := .accessory .restitution n
def money := Object.money 1
def thing := Object.thing 45
def right := Object.right 45
def quiet (o : Object) := (o,0,0,Rights.mk 0 0,Obligations.Security.Backing.absent,Rights.mk 0 0,Obligations.Security.Backing.absent)


theorem C0030_property :
    result (first (lot money)).lane (asOf 9) false = some ⟨0,30⟩ ∧
    old (lot money) = some (rest 30) ∧ old (lot thing) = some (rest 30) ∧
    received (first (lot right)).lane (asOf 9) = 30 ∧ old (lot right) = none ∧
    inspect (lot money) = [(money,30,0,⟨0,30⟩,rest 30,⟨0,0⟩,.absent)] ∧
    inspect (lot thing) = [(thing,30,0,⟨0,30⟩,rest 30,⟨0,0⟩,.absent)] ∧
    inspect (lot right) = [(right,30,0,⟨0,30⟩,rest 30,⟨0,0⟩,.absent)] ∧
    old (file money [accept other]) = some .absent ∧
    old (file money [accept (give 30 1),accept (giveBack 30 2)]) = some .absent ∧
    old (file money [accept (give 30 1),accept (giveBack 31 2)]) = none ∧
    inspect (file money [accept other]) = [quiet money] ∧
    inspect (file money [accept (give 30 1),accept (giveBack 30 2)]) =
      [(money,30,30,⟨0,0⟩,.absent,⟨0,0⟩,.absent)] ∧
    inspect (file money [accept (give 30 1),accept (giveBack 31 2)]) = [] := by
  repeat' first | apply And.intro | rfl

def takeRight := original right
def refund (n : Nat) (o := right) (day := 6) := transfer 7 10 20 n day 1 o
def payment := transfer 8 10 20 50 2 2 money
def moneyBack := transfer 8 20 10 15 5 1 money
def wrongMoney := refund 30 money 3
def wrongThing := refund 30 thing 4
def both := file right [accept takeRight,accept other,accept payment,accept wrongMoney,
    accept wrongThing,accept moneyBack] 20
def part := add both (refund 12)
def done := add part (refund 18 right 7)

def inHand : Report := ⟨right,30,0,⟨7,10,20,.restitution,30,30,by decide⟩,true,rest 20⟩
def remaining : Report := ⟨right,30,12,⟨7,10,20,.restitution,18,18,by decide⟩,true,rest 18⟩
def counter : Report := ⟨money,50,15,⟨8,20,10,.restitution,35,35,by decide⟩,true,rest 35⟩

theorem twoDirections :
    evaluate .relative both = [(inHand,counter)] ∧
    evaluate .relative part = [(remaining,counter)] ∧
    inspect done = [(right,30,30,⟨0,0⟩,.absent,⟨0,35⟩,rest 35)] ∧
    inspect (add both (refund 30)) = [(right,30,30,⟨0,0⟩,.absent,⟨0,35⟩,rest 35)] ∧
    inspect (add part (refund 19 right 7)) = [] ∧
    inspect (add both (refund 12 (.right 46))) = inspect both ∧
    inspect (add both (transfer 7 10 21 12 6 1 right)) = inspect both ∧
    inspect (add both (transfer 7 10 20 12 6 1 right 18)) = inspect both ∧
    inspect (add both (transfer 9 10 20 12 6 1 right)) = inspect both := by
  repeat' first | apply And.intro | rfl

theorem realReturn :
    Secured .relative (first part) remaining .restitution 18 ∧
    remaining.rights = ⟨0,18⟩ ∧ counter.rights = ⟨0,35⟩ ∧
    (∀ n, remaining.cover ≠ .accessory .contract n) ∧
    (∀ n, counter.cover ≠ .accessory .contract n) := by
  have h : (remaining,counter) ∈ evaluate .relative part := by
    rw [twoDirections.2.1]
    exact .head _
  exact ⟨((securedPair_iff ..).mp ⟨h,rfl⟩).2.1,rfl,rfl,(noContract h).2.2⟩


theorem separate :
    evaluate .relative (flip part) = [(counter,remaining)] ∧
    inspect (file money [accept (give 30 1),accept payment,accept (giveBack 12 3),
        accept moneyBack]) = [(money,30,12,⟨0,18⟩,rest 18,⟨0,35⟩,rest 35)] ∧
    inspect (file money [accept (give 30 1),accept (transfer 8 10 20 12 3 1)]) =
      [(money,30,0,⟨0,30⟩,rest 30,⟨0,12⟩,rest 12)] ∧
    inspect (file money [accept (give 30 1),accept (transfer 7 10 20 12 3 1)]) =
      [(money,30,12,⟨0,18⟩,rest 18,⟨0,0⟩,.absent)] ∧
    inspect {part with second := {part.second with note :=
      ⟨price,{namedEntry 3 8 60 with effective := false}⟩}} =
      [(right,30,12,⟨0,18⟩,rest 18,⟨0,35⟩,.absent)] := by
  repeat' first | apply And.intro | rfl

theorem timing :
    inspect {part with cut := asOf 0} = [quiet right] ∧
    inspect {part with cut := asOf 1} = [(right,30,0,⟨0,30⟩,rest 20,⟨0,0⟩,.absent)] ∧
    inspect {part with cut := asOf 4} = [(right,30,0,⟨0,30⟩,rest 20,⟨0,50⟩,rest 50)] ∧
    inspect {part with cut := ⟨6,0⟩} = inspect both ∧
    inspect {part with cut := ⟨6,1⟩} = inspect part ∧
    (evaluate .relative {part with cut := asOf 7}).map (fun (x,y) => (x.debt.due,y.debt.due)) =
      [(0,0)] ∧
    (evaluate .relative {part with cut := collect}).map (fun (x,y) => (x.debt.due,y.debt.due)) =
      [(18,35)] := by
  repeat' first | apply And.intro | rfl


def premature := file right [⟨takeRight,none⟩, accept (refund 12 right 2),
    accept (transfer 7 20 10 30 3 1 right)]
def attempt (d : Option Accepted.Decision) := file right [⟨takeRight,d⟩]

theorem attack :
    received (first premature).lane premature.cut = 30 ∧
    paid (first premature).lane premature.cut = 12 ∧
    within (first premature).lane premature.cut = true ∧
    inspect premature = [] ∧
    inspect (attempt none) = [quiet right] ∧
    inspect (attempt (some ⟨10,7,101,.no⟩)) = [quiet right] ∧
    inspect (attempt (some ⟨10,7,101,.unknown⟩)) = [] ∧
    inspect (attempt (some ⟨20,7,101,.yes⟩)) = [] ∧
    inspect (attempt (some ⟨10,8,101,.yes⟩)) = [] ∧
    inspect (attempt (some ⟨10,7,102,.yes⟩)) = [] ∧
    inspect (file right [accept takeRight,⟨refund 12,none⟩]) = inspect (lot right) ∧
    inspect (file right [accept takeRight,⟨refund 12,some ⟨20,7,601,.no⟩⟩]) = inspect (lot right) ∧
    inspect (file right [accept takeRight,accept {refund 12 with uid := 101}]) = [] ∧
    inspect (file right [accept takeRight,accept {refund 12 with time := takeRight.time}]) = [] ∧
    inspect (file right [accept takeRight,accept (refund 31)]) = [] := by
  repeat' first | apply And.intro | rfl

def replaceFirst (f : File) (s : Side) := {f with first := s}
def swap (o : Object) : File := replaceFirst part
  {part.first with link := {part.first.link with main := {advance with object := o}}}

theorem identity :
    inspect (file right [accept (original thing)]) = [quiet right] ∧
    inspect (file thing [accept takeRight]) = [quiet thing] ∧
    inspect (file (.right 46) [accept takeRight]) = [quiet (.right 46)] ∧
    inspect (file right [accept takeRight,accept (refund 12 thing)]) = inspect (lot right) ∧
    inspect (file thing [accept (original thing),accept (refund 12 thing)]) =
      [(thing,30,12,⟨0,18⟩,rest 18,⟨0,0⟩,.absent)] ∧
    inspect (swap right) = inspect part ∧ inspect (swap thing) = [] ∧
    inspect (swap (.right 46)) = [] ∧
    inspect (replaceFirst part {part.first with note :=
      {part.first.note with named := {advance with object := thing}}}) = [] ∧
    inspect {part with second := side {price with key := 7} 34 60} = [] ∧
    inspect {part with second := side {price with source := 41} 34 60} = [] ∧
    inspect {part with second := side {price with deal := 18} 34 60} = [] ∧
    inspect {part with second := side {price with debtor := 21} 34 60} = [] ∧
    inspect (file right [accept (transfer 7 20 10 101 1 1 right)]) = [] ∧
    inspect (lot (.service 45)) = [] := by
  repeat' first | apply And.intro | rfl

def view (f : File) (v := Reading.relative) :=
  (evaluate v f).map fun (a,_) => (a.applies,a.rights,a.cover)
def patch (i : Paper) : File := replaceFirst part {part.first with
    link := {part.first.link with method := i.method},
    note := {part.first.note with conditions := i}}

theorem limits :
    view part = [(true,⟨0,18⟩,rest 18)] ∧
    view (patch (namedEntry 3 7 9)) = [(true,⟨0,18⟩,rest 9)] ∧
    view (patch (namedEntry 3 7 0)) = [(true,⟨0,18⟩,.absent)] ∧
    view (patch (namedEntry 3 8 20)) = [(true,⟨0,18⟩,.absent)] ∧
    view (patch {namedEntry 3 7 20 with effective := false}) = [(true,⟨0,18⟩,.absent)] ∧
    view part .strict = [(true,⟨0,18⟩,.absent)] ∧
    view (patch (namedEntry 6 7 20)) .relative = [(true,⟨0,18⟩,rest 18)] ∧
    view (patch (namedEntry 6 7 20)) .explicitPenalty = [(true,⟨0,18⟩,.absent)] ∧
    view (patch (namedEntry 7 7 20)) = [(true,⟨0,18⟩,.independentTerms)] := by
  repeat' first | apply And.intro | rfl

theorem qualification :
    view {part with invalid := .no} = [] ∧
    view {part with invalid := .unknown} = [] ∧
    view (replaceFirst part {part.first with inKind := none}) = [] ∧
    view (replaceFirst part {part.first with inKind := some false}) = [] ∧
    view (replaceFirst part {part.first with property := some false}) = [(false,⟨0,18⟩,.absent)] ∧
    view (replaceFirst part {part.first with related := some false}) = [(false,⟨0,18⟩,.absent)] ∧
    view (replaceFirst part {part.first with property := none}) =
      [(true,⟨0,18⟩,rest 18),(false,⟨0,18⟩,.absent)] ∧
    view (replaceFirst part {part.first with related := none}) =
      [(true,⟨0,18⟩,rest 18),(false,⟨0,18⟩,.absent)] := by
  repeat' first | apply And.intro | rfl



def title : Cession.Right :=
  ⟨⟨45,71,450,.agreement,70,20,.doAct,.thing 91,30⟩,.ordinary,⟨⟨11,1⟩,some 51,some 52⟩⟩
def held : Cession.Right := {title with b := {title.b with creditor := 10}}
def certificate (x : Cession.Right) (n : Nat) := {x with b := {x.b with units := n}}
def divisible : Cession.Votes.Facts := {divisible := true}
def initial : Cession.Share := ⟨certificate title 0,held,101,⟨1,1⟩⟩
def returned : Cession.Share := ⟨certificate held 18,certificate title 12,601,⟨6,1⟩⟩

theorem ownership :
    shares title takeRight divisible = some initial ∧
    shares initial.acquired (refund 12) divisible = some returned ∧
    shares returned.prior (refund 18 right 7) divisible =
      some ⟨certificate held 0,certificate title 18,701,⟨7,1⟩⟩ ∧
    shares held (refund 30) divisible = some ⟨certificate held 0,title,601,⟨6,1⟩⟩ ∧
    shares title (refund 12) divisible = none ∧
    shares held (refund 12 (.right 46)) divisible = none ∧
    shares held (refund 12 thing) divisible = none ∧
    shares held (refund 12) {} = none ∧
    shares held (refund 31) divisible = none ∧
    shares returned.prior (refund 19 right 7) divisible = none := by
  repeat' first | apply And.intro | rfl

theorem combined :
    returned.prior = {held with b := {held.b with units := remaining.debt.balance}} ∧
    returned.acquired = {held with b := {held.b with creditor := inHand.debt.creditor,units := 12}} ∧
    returned.source = (refund 12).uid ∧ returned.atDate = (refund 12).time ∧
    remaining.rights.contractual = 0 := by
  have h : (inHand,counter) ∈ evaluate .relative both := by rw [twoDirections.1]; exact .head _
  have k : (remaining,counter) ∈ evaluate .relative part := by rw [twoDirections.2.1]; exact .head _
  exact (returnShare (r := initial.acquired) (e := refund 12) h k rfl rfl (by apply (direct_iff ..).mp; rfl)
    rfl ownership.2.1).2.2.2

end Dogma.Backing.Return.RetainedRight.Tests
