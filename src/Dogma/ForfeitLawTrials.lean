import Dogma.ForfeitLaw
import Dogma.ForfeitExamples
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
namespace Dogma.Forfeit.Law.Trials
open Writing.Trials (sale office draft trigger)
open Obligations.Penalty (Tariff)
open Redress.Fault.Trials (day)

def wage : Tariff := ⟨0,100,none⟩
def clause (n : Nat) := Tariff.mk 0 n none
def act (b : Bond) (e : Evidence) : Statute := ⟨b,.delay,wage,e⟩
def motive (literal : Bool) (b : Bond) : Person × Person :=
  (if literal then b.creditor else b.debtor,b.debtor)

def external (x : Evidence) (n : Nat) :=
  decideCase .author (some (act sale x)) (some {office with tariff:=clause n}) sale .delay .yes

theorem levels :
    external .yes 40=[floor wage] ∧ external .yes 100=[floor wage] ∧
    external .yes 0=[floor wage] ∧ external .yes 160=[higher (clause 160)] ∧
    external .no 160=[floor wage] ∧
    external .unknown 160=[floor wage,higher (clause 160)] ∧ external .conflict 160=[] ∧
    compare .citation wage (clause 40) true=.reductionOpen ∧
    compare .citation wage (clause 100) true=floor wage ∧
    compare .author wage office.tariff true=.crossing ∧
    (wage.scaledAt 100,office.tariff.scaledAt 100)=(10000,50000) ∧
    (wage.scaledAt 1000,office.tariff.scaledAt 1000)=(100000,50000) ∧
    motive true sale=(3,2) ∧ motive false sale=(2,2) := by
  repeat' first | apply And.intro | rfl

def printRow (n : Nat) : Ruling → List Nat
  | .chosen z =>
    [match z.origin with | .statute => 2 | .increasedStatute => 3 | .contract => 1,
    z.tariff.dailyBps,z.tariff.scaledAt n]
  | .crossing => [4,0,0]
  | _ => []

def row (bps allowed flat : Nat) :=
  let terms := {office with tariff:=if flat==1 then office.tariff else clause bps}
  let v := if allowed==1 then Evidence.yes else Evidence.no
  (decideCase .author (some (act sale v)) (some terms) sale .delay .yes).map (printRow 1000)
def two (consent event written : Nat) :=
  let a := {draft written 1 consent 1 with tariff:=clause 200}
  (decideCase .author (some (act sale .yes)) (some a) sale (trigger event) .yes).map (printRow 290)



def base (consent event written : Nat) :=
  let a := {draft written 1 consent 1 with tariff:=clause 200}
  let s := {act sale .yes with cause:=trigger event}
  (decideCase .author (some s) (some a) sale (trigger event) .yes).map (printRow 290)
theorem points :
    row 50 1 0=[[2,100,100000]] ∧ row 200 1 1=[[4,0,0]] ∧
    row 200 0 1=[[2,100,100000]] ∧ base 1 4 1=[[3,200,58000]] ∧
    base 1 4 0=[[2,100,29000]] ∧ base 1 5 1=[[2,100,29000]] ∧
    base 0 4 1=[[2,100,29000]] ∧ two 1 5 1=[[]] ∧
    decideCase .author (some (act sale .yes)) none sale .delay .unknown=[floor wage] ∧
    decideCase .author none (some office) sale .delay .unknown=[.documents] := by
  repeat' first | apply And.intro | rfl

def parallel (l d : Trigger) (n : Nat) (w : Evidence := .yes)
    (allow : Evidence := .yes) (other := false) :=
  let event := Forfeit.Trials.taxi true
  let b := event.file.breach.debt
  let e := if other then {event with file:={event.file with breach:={event.file.breach with kind:=.defective}}} else event
  let a := {office with tariff:=clause n,subject:=[(b,d)]}
  let s := {act b allow with cause:=l}
  decideDay .author (some s) (some a) e w

theorem common :
    parallel .missing .delay 40 = [floor wage] ∧
    parallel .missing .delay 40 .unknown = [floor wage] ∧
    parallel .missing .delay 160 .unknown = [.atLeast wage] ∧
    parallel .missing .delay 160 .unknown .no = [floor wage] ∧
    parallel .missing .delay 160 = [higher (clause 160)] ∧
    parallel .missing .delay 160 .yes .unknown = [floor wage,higher (clause 160)] ∧
    parallel .delay .any 160 = [higher (clause 160)] ∧
    parallel .any .quality 160 = [floor wage] ∧
    parallel .delay .any 160 .yes .yes true = [.chosen ⟨.contract,clause 160⟩] ∧
    parallel .delay .delay 160 .yes .yes true = [.absent] := by
  repeat' first | apply And.intro | rfl

def invoice (allow : Evidence) (requested : Nat) (p : Forfeit.Day) :=
  let b := (Forfeit.Trials.money 1000)
  let a := {office with tariff:=clause requested,subject:=[(b,.delay)]}
  let options := decideDay .author (some (act b allow)) (some a) p .yes
  options.filterMap fun z => do
    let k ← endPrice b .delay (day 0) none 1 z
    let h := {Forfeit.Trials.record p 7 with title:=k}
    let fee ← bill h (fun d => status h.view h.strength k (h.day d) h.observe==Evidence.yes) 1
    return (k.chosen.origin,fee)

theorem impossible :
    parallel .missing .delay 160 .unknown .conflict = [] ∧
    parallel .missing .delay 160 .conflict .yes = [] ∧
    parallel .missing .delay 99 .conflict .yes = [] ∧
    parallel .missing .delay 99 .unknown .yes = [floor wage] ∧
    parallel .missing .delay 160 .unknown .unknown = [.atLeast wage] ∧
    invoice .conflict 99 (Forfeit.Trials.taxi true) = [] := by
  repeat' first | apply And.intro | rfl

theorem charged :
    invoice .yes 160 (Forfeit.Trials.taxi true)=[(.increasedStatute,160000)] ∧
    invoice .no 160 (Forfeit.Trials.taxi true)=[(.statute,100000)] ∧
    invoice .yes 40 (Forfeit.Trials.taxi true)=[(.statute,100000)] ∧
    invoice .unknown 160 (Forfeit.Trials.taxi true)=[(.statute,100000),(.increasedStatute,160000)] ∧
    invoice .unknown 160 (Forfeit.Trials.taxi false)=[(.statute,0),(.increasedStatute,0)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.Trials
