import Dogma.MeansCorrespondence
set_option autoImplicit false
set_option maxHeartbeats 10500000
namespace Dogma.Secondary.Means.Instant
open Offset

namespace Test
open Dogma.Secondary.Trials

def facts : Facts :=
  {principal:=Means.Trials.active,opposite:=Means.Trials.passive 100,
   birth:=⟨1,0⟩,otherBirth:=⟨1,0⟩}

def bank (n : Nat) (atTime := cut) : Bank :=
  ⟨⟨66,2,1,7,17,1,atTime,.yes⟩,⟨66,2,1,atTime,n⟩⟩
def item (n : Nat) (d : Facts := facts) (refusal := 100) : Docket :=
  {facts:=d,relation:={basic 100 with debt:=d.principal.b},
   history:=⟨call,some (reply refusal (some last))⟩,bank:=bank n}
def finite (d : Facts := facts) : Facts :=
  {d with ban:={d.ban with contract:=.yes,scope:={byParty:=some 1,onClaim:=some 8,above:=40}}}
def paid (other : Bool) (n : Nat) (id := 12) (time := cut) : Register.Event :=
  if other then ⟨id,18,time,.payment ⟨8,1,2,.money 1,n⟩⟩
  else ⟨id,17,time,.payment ⟨7,2,1,.money 1,n⟩⟩
def paper : Item Statement :=
  ⟨31,18,⟨3,1⟩,⟨1,2,7,8,30,none⟩⟩
def served : Register.Event := ⟨14,18,⟨3,2⟩,.delivery 31 2⟩
def real (d : Facts := facts) : Docket :=
  {item 0 d with papers:=fun j => if j=31 then some paper else none,entries:=[served]}
def noOther : Facts := {facts with otherRight:=.no}
def empty : Instruction := ⟨66,17,2,1,7,1,cut,100,true,0⟩

def showOne (o : Opinion) : List Nat :=
  match o with
  | .absent _ => [9]
  | .journalGap => [8]
  | .found r => [r.booked.principalLeft,r.canOffset,r.canDebit,r.maySeek.block.lo,
                r.maySeek.block.hi,r.maySeek.extraZero.toNat,r.booked.cash,r.booked.net]
def showAll (a : Docket) (v : View := {}) (t := cut) :=
  (consult v a t).map fun rows => rows.map (fun y => showOne y.2)

def covered (a : Docket) (v : View := {}) (t := cut) :=
  (showAll a v t).getD [[7]]

theorem timeAndRight :
    covered (item 0 {facts with otherBirth:=⟨6,6⟩})=[[100,0,0,100,100,0,0,0]] ∧
    covered (item 0 {facts with otherBirth:=⟨6,5⟩})=[[100,100,0,0,0,0,0,0]] ∧
    covered (item 0 noOther)=[[100,0,0,100,100,0,0,0]] ∧
    covered (item 0 {facts with barred:=true})=[[100,0,0,100,100,0,0,0]] ∧
    covered (item 0 {facts with otherRight:=.unknown})=
      [[100,0,0,100,100,0,0,0],[100,100,0,0,0,0,0,0]] ∧
    covered (item 0 {facts with right:=.unknown})=[[9],[100,100,0,0,0,0,0,0]] ∧
    covered (item 0 {facts with right:=.conflict})=[] ∧
    covered (item 0 {facts with otherRight:=.conflict})=[] ∧
    consult {} (item 0 {facts with principal:={facts.principal with term:=.on ⟨7,0⟩}}) cut=none ∧
    consult {} (item 0 facts 101) cut=none := by
  repeat' first | apply And.intro | rfl

theorem separate :
    covered (item 0 (finite facts))=[[100,40,0,60,60,0,0,0]] ∧
    covered (item 0 (finite facts)) {repeatRule:=.separate 2}=[[100,80,0,20,20,0,0,0]] ∧
    covered (item 0 (finite facts)) {repeatRule:=.separate 3}=[[100,100,0,0,0,0,0,0]] ∧
    covered (item 0 (finite facts)) {repeatRule:=.collective 3}=[[100,40,0,60,60,0,0,0]] ∧
    covered (item 0 (finite facts)) {treatment:=.exhaust}=[[100,40,0,0,0,0,0,0]] ∧
    covered (item 0 (finite facts)) {treatment:=.complete}=[[100,40,0,100,100,0,0,0]] ∧
    covered (item 0 {facts with ban:={(finite facts).ban with scope:={byParty:=some 2,above:=40}}})=
      [[100,100,0,0,0,0,0,0]] ∧
    covered (item 0 {facts with ban:={(finite facts).ban with scope:={onClaim:=some 9,above:=40}}})=
      [[100,100,0,0,0,0,0,0]] := by
  repeat' first | apply And.intro | rfl

theorem paperAndCash :
    covered (item 0)=[[100,100,0,0,0,0,0,0]] ∧
    covered (real facts)=[[70,70,0,0,0,0,0,30]] ∧
    covered {real facts with entries:=[served,{served with uid:=15,time:=⟨3,3⟩}]}=
      [[70,70,0,0,0,0,0,30]] ∧
    covered {real facts with entries:=[{served with what:=.delivery 31 1}]}=
      [[100,100,0,0,0,0,0,0]] ∧
    covered {item 0 with entries:=[paid true 70]}=[[100,30,0,70,70,0,0,0]] ∧
    covered {item 0 with entries:=[paid true 70 12 ⟨6,6⟩]}=[[100,100,0,0,0,0,0,0]] ∧
    covered {item 0 noOther 60 with entries:=[paid false 30]}=[[70,0,0,30,60,0,30,0]] ∧
    covered {item 0 with entries:=[paid true 101]}=[[8]] ∧
    covered {item 0 with entries:=[{paid true 70 with what:=.payment ⟨8,1,3,.money 1,70⟩}]}=[[8]] ∧
    covered {item 0 with entries:=[paid false 30 12 ⟨4,1⟩]}=[[7]] := by
  repeat' first | apply And.intro | rfl

def later : Moment := ⟨7,2⟩
def wrongMoney : Facts :=
  {noOther with principal:={noOther.principal with b:={noOther.principal.b with object:=.thing 31}}}

theorem dates :
    emptyAttempt (debt 100) (bank 0) cut 100 empty=true ∧
    emptyAttempt (debt 100) (bank 0) cut 100 {empty with account:=68}=false ∧
    emptyAttempt (debt 100) (bank 0) later 100 empty=false ∧
    covered (item 0 noOther)=[[100,0,0,100,100,0,0,0]] ∧
    consult {} (item 0 noOther) later=none ∧
    covered {item 0 noOther with bank:=bank 100 later} {} later=[[100,0,100,0,0,0,0,0]] ∧
    covered (item 100 wrongMoney)=[[100,0,0,100,100,0,0,0]] ∧
    covered (item 101 noOther)=[[100,0,100,0,0,0,0,0]] ∧
    covered {item 100 noOther with bank:={bank 100 with
      order:={(bank 100).order with permit:=.unknown}}}=
      [[100,0,0,100,100,0,0,0],[100,0,100,0,0,0,0,0]] := by
  repeat' first | apply And.intro | rfl

theorem both :
    covered (item 60 (finite facts))=[[100,40,60,0,40,0,0,0]] ∧
    covered (item 60 (finite facts)) {treatment:=.complete}=[[100,40,60,100,100,1,0,0]] ∧
    (amounts .complete 100 100 0 40 60 100).allows 0=true ∧
    (amounts .complete 100 100 0 40 60 100).allows 50=false ∧
    (amounts .complete 100 100 0 40 60 100).allows 100=true ∧
    (amounts .uncovered 100 100 0 40 60 100).allows 40=true ∧
    (amounts .uncovered 100 100 0 40 60 100).allows 41=false := by
  repeat' first | apply And.intro | rfl
end Test
end Dogma.Secondary.Means.Instant
