import Dogma.InstantChoice
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 9600000
namespace Dogma.Faith.Negotiations.PriceUse.Instant.Tests

def offer : Negotiations.Act := ⟨81,17,⟨4,1⟩,⟨11,22,.text 3⟩⟩
def signed : Negotiations.Act := ⟨82,17,⟨4,2⟩,⟨22,11,.signature 3⟩⟩
def u : Interest.Use := ⟨⟨84,17,⟨4,4⟩,⟨3,81,11,22⟩⟩,83,.unknown⟩
def office : Interest.File :=
  ⟨⟨17,11,22,.obligation⟩,⟨5,0⟩,[offer,signed],offer,⟨81,3,true,.yes⟩,none,some u⟩
def x : Input := ⟨office,.yes,[.profitByReading],.unknown,⟨100,100,11⟩,none⟩
def debt : Bond := ⟨91,17,83,.agreement,11,22,.doAct,.money 1,100⟩
def d : Copy := ⟨signed,81,3,debt,1,⟨6,1⟩⟩
def y : Duration.Shift := ⟨debt,81,3,84,⟨6,1⟩,⟨6,2⟩⟩
def withLine := {x with file:=marked office d}
def flag (rs : Option (List Record)) :=
  rs.map fun ls => ls.map fun r =>
    (r.author.formalArgument,r.author.intendedLure,r.author.possibleReproach,r.permission)
def yes := some [(true,true,true,Evidence.unknown)]
def no := some [(false,true,false,Evidence.unknown)]
theorem binding :
    flag (Duration.report x y true)=no ∧ Duration.report withLine y true=none ∧
    flag (report x d u y true)=yes ∧ flag (report withLine d u y true)=yes ∧
    flag (report x d u y false)=yes ∧
    flag (report {x with recognition:=.no} d u y true)=no := by
  repeat' first | apply And.intro | rfl

def hidden (h : Evidence) := {x with file:={office with clause:={office.clause with intention:=h}}}
theorem motives :
    flag (report {x with recognition:=.unknown} d u y true)=
      some [(false,true,false,.unknown),(true,true,true,.unknown)] ∧
    flag (report (hidden .no) d u y true)=some [(true,false,false,.unknown)] ∧
    flag (report (hidden .no) d u y false)=some [(true,false,true,.unknown)] ∧
    flag (report {x with aims:=[],permitted:=.no} d u y true)=some [(true,false,true,.no)] ∧
    report {x with recognition:=.conflict} d u y true=some [] := by
  repeat' first | apply And.intro | rfl

def substitute (b : Bond) := {y with obligation:=b}
def lender := {debt with debtor:=22,creditor:=11}
theorem fortunes :
    report x d u (substitute lender) true=none ∧
    flag (report x {d with debt:=lender} u (substitute lender) true)=
      some [(true,true,false,.unknown)] ∧
    flag (report x {d with debt:=lender} u
      {substitute lender with invoked:=⟨6,0⟩} true)=yes ∧
    flag (report x d u {y with invoked:=⟨6,1⟩} true)=some [(true,true,false,.unknown)] := by
  repeat' first | apply And.intro | rfl

def fake := substitute {debt with key:=92,source:=93,object:=.thing 2,units:=999}
theorem exact :
    Duration.valid x fake=true ∧ report x d u fake true=none ∧
    report x d u (substitute {debt with key:=92}) true=none ∧
    report x d u (substitute {debt with units:=101}) true=none ∧
    report x d u (substitute {debt with source:=85}) true=none ∧
    report x d u {y with first:=⟨6,0⟩} true=none ∧
    report {x with price:=⟨101,101,11⟩} d u y true=none ∧
    report {x with price:=⟨100,110,11⟩} d u y true=none := by
  repeat' first | apply And.intro | rfl

def registered (a : Negotiations.Act) : Input :=
  {x with file:={office with log:=[offer,signed,a],accepted:=some ⟨a,3,81,82⟩}}
def laterStamp := registered ⟨83,17,⟨4,3⟩,⟨11,22,.contract⟩⟩
def differentParty := registered ⟨83,17,⟨4,2⟩,⟨33,22,.contract⟩⟩
def early := {u with act:={u.act with time:=⟨4,2⟩}}
def reused := {u with act:={u.act with uid:=83}}
def withUse (v : Interest.Use) := {x with file:={office with reading:=some v}}
theorem stamps :
    flag (Duration.report laterStamp y true)=yes ∧ report laterStamp d u y true=none ∧
    report differentParty d u y true=none ∧
    report (withUse early) d early y true=none ∧
    report (withUse reused) d reused {y with act:=83} true=none ∧
    report (withUse {u with closeId:=80}) d {u with closeId:=80} y true=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Faith.Negotiations.PriceUse.Instant.Tests
