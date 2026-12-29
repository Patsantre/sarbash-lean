import Dogma.OffsetProtected
import Dogma.OffsetReasonTrials
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 37000
namespace Dogma.Offset.Register.Audit.Dates.Examples
open Hearing.Examples Register.Tests

def terms (dueA : Nat) (stat pre flag : Bool) : Hearing.File :=
  let a := {money 10 5 true dueA with permittedEarly:=stat}
  let b := {money 20 8 false 4 with permittedEarly:=pre}
  let f := effective 32 10 20 1
  {f with d:={f.d with active:=a,passive:=b},canPrepay:=flag}

def folders (f : Hearing.File) :=
  {Detail.Test.data f with rights:=fun k => if k=10 then some f.d.active else if k=20 then some f.d.passive else none}

def evidence (f : Hearing.File) (stat := false) (rs : List Early.Rule := [])
    (other := false) (trade := false) : Grounds :=
  let b := f.d.passive.b
  let x : Early.Setting :=
    ⟨if other then {b with debtor:=9} else b,trade,trade,rs,false⟩
  ⟨.both,fun k => if k=20 then some x else none,fun k => if k==10 && stat then some (f.d.active.b,f.d.active.term) else none,false⟩

def kind (v : Veto.Kind) (k := 20) : Ban.Common :=
  {statute:=.no,agreement:=.no,kind:=fun i => if i=k then v else .other}

def simple (f : Hearing.File) (t : Hearing.TimeRule) :=
  (Detail.audit .filed (folders f) (policy {} t) [q] ⟨3,1⟩).map fun out =>
    (out.1.ledger.offset 20,out.2.map fun x => x.2.map Detail.Report.obstacles)

def trial (f : Hearing.File) (g : Grounds) (u : Ban.Common := kind .other)
    (v := Veto.Social.either) (xs := [q]) :=
  (review g .filed (folders f) {} v u xs ⟨5,1⟩).map fun rs => rs.map fun a =>
    a.2.map fun z => (z.1.ledger.offset 10,z.1.ledger.offset 20,z.1.lines.map Line.action,
      z.2.map fun h => h.2.map Detail.Report.obstacles,z.1.failure)
def onTime := terms 2 false true true
def late := terms 4 true true true
def future := terms 4 false true true
def oneSided := terms 2 false true false
def otherSide := terms 2 false false true
def noPre := terms 2 false false false
def yes : Early.Rule := ⟨20,.terms,true⟩
def no : Early.Rule := ⟨20,.terms,false⟩
def ten : Early.Rule := ⟨10,.terms,true⟩
def check (f : Hearing.File) := trial f (evidence f)

def success : Except Fault (List (Option
    (Nat × Nat × List Change × List (Option (List Detail.Fault)) × Option (Key × Issue)))) :=
  .ok [some (1,1,[.net 32 10 20 1],[some []],none)]
def notYet (why : Detail.Fault) : Except Fault (List (Option
    (Nat × Nat × List Change × List (Option (List Detail.Fault)) × Option (Key × Issue)))) :=
  .ok [some (0,0,[.stop 32],[some [why]],none)]

theorem inconsistent :
    simple oneSided .active=some (0,[some [.passiveNotDue]]) ∧
    simple oneSided .symmetric=some (1,[some []]) ∧
    simple otherSide .active=some (1,[some []]) ∧
    simple otherSide .symmetric=some (0,[some [.passiveNotDue]]) ∧
    check oneSided=.error (.statements [(42,.mismatch)]) ∧
    check otherSide=.error (.statements [(42,.passive),(42,.mismatch)]) ∧
    check noPre=.error (.statements [(42,.passive)]) ∧
    check late=.error (.statements [(42,.active)]) ∧
    trial onTime (evidence onTime false [yes,no])=.error (.statements [(42,.incompatible)]) ∧
    trial onTime (evidence onTime false [] true)=.error (.statements [(42,.anotherDebt)]) ∧
    trial onTime {evidence onTime with setting:=fun _ => none}=.error (.statements [(42,.missing)]) ∧
    trial onTime (evidence onTime) {kind .other with agreement:=.conflict}=.error .assumptions ∧
    trial onTime (evidence onTime) (kind .other) .either [q,q]=.error .order := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem distinctRights :
    check onTime=success ∧
    trial noPre (evidence noPre false [no])=notYet .passiveNotDue ∧
    trial onTime (evidence onTime false [yes] false true)=success ∧
    trial noPre (evidence noPre false [ten] false true)=notYet .passiveNotDue ∧
    trial late (evidence late true)=success ∧
    check future=notYet .activeNotDue ∧
    trial future (evidence future) (kind .other) .either [q,receipt 43 132 5 1]=
      .ok [some (0,0,[.stop 32,.duplicate],[some [.activeNotDue],none],none)] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem subsistence :
    trial onTime (evidence onTime) (kind .health)=notYet .veto ∧
    trial onTime (evidence onTime) (kind .life)=notYet .veto ∧
    trial onTime (evidence onTime) (kind .alimony)=notYet .veto ∧
    trial onTime (evidence onTime) (kind .support)=notYet .veto ∧
    trial onTime (evidence onTime) (kind .health 10) .recipient=success ∧
    trial onTime (evidence onTime) (kind .health 10) .either=notYet .veto ∧
    trial onTime (evidence onTime) (kind .health 20) .recipient=notYet .veto ∧
    trial noPre (evidence noPre false [no]) (kind .health 20) .recipient=
      .ok [some (0,0,[.stop 32],[some [.veto,.passiveNotDue]],none)] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Dogma.Offset.Register.Audit.Dates.Examples
