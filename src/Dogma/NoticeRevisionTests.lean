import Dogma.NoticeRevisionBridge
import Dogma.AlertArrangementTests
import Dogma.AlertJointTests
import Dogma.OriginationNoticeTests



set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace Dogma.Personal.Alert.NoticeRevision.Tests
open Arrangement Arrangement.Source
open Arrangement.Tests (two rule)
open Against (lack called)
open Papers.Listing.Bundle.Tests (c j)
open OriginalReceipt (record)

def payment := Moment.mk 5 1
def wire := {j with previous := [], actual := {j.actual with time := payment},cut := ⟨6,1⟩}
def claim : Item Bond := ⟨52,11,⟨6,0⟩,called⟩
def f := {two with stop := payment}
def second := Arrangement.Tests.next
def early : Edition := ⟨22,1,rule,none⟩
def during := {early with number := 2,pact := {rule with agreed := ⟨1,2⟩}}
def late := {during with pact := {rule with agreed := ⟨5,2⟩}}
def saving (e : Edition) := {e with pact := {e.pact with exceptFor := [],retain := true}}
def each := View.byDefect .each
def all := View.byDefect .all

def input (es : List Edition) (file := f) (v := all) (w := Basis.claim) : Input :=
  ⟨file,Portion.filing c file,w,v,es⟩

def ids (y : Surplus.Review) :=
  let b := y.initial
  let i := b.instruction
  (b.canInform,b.canJoin,b.notified,i.mustTell.map Defect.id,i.notTold.map Defect.id,
   i.notSent.map Paper.id,y.lost.map Defect.id,y.kept.map Defect.id)

def test (es : List Edition) (file := f) (v := all) (w := Basis.claim) :=
  (verdict c wire (input es file v w)).map fun x => ids x.2

abbrev Summary := Option (Bool × Bool × Bool × List Key × List Key × List Key × List Key × List Key)
def base : Summary := some (true,true,true,[1,2],[2],[],[1,2],[])
def exempt : Summary := some (true,true,true,[1],[],[],[],[1,2])
def saved : Summary := some (true,true,true,[1,2],[2],[],[],[1,2])

def old (p : Option Pact) (file := f) (m := VolumeCheck.Meaning.nominal) :=
  (Arrangement.Joint.read m (record c wire) file p .claim all called).map fun r =>
    (r.mustTell.map Defect.id,r.notTold.map Defect.id,r.lostIssues.map Defect.id)

theorem chronology :
    f.p.called = ⟨1,1⟩ ∧ early.pact.agreed = ⟨1,0⟩ ∧ during.pact.agreed = ⟨1,2⟩ ∧
    wire.actual.time = ⟨5,1⟩ ∧ late.pact.agreed = ⟨5,2⟩ ∧
    test [] = base ∧ test [early] = exempt ∧ test [during] = exempt ∧
    test [saving early] = saved ∧ test [saving during] = saved ∧
    test [late] = base ∧ test [saving late] = base ∧
    test [{during with pact := {rule with agreed := payment}}] = base ∧
    test [{during with pact := {rule with agreed := ⟨5,0⟩}}] = exempt ∧
    test [{during with pact := {rule with agreed := f.p.called}}] = exempt ∧
    test [late,early] = exempt ∧ test [early,late] = exempt := by
  repeat' first | apply And.intro | rfl

theorem contrast :
    old none = some ([1,2],[2],[1,2]) ∧ old (some early.pact) = some ([1],[],[]) ∧
    old (some (saving early).pact) = some ([1,2],[2],[]) ∧
    old (some during.pact) = none ∧ old (some late.pact) = none ∧
    old (some early.pact) f .secured = some ([1],[],[]) ∧
    old (some during.pact) f .secured = none ∧
    (answer (input [during]) (some during)).mustTell = [lack] ∧
    due .claim (atPayment f) second = true ∧
    contest c wire (input [during]) claim second = some (some during,true) ∧
    contest c wire (input [saving during]) claim second = some (some (saving during),true) ∧
    contest c wire (input [late]) claim second = some (none,false) ∧
    contest c wire (input [saving late]) claim second = some (none,false) := by
  repeat' first | apply And.intro | rfl



def z : Transfer.Result := ⟨60,called,c.terms,payment⟩
theorem witness :
    Portion.Linked c wire f z ∧
    (∀ v w, ∃ y, verdict c wire (input [saving during] f v w) = some (some (saving during),y) ∧
      y.title = z ∧ second ∈ y.initial.instruction.notTold ∧ second ∈ y.kept) ∧
    Barred c (input [late]) none second ∧
    ¬ Duty c (input [during]) (some during) second := by
  have h : verdict c wire (input [late]) = some (none,finish c wire (input [late]) none z) := rfl
  refine ⟨((verdict_iff ..).mp h).2.2.1,?_,(protection h second).1.mp (by decide),?_⟩
  · intro v w
    refine ⟨finish c wire (input [saving during] f v w) (some (saving during)) z,rfl,rfl,
      ?_,?_⟩
    all_goals cases w <;> cases v with
    | byRequest => decide
    | byDefect r => cases r <;> decide
  · intro h
    exact h.2.2 ⟨during,rfl,by decide⟩

def snapshot (es : List Edition) (t : Moment) (file := f) :=
  (prepare c wire.birth [] .yes (input es {file with stop := t})).map fun (p,b) =>
    (p.map Edition.number,b.canInform,b.canJoin,b.notified,b.instruction.mustTell.map Defect.id,
      b.instruction.notTold.map Defect.id)

def closing := {early with closed := some during.pact.agreed}
def fresh := saving during

theorem stages :
    snapshot [during] ⟨1,1⟩ = none ∧
    snapshot [during] ⟨1,2⟩ = some (none,true,false,false,[],[]) ∧
    snapshot [early] ⟨1,2⟩ = some (some 1,true,false,false,[],[]) ∧
    snapshot [closing,fresh] ⟨1,2⟩ = some (some 1,true,false,false,[],[]) ∧
    snapshot [closing,fresh] ⟨1,3⟩ = some (some 2,true,true,false,[],[]) ∧
    snapshot [closing,fresh] ⟨1,4⟩ = some (some 2,true,true,true,[1,2],[1,2]) ∧
    snapshot [during] ⟨1,4⟩ = some (some 2,true,true,true,[1],[1]) ∧
    snapshot [during] ⟨2,1⟩ = some (some 2,true,true,true,[1],[]) ∧
    snapshot [late] payment = some (none,true,true,true,[1,2],[2]) := by
  repeat' first | apply And.intro | rfl



def byCall (n : Key) : File :=
  {f with
    p := {f.p with callId := n,suit := none},letters := (Against.paper n).letters,
    joined := [],told := [⟨0,2,n,1,⟨2,0⟩⟩]}
def address24 := {fresh with call := 24}
def list := [during,address24]

theorem addresses :
    test list (byCall 22) = some (true,false,true,[1],[],[],[],[1,2]) ∧
    test list (byCall 24) = some (true,false,true,[1,2],[2],[],[],[1,2]) ∧
    test list (byCall 25) = some (true,false,true,[1,2],[2],[],[1,2],[]) ∧
    test [during] (byCall 24) = test [] (byCall 24) ∧
    test list {byCall 24 with letters := (byCall 22).letters} =
      some (true,false,false,[],[],[],[],[1,2]) ∧
    test list {byCall 24 with told := (byCall 22).told} =
      some (true,false,true,[1,2],[1,2],[],[],[1,2]) ∧
    verdict c wire {input list (byCall 24) with filing := (input list (byCall 22)).filing} = none ∧
    contest c wire (input list (byCall 24)) claim second = some (some address24,true) ∧
    contest c wire (input list (byCall 25)) claim second = some (none,false) := by
  repeat' first | apply And.intro | rfl




theorem mixing :
    test [early,fresh] = none ∧ test [fresh,early] = none ∧
    test [during,fresh] = none ∧ test [early,early] = none ∧
    test [closing,fresh] = saved ∧ test [fresh,closing] = saved ∧
    test [closing,{fresh with number := closing.number}] = none ∧
    test [{early with closed := some early.pact.agreed}] = none ∧
    test [{during with closed := some payment}] = exempt ∧
    test [{during with closed := some ⟨5,0⟩}] = base ∧
    test [closing] = base ∧
    contest c wire (input [closing,fresh]) claim second = some (some fresh,true) ∧
    contest c wire (input [closing,fresh]) claim second ≠ some (some during,true) ∧
    contest c wire (input [early,fresh]) claim second = none := by
  repeat' first | apply And.intro | rfl | decide

def invalid (p : Pact) := test [{early with pact := p}]
def send (t : Moment) : File :=
  {f with told := f.told ++ [⟨0,2,23,2,t⟩]}

theorem identity :
    invalid {rule with undertaking := 101} = base ∧
    invalid {rule with principal := {rule.principal with deal := 12}} = base ∧
    invalid {rule with surety := 1} = base ∧ invalid {rule with debtor := 1} = none ∧
    invalid {rule with effective := .unknown} = none ∧
    invalid {rule with effective := .conflict} = none ∧
    invalid {rule with effective := .no} = none ∧
    test [during] {f with agreement := true} = none ∧
    test [during] {f with issues := [lack,second,second]} = none ∧
    test [during] {f with stop := ⟨5,3⟩} = none ∧
    test [late] {f with stop := ⟨5,3⟩} = none ∧
    test [] (send payment) = base ∧
    test [] (send ⟨5,0⟩) = some (true,true,true,[1,2],[],[],[],[1,2]) ∧
    verdict c {wire with payable := .unknown} (input [during]) = none ∧
    verdict c {wire with cut := ⟨5,0⟩} (input [during]) = none ∧
    contest c wire (input [during]) {claim with time := payment} second = none ∧
    contest c wire (input [during]) {claim with uid := 22} second = none ∧
    contest c wire (input [during]) {claim with what := {called with units := 41}} second = none ∧
    contest c wire (input [during]) {claim with what := {called with key := 8}} second = none ∧
    contest c wire (input [during]) claim {second with available := payment} = none := by
  repeat' first | apply And.intro | rfl

def evidenceFor (reason : Key) : File := {send ⟨5,0⟩ with proof := [⟨77,reason,⟨2,0⟩,true,true⟩]}

theorem variants :
    test [] f each = some (true,true,true,[1,2],[2],[],[2],[1]) ∧
    test [] f .byRequest = base ∧
    test [] {f with joined := []} = some (true,true,false,[],[],[],[],[1,2]) ∧
    test [during] (byCall 22) each .lawsuit = some (true,false,false,[],[],[],[],[1,2]) ∧
    test [during] f each .lawsuit = exempt ∧
    test [] (evidenceFor 2) each = some (true,true,true,[1,2],[],[77],[2],[1]) ∧
    test [during] (evidenceFor 2) each = exempt ∧
    test [fresh] (evidenceFor 2) each = some (true,true,true,[1,2],[],[77],[],[1,2]) ∧
    test [during] (evidenceFor 22) .byRequest = some (true,true,true,[1],[],[77],[1],[2]) ∧
    test [during] (evidenceFor 24) .byRequest = exempt ∧
    test [] (evidenceFor 22) each = some (true,true,true,[1,2],[],[],[],[1,2]) := by
  repeat' first | apply And.intro | rfl

def laterDefence (es : List Edition) (r := claim) :=
  ifWaiver c wire (input es) r second



theorem prospective :
    laterDefence [late] = some (none,false,some late,false) ∧
    laterDefence [saving late] = some (none,false,some (saving late),true) ∧
    laterDefence [saving late] {claim with time := ⟨5,2⟩} = some (none,false,none,false) ∧
    laterDefence [{saving late with call := 24}] = some (none,false,none,false) ∧
    laterDefence [{saving late with closed := some ⟨5,3⟩}] = some (none,false,none,false) ∧
    laterDefence [late,saving late] = none ∧
    test [late,saving late] = base ∧
    verdict c wire (input [saving late]) = verdict c wire (input []) ∧
    (verdict c wire (input [saving late])).map (fun v => v.2.initial.instruction.notTold) =
      some [second] := by
  repeat' first | apply And.intro | rfl




def excessive := Surplus.resize f 101
theorem counterexamples :
    old (some early.pact) (byCall 24) = some ([1],[],[]) ∧
    contest c wire (input [early] (byCall 24)) claim second = some (none,false) ∧
    old none excessive = none ∧ old (some early.pact) excessive = none ∧
    test [early] excessive = exempt ∧
    contest c wire (input [early] (Surplus.resize f 39)) claim second = none ∧
    test [early] {f with proof := [⟨77,2,⟨2,0⟩,true,false⟩,⟨77,2,⟨2,0⟩,true,false⟩]} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.NoticeRevision.Tests
