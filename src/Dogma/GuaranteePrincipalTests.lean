import Dogma.GuaranteePrincipalFile
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 14000
namespace Dogma.Guarantee.Review.Principal.Example
open Guarantee.Call
def more := {extra with accompaniesRequest:=some true}
def batch := {amended with additions:=[more]}
def late := Moment.mk 15 1
def early := Moment.mk 13 4
def main := Moment.mk 11 1
def edge := Moment.mk 11 2
def give (a : Sent) (t := edge) : Transfer := ⟨5,8,3,2,t,true,a⟩
def first := [give .notice,give (.copy amended),give (.annex 0 0 act),give (.annex 0 1 explanation)]
def lastLeaf := give (.annex 1 0 explanation) ⟨14,1⟩

def display (xs : List Transfer) (f := batch) (t := late) (v := View.actual)
    (limit := some edge) :=
  (report v bank t f xs limit).map fun z =>
    (z.due.length,z.missing.map Duty.act,z.prompt,z.allKnown,z.complete)

theorem timingAndPapers :
    display first batch early=some (4,[],.prompt,true,true) ∧
    display first=some (5,[.annex 1 0],.prompt,true,false) ∧
    display (first++[lastLeaf])=some (5,[],.prompt,true,true) ∧
    display (first++[{lastLeaf with time:=⟨14,0⟩}])=some (5,[.annex 1 0],.prompt,true,false) ∧
    display (first++[give (.annex 1 0 act) ⟨14,1⟩])=some (5,[.annex 1 0],.prompt,true,false) ∧
    display (first++[{lastLeaf with handed:=false}])=some (5,[.annex 1 0],.prompt,true,false) ∧
    display first {batch with additions:=[{extra with fromParty:=9,sent:=⟨16,1⟩}]}=
      some (4,[],.prompt,false,false) ∧
    display first {batch with additions:=[{extra with fromParty:=9,sent:=⟨16,1⟩,delivery:=.received ⟨17,1⟩}]}=
      some (4,[],.prompt,true,true) ∧
    display first {batch with additions:=[extra]}=some (4,[],.prompt,false,false) ∧
    display first {batch with additions:=[{extra with accompaniesRequest:=some false}]}=
      some (4,[],.prompt,true,true) := by
  repeat' first | apply And.intro | rfl

def reversed := {more with sent:=⟨16,1⟩}
def schedule (p : Letter) (t : Moment) :=
  display first {batch with additions:=[p]} t

theorem backwards :
    accounted .actual bank late 8 reversed=true ∧ chronology late reversed=false ∧
    schedule reversed ⟨14,0⟩=some (4,[],.prompt,true,true) ∧
    schedule reversed ⟨14,1⟩=some (4,[],.prompt,false,false) ∧
    schedule reversed ⟨15,1⟩=some (4,[],.prompt,false,false) ∧
    schedule reversed ⟨16,1⟩=some (4,[],.prompt,false,false) ∧
    schedule {reversed with delivery:=.deemed ⟨14,1⟩} late=some (4,[],.prompt,false,false) ∧
    schedule {reversed with delivery:=.received ⟨16,1⟩} late=some (4,[],.prompt,true,true) ∧
    schedule {reversed with delivery:=.received ⟨16,1⟩} ⟨16,1⟩=
      some (5,[.annex 1 0],.prompt,true,false) := by
  repeat' first | apply And.intro | rfl

def unstated := {file with bodyStates:=[]}
def pages := {amended with main:={amended.main with annexes:=[act,act]}}
def deemed := {amended with main:={amended.main with delivery:=.deemed ⟨11,1⟩}}
def actionOnly (a : Transfer) := display [a,give (.copy unstated)] unstated
theorem beforeDecision :
    paperwork bank prescribed unstated=false ∧
    display [give .notice,give (.copy {unstated with main:={sheet with channel:=.hand}})] unstated=
      some (2,[],.prompt,true,true) ∧
    actionOnly (give .notice)=some (2,[],.prompt,true,true) ∧
    actionOnly (give .notice ⟨11,3⟩)=some (2,[],.late,true,true) ∧
    actionOnly (give .notice ⟨11,0⟩)=some (2,[.notify],.late,true,false) ∧
    actionOnly {give .notice with recipient:=1}=some (2,[.notify],.late,true,false) ∧
    display [give .notice,give (.copy file)] unstated=some (2,[.copy],.prompt,true,false) ∧
    display [give .notice,give (.copy pages),give (.annex 0 0 act),give (.annex 0 0 act)]
      pages=some (4,[.annex 0 1],.prompt,true,false) ∧
    display first {amended with main:={amended.main with inventoryKnown:=false}}=
      some (4,[],.prompt,false,false) ∧
    display first amended early .actual none=some (4,[],.unclear,true,true) ∧
    display first amended early .actual (some ⟨10,1⟩)=none := by
  repeat' first | apply And.intro | rfl

theorem arrivalMode :
    arrival .actual bank late 8 deemed.main=.uncertain ∧
    arrival .equivalent bank late 8 deemed.main=.arrived main ∧
    arrival .actual bank late 8 {sheet with delivery:=.unproved}=.uncertain ∧
    arrival .actual bank late 8 {sheet with delivery:=.notDelivered}=.pending ∧
    arrival .actual bank late 8 {sheet with toParty:=2}=.wrong ∧
    arrival .actual bank late 8 {sheet with fromParty:=4}=.wrong ∧
    arrival .actual bank late 8 {sheet with delivery:=.received ⟨8,1⟩}=.wrong ∧
    arrival .actual bank ⟨11,0⟩ 8 sheet=.pending ∧
    arrival .actual bank main 8 sheet=.arrived main ∧
    (display first batch ⟨11,0⟩).isNone=true := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Review.Principal.Example
