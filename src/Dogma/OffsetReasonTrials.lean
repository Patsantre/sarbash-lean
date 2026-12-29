import Dogma.OffsetReasons
import Dogma.OffsetMandateTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Dogma.Offset.Register.Audit.Detail.Test
open Dogma.Offset.Register.Tests

def data (f : Hearing.File) (matching := true) : Registry :=
  {source with acts:=fun i => if i=32 then some f else application i
               copies:=fun i =>
                 if i=132 && matching then some ⟨32,f.d.notice.what⟩ else documents i}

def ordinary := effective 32 10 20 1
def message (s : Statement) := {ordinary with d:=changeNotice ordinary.d s}
def changeNumber := message {ordinary.d.notice.what with active:=19}
def changeParty := message {ordinary.d.notice.what with fromParty:=8}
def two := {message {ordinary.d.notice.what with active:=19,fromParty:=8} with prohibited:=true}

def view (f : Hearing.File) (p : Policy := {}) (m := true) :=
  let docs := Copies.grounded (fun _ => some (version f))
  (audit docs (data f m) p [q] ⟨3,1⟩).map fun a =>
    (a.1.ledger.seen 32,a.1.ledger.offset 10,a.1.failure,
       a.2.map fun w => w.2.map fun u => (u.right,u.obstacles,u.decision))

def result (e : Evidence) (xs : List Fault) (d : Finding) (halt := false) (n := 0) :=
  some (!halt,n,if halt then some (42,Issue.recorded .unresolved) else none,[some (e,xs,d)])

theorem objections :
    view ordinary=result .yes [] (.amount (.posted 1)) false 1 ∧
    view {ordinary with prohibited:=true}=result .yes [.veto] .blocked ∧
    view {ordinary with availableRight:=.no}=result .no [] .blocked ∧
    view changeNumber=result .yes [.activeKey] .blocked ∧
    view changeParty=result .yes [.fromParty] .blocked ∧
    view two=result .yes [.veto,.fromParty,.activeKey] .blocked ∧
    view changeNumber {} false=some (false,0,some (42,.recorded (.altered 132)),[none]) := by
  repeat' first | apply And.intro | rfl

theorem information :
    view {ordinary with availableRight:=.unknown}=result .unknown [] .unknown true ∧
    view {ordinary with availableRight:=.unknown,prohibited:=true}=
      result .unknown [.veto] .blocked ∧
    view {ordinary with availableRight:=.conflict}=result .conflict [] .conflict true ∧
    view {ordinary with availableRight:=.conflict,prohibited:=true}=
      result .conflict [.veto] .conflict true ∧
    view ordinary {volume:=.partialOpen}=result .yes [] (.amount .undecided) true ∧
    view ordinary {law:={view:={early:=.carryForward}}}=result .yes [] .postpone true := by
  repeat' first | apply And.intro | rfl

def history (f : Hearing.File) :=
  (audit .filed (data f) {} [x,q,receipt 43 132 4 1] ⟨4,1⟩).map fun a =>
    (a.1.ledger.offset 20,a.1.failure,a.2.map fun w => (w.1,w.2.map Report.decision))

theorem priorRows :
    history {ordinary with availableRight:=.unknown}=
      some (3,some (42,.recorded .unresolved),[(41,some (.amount (.posted 3))),(42,some .unknown)]) ∧
    history two=some (3,none,[(41,some (.amount (.posted 3))),(42,some .blocked),(43,none)]) ∧
    ((audit (.grounded (fun _ => some (version (Mandate.Check.third (grant false)))))
        (Mandate.Check.cabinet (grant false)) {} [receipt 81 130 10 1 20] ⟨10,1⟩).map
        fun a => a.2.map fun w => w.2.map Report.obstacles)=some [some [.lacksAuthority]] := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Audit.Detail.Test
