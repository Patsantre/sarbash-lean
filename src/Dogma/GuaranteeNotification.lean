import Dogma.GuaranteeDeadline
import Obligations.PerformanceTerm



set_option autoImplicit false
namespace Dogma.Guarantee.Review
inductive Action where | notify | copy | annex (packet index : Nat) deriving DecidableEq, Repr
structure Duty where
  act : Action
  ready : Moment
structure Message where
  doc : Key
  demand : Key
  sender : Person
  recipient : Person
  time : Moment
  tasks : List Action
structure Reference where
  doc : Key
  demand : Key
  guarantor : Person
  principal : Person
  cut : Moment

def valid (r : Reference) (d : Duty) (m : Message) :=
  m.doc==r.doc && m.demand==r.demand && m.sender==r.guarantor && m.recipient==r.principal &&
    d.ready.through m.time && m.time.through r.cut && decide (d.act ∈ m.tasks)

def done (r : Reference) (ms : List Message) (d : Duty) := ms.any (valid r d)
def openTasks (r : Reference) (xs : List Duty) (ms : List Message) :=
  xs.filter (fun d => !done r ms d)

theorem done_iff (r ms d) : done r ms d=true ↔
    ∃ m ∈ ms, m.doc=r.doc ∧ m.demand=r.demand ∧ m.sender=r.guarantor ∧ m.recipient=r.principal ∧
      d.ready.through m.time=true ∧ m.time.through r.cut=true ∧ d.act ∈ m.tasks := by
  simp [done,valid,List.any_eq_true,and_assoc]
theorem remaining (r xs ms d) : d ∈ openTasks r xs ms ↔ d ∈ xs ∧ ¬done r ms d=true := by
  simp [openTasks,List.mem_filter]

inductive Timing where | waiting | prompt | late | unclear | noSeparateDeadline deriving DecidableEq, Repr
inductive Reading where | both | noticeOnly deriving DecidableEq, Repr
def hit (r : Reference) (ms : List Message) (d : Duty) (last : Option Moment) :=
  ms.any (fun m => valid r d m && (m.time==d.ready || last.any (m.time.through ·)))
def timing (r : Reference) (ms : List Message) (d : Duty) (last : Option Moment) (v : Reading) :=
  if v==Reading.noticeOnly && d.act != Action.notify then Timing.noSeparateDeadline
  else if hit r ms d last then .prompt
  else match last with
    | none => .unclear
    | some t => if t.earlier r.cut then .late else .waiting

theorem prompt_iff (r ms d last v) : timing r ms d last v=.prompt ↔
    (v=.both ∨ d.act=.notify) ∧ ∃ m ∈ ms, valid r d m=true ∧
      (m.time=d.ready ∨ ∃ t, last=some t ∧ m.time.through t=true) := by
  have u : hit r ms d last=true ↔ ∃ m ∈ ms, valid r d m=true ∧
      (m.time=d.ready ∨ ∃ t, last=some t ∧ m.time.through t=true) := by
    cases last <;> simp [hit,List.any_eq_true,Option.any]
  rw [← u]
  cases v <;> cases a : d.act <;> cases last <;>
    simp [timing,a] <;> split <;> simp
def ref : Reference := ⟨5,8,3,2,⟨14,2⟩⟩
def request : Duty := ⟨.notify,⟨13,1⟩⟩
def copy : Duty := ⟨.copy,⟨13,1⟩⟩
def sheets := [request,copy,⟨.annex 1 0,⟨14,1⟩⟩]
def note (d i : Nat) := Message.mk 5 8 3 2 ⟨d,i⟩ [.notify,.copy,.annex 1 0]
def rightNow := {note 13 1 with tasks:=[.notify]}
def late := {note 20 1 with tasks:=[.copy,.annex 1 0]}
def later := {ref with cut:=⟨20,1⟩}
theorem copied :
    (openTasks ref sheets [note 13 1]).map Duty.act=[.annex 1 0] ∧
    (openTasks ref sheets [note 13 1,note 14 1]).length=0 ∧
    (openTasks ref sheets [{note 14 1 with demand:=9}]).length=3 ∧
    (openTasks ref sheets [{note 14 1 with recipient:=7}]).length=3 ∧
    timing later [rightNow,late] request none .both=.prompt ∧
    timing later [rightNow,late] copy none .both=.unclear ∧
    timing later [rightNow,late] copy (some ⟨13,2⟩) .both=.late ∧
    timing later [rightNow,late] copy (some ⟨13,2⟩) .noticeOnly=.noSeparateDeadline ∧
    done later [rightNow,late] copy=true ∧ done ref [rightNow,late] copy=false := by
  repeat' first | apply And.intro | rfl

def priorNotice (d i correct bounded : Nat) :=
  let msg := {note d i with recipient:=if correct=1 then 2 else 9}
  let ms := if d=0 then [] else [msg]
  let endAt := if bounded=1 then some (Moment.mk 13 2) else none
  let n := match timing ref ms request endAt .both with
    | .prompt => 1 | .late => 2 | .unclear => 3 | _ => 9
  [n,(openTasks ref sheets ms).length,(done ref ms request).toNat]
end Dogma.Guarantee.Review
