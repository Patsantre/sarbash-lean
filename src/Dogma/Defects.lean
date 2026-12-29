import Dogma.ForeignTender
import Dogma.TransferConsent



set_option autoImplicit false
namespace Dogma.Defects
open Actor

inductive Reading where | context | literal
  deriving Repr, DecidableEq

structure Case where
  frame : Frame
  delivered : Bool
  defect : Bool
  otherStatute : Bool
  separateLapse : Bool
  deadline : Moment
  asOf : Moment
  deriving Repr, DecidableEq



def claimObject : Object → Bool
  | .right _ => true
  | _ => false

theorem claim_iff (o) : claimObject o=true ↔ ∃ k, o=Object.right k := by
  cases o <;> simp [claimObject]

def harmKind (c : Case) :=
  c.delivered && c.defect && !Foreign.money c.frame.principal.object &&
  !claimObject c.frame.principal.object && c.frame.same && c.frame.proposal.time.through c.asOf

def Bad (c : Case) :=
  c.delivered = true ∧ c.defect = true ∧
  (¬∃ k, c.frame.principal.object = .money k) ∧
  (¬∃ k, c.frame.principal.object = .right k) ∧ Same c.frame ∧
  c.frame.proposal.time.through c.asOf = true

theorem bad_iff (c : Case) : harmKind c = true ↔ Bad c := by
  simp [harmKind,Bad,← Foreign.money_iff,← claim_iff,← same_iff,and_assoc]



structure Damage where
  event : Key
  victim : Person
  asset : Nat
  lost : Nat
  causedByMixing : Bool
  deriving DecidableEq, Repr

def loss (c : Case) (z : Damage) :=
  harmKind c && z.causedByMixing && z.event == c.frame.proposal.uid &&
  z.victim == c.frame.principal.creditor && decide (0 < z.lost)

theorem link_iff (c : Case) (z : Damage) :
    loss c z = true ↔ Bad c ∧ z.causedByMixing = true ∧ z.event = c.frame.proposal.uid ∧
    z.victim = c.frame.principal.creditor ∧ 0 < z.lost := by
  simp [loss,bad_iff,and_assoc]

def target (r : Frame) (direct : Bool) :=
  if !r.intact then none else if r.remote then
    if r.assigned && !direct then some r.principal.debtor else some r.proposal.what.giver
  else if actor r.jobs r.principal r.proposal == r.principal.debtor then some r.principal.debtor
  else none

def Responsible (r : Frame) (direct : Bool) (p : Person) :=
  r.intact=true ∧ ((Outsider r ∧ ((Commissioned r ∧ direct = false ∧ p = r.principal.debtor) ∨
    ((¬Commissioned r ∨ direct = true) ∧ p = r.proposal.what.giver))) ∨
  (¬Outsider r ∧ (r.proposal.what.giver = r.principal.debtor ∨
    ∃ j ∈ r.jobs, Service j r.principal r.proposal) ∧ p = r.principal.debtor))

theorem target_iff (r : Frame) (d : Bool) (p : Person) :
    target r d = some p ↔ Responsible r d p := by
  simp only [Responsible,← own_act,← remote_iff,← assigned_iff,target]
  cases r.intact
  · simp
  by_cases z : actor r.jobs r.principal r.proposal = r.principal.debtor <;>
    cases r.remote <;> cases r.assigned <;> cases d <;> simp [z] <;> exact eq_comm

def statute (v : Reading) (c : Case) := c.otherStatute || v == .literal

def quality (v : Reading) (c : Case) :=
  if harmKind c then target c.frame (statute v c) else none

theorem quality_iff (v : Reading) (c : Case) (p : Person) :
    quality v c = some p ↔ Bad c ∧ Responsible c.frame (statute v c) p := by
  simp only [quality,← target_iff,← bad_iff]
  cases harmKind c <;> simp

theorem notPhysical (v) (c : Case) (k) (h : c.frame.principal.object=Object.right k) :
    quality v c=none := by
  simp [quality,harmKind,h,claimObject]

theorem if_result {α : Type} (P : Prop) [Decidable P] (x : Option α) (p : α) :
    (if P then x else none) = some p ↔ P ∧ x = some p := by
  by_cases h : P <;> simp [h]

def delay (c : Case) : Option Person :=
  if c.separateLapse && c.deadline.earlier c.asOf then some c.frame.principal.debtor else none

theorem delay_iff (c : Case) (p : Person) :
    delay c = some p ↔ c.separateLapse = true ∧ c.deadline.earlier c.asOf = true ∧
    c.frame.principal.debtor = p := by
  simp [delay,if_result,and_assoc]





def atDeadline (c : Case) :=
  let b := c.frame.principal


  {c.frame with proposal:=⟨0,b.deal,c.deadline,
    ⟨b.key,c.frame.proposal.what.giver,b.creditor,b.object,b.units⟩⟩}





def arrived (c : Case) :=
  let b := c.frame.principal
  let x := c.frame.proposal
  c.delivered && x.time.through c.asOf && x.deal==b.deal &&
    x.what.forKey==b.key && x.what.recipient==b.creditor && decide (0 < x.what.units)

theorem arrival_iff (c) : arrived c=true ↔
    c.delivered=true ∧ c.frame.proposal.time.through c.asOf=true ∧
    c.frame.proposal.deal=c.frame.principal.deal ∧
    c.frame.proposal.what.forKey=c.frame.principal.key ∧
    c.frame.proposal.what.recipient=c.frame.principal.creditor ∧ 0<c.frame.proposal.what.units := by
  simp [arrived,and_assoc]

def orderedBy (r : Frame) :=
  Trace.ordered (opened r) &&
  (opened r).all (fun x => !instructs r.principal r.proposal x ||
    x.time.earlier r.proposal.time) &&
  r.directions.any (instructs r.principal r.proposal)

def Ordered (r : Frame) :=
  Trace.Admissible (opened r) ∧
    (∀ x ∈ opened r, Instruction r.principal r.proposal x →
      x.time.earlier r.proposal.time=true) ∧
    ∃ x ∈ r.directions, Instruction r.principal r.proposal x

theorem byDeadline (r) : orderedBy r=true ↔ Ordered r := by
  have u (p q : Bool) : (!p || q)=true ↔ (p=true → q=true) := by cases p <;> simp
  simp only [orderedBy,Ordered,Trace.ordered_iff,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true,u,instructions_iff,and_assoc]

def answerFor (r : Frame) (direct : Bool) :=
  if r.remote && direct then r.proposal.what.giver else r.principal.debtor

def absence (c : Case) :=
  let r := atDeadline c
  if r.same && orderedBy r && r.proposal.what.giver != r.principal.creditor &&
      r.proposal.what.giver != r.principal.debtor && !arrived c &&
      c.deadline.earlier c.asOf then
    some (answerFor r c.otherStatute) else none

theorem absence_iff (c : Case) (p : Person) :
    absence c = some p ↔
      let r := atDeadline c
      Same r ∧ Ordered r ∧ r.proposal.what.giver≠r.principal.creditor ∧
        r.proposal.what.giver≠r.principal.debtor ∧ arrived c = false ∧
        c.deadline.earlier c.asOf = true ∧ answerFor r c.otherStatute=p := by
  simp [absence,if_result,byDeadline,same_iff,and_assoc]

structure Link where
  order : Key
  debt : Key
  performer : Person
  occasion : Moment
  caused : Evidence
  deriving Repr, DecidableEq

def linked (c : Case) (l : Link) :=
  let r := atDeadline c
  l.debt == r.principal.key && l.performer == r.proposal.what.giver && l.occasion == c.deadline &&
  Trace.ordered (opened r) && r.directions.any (fun a =>
    a.uid == l.order && instructs r.principal r.proposal a)

def because (c : Case) (l : Link) :=
  if linked c l && l.caused == Evidence.yes then absence c else none

theorem reason (c : Case) (l : Link) (p : Person) :
    because c l=some p ↔
    l.debt=c.frame.principal.key ∧ l.performer=c.frame.proposal.what.giver ∧
    l.occasion=c.deadline ∧ Trace.Admissible (opened (atDeadline c)) ∧
    (∃ a ∈ c.frame.directions, a.uid=l.order ∧
      Instruction c.frame.principal (atDeadline c).proposal a) ∧
    l.caused=.yes ∧ absence c=some p := by
  simp [because,if_result,linked,Trace.ordered_iff,List.any_eq_true,instructions_iff,
    atDeadline,and_assoc]

def both (v : Reading) (c : Case) := (quality v c, delay c)
theorem both_iff (v : Reading) (c : Case) (p q : Person) :
    both v c = (some p,some q) ↔ Bad c ∧ Responsible c.frame (statute v c) p ∧
    c.separateLapse = true ∧ c.deadline.earlier c.asOf = true ∧
    c.frame.principal.debtor = q := by
  simp [both,quality_iff,delay_iff,and_assoc]

theorem collision (c : Case) (h : Bad c) (t : Outsider c.frame)
    (a : Commissioned c.frame) (s : c.otherStatute = false) :
    quality .context c = some c.frame.principal.debtor ∧
    quality .literal c = some c.frame.proposal.what.giver ∧
    ¬∃ p, quality .context c = some p ∧ quality .literal c = some p := by
  have z := t.1
  simp [quality,target,statute,(bad_iff _).mpr h,(remote_iff _).mpr t,(assigned_iff _).mpr a,a.1,s,z]

theorem agreement (c : Case) (a : ¬Commissioned c.frame ∨ c.otherStatute = true) :
    quality .context c = quality .literal c := by
  rw [← assigned_iff] at a
  rcases a with h | h <;> simp [quality,statute,target,h]

def incident (obj : Object) (assigned special defect : Bool) (day : Nat) (own : Bool) : Case :=
  let f := forDebtor obj 30 6 100
  ⟨{f with directions:=if assigned then [instruction true false] else []},
    true,defect,special,own,⟨8,9⟩,⟨day,9⟩⟩

def supply := incident (.thing 6) false false true 10 true
def work := incident (.work 1) true false true 8 false

theorem samples :
    both .context supply = (some 30,some 10) ∧
    both .literal supply = (some 30,some 10) ∧
    loss supply ⟨8,20,61,15,true⟩ = true ∧
    loss supply ⟨7,20,61,15,true⟩ = false ∧
    loss supply ⟨8,20,61,15,false⟩ = false ∧
    both .literal (incident (.money 1) false false true 10 true) = (none,some 10) ∧
    both .context work = (some 10,none) ∧ both .literal work = (some 30,none) ∧
    quality .context {work with otherStatute:=true} = some 30 ∧
    quality .literal {work with frame:={work.frame with jobs:=[staff]}} = some 10 ∧
    quality .literal {work with delivered:=false} = none ∧
    absence {work with delivered:=false,asOf:=⟨10,9⟩} = some 10 ∧
    absence {work with delivered:=false,otherStatute:=true,asOf:=⟨10,9⟩} = some 30 := by decide

def notPerformed (onDay supposed : Nat) :=
  let f := work.frame
  {work with delivered:=false,asOf:=⟨10,9⟩,frame:={f with
    proposal:={f.proposal with time:=⟨supposed,0⟩}
    directions:=[{instruction true false with time:=⟨onDay,1⟩}]}}

theorem notYet :
    absence (notPerformed 11 12)=none ∧ absence (notPerformed 11 14)=none ∧
    absence (notPerformed 9 12)=none ∧ absence (notPerformed 7 3)=some 10 ∧
    because (notPerformed 7 12) ⟨6,7,30,⟨8,9⟩,.yes⟩=some 10 ∧
    because (notPerformed 7 12) ⟨6,7,30,⟨8,9⟩,.unknown⟩=none ∧
    because (notPerformed 7 12) ⟨6,7,31,⟨8,9⟩,.yes⟩=none := by decide

end Dogma.Defects
