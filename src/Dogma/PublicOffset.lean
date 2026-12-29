import Dogma.ThirdOffset
import Dogma.OffsetClock




set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
namespace Dogma.Offset.Public
open Revision

structure Packet where
  entry : Integrated.Request
  opening : Life.Event
  posting : Life.Event
  pair : Pair
  posted : Nat

def asOf (u : Packet) : Moment := Clock.fromLife u.posting
def claim (u : Packet) := u.pair.passive.b
def file (u : Packet) := u.entry.input.offsets
def raw (u : Packet) := u.entry.input.story.raw

def strip (u : Packet) :=
  let d := claim u
  (raw u).events == [u.opening,u.posting] &&
  u.opening.id != u.posting.id && Life.before u.opening u.posting &&
  (Clock.fromLife u.opening).through u.pair.notice.time &&
  u.opening.fact == .opened && u.opening.debt == d.key &&
  u.posting.debt == d.key && u.posting.fact == .offsetApplied d.debtor u.posted &&
  decide (u.posting.day ≤ (raw u).asOf) &&
  (raw u).terms.debt == d.key && (raw u).terms.creditor == d.creditor &&
  (raw u).terms.original == d.debtor && (raw u).terms.principal == d.units

def Strip (u : Packet) :=
  let d := claim u
  (raw u).events = [u.opening,u.posting] ∧
  u.opening.id ≠ u.posting.id ∧ Life.before u.opening u.posting = true ∧
  (Clock.fromLife u.opening).through u.pair.notice.time = true ∧
  u.opening.fact = .opened ∧ u.opening.debt = d.key ∧ u.posting.debt = d.key ∧
  u.posting.fact = .offsetApplied d.debtor u.posted ∧ u.posting.day ≤ (raw u).asOf ∧
  (raw u).terms.debt = d.key ∧ (raw u).terms.creditor = d.creditor ∧
  (raw u).terms.original = d.debtor ∧ (raw u).terms.principal = d.units

theorem strip_iff (u : Packet) : strip u = true ↔ Strip u := by
  simp [strip,Strip,and_assoc]

def convert (m : Obligations.Surety.Moment) : Moment := ⟨m.day,m.withinDay⟩



def data (u : Packet) (s : Mixed.B.Statement) (t : Mixed.B.Title) :=
  let n := u.pair.notice.what
  s.title == n.active && s.declared == n.amount && s.byWhom == n.fromParty &&
  (s.received.map convert) == n.received && (convert s.known).through (asOf u) &&
  t.holder == u.pair.active.b.creditor && t.face == u.pair.active.b.units &&
  (convert t.available).through (n.received.getD u.pair.notice.time) &&
  s.reciprocal == some (reciprocal u.pair.active.b u.pair.passive.b) &&
  s.homogeneous == some true && s.termsMet == some true && s.allowed == some true &&
  s.valid == some true

def Consistent (u : Packet) (s : Mixed.B.Statement) (t : Mixed.B.Title) :=
  let n := u.pair.notice.what
  s.title = n.active ∧ s.declared = n.amount ∧ s.byWhom = n.fromParty ∧
  s.received.map convert = n.received ∧ (convert s.known).through (asOf u) = true ∧
  t.holder = u.pair.active.b.creditor ∧ t.face = u.pair.active.b.units ∧
  (convert t.available).through (n.received.getD u.pair.notice.time) = true ∧
  s.reciprocal = some (reciprocal u.pair.active.b u.pair.passive.b) ∧
  s.homogeneous = some true ∧ s.termsMet = some true ∧ s.allowed = some true ∧
  s.valid = some true

theorem data_iff (u : Packet) (s : Mixed.B.Statement) (t : Mixed.B.Title) :
    data u s t = true ↔ Consistent u s t := by
  simp [data,Consistent,and_assoc]

def evidence (u : Packet) :=
  (file u).ref u.posting.id == some u.pair.notice.uid &&
  ((file u).statements u.pair.notice.uid).any fun s =>
    ((file u).titles s.title).any fun t => data u s t

def Documents (u : Packet) :=
  (file u).ref u.posting.id = some u.pair.notice.uid ∧
    ∃ s t, (file u).statements u.pair.notice.uid = some s ∧
      (file u).titles s.title = some t ∧ Consistent u s t

theorem evidence_iff (u : Packet) : evidence u = true ↔ Documents u := by
  have test {α : Type} (x : Option α) (p : α → Bool) :
      x.any p = true ↔ ∃ a, x = some a ∧ p a = true := by cases x <;> simp [Option.any]
  simp only [evidence,Documents,Bool.and_eq_true,beq_iff_eq,test,data_iff]
  exact ⟨fun ⟨h,s,a,t,b,g⟩ => ⟨h,s,t,a,b,g⟩,fun ⟨h,s,t,a,b,g⟩ => ⟨h,s,a,t,b,g⟩⟩

def validate (v : Reading) (u : Packet) :=
  if strip u && evidence u then
    (single v u.pair (asOf u)).bind fun b => if b.net = u.posted then some b else none
  else none

def review (v : Reading) (u : Packet) (p : Integrated.Policy) :=
  (Integrated.evaluate u.entry p,validate v u)

theorem public_iff (v : Reading) (u : Packet) (p : Integrated.Policy) (b : Bal) :
    (review v u p).2 = some b ↔
    Strip u ∧ Documents u ∧ Eligible v u.pair (asOf u) ∧
    Consumed (sheet u.pair).start b u.pair.notice.what.amount ∧ b.net = u.posted := by
  rw [← @and_assoc (Eligible v u.pair (asOf u)) _ _,← one_iff]
  simp only [review,validate]
  split
  · next h =>
    rw [Bool.and_eq_true,strip_iff,evidence_iff] at h
    cases single v u.pair (asOf u) with
    | none => simp
    | some x =>
      simp only [Option.bind,Option.some.injEq,h.1,h.2,true_and]
      split <;> simp_all <;> intro he <;> cases he <;> assumption
  · next h =>
    rw [Bool.and_eq_true,strip_iff,evidence_iff] at h
    exact ⟨(fun he => by cases he),fun ⟨a,c,_⟩ => False.elim (h ⟨a,c⟩)⟩

def dossier (d : Pair) (who : Nat) (isMutual : Bool) : Packet :=
  ⟨ForeignOffset.Probe.request 10 who who isMutual,⟨1,7,1,1,.opened⟩,
    ForeignOffset.Probe.posted 10 60,d,60⟩
def proper := dossier good 30 false

def lateTitle : Packet :=
  let p := proper.entry
  let f := {p.base.offsets with titles:=fun _ => some ⟨30,60,⟨10,2⟩⟩}
  {proper with entry:={p with base:={p.base with offsets:=f}}}

theorem new_case :
    (review {} proper Integrated.strict).1 =
      .error (.history (.primary (.offset (.rejected 2 .signer)))) ∧
    (review {} proper Integrated.strict).2 = some ⟨40,0,0,60⟩ ∧
    (review {} (dossier ordinary 10 true) Integrated.strict).2 = some ⟨40,0,0,60⟩ ∧
    (review {} (dossier good 10 true) Integrated.strict).2 = none ∧
    (review {} (dossier good 30 true) Integrated.strict).2 = none ∧
    (review {} lateTitle Integrated.strict).2 = none ∧
    (review {} {proper with posted:=59} Integrated.strict).2 = none ∧
    (review {} {proper with pair:={good with delegated:=none}} Integrated.strict).2 = none ∧
    (review {} {proper with pair:=bar .lifeHealth} Integrated.strict).2 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Public
