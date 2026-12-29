import Dogma.RateTrials



set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Dogma.Overdue.GroundProof

inductive Record where
  | held (balance : Nat) (rightToKeep : Evidence)
  | returnDue (toReturn : Nat) (avoided : Evidence)
  | credit (transfer : Delivery) (withoutBasis : Evidence)
  | saving (whoseExpense : Person) (amount : Nat) (withoutBasis : Evidence)
  | named (kind : Key) (pastDue : Evidence)
  deriving DecidableEq, Repr

structure Finding where
  debt : Bond
  decision : Key
  dated : Moment
  first : Option Nat
  evidence : Item Record
  occurrence : Option Moment
  deriving DecidableEq, Repr

def supports (b : Bond) (c : Cause) (r : Record) :=
  match c,r with
  | .retention,.held n e => decide (b.units ≤ n) && e == Evidence.no
  | .evasion,.returnDue n e => n==b.units && e == Evidence.yes
  | .received,.credit x e => b.basis==Ground.enrichment && x.forKey==b.source &&
    x.giver==b.creditor && x.recipient==b.debtor && x.object==b.object && x.units==b.units && e == Evidence.yes
  | .saved,.saving p n e => b.basis==Ground.enrichment &&
    p==b.creditor && n==b.units && e == Evidence.yes
  | .other k,.named j e => k==j && e == Evidence.yes
  | _,_ => false

def Supported (b : Bond) (c : Cause) (r : Record) :=
  (c=.retention ∧ ∃ n, r=.held n .no ∧ b.units≤n) ∨
  (c=.evasion ∧ r=.returnDue b.units .yes) ∨
  (c=.received ∧ b.basis=.enrichment ∧
    r=.credit ⟨b.source,b.creditor,b.debtor,b.object,b.units⟩ .yes) ∨
  (c=.saved ∧ b.basis=.enrichment ∧ r=.saving b.creditor b.units .yes) ∨
  (∃ k, c=.other k ∧ r=.named k .yes)

theorem supports_iff (b c r) : supports b c r=true ↔ Supported b c r := by
  cases c <;> cases r <;> simp [supports,Supported,and_assoc]
  · exact and_comm
  · rename_i d _
    cases d
    simp [and_assoc]
  · intro _
    exact eq_comm





def triggered (c : Cause) := c==.received || c==.saved

def onset (l : Book) (f : Finding) :=
  if triggered l.reason.cause then f.occurrence else some f.evidence.time

def chronology (l : Book) (f : Finding) (d : Nat) :=
  (onset l f).any fun t =>
    t.through f.evidence.time && decide (t.day≤d) &&
    (!triggered l.reason.cause || l.payments.all fun e =>
      !l.reason.debt.direct e || t.earlier e.time)

def Chronological (l : Book) (f : Finding) (d : Nat) :=
  ∃ t, onset l f=some t ∧ t.through f.evidence.time=true ∧ t.day≤d ∧
    (triggered l.reason.cause=true →
      ∀ e ∈ l.payments, Qualifies l.reason.debt e → t.earlier e.time=true)

theorem chronology_iff (l f d) : chronology l f d=true ↔ Chronological l f d := by
  cases a : onset l f <;> cases b : triggered l.reason.cause <;>
    simp [chronology,Chronological,Option.any,a,b,List.all_eq_true,← direct_iff,and_assoc]
  all_goals
    intro _ _
    apply forall_congr'; intro e
    apply forall_congr'; intro _
    cases l.reason.debt.direct e <;> simp

def check (l : Book) (f : Finding) (atTime : Moment) :=
  f.debt==l.reason.debt && f.evidence.deal==f.debt.deal && f.decision != f.evidence.uid &&
  f.evidence.time.through f.dated && f.dated.through atTime &&
  f.first==l.reason.first && f.first.any (fun d => chronology l f d && decide (d≤atTime.day)) &&
  supports f.debt l.reason.cause f.evidence.what &&
  l.payments.all (fun e => e.uid != f.decision && e.uid != f.evidence.uid)

def Addressed (l : Book) (f : Finding) (s : Moment) :=
  f.debt=l.reason.debt ∧ f.evidence.deal=f.debt.deal ∧ f.decision≠f.evidence.uid ∧
  f.evidence.time.through f.dated=true ∧ f.dated.through s=true ∧
  f.first=l.reason.first ∧ (∃ d, f.first=some d ∧ Chronological l f d ∧ d≤s.day) ∧
  Supported f.debt l.reason.cause f.evidence.what ∧
  ∀ e ∈ l.payments, e.uid≠f.decision ∧ e.uid≠f.evidence.uid

theorem address (l f t) : check l f t=true ↔ Addressed l f t := by
  have a (x : Option Nat) :
      (x.any fun d => chronology l f d && decide (d≤t.day))=true ↔
      ∃ d, x=some d ∧ Chronological l f d ∧ d≤t.day := by
    cases x <;> simp [Option.any,chronology_iff]
  simp only [check,Addressed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    a,supports_iff,List.all_eq_true,and_assoc]

def schedule (v : Injury.Reading) (l : Book) (f : Finding) (atTime : Moment)
    (burden : Nat → Evidence) (d : Nat) : Option Nat :=
  if check l f atTime && decide (d≤atTime.day) then capital v l burden d else none

theorem opens (v l f t r d n) (pos : 0<n) :
    schedule v l f t r d=some n ↔ Addressed l f t ∧ d≤t.day ∧
      ∃ start, begins .presumed l.reason=some start ∧
      Trace.Admissible l.payments ∧ d≤l.complete ∧ start≤d ∧ shortened v l.limit d=false ∧
      r d=.yes ∧ ∃ paid, Received l.reason.debt ⟨d,0⟩ (firstDay l d) paid ∧
        l.reason.debt.units-paid=n := by
  rw [schedule,Defects.if_result,applies _ _ _ _ _ pos]
  simp [address,and_assoc]

theorem noStart (v l f t r d) (u : f.first=none) :
    schedule v l f t r d=none := by simp [schedule,check,u,Option.any]

theorem sameEvent (b c d e) (p : supports b c e=true) (q : supports b d e=true) :
    c=d := by
  cases c <;> cases d <;> cases e <;> simp [supports] at p q ⊢
  all_goals exact p.1.trans q.1.symm

theorem returnAfter (l f s) (h : check l f s=true)
    (b : l.reason.cause=.received ∨ l.reason.cause=.saved) :
    ∃ t, f.occurrence=some t ∧ t.through f.evidence.time=true ∧
      ∀ e ∈ l.payments, Qualifies l.reason.debt e → t.earlier e.time=true := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,⟨t,r,u,_,g⟩,_⟩,_⟩ := (address l f s).mp h
  have a : triggered l.reason.cause=true := by rcases b with p|p <;> simp [triggered,p]
  exact ⟨t,by simpa [onset,a] using r,u,g a⟩

namespace Trial
open Overdue.Trials (debt file)
def claim (c : Cause) :=
  match c with
  | .saved | .received => {debt with basis:=.enrichment}
  | _ => debt

def record (c : Cause) (x : Record) : Finding :=
  ⟨claim c,22,⟨4,2⟩,some 3,⟨21,1,⟨2,3⟩,x⟩,some ⟨2,3⟩⟩
def day (c : Cause) (r : Record) (d := 4) (seen := Moment.mk 5 1) :=
  let l := file 100
  schedule .quotation {l with reason:={l.reason with cause:=c,debt:=claim c}}
    (record c r) seen (fun _ => .yes) d

def paid := Record.credit ⟨1,5,4,.money 9,10000⟩ .yes
def saved := Record.saving 5 10000 .yes
theorem differences :
    day .retention (.held 10000 .no) 3=some 10000 ∧
    day .retention (.held 10000 .no)=some 9900 ∧
    day .retention (.held 10000 .yes)=none ∧
    day .evasion (.held 10000 .no)=none ∧
    day .evasion (.returnDue 10000 .yes)=some 9900 ∧
    day .evasion (.returnDue 10000 .unknown)=none ∧
    day .received paid=some 9900 ∧ day .saved paid=none ∧
    day .saved saved=some 9900 ∧ day .received saved=none ∧
    day .saved (.saving 7 10000 .yes)=none ∧
    day .received (.credit ⟨1,4,5,.money 9,10000⟩ .yes)=none ∧
    day .received (.credit ⟨2,5,4,.money 9,10000⟩ .yes)=none ∧
    day .received (.credit ⟨1,5,4,.money 8,10000⟩ .yes)=none ∧
    day (.other 44) (.named 44 .yes)=some 9900 ∧
    day (.other 44) (.named 45 .yes)=none ∧
    day .saved saved 4 ⟨4,1⟩=none ∧ day .saved saved 2=some 0 := by
  repeat' first | apply And.intro | rfl
def returned (p : Moment) (n : Nat) (o := some (Moment.mk 2 3)) (k := Moment.mk 2 3)
    (toWho := 5) (c := Cause.received) :=
  let l := file n
  let m := Overdue.Trials.remittance toWho p.day p.pos n
  let f := record c (if c=.received then paid else saved)
  schedule .quotation {l with reason:={l.reason with cause:=c,debt:=claim c},payments:=[m]}
    {f with occurrence:=o,evidence:={f.evidence with time:=k}} ⟨5,1⟩ (fun _ => .yes) 3

theorem returns :
    returned ⟨1,1⟩ 4000=none ∧ returned ⟨2,2⟩ 10000=none ∧
    returned ⟨2,3⟩ 4000=none ∧ returned ⟨2,4⟩ 4000=some 6000 ∧
    returned ⟨2,4⟩ 4000 none=none ∧
    returned ⟨2,4⟩ 4000 (some ⟨2,3⟩) ⟨4,1⟩=some 6000 ∧
    returned ⟨2,4⟩ 4000 (some ⟨2,3⟩) ⟨2,2⟩=none ∧
    returned ⟨1,1⟩ 4000 (some ⟨2,3⟩) ⟨2,3⟩ 8=some 10000 ∧
    returned ⟨2,2⟩ 4000 (some ⟨2,3⟩) ⟨2,3⟩ 5 .saved=none ∧
    returned ⟨2,4⟩ 4000 (some ⟨2,3⟩) ⟨2,3⟩ 5 .saved=some 6000 := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Overdue.GroundProof
