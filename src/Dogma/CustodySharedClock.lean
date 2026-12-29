import Dogma.CustodyAnswer




set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference

def answered (i : Input) (o : Offer) (a : Reply) :=
  a.address.event == o.act.uid && a.address.debt == o.act.what.forKey &&
  a.address.sender == o.act.what.recipient && a.address.recipient == o.act.what.giver &&
  o.act.time.through a.address.whenAt && a.address.whenAt.through i.ledger.file.cut

def Addressed (i : Input) (o : Offer) (a : Reply) :=
  a.address.event = o.act.uid ∧ a.address.debt = o.act.what.forKey ∧
  a.address.sender = o.act.what.recipient ∧ a.address.recipient = o.act.what.giver ∧
  o.act.time.through a.address.whenAt = true ∧ a.address.whenAt.through i.ledger.file.cut = true

theorem addressed (i o a) : answered i o a = true ↔ Addressed i o a := by
  simp [answered,Addressed,and_assoc]

def inTime (u : Relation) (d : DebtPaper) (q : Address) (x : Book) (o : Offer) :=
  x.reports.all (beforeReturn u d q) &&
  o.reply.all (fun r => statedNumber r != some d.number || precedes u q.whenAt r.address.whenAt)

def Timely (u : Relation) (d : DebtPaper) (q : Address) (x : Book) (o : Offer) :=
  (∀ r ∈ x.reports, BeforeReturn u d q r) ∧
  ∀ a, o.reply = some a → statedNumber a = some d.number →
    precedes u q.whenAt a.address.whenAt = true

theorem timely (u d q x o) : inTime u d q x o = true ↔ Timely u d q x o := by
  cases e : o.reply with
  | none => simp [inTime,Timely,List.all_eq_true,prior,e,Option.all]
  | some a =>
    by_cases h : statedNumber a = some d.number <;>
      simp [inTime,Timely,List.all_eq_true,prior,e,Option.all,h]



def plain (o : Offer) := {o with reply:=none}
def checkClock (u : Relation) (cs : Citations) (x : Book) (o : Offer) :=
  o.papers.original.all fun d => o.papers.request.all fun q =>
    !decide ((o.act.uid,d.number) ∈ cs) || inTime u d q x o

def Clock (u : Relation) (cs : Citations) (x : Book) (o : Offer) :=
  ∀ d q, o.papers.original = some d → o.papers.request = some q →
    (o.act.uid,d.number) ∈ cs → Timely u d q x o

theorem clock_iff (u cs x o) : checkClock u cs x o = true ↔ Clock u cs x o := by
  cases d : o.papers.original with
  | none => simp [Clock,checkClock,d,Option.all]
  | some p =>
    by_cases h : (o.act.uid,p.number) ∈ cs <;> cases q : o.papers.request <;>
      simp [Clock,checkClock,d,q,h,Option.all,timely]

def ok (u : Relation) (cs : Citations) (v : When) (i : Input) (x : Book) (o : Offer) :=
  checkClock u cs x o && o.reply.all (answered i o) &&
  (retained i.ledger x o || Denials.second v i x o || admitAt u cs v i x (plain o))

def Allowed (u : Relation) (cs : Citations) (v : When) (i : Input) (x : Book) (o : Offer) :=
  Clock u cs x o ∧ (∀ a, o.reply = some a → Addressed i o a) ∧
  ((Unspent i.ledger x o ∨ Denials.Separate v i x o) ∨ CiteAt u cs v i x (plain o))

theorem ok_iff (u cs v i x o) : ok u cs v i x o = true ↔ Allowed u cs v i x o := by
  have a : o.reply.all (answered i o) = true ↔ ∀ r, o.reply = some r → Addressed i o r := by
    cases o.reply <;> simp [Option.all,addressed]
  simp only [ok,Allowed,Bool.and_eq_true,Bool.or_eq_true,clock_iff,a,retained_iff,
    Denials.second_iff,cite,and_assoc]

def start (u : Relation) (cs : Citations) (v : When) (i : Input) : Option Book := do
  let x ← Copies.audit u i.ledger
  if i.offer.all (ok u cs v i x) then some x else none

def Checked (u cs v) (i : Input) (x : Book) :=
  Copies.RecordedAt u i.ledger x ∧ ∀ o, i.offer = some o → Allowed u cs v i x o

theorem start_iff (u cs v i x) : start u cs v i = some x ↔ Checked u cs v i x := by
  simp only [start,Checked,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Copies.audit_iff]
  cases i.offer <;> simp [Option.all,ok_iff]

def screen (u : Relation) (cs : Citations) (w : Past.Sequence) (clock : Window)
    (v : When) (scope : Scope) (c : Cause) (i : Input) :=
  (start u cs v i).map fun x =>
    (Past.history w v i x,decideOn clock v scope c (Past.screened w v i x) x)

theorem screen_iff (u cs w clock v scope c i h r) :
    screen u cs w clock v scope c i = some (h,r) ↔
      ∃ x, Checked u cs v i x ∧ Past.history w v i x = h ∧
        decideOn clock v scope c (Past.screened w v i x) x = r := by
  simp only [screen,Option.map_eq_some',start_iff,Prod.mk.injEq]

theorem range_iff (u cs w clock v scope c i z) :
    (screen u cs w clock v scope c i).bind (fun y => y.2.protectedPart) = some z ↔
      ∃ x, Checked u cs v i x ∧ Covered clock v scope (Past.screened w v i x) x z := by
  simp only [screen,←start_iff,←During.allowed_iff]
  cases start u cs v i <;> simp [decideOn,Option.map,Option.bind]

theorem compare {u cs w clock v scope c i h r} (j : screen u cs w clock v scope c i = some (h,r))
    {o d q} (t : i.offer = some o) (a : o.papers.original = some d)
    (b : o.papers.request = some q) (k : (o.act.uid,d.number) ∈ cs) :
    ∃ x, Copies.RecordedAt u i.ledger x ∧ Timely u d q x o ∧
      total i.ledger.entries + r.account.left = r.account.original.units := by
  obtain ⟨x,f,_,rfl⟩ := (screen_iff ..).mp j
  exact ⟨x,f.1,(f.2 o t).1 d q a b k,(Copies.money f.1 v).2⟩

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared
