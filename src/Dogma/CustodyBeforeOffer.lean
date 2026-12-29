import Dogma.CustodySharedReport



set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared.PreRequest
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference

inductive Timing where
  | forecast
  | fromOffer
  deriving Repr, DecidableEq

def early (o : Offer) :=
  o.papers.original.isSome && o.papers.request.any fun q => q.whenAt.earlier o.act.time

theorem early_iff (o) : early o = true ↔
    ∃ d q, o.papers.original = some d ∧ o.papers.request = some q ∧
        q.whenAt.earlier o.act.time = true := by
  cases h : o.papers.original <;> cases j : o.papers.request <;>
    simp [early,h,j,Option.any]

def referring (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) (d : DebtPaper) (p : Protest) (q : Address) :=
  let a := i.ledger
  linked a d && p.denial.act==.issue && o.reply.isNone && o.papers.available &&
    decide ((o.act.uid,d.number) ∈ cs) && identifies a.file x.base o.act.time o.papers p &&
    q.event==o.act.uid && q.debt==x.base.key && q.sender==x.base.debtor &&
    q.recipient==x.base.creditor && q.whenAt.earlier o.act.time &&
    q.whenAt.through p.denial.address.whenAt && relates x.base d q.whenAt &&
    Denials.direction a x o p && x.reports.all (beforeReturn u d q) &&
    i.prior.all (Denials.was v a x o)

def Referring (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) (d : DebtPaper) (p : Protest) (q : Address) :=
  let a := i.ledger
  Stable a d ∧ p.denial.act=.issue ∧ o.reply=none ∧ o.papers.available=true ∧
    (o.act.uid,d.number) ∈ cs ∧ Identifies a.file x.base o.act.time o.papers p ∧
    q.event=o.act.uid ∧ q.debt=x.base.key ∧ q.sender=x.base.debtor ∧
    q.recipient=x.base.creditor ∧ q.whenAt.earlier o.act.time=true ∧
    q.whenAt.through p.denial.address.whenAt=true ∧ Issued x.base d q.whenAt ∧
    Directed (Portion.checked (tender a x o) (request a o p)).scene p.denial.address ∧
    (∀ r ∈ x.reports,BeforeReturn u d q r) ∧
    (∀ b,i.prior=some b → Denials.Was v a x o b)

theorem referring_iff (u cs v i x o d p q) :
    referring u cs v i x o d p q=true ↔ Referring u cs v i x o d p q := by
  cases j : i.prior <;> cases z : o.reply <;>
    simp [referring,Referring,Denials.direction,j,z,Option.all,linked_iff,identifies_iff,
      issued_iff,addressed_iff,List.all_eq_true,prior,Denials.was_iff,and_assoc]

def admitAt (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) :=
  o.papers.original.any fun d => o.protest.any fun p =>
    o.papers.request.any (referring u cs v i x o d p)

def CiteAt (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) :=
  ∃ d p q,o.papers.original=some d ∧ o.protest=some p ∧ o.papers.request=some q ∧
    Referring u cs v i x o d p q

theorem cite (u cs v i x o) : admitAt u cs v i x o=true ↔ CiteAt u cs v i x o := by
  cases a : o.papers.original <;> cases p : o.protest <;> cases q : o.papers.request <;>
    simp [admitAt,CiteAt,a,p,q,Option.any,referring_iff]

def ok (k : Timing) (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) :=
  if early o then k == .forecast && checkClock u cs x o &&
    o.reply.all (answered i o) && admitAt u cs v i x (plain o)
  else Shared.ok u cs v i x o

def Allowed (k : Timing) (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) :=
  if early o then k = .forecast ∧ Clock u cs x o ∧
    (∀ a, o.reply = some a → Addressed i o a) ∧ CiteAt u cs v i x (plain o)
  else Shared.Allowed u cs v i x o

theorem ok_iff (k u cs v i x o) : ok k u cs v i x o = true ↔ Allowed k u cs v i x o := by
  have a : o.reply.all (answered i o) = true ↔ ∀ r, o.reply = some r → Addressed i o r := by
    cases o.reply <;> simp [Option.all,addressed]
  unfold ok Allowed
  split
  · simp only [Bool.and_eq_true,beq_iff_eq,clock_iff,a,cite,and_assoc]
  · exact Shared.ok_iff ..

def start (k : Timing) (u : Relation) (cs : Citations) (v : When) (i : Input) : Option Book := do
  let x ← Copies.audit u i.ledger
  if i.offer.all (ok k u cs v i x) then some x else none

def Checked (k u cs v) (i : Input) (x : Book) :=
  Copies.RecordedAt u i.ledger x ∧ ∀ o, i.offer = some o → Allowed k u cs v i x o

theorem start_iff (k u cs v i x) : start k u cs v i = some x ↔ Checked k u cs v i x := by
  simp only [start,Checked,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Copies.audit_iff]
  cases i.offer <;> simp [Option.all,ok_iff]

def screen (k : Timing) (u : Relation) (cs : Citations) (w : Past.Sequence) (clock : Window)
    (v : When) (scope : Scope) (c : Cause) (i : Input) :=
  (start k u cs v i).map fun x =>
    (Past.history w v i x,decideOn clock v scope c (Past.screened w v i x) x)

theorem screen_iff (k u cs w clock v scope c i h r) :
    screen k u cs w clock v scope c i = some (h,r) ↔
      ∃ x, Checked k u cs v i x ∧ Past.history w v i x = h ∧
        decideOn clock v scope c (Past.screened w v i x) x = r := by
  simp only [screen,Option.map_eq_some',start_iff,Prod.mk.injEq]

theorem range_iff (k u cs w clock v scope c i z) :
    (screen k u cs w clock v scope c i).bind (fun y => y.2.protectedPart) = some z ↔
      ∃ x, Checked k u cs v i x ∧ Covered clock v scope (Past.screened w v i x) x z := by
  simp only [screen,←start_iff,←During.allowed_iff]
  cases start k u cs v i <;> simp [decideOn,Option.map,Option.bind]

theorem legacy (k u cs w clock v scope c) (i : Input)
    (e : ∀ o, i.offer=some o → early o=false) :
    screen k u cs w clock v scope c i = Shared.screen u cs w clock v scope c i := by
  have h : start k u cs v i = Shared.start u cs v i := by
    unfold start Shared.start
    cases q : i.offer with
    | none => rfl
    | some o => simp [Option.all,ok,e o q]
  simp only [screen,Shared.screen,h]

theorem blocked (u cs w clock v scope c) (i : Input) (o : Offer)
    (h : i.offer=some o) (e : early o=true) :
    screen .fromOffer u cs w clock v scope c i = none := by
  simp [screen,start,h,Option.all,ok,e]

theorem timing {k u cs w clock v scope c i h r} (j : screen k u cs w clock v scope c i = some (h,r))
    {o d q} (t : i.offer = some o) (a : o.papers.original = some d)
    (b : o.papers.request = some q) (p : q.whenAt.earlier o.act.time = true) :
    k = .forecast ∧ (o.act.uid,d.number) ∈ cs ∧
    ∃ x, Copies.RecordedAt u i.ledger x ∧ Timely u d q x o ∧
      total i.ledger.entries + r.account.left = r.account.original.units := by
  obtain ⟨x,f,_,rfl⟩ := (screen_iff ..).mp j
  have v' := f.2 o t
  rw [Allowed,if_pos ((early_iff _).mpr ⟨d,q,a,b,p⟩)] at v'
  obtain ⟨l,z,_,d',p',q',s,_,_,j'⟩ := v'
  change o.papers.original = some d' at s
  cases Option.some.inj (a.symm.trans s)
  have lnk := j'.2.2.2.2.1
  exact ⟨l,lnk,x,f.1,z d q a b lnk,(Copies.money f.1 v).2⟩
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared.PreRequest
