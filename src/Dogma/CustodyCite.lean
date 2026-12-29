import Dogma.OfferedThenTaken



set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference


def beforeReturn (u : Relation) (d : DebtPaper) (q : Address) (r : Report) :=
  r.delivered != some d.number || r.atReply.any (precedes u q.whenAt)

def BeforeReturn (u : Relation) (d : DebtPaper) (q : Address) (r : Report) :=
  r.delivered=some d.number →
    ∃ t,r.atReply=some t ∧ precedes u q.whenAt t=true

theorem prior (u d q r) : beforeReturn u d q r=true ↔ BeforeReturn u d q r := by
  by_cases h : r.delivered=some d.number <;> cases a : r.atReply <;>
    simp [beforeReturn,BeforeReturn,a,Option.any,h]

def referring (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) (d : DebtPaper) (p : Protest) (q : Address) :=
  let a := i.ledger
  linked a d && p.denial.act==.issue && o.reply.isNone && o.papers.available &&
    decide ((o.act.uid,d.number) ∈ cs) && identifies a.file x.base o.act.time o.papers p &&
    q.event==o.act.uid && q.debt==x.base.key && q.sender==x.base.debtor &&
    q.recipient==x.base.creditor && o.act.time.through q.whenAt &&
    q.whenAt.through p.denial.address.whenAt && relates x.base d q.whenAt &&
    Denials.direction a x o p && x.reports.all (beforeReturn u d q) &&
    i.prior.all (Denials.was v a x o)

def Referring (u : Relation) (cs : Citations) (v : When)
    (i : Input) (x : Book) (o : Offer) (d : DebtPaper) (p : Protest) (q : Address) :=
  let a := i.ledger
  Stable a d ∧ p.denial.act=.issue ∧ o.reply=none ∧ o.papers.available=true ∧
    (o.act.uid,d.number) ∈ cs ∧ Identifies a.file x.base o.act.time o.papers p ∧
    q.event=o.act.uid ∧ q.debt=x.base.key ∧ q.sender=x.base.debtor ∧
    q.recipient=x.base.creditor ∧ o.act.time.through q.whenAt=true ∧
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

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
