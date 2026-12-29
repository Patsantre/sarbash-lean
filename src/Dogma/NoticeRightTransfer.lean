import Dogma.NoticeFollowup
import Dogma.CessionTermsAt
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Repeat.NoticeService.InRight
open NoticeThing (Transfer Letter Mail Report)
open Accepted.Completion (Scope)
open Cession.TermsAt (ledger successor)




structure Attachment where
  promised : Bond
  delivery : Item Delivery
  original : Cession.Right
  alienation : Cession.Move
  deriving Repr, DecidableEq

structure Case where
  link : Attachment
  transfer : Transfer
  sale : Cession.TermsAt.File

def belongs (i : Case) :=
  let x := i.transfer
  let b := x.file.debt
  let f := i.sale
  i.link.promised == b && i.link.delivery == x.act &&
  i.link.original == f.initial && i.link.alienation == f.move &&
  b.object == .right f.initial.b.key && b.units == 1 && b.debtor == f.move.old &&
  b.creditor == f.move.next && x.time == f.move.date && f.asOf == x.time

def Linked (i : Case) :=
  let x := i.transfer
  let b := x.file.debt
  let f := i.sale
  i.link.promised=b ∧ i.link.delivery=x.act ∧
  i.link.original=f.initial ∧ i.link.alienation=f.move ∧
  b.object=.right f.initial.b.key ∧ b.units=1 ∧ b.debtor=f.move.old ∧
  b.creditor=f.move.next ∧ x.time=f.move.date ∧ f.asOf=x.time

theorem linked_iff (i) : belongs i=true ↔ Linked i := by
  simp only [belongs,Linked,Bool.and_eq_true,beq_iff_eq,and_assoc]

def title (i : Case) := if belongs i then ledger i.sale else none

def Conveyed (i : Case) (a b : Cession.Mail.State) :=
  Linked i ∧ Cession.TermsAt.Facts i.sale a ∧ b=successor a i.sale.move

theorem title_iff (i a b) : title i=some (a,b) ↔ Conveyed i a b := by
  by_cases h : Linked i <;> simp [title,linked_iff,h,Conveyed,Cession.TermsAt.ledger_iff]

theorem parties {i a b} (h : title i=some (a,b)) :
    a.current.b.creditor=i.transfer.file.debt.debtor ∧
    b.current.b.creditor=i.transfer.file.debt.creditor ∧
    i.transfer.file.debt.object=.right b.current.b.key ∧
    b.current.b.debtor=i.link.original.b.debtor ∧
    b.current.b.units + b.toHolder + b.toOthers=i.link.original.b.units ∧
    0 < b.current.b.units ∧
    Cession.Mail.review i.sale.initial i.sale.box i.transfer.time
      (i.sale.journal a)=some b := by
  obtain ⟨l,f,g⟩ := (title_iff ..).mp h
  have k := (Cession.TermsAt.ledger_iff ..).mpr ⟨f,g⟩
  obtain ⟨_,u,_,p,c,_,d,_⟩ := Cession.TermsAt.balanceAt k
  obtain ⟨_,_,r,_,o,_,x,y,t,_⟩ := l
  have q := (Cession.TermsAt.origin f).2.2
  have j : b.current.b.key=i.sale.initial.b.key := by
    rw [g]; change a.current.b.key=_; rw [q]
  rw [r]
  exact ⟨f.same.2.2.2.1.trans x.symm,c.trans y.symm,by rw [j,o],d,u,p,
    Cession.TermsAt.replay k i.transfer.time (by rw [t]; simp [Moment.through])⟩

def paid (x : Transfer) (t : Moment) :=
  x.cause == .paid && x.record.order.claim == x.file.debt &&
  Personal.Promise.Natural.proper x.file x.time [x.act] &&
  x.act.what.units == x.file.debt.units && x.record.goods.received && !x.record.faulty &&
  Standard.response .alternative x.record.order.atPlace x.record.goods.place == .yes &&
  x.time.through t

structure Actual (x : Transfer) (t : Moment) : Prop where
  own : x.cause = .paid
  same : x.record.order.claim = x.file.debt
  history : Personal.Promise.Natural.History x.file x.time [x.act]
  volume : x.act.what.units = x.file.debt.units
  received : x.record.goods.received = true
  quality : x.record.faulty = false
  place : Standard.Allowed .alternative x.record.order.atPlace x.record.goods.place
  seen : x.time.through t = true

theorem paid_iff (x t) : paid x t=true ↔ Actual x t := by
  simp only [paid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Personal.Promise.Natural.history_iff,Standard.correct_iff,and_assoc]
  constructor
  · rintro ⟨o,b,h,v,r,q,p,a⟩; exact ⟨o,b,h,v,r,q,p,a⟩
  · intro h; exact ⟨h.own,h.same,h.history,h.volume,h.received,h.quality,h.place,h.seen⟩

theorem common (x t) :
    recorded x t=true ↔
      (Transfer.Subject x.file.debt ∨ ∃ j, x.file.debt.object=.service j) ∧ paid x t=true := by
  rw [recorded_iff,paid_iff]
  constructor
  · intro h
    exact ⟨h.subject,h.own,h.same,h.history,h.volume,h.received,h.quality,h.place,h.seen⟩
  · rintro ⟨s,h⟩
    exact ⟨s,h.own,h.same,h.history,h.volume,h.received,h.quality,h.place,h.seen⟩

theorem proper {x t} (h : Actual x t) : Accepted.Proper x.record ↔
    x.time.through x.record.order.due = true := by
  have a : Qualifies x.file.debt x.act := (h.history.2.2.2.2.2 x.act (by simp)).1
  have b := h.volume
  rw [← h.same] at a b
  simp only [Accepted.Proper,Quality.Exact,← Moment.through_iff,Transfer.time,Transfer.act,
    h.received,h.quality,h.place,show Qualifies x.record.order.claim x.record.goods.act from a,
    show x.record.goods.act.what.units = x.record.order.claim.units from b,true_and,and_true]

theorem finalAct {x t} (v : Scope) (h : Actual x t) :
    Accepted.State.ended ∈ Accepted.Completion.read v x.record t ↔ Ends v x t := by
  cases v with
  | delivery =>
    rw [Accepted.Completion.direct,proper h]
    simp [Ends,show x.record.goods.act.time.through t = true from h.seen]
  | decision r =>
    rw [Accepted.Completion.confirmed,proper h]
    cases r <;> simp [Ends,h.quality]

end Dogma.Repeat.NoticeService.InRight
