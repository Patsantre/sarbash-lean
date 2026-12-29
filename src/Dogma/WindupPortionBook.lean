import Dogma.WindupUnity
import Dogma.CessionFiction




set_option autoImplicit false
namespace Dogma.Windup.Portions
open Cession Cession.Mail

structure Ticket where
  cash : Item Delivery


  toBuyer : Option Nat
  deriving Repr, DecidableEq

structure File where
  first : Book
  asset : Right
  sale : Event
  allowed : Bool
  closeAt : Moment
  seenAt : Moment
  residual : Evidence
  inbox : Box
  exhaustive : Evidence
  later : List Ticket

def documents (f : File) := f.first.settled ++ f.later.map Ticket.cash
def runs (f : File) := assign f.first f.asset f.sale f.closeAt f.seenAt f.allowed

def Early (f : File) (s : Share) :=
  let q := f.first
  let r := f.asset
  let e := f.sale
  Record q ∧ q.obligation = r.b ∧ q.entry.entity = r.b.creditor ∧
  Closed q.entry f.closeAt f.seenAt ∧ e.move.date.earlier q.entry.when = true ∧
  contractual e.cause = true ∧ (∀ x ∈ q.settled, x.time.earlier e.move.date = true) ∧
  Change (right q r) e f.seenAt f.allowed s

theorem early_iff (f s) : runs f = some s ↔ Early f s := advanced ..



def consult (f : File) (u : Ticket) :=
  u.cash.what.recipient == f.sale.move.old && u.toBuyer != some 0

def noticeOK (b : Box) (m : Move) (t : Moment) :=
  sequenceOK b m t && (!seen b t m || Fiction.priorLetter b t m)

def Notice (b : Box) (m : Move) (t : Moment) :=
  ConsistentDates b m t ∧
  ((∀ l ∈ b.letters, ¬ Effective b.view m t l) ∨
    ∃ l ∈ b.letters, Concerns b.view m l ∧
      ∃ d, l.reached=some d ∧ l.sent.through d=true ∧ d.earlier t=true)

theorem notice_iff (b m t) : noticeOK b m t = true ↔ Notice b m t := by
  have no : seen b t m = false ↔ ∀ l ∈ b.letters, ¬ Effective b.view m t l := by
    simp [← Bool.not_eq_true,notified]
  simp only [noticeOK,Notice,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    sequence_iff,no,Fiction.prior_iff]

def proper (f : File) (u : Ticket) :=
  let x := u.cash
  let m := f.sale.move
  m.date.earlier x.time && x.time.earlier f.first.entry.when &&
  (x.what.recipient == m.old || x.what.recipient == m.next) &&
  {f.asset.b with creditor := x.what.recipient}.direct x &&
  u.toBuyer.all (fun k => decide (k ≤ x.what.units)) &&
  (!consult f u || (f.exhaustive == .yes && noticeOK f.inbox m x.time))

def Proper (f : File) (u : Ticket) :=
  let x := u.cash
  let m := f.sale.move
  m.date.earlier x.time = true ∧ x.time.earlier f.first.entry.when = true ∧
  (x.what.recipient = m.old ∨ x.what.recipient = m.next) ∧
  Qualifies {f.asset.b with creditor := x.what.recipient} x ∧
  (∀ n, u.toBuyer = some n → n ≤ x.what.units) ∧
  (x.what.recipient = m.old → u.toBuyer ≠ some 0 →
    f.exhaustive = .yes ∧ Notice f.inbox m x.time)

theorem proper_iff (f u) : proper f u = true ↔ Proper f u := by
  have last : (!consult f u || (f.exhaustive == .yes &&
      noticeOK f.inbox f.sale.move u.cash.time)) = true ↔
      (u.cash.what.recipient = f.sale.move.old → u.toBuyer ≠ some 0 →
        f.exhaustive = .yes ∧ Notice f.inbox f.sale.move u.cash.time) := by
    rw [Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
    simp only [consult,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,notice_iff]
    exact ⟨fun h r n => h.resolve_left fun t => t ⟨r,n⟩, fun h =>
      if v : u.cash.what.recipient = f.sale.move.old ∧ u.toBuyer ≠ some 0 then
        Or.inr (h v.1 v.2) else Or.inl v⟩
  have cap : u.toBuyer.all (fun k => decide (k ≤ u.cash.what.units)) = true ↔
      ∀ n, u.toBuyer = some n → n ≤ u.cash.what.units := by
    cases e : u.toBuyer <;> simp [e,Option.all]
  simp only [proper,Proper,Bool.and_eq_true,last,cap,Bool.or_eq_true,beq_iff_eq,direct_iff,and_assoc]

def monetary : Object → Bool
  | .money _ => true
  | _ => false

def consistent (f : File) :=
  let q := f.first
  let m := f.sale.move
  UnityFile.exactSize q f.sale && f.residual == .yes &&
  m.id != q.entry.id && Trace.ordered (documents f) &&
  (documents f).all (fun p => p.uid != m.id && p.uid != q.entry.id) &&
  (monetary f.asset.b.object && f.asset.b.conduct == .doAct) && f.later.all (proper f)

def Checked (f : File) :=
  let q := f.first
  let m := f.sale.move
  (∃ c, f.sale.cause = .agreement c ∧ c.quantity ≤ (rest q).units) ∧
  f.residual = .yes ∧ m.id ≠ q.entry.id ∧ Trace.Admissible (documents f) ∧
  (∀ p ∈ documents f, p.uid ≠ m.id ∧ p.uid ≠ q.entry.id) ∧
  (∃ k, f.asset.b.object = .money k) ∧ f.asset.b.conduct = .doAct ∧ ∀ p ∈ f.later, Proper f p

theorem consistent_iff (f) : consistent f = true ↔ Checked f := by
  have unitMoney : monetary f.asset.b.object = true ↔ ∃ k, f.asset.b.object = .money k := by
    cases f.asset.b.object <;> simp [monetary]
  have exp : UnityFile.exactSize f.first f.sale = true ↔
      ∃ c, f.sale.cause = .agreement c ∧ c.quantity ≤ (rest f.first).units := by
    cases q : f.sale.cause <;> simp [UnityFile.exactSize,q]
  simp only [Checked,consistent,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,exp,unitMoney,
    Trace.ordered_iff,List.all_eq_true,proper_iff,and_assoc]

end Dogma.Windup.Portions
