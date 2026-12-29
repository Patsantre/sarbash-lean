import Dogma.LossRationalOffset
import Dogma.Sale







set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Dogma.Plural.Against.SourceKind
open Passive Timeline

inductive Kind where | goods | work | service
  deriving DecidableEq, Repr

def Kind.subject (k : Kind) (i : Nat) : Object :=
  match k with
  | .goods => .thing i
  | .work => .work i
  | .service => .service i



structure Paper (α : Type) where
  text : α
  signs : Origin.Assembly
  signedAt : Moment
  valid : Evidence
  live : Evidence

def Paper.bound {α : Type} [DecidableEq α] (d : Paper α) (key : Key) (persons : List Person)
    (t : Moment) (copy : α) :=
  d.signs.draft == key && d.signs.people == persons && Origin.concord d.signs &&
    d.signedAt.earlier t && decide (d.text=copy)

def Paper.Bound {α : Type} (d : Paper α) (key : Key) (persons : List Person)
    (t : Moment) (copy : α) :=
  d.signs.draft=key ∧ d.signs.people=persons ∧ Origin.Agreed d.signs ∧
    d.signedAt.earlier t=true ∧ d.text=copy

theorem Paper.exact {α : Type} [DecidableEq α] (d : Paper α) (key persons t copy) :
    Paper.bound d key persons t copy=true ↔ Paper.Bound d key persons t copy := by
  simp [Paper.bound,Paper.Bound,Origin.concord_iff,and_assoc]

inductive Principal where
  | loan
  | price (kind : Kind) (id : Nat)
  deriving DecidableEq, Repr

structure Input where
  q : Inquiry
  mainPaper : Paper (File × Principal × Offset.Term)
  cause : Principal
  given : Item Delivery
  forGroup : Evidence
  otherPaper : Paper (Bond × Bond × Offset.Term)
  kind : Kind
  complete : Evidence



def fits (u : Principal) (f : File) (g : Delivery) :=
  match u with
  | .loan => f.group.formation == Parties.Association.borrowing && g.object == f.object && decide (g.units ≤ f.face)
  | .price k i => f.group.formation == Parties.Association.another && g.object == k.subject i

def Fits (u : Principal) (f : File) (g : Delivery) : Prop :=
  match u with
  | .loan => f.group.formation=.borrowing ∧ g.object=f.object ∧ g.units ≤ f.face
  | .price k i => f.group.formation=.another ∧ g.object=k.subject i

theorem fits_iff (u f g) : fits u f g=true ↔ Fits u f g := by
  cases u <;> simp [fits,Fits,and_assoc]

def primary (x : Input) :=
  let f := x.q.a.loan.file
  let e := x.given
  f.basis == .agreement && Foreign.money f.object &&
  x.mainPaper.bound f.source (f.group.holders.one :: f.group.payers.ids) e.time (f,x.cause,x.q.a.term) &&
  e.deal == f.deal && e.what.forKey == f.source && e.what.giver == f.group.holders.one &&
  f.group.payers.member e.what.recipient && decide (0<e.what.units) &&
  fits x.cause f e.what && e.time.earlier x.q.a.said.time &&
  e.time.through x.q.t && e.uid != x.q.a.said.uid && e.uid != x.q.work.delivered.uid

def Primary (x : Input) :=
  let f := x.q.a.loan.file
  let e := x.given
  f.basis=.agreement ∧ (∃ c, f.object=.money c) ∧
  x.mainPaper.Bound f.source (f.group.holders.one :: f.group.payers.ids) e.time (f,x.cause,x.q.a.term) ∧
  e.deal=f.deal ∧ e.what.forKey=f.source ∧ e.what.giver=f.group.holders.one ∧
  e.what.recipient∈f.group.payers.ids ∧ 0<e.what.units ∧
  Fits x.cause f e.what ∧ e.time.earlier x.q.a.said.time=true ∧
  e.time.through x.q.t=true ∧ e.uid≠x.q.a.said.uid ∧ e.uid≠x.q.work.delivered.uid

theorem primary_iff (x) : primary x=true ↔ Primary x := by
  simp [primary,Primary,Foreign.money_iff,Paper.exact,Parties.member_iff,fits_iff,and_assoc]



def sale (x : Input) : Sale.Terms :=
  let w := x.q.work
  ⟨w.job.deal,w.job.source,x.otherPaper.signedAt,w.job.debtor,w.job.creditor,
    w.result,w.currency,w.agreedPrice,w.job.key,w.priceKey⟩

def fee (x : Input) :=
  match x.kind with
  | .goods => Sale.fee (sale x)
  | _ => x.q.work.debt

def title (x : Input) :=
  let w := x.q.work
  let a := x.q.a
  x.otherPaper.bound w.job.source [a.via,a.loan.file.group.holders.one] w.delivered.time
    (w.job,a.price.b,a.price.term) &&
  w.job.deal != a.loan.file.deal && w.job.key != w.priceKey &&
  w.job.basis == .agreement && w.job.object == x.kind.subject w.result &&
  (x.kind != .goods || w.job == Sale.transfer (sale x)) &&
  w.job.debtor == a.via && w.job.creditor == a.loan.file.group.holders.one &&
  w.job.direct w.delivered && w.delivered.what.units == w.job.units &&
  a.price.b == fee x && w.delivered.uid != a.said.uid &&
  w.delivered.time.earlier a.said.time && w.delivered.time.through x.q.t

def Title (x : Input) :=
  let w := x.q.work
  let a := x.q.a
  x.otherPaper.Bound w.job.source [a.via,a.loan.file.group.holders.one] w.delivered.time
    (w.job,a.price.b,a.price.term) ∧
  w.job.deal≠a.loan.file.deal ∧ w.job.key≠w.priceKey ∧
  w.job.basis=.agreement ∧ w.job.object=x.kind.subject w.result ∧
  (x.kind≠.goods ∨ w.job=Sale.transfer (sale x)) ∧
  w.job.debtor=a.via ∧ w.job.creditor=a.loan.file.group.holders.one ∧
  Qualifies w.job w.delivered ∧ w.delivered.what.units=w.job.units ∧
  a.price.b=fee x ∧ w.delivered.uid≠a.said.uid ∧
  w.delivered.time.earlier a.said.time=true ∧ w.delivered.time.through x.q.t=true

theorem title_iff (x) : title x=true ↔ Title x := by
  simp [title,Title,Paper.exact,direct_iff,and_assoc]


def ordered (x : Input) :=
  let q := x.q
  orderedMail q.a && Trace.ordered (rows q) && (rows q).all fun e =>
    separated q e && e.uid != x.given.uid &&
      ((event q.a.loan e).isNone || x.given.time.earlier e.time)

def Ordered (x : Input) :=
  let q := x.q
  (∀ k,q.a.said.what.received=some k → q.a.said.time.through k=true) ∧
  Trace.Admissible (rows q) ∧
  ∀ e∈rows q, e.uid≠q.a.said.uid ∧ e.uid≠q.work.delivered.uid ∧
    q.a.said.what.received≠some e.time ∧
    (forWork q.a q.t e=0 ∨ q.work.delivered.time.earlier e.time=true) ∧
    e.uid≠x.given.uid ∧ (event q.a.loan e=none ∨ x.given.time.earlier e.time=true)

theorem ordered_iff (x) : ordered x=true ↔ Ordered x := by
  have test (o : Option (Person × Nat)) : o.isNone=true ↔ o=none := by cases o <;> simp
  simp [ordered,Ordered,mail_iff,Trace.ordered_iff,List.all_eq_true,separated,test,and_assoc]

def evidence (x : Input) :=
  [x.mainPaper.valid,x.mainPaper.live,x.forGroup,x.otherPaper.valid,x.otherPaper.live,
   x.q.work.signed,x.q.work.accepted,x.complete]

def supported (x : Input) :=
  primary x && title x && opposing x.q.a && ordered x

def Sources (x : Input) :=
  Primary x ∧ Title x ∧
  Ready x.q.a.loan ∧ x.q.a.via∈x.q.a.loan.file.group.payers.ids ∧
  x.q.a.price.b.key≠x.q.a.loan.file.key ∧ 0<x.q.a.price.b.units ∧
  x.q.a.price.b.debtor=x.q.a.loan.file.group.holders.one ∧
  x.q.a.price.b.creditor=x.q.a.via ∧ Ordered x

theorem sources_iff (x) : supported x=true ↔ Sources x := by
  simp [supported,Sources,primary_iff,title_iff,opposing_iff,ordered_iff,and_assoc]

def Known (x : Input) := Sources x ∧ ∀ e∈evidence x,e=.yes



def plausible (x : Input) :=
  supported x && (evidence x).all (fun e => e.allows true)

def assess (x : Input) :=
  if supported x && (evidence x).all (· == .yes) then some (answer x.q) else none

theorem possible_iff (x) : plausible x=true ↔
    Sources x ∧ ∀ e∈evidence x,e=.yes ∨ e=.unknown := by
  have ok (e : Evidence) : e.allows true=true ↔ e=.yes ∨ e=.unknown := by cases e <;> decide
  simp [plausible,sources_iff,List.all_eq_true,ok]

theorem assessed (x z) : assess x=some z ↔ Known x ∧ z=answer x.q := by
  simp [assess,Known,sources_iff,List.all_eq_true,eq_comm (a:=z)]

theorem noReference {x z} (h : assess x=some z) :
    x.otherPaper.valid=.yes ∧ x.otherPaper.live=.yes ∧ x.q.work.accepted=.yes ∧
    x.otherPaper.text=(x.q.work.job,x.q.a.price.b,x.q.a.price.term) ∧
    Origin.Agreed x.otherPaper.signs ∧ Qualifies x.q.work.job x.q.work.delivered ∧
    x.q.a.price.b=fee x ∧ x.q.a.price.b.source=
      (if x.kind=.goods then x.q.work.job.source else x.q.work.job.key) := by
  obtain ⟨⟨s,a⟩,_⟩ := (assessed ..).mp h
  obtain ⟨b,_,_,_,_,_,_,_,g,_,u,_⟩ := s.2.1
  refine ⟨a _ (by simp [evidence]),a _ (by simp [evidence]),a _ (by simp [evidence]),
    b.2.2.2.2,b.2.2.1,g,u,?_⟩
  rw [u]
  cases k : x.kind <;> simp [fee,k,sale,Sale.fee,Project.debt]

end Dogma.Plural.Against.SourceKind
