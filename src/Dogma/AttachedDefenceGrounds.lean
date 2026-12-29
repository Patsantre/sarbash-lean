import Dogma.PleaDelivery
import Dogma.BackingIncentive
import Dogma.BackingTitle
import Dogma.GuaranteePleas
import Dogma.Reserve
import Dogma.ForfeitLaw
import Dogma.EarnestRight
import Dogma.CessionSource





set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
namespace Dogma.AttachedDefence
open Personal.Plea.Bargain
open Personal.Promise
open Obligations.Security (Method)
open Obligations.Penalty (Tariff)




inductive Relief where
  | collect
  | realise (item : Key)
  | hold (item : Key)
  | accrue
  | keep
  | draw
  | honour (event : Key)
  | appropriate (item : Key)
  | applyProceeds (right : Key)
  deriving Repr, DecidableEq

def method : Relief → Method
  | .collect => .surety
  | .realise _ => .pledge
  | .hold _ => .retention
  | .accrue => .penalty
  | .keep => .earnest
  | .draw => .securityPayment
  | .honour _ => .independentGuarantee
  | .appropriate _ => .other .agreement "transfer of title"
  | .applyProceeds _ => .other .law "factor"

structure Demand where
  main : Bond
  creditor : Person
  against : Person
  remedy : Relief
  amount : Nat
  deriving DecidableEq, Repr



structure File where
  sale : History
  paper : Key
  relation : Backing.Relation
  call : Item Demand

def price (f : File) := f.sale.record.terms.price
def nowAt (f : File) := f.sale.record.atTime

structure Mortgage where
  fund : Backing.Asset.Fund
  terms : Backing.Assent.Thing.Clause
  signatures : List Backing.Assent.Thing.Vote
  written : Bool
  needsNotary : Bool
  certified : Bool

structure Custody where
  fund : Backing.Asset.Fund
  receipt : Item Delivery
  toBeReturnedTo : Person
  released : Option Moment
  lawful : Evidence

inductive Rate where
  | pact (offer : Forfeit.Writing.Offer) (proof : Evidence)
  | law (rule : Forfeit.Law.Statute)

def tariff : Rate → Tariff
  | .law r => r.minimum
  | .pact a _ => a.tariff

structure Delay where
  rate : Rate
  liability : Item (Bond × Person)
  starts : Moment

structure Bank where
  text : Guarantee.Certificate.Paper
  seals : List Guarantee.Certificate.Attestation
  issue : Obligations.IndependentGuarantee.Case Key Person
  order : Guarantee.Order
  issued : Moment
  trigger : Key
  last : Nat
  annexes : Evidence

structure Conveyance where
  terms : Backing.Assent.Thing.Clause
  votes : List Backing.Assent.Thing.Vote
  hand : Item Delivery
  conforming : Evidence



structure Factoring where
  source : Backing.Scope.Recognition
  right : Cession.Right
  move : Cession.Move
  pact : Cession.Bargain
  allowed : Bool
  proceeds : Item Delivery
  secures : Bond
  settlement : Key



structure UnpaidPrice extends Earnest.Right.Incident where
  principal : Bond

inductive Papers where
  | surety (c : Cover) (limits : Personal.Plea.Catalogue.Writing)
  | pledge (a : Mortgage)
  | retention (a : Custody)
  | penalty (a : Delay)
  | earnest (book : Earnest.Paper.Folder) (event : UnpaidPrice)
  | reserve (x : Reserve.File)
  | guarantee (b : Bank)
  | title (a : Conveyance)
  | factor (a : Factoring)

def relief : Papers → Relief
  | .surety .. => .collect
  | .pledge a => .realise a.fund.item
  | .retention a => .hold a.fund.item
  | .penalty .. => .accrue
  | .earnest .. => .keep
  | .reserve .. => .draw
  | .guarantee b => .honour b.trigger
  | .title a => .appropriate a.terms.asset
  | .factor a => .applyProceeds a.right.b.key

def faces (f : File) (a : Backing.Asset.Fund) :=
  a.provider==f.relation.provider && a.beneficiary==f.relation.beneficiary &&
  a.deal==f.relation.deal && a.principal==f.relation.link && a.eligible &&
  a.item != f.sale.record.terms.thing

def voted (a : Mortgage) (t : Moment) (p : Person) :=
  a.signatures.any fun v => v.deal==a.fund.deal && v.time.through t && v.what==(p,a.terms)

def pledged (f : File) (a : Mortgage) :=
  faces f a.fund && a.terms.asset==a.fund.item &&
  a.terms.proposal.debt==money f.sale && a.terms.proposal.terms==f.paper &&
  a.terms.proposal.giver==a.fund.provider && a.terms.proposal.description=="mortgage" &&
  Trace.ordered a.signatures && voted a (nowAt f) a.fund.provider &&
  voted a (nowAt f) a.fund.beneficiary &&
  Obligations.Security.mortgageForm a.written a.needsNotary a.certified

def handover (f : File) (a : Custody) : Bond :=
  {money f.sale with key:=f.paper,object:=.thing a.fund.item,units:=1}

def held (f : File) (a : Custody) :=
  faces f a.fund && a.fund.provider==(money f.sale).debtor &&
  a.toBeReturnedTo==a.fund.provider && a.lawful==.yes &&
  (handover f a).direct a.receipt && a.receipt.what.units==1 &&
  a.receipt.time.inside f.sale.record.terms.concluded (nowAt f) &&
  a.released.all (fun t => (nowAt f).earlier t)

def accrues (d : Bond) : Rate → Bool
  | .law r => Forfeit.Law.enact r d .delay
  | .pact a p => Forfeit.Writing.samePaper a &&
      Forfeit.Writing.rule .citation (Forfeit.Law.project a d .delay) d .delay p==.effective


def charged (f : File) (a : Delay) :=
  f.relation.provider==(money f.sale).debtor &&
  a.liability.deal==f.paper && a.liability.what==(money f.sale,f.relation.provider) &&
  a.liability.time.day==f.sale.dueDay+1 && a.liability.time.through (nowAt f) &&
  a.starts.through a.liability.time && accrues (money f.sale) a.rate &&
  (tariff a.rate).fine==0 && (tariff a.rate).totalCap.isNone

def forfeited (f : File) (x : Earnest.Paper.Folder) (e : UnpaidPrice) :=
  let p := f.sale.record.terms
  x.sale.id==p.deal && x.sale.buyer==p.buyer && x.sale.seller==p.seller &&
  x.sale.price==p.price && x.sale.due.day==f.sale.dueDay &&
  x.words.id==f.paper && x.words.kind==.earnest && x.words.size==x.payment.sum &&
  x.payment.transferred.inside p.concluded x.sale.due && decide (x.payment.sum < p.price) &&
  Earnest.Paper.instrument x (nowAt f) && f.relation.provider==p.buyer && e.liable==p.buyer &&
  e.principal==money f.sale && decide (f.sale.dueDay<e.established.day) &&
  (Earnest.Right.rights x e.toIncident (nowAt f) (nowAt f)).any
    (fun z => z.components.retained==x.payment.sum)

def funded (f : File) (x : Reserve.File) :=
  let p := f.sale.record.terms
  x.pact.deal==f.paper && x.pact.giver==f.relation.provider && x.born==p.concluded &&
  x.due==⟨p.priceKey,p.buyer,p.seller,.money p.currency,p.price,.payment⟩ &&
  Reserve.covered .automatic .independent x (nowAt f)

def promised (f : File) (c : Cover) :=
  c.guaranty.route==.solidary &&
  recover c (apparent f.sale) (nowAt f)==some
    ⟨f.relation.beneficiary,f.relation.provider,f.paper,f.relation.link,
      .money f.sale.record.terms.currency,f.call.what.amount⟩

def undertaking (f : File) (b : Bank) : Guarantee.Undertaking :=
  ⟨f.paper,⟨(money f.sale).debtor,f.relation.beneficiary,f.relation.provider⟩,
    f.relation.link,.money f.sale.record.terms.currency,.fixed f.call.what.amount,
    b.issued,b.trigger,b.last⟩



def bankCall (f : File) (b : Bank) :=
  let g := undertaking f b
  let d := b.text.text
  let q := f.call.what
  Guarantee.issue .applicant g (money f.sale) b.order &&
  d.id==g.id && d.principal==some g.parties.principal && d.guarantor==some g.parties.guarantor &&
  d.beneficiary==some g.parties.named && d.secured==some g.secured &&
  d.subject==g.object && d.issueDate==some b.issued.day &&
  d.validity==some {expiry:=.dated b.last} && d.quantity==some (.fixed q.amount) &&
  d.callEvent==some b.trigger && d.requiredFacts==[] &&
  b.issued.through (nowAt f) && b.annexes==.yes &&
  Guarantee.Certificate.inspect b.text g.parties.guarantor b.seals .yes b.issue (nowAt f)
    ==some (.nominal q.amount) &&
  Guarantee.called g ⟨f.call.deal,q.creditor,q.against,g.object,b.trigger,q.amount⟩

def conveyed (f : File) (a : Conveyance) :=
  f.relation.provider==(money f.sale).debtor && a.terms.proposal.terms==f.paper &&
  a.terms.proposal.description=="transfer of title" && a.terms.proposal.limit==price f &&
  a.terms.asset != f.sale.record.terms.thing &&
  Backing.Assent.Thing.interpret a.terms (money f.sale) a.votes a.hand (nowAt f)
    a.conforming .breached==.retained

def assigned (f : File) (a : Factoring) :=
  a.settlement==f.paper && a.move.id==a.settlement && a.secures==money f.sale &&
  Backing.Scope.statutory a.source "factor" a.settlement a.move.date &&
  a.move.old==f.relation.provider && a.move.next==f.relation.beneficiary &&
  f.relation.provider==(money f.sale).debtor && a.right.b.key != f.relation.link &&
  a.right.b.object==(money f.sale).object && a.move.date.through a.proceeds.time &&
  a.proceeds.time.through (nowAt f) &&
  (Cession.change a.right ⟨a.move,.agreement a.pact,some a.move.date⟩ (nowAt f) a.allowed).any
    (fun z => z.acquired.b.direct a.proceeds && decide (a.proceeds.what.units ≤ z.acquired.b.units))

def established (f : File) : Papers → Bool
  | .surety c _ => promised f c
  | .pledge a => pledged f a
  | .retention a => held f a
  | .penalty a => charged f a
  | .earnest x e => forfeited f x e
  | .reserve x => funded f x
  | .guarantee b => bankCall f b
  | .title a => conveyed f a
  | .factor a => assigned f a

end Dogma.AttachedDefence
