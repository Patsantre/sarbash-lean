import Dogma.AttachedDefenceGrounds

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
namespace Dogma.AttachedDefence
open Personal.Plea.Bargain Personal.Promise

def Pool (f : File) (a : Backing.Asset.Fund) :=
  a.provider=f.relation.provider ∧ a.beneficiary=f.relation.beneficiary ∧
  a.deal=f.relation.deal ∧ a.principal=f.relation.link ∧ a.eligible=true ∧
  a.item≠f.sale.record.terms.thing

def Signed (a : Mortgage) (t : Moment) (p : Person) :=
  ∃ v ∈ a.signatures, v.deal=a.fund.deal ∧ v.time.through t=true ∧ v.what=(p,a.terms)

def MortgageCase (f : File) (a : Mortgage) :=
  Pool f a.fund ∧ a.terms.asset=a.fund.item ∧
  a.terms.proposal.debt=money f.sale ∧ a.terms.proposal.terms=f.paper ∧
  a.terms.proposal.giver=a.fund.provider ∧ a.terms.proposal.description="mortgage" ∧
  Trace.Admissible a.signatures ∧ Signed a (nowAt f) a.fund.provider ∧
  Signed a (nowAt f) a.fund.beneficiary ∧
  a.written=true ∧ (a.needsNotary=true → a.certified=true)

def InHand (f : File) (a : Custody) :=
  Pool f a.fund ∧ a.fund.provider=(money f.sale).debtor ∧
  a.toBeReturnedTo=a.fund.provider ∧ a.lawful=.yes ∧
  Qualifies (handover f a) a.receipt ∧ a.receipt.what.units=1 ∧
  a.receipt.time.inside f.sale.record.terms.concluded (nowAt f)=true ∧
  ∀ t, a.released=some t → (nowAt f).earlier t=true

def Binds (d : Bond) : Rate → Prop
  | .law r => r.subject=d ∧ Forfeit.Law.within r.cause .delay=true
  | .pact a p => Forfeit.Writing.samePaper a=true ∧
      a.debtor=⟨d.debtor,true⟩ ∧ a.creditor=⟨d.creditor,true⟩ ∧
      (∃ r ∈ a.subject, r.1=d ∧ Forfeit.Law.within r.2 .delay=true) ∧
      a.form≠.oral ∧ a.other=true ∧ p=.yes

def OneDay (f : File) (a : Delay) :=
  f.relation.provider=(money f.sale).debtor ∧
  a.liability.deal=f.paper ∧ a.liability.what=(money f.sale,f.relation.provider) ∧
  a.liability.time.day=f.sale.dueDay+1 ∧ a.liability.time.through (nowAt f)=true ∧
  a.starts.through a.liability.time=true ∧ Binds (money f.sale) a.rate ∧
  (tariff a.rate).fine=0 ∧ (tariff a.rate).totalCap=none

def Retain (f : File) (x : Earnest.Paper.Folder) (e : UnpaidPrice) :=
  let p := f.sale.record.terms
  x.sale.id=p.deal ∧ x.sale.buyer=p.buyer ∧ x.sale.seller=p.seller ∧
  x.sale.price=p.price ∧ x.sale.due.day=f.sale.dueDay ∧
  x.words.id=f.paper ∧ x.words.kind=.earnest ∧ x.words.size=x.payment.sum ∧
  x.payment.transferred.inside p.concluded x.sale.due=true ∧ x.payment.sum<p.price ∧
  Earnest.Paper.Joint x (nowAt f) ∧ f.relation.provider=p.buyer ∧ e.liable=p.buyer ∧
  e.principal=money f.sale ∧ f.sale.dueDay<e.established.day ∧
  ∃ z, Earnest.Right.Due x e.toIncident (nowAt f) (nowAt f) z ∧ z.components.retained=x.payment.sum

def Application (f : File) (x : Reserve.File) :=
  let p := f.sale.record.terms
  x.pact.deal=f.paper ∧ x.pact.giver=f.relation.provider ∧ x.born=p.concluded ∧
  x.due=⟨p.priceKey,p.buyer,p.seller,.money p.currency,p.price,.payment⟩ ∧
  Reserve.Used .automatic .independent x (nowAt f)

def PersonalCase (f : File) (c : Cover) :=
  let h := apparent f.sale
  let n := amount (prepare c h (nowAt f)) h.due
  c.guaranty.route=.solidary ∧ Within c h (nowAt f) ∧ 0<n ∧
  Suit.mk f.relation.beneficiary f.relation.provider f.paper f.relation.link
      (.money f.sale.record.terms.currency) f.call.what.amount =
    ⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,h.file.debt.key,.money h.currency,n⟩

def Autonomous (f : File) (b : Bank) :=
  let g := undertaking f b
  let d := b.text.text
  let q := f.call.what
  Guarantee.issue .applicant g (money f.sale) b.order=true ∧
  d.id=g.id ∧ d.principal=some g.parties.principal ∧ d.guarantor=some g.parties.guarantor ∧
  d.beneficiary=some g.parties.named ∧ d.secured=some g.secured ∧
  d.subject=g.object ∧ d.issueDate=some b.issued.day ∧
  d.validity=some {expiry:=.dated b.last} ∧ d.quantity=some (.fixed q.amount) ∧
  d.callEvent=some b.trigger ∧ d.requiredFacts=[] ∧
  b.issued.through (nowAt f)=true ∧ b.annexes=.yes ∧
  (Guarantee.Certificate.Verified b.text g.parties.guarantor b.seals .yes ∧
    ∃ z, d.review=.ok (.independent z) ∧
      ∃ w, b.issue.windowAt z (.atMoment ⟨(nowAt f).day,(nowAt f).pos⟩)=.ok (some w) ∧
        w.first≤(nowAt f).day ∧ (nowAt f).day≤w.last ∧ z.issued≤(nowAt f).day ∧
        Guarantee.Settlement.Calculates b.issue.observed (nowAt f).day z.quantity q.amount) ∧
  Guarantee.called g ⟨f.call.deal,q.creditor,q.against,g.object,b.trigger,q.amount⟩=true

def Ownership (f : File) (a : Conveyance) :=
  f.relation.provider=(money f.sale).debtor ∧ a.terms.proposal.terms=f.paper ∧
  a.terms.proposal.description="transfer of title" ∧ a.terms.proposal.limit=price f ∧
  a.terms.asset≠f.sale.record.terms.thing ∧
  Backing.Assent.Thing.Effective a.terms (money f.sale) a.votes a.hand (nowAt f) a.conforming

def Proceeds (f : File) (a : Factoring) :=
  a.settlement=f.paper ∧ a.move.id=a.settlement ∧ a.secures=money f.sale ∧
  a.source.name="factor" ∧ a.source.code=a.settlement ∧
  a.source.begins.through a.move.date=true ∧ a.source.confirmed=.yes ∧
  a.move.old=f.relation.provider ∧ a.move.next=f.relation.beneficiary ∧
  f.relation.provider=(money f.sale).debtor ∧ a.right.b.key≠f.relation.link ∧
  a.right.b.object=(money f.sale).object ∧ a.move.date.through a.proceeds.time=true ∧
  a.proceeds.time.through (nowAt f)=true ∧
  ∃ z, Cession.Change a.right ⟨a.move,.agreement a.pact,some a.move.date⟩ (nowAt f) a.allowed z ∧
    Qualifies z.acquired.b a.proceeds ∧ a.proceeds.what.units ≤ z.acquired.b.units

def Grounds (f : File) : Papers → Prop
  | .surety c _ => PersonalCase f c
  | .pledge a => MortgageCase f a
  | .retention a => InHand f a
  | .penalty a => OneDay f a
  | .earnest x e => Retain f x e
  | .reserve x => Application f x
  | .guarantee b => Autonomous f b
  | .title a => Ownership f a
  | .factor a => Proceeds f a

theorem rates (d a) : accrues d a=true ↔ Binds d a := by
  cases a <;> simp [accrues,Binds,Forfeit.Law.enact,Forfeit.Writing.effective,
    Forfeit.Law.covered_iff,and_assoc]

private theorem anyOption {α : Type} (x : Option α) (p : α → Bool) :
    x.any p=true ↔ ∃ y, x=some y ∧ p y=true := by cases x <;> simp [Option.any]

theorem formation (f a) : established f a=true ↔ Grounds f a := by
  cases a with
  | surety c w => simp only [established,Grounds,PersonalCase,promised,Bool.and_eq_true,
      beq_iff_eq,recover_iff]
  | pledge a =>
    have m : Obligations.Security.mortgageForm a.written a.needsNotary a.certified=true ↔
        a.written=true ∧ (a.needsNotary=true → a.certified=true) :=
      Backing.Forms.mortgage ..
    simp [established,Grounds,pledged,MortgageCase,faces,Pool,voted,Signed,List.any_eq_true,
      Trace.ordered_iff,m,and_assoc]
  | retention a =>
    cases h : a.released <;> simp [established,Grounds,held,InHand,faces,Pool,h,Option.all,
      direct_iff,and_assoc]
  | penalty a =>
    cases h : (tariff a.rate).totalCap <;>
      simp [established,Grounds,charged,OneDay,rates,h,and_assoc]
  | earnest x e =>
    simp only [established,Grounds,forfeited,Retain,anyOption,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,Earnest.Paper.same,Earnest.Right.bill,and_assoc]
  | reserve x =>
    simp only [established,Grounds,funded,Application,Bool.and_eq_true,beq_iff_eq,
      Reserve.covered_iff,and_assoc]
  | guarantee b =>
    simp only [established,Grounds,bankCall,Autonomous,Bool.and_eq_true,beq_iff_eq,
      Guarantee.Certificate.nominal,and_assoc]
  | title a =>
    simp [established,Grounds,conveyed,Ownership,Backing.Assent.Thing.retained,and_assoc]
  | factor a =>
    simp only [established,Grounds,assigned,Proceeds,Backing.Scope.statutory,Backing.authorized,
      anyOption,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,Cession.change_iff,
      direct_iff,and_assoc]




def left (f : File) (a : Papers) (n : Nat) :=
  let rest := price f - n
  match a with
  | .surety c _ => min rest ((c.guaranty.totalPaymentLimit.map (·-c.spent)).getD (price f))
  | .pledge z => min rest (min z.fund.value z.terms.proposal.limit)
  | .retention z => min rest z.fund.value
  | .penalty z => (tariff z.rate).scaledAt rest
  | .earnest x _ => if x.payment.sum < rest then x.payment.sum else 0
  | .reserve x => min rest x.funding.sent
  | .guarantee _ => f.call.what.amount
  | .title _ => if rest=0 then 0 else 1
  | .factor z => min rest z.proceeds.what.units

def Bounded (x c r : Nat) := r≤x ∧ r≤c ∧ (r=x ∨ r=c)

def Remainder (f : File) (a : Papers) (n z : Nat) :=
  let rest := price f - n
  match a with
  | .surety c _ => Bounded rest ((c.guaranty.totalPaymentLimit.map (·-c.spent)).getD (price f)) z
  | .pledge h => Bounded rest (min h.fund.value h.terms.proposal.limit) z
  | .retention h => Bounded rest h.fund.value z
  | .penalty h => z=(tariff h.rate).dailyBps * rest
  | .earnest x _ => (x.payment.sum+n < price f ∧ z=x.payment.sum) ∨
      (price f ≤ x.payment.sum+n ∧ z=0)
  | .reserve x => Bounded rest x.funding.sent z
  | .guarantee _ => z=f.call.what.amount
  | .title _ => (n<price f ∧ z=1) ∨ (price f≤n ∧ z=0)
  | .factor h => Bounded rest h.proceeds.what.units z

theorem linear (f a) (h : Grounds f (.penalty a)) (n : Nat) :
    left f (.penalty a) n=(tariff a.rate).dailyBps * (price f-n) := by
  obtain ⟨_,_,_,_,_,_,_,u,v⟩ := (show OneDay f a from h)
  simp [left,Obligations.Penalty.Tariff.scaledAt,u,v,Nat.mul_comm]

theorem remainder (f a n z) (h : Grounds f a) :
    left f a n=z ↔ Remainder f a n z := by
  cases a with
  | penalty a => rw [linear f a h]; exact eq_comm
  | _ => simp only [left,Remainder,Bounded] <;> (repeat' split) <;> omega

theorem monotone (f a) (h : Grounds f a) (m n : Nat) (e : m≤n) :
    left f a n ≤ left f a m := by
  cases a with
  | penalty a =>
    rw [linear f a h,linear f a h]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left e _)
  | _ => simp only [left] <;> (repeat' split) <;> omega




def fits (f : File) (a : Papers) :=
  context f.sale && f.sale.quantity==price f &&
  f.relation.main==money f.sale && f.relation.method==method (relief a) &&
  Backing.attaches f.relation &&
  f.paper != f.sale.record.terms.priceKey && f.paper != f.sale.record.terms.articleKey &&
  f.call.deal==f.paper && f.call.time==nowAt f &&
  f.call.what.main==money f.sale && f.call.what.against==f.relation.provider &&
  f.call.what.creditor==f.relation.beneficiary && f.call.what.remedy==relief a &&
  decide (0<f.call.what.amount) && f.call.what.amount==left f a 0 &&
  established f a

def Admissible (f : File) (a : Papers) :=
  context f.sale=true ∧ f.sale.quantity=price f ∧
  f.relation.main=money f.sale ∧ f.relation.method=method (relief a) ∧
  Backing.Tied f.relation ∧
  f.paper≠f.sale.record.terms.priceKey ∧ f.paper≠f.sale.record.terms.articleKey ∧
  f.call.deal=f.paper ∧ f.call.time=nowAt f ∧
  f.call.what.main=money f.sale ∧ f.call.what.against=f.relation.provider ∧
  f.call.what.creditor=f.relation.beneficiary ∧ f.call.what.remedy=relief a ∧
  0<f.call.what.amount ∧ Remainder f a 0 f.call.what.amount ∧ Grounds f a

theorem admissible (f a) : fits f a=true ↔ Admissible f a := by
  simp only [fits,Admissible,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    Backing.attaches_iff,formation,and_assoc]
  by_cases g : Grounds f a
  · rw [←remainder f a 0 _ g,eq_comm (a:=left f a 0)]
  · simp [g]

theorem face (f a) (h : Admissible f a) :
    Grounds f a ∧ left f a 0=f.call.what.amount := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,g⟩ := h
  exact ⟨g,(remainder _ _ _ _ g).mpr r⟩

theorem beneficiary (f a) (h : Admissible f a) :
    f.call.what.creditor=(money f.sale).creditor ∧
    f.call.what.against=f.relation.provider ∧ f.call.what.main=money f.sale := by
  obtain ⟨_,_,d,_,u,_,_,_,_,m,j,k,_⟩ := h
  exact ⟨k.trans (u.2.2.2.1.trans (congrArg Bond.creditor d)),j,m⟩


theorem reserveDraw (f x) (h : Admissible f (.reserve x)) (n : Nat) :
    let u := {x with due:={x.due with amount:=price f-n}}
    Reserve.draw .automatic .independent u (nowAt f)=left f (.reserve x) n := by
  obtain ⟨_,_,_,_,m⟩ := (show Application f x from (face _ _ h).1)
  have y := (Reserve.covered_iff ..).mpr m
  intro u
  have w : Reserve.covered .automatic .independent u (nowAt f)=true := y
  rw [Reserve.draw,if_pos w]
  exact Nat.min_comm ..

end Dogma.AttachedDefence
