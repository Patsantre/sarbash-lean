import Dogma.ThirdInKindGift
import Dogma.PartialDefence
import Dogma.CessionConsent
import Dogma.CessionGrounds
import Dogma.CessionDates
import Dogma.CessionPleaSource
import Dogma.OutsideRole




set_option autoImplicit false
namespace Dogma.ThirdInKind
open Replacement InnerGift GiftSeries

inductive Voice where | citation | author
  deriving DecidableEq, Repr

def claim (b : Book) (q : Request) : Voice → Option Portion
  | .citation => (receive (outside b) q).bind (·.quotation.detail)
  | .author => (run b q).bind (·.explanation.detail)

def Ground (b : Book) (q : Request) : Voice → Prop
  | .citation => Observed (outside b) q
  | .author => Admissible b q ∧ Interest q.f

theorem claim_iff (b q v p) : claim b q v=some p ↔
    Ground b q v ∧ LimitsMet q ∧ Statutory q p := by
  cases v with
  | citation =>
    simp only [claim,Option.bind_eq_some,Ground]
    constructor
    · rintro ⟨z,u,t⟩
      exact ⟨((receive_iff ..).mp u).1,(transfer_iff u _).mp t⟩
    rintro ⟨h,t⟩
    have u : receive (outside b) q=some _ := if_pos ((check_iff ..).mpr h)
    exact ⟨_,u,(transfer_iff u _).mpr t⟩
  | author =>
    simp only [claim,Option.bind_eq_some,Ground]
    constructor
    · rintro ⟨z,u,t⟩
      obtain ⟨i,k⟩ := (author_iff u _).mp t
      exact ⟨⟨((run_iff ..).mp u).1,i⟩,(transfer_iff (projects u) _).mp k⟩
    rintro ⟨⟨h,i⟩,t⟩
    have u : run b q=some _ := if_pos ((valid_iff ..).mpr h)
    exact ⟨_,u,(author_iff u _).mpr ⟨i,(transfer_iff (projects u) _).mpr t⟩⟩

theorem observed {b q v} (g : Ground b q v) : Observed (outside b) q := by
  cases v with
  | citation => exact g
  | author => exact g.1.observation



theorem part_goods (q : Request) (g : Goods q) :
    permit q=true ↔
      q.limits.personalBan=false ∧ q.limits.statutoryBan=false ∧
      q.limits.conditionsDisplaced=false ∧
      (q.f.paid=q.f.bond.units ∨ (q.limits.nonCashRestriction=false ∧
        q.limits.divisible=true ∧ q.limits.greaterBurden=false)) ∧
      q.terms.due=q.f.t.due ∧ separate q.f.bond q.terms=true := by
  obtain ⟨i,o⟩ := g
  simp [permit_iff,LimitsMet,Follows,Divided,o,and_assoc]

theorem part_cash (q : Request) (m : Money q) :
    permit q=true ↔
      q.limits.personalBan=false ∧ q.limits.statutoryBan=false ∧
      q.limits.conditionsDisplaced=false ∧
      (q.f.paid=q.f.bond.units ∨ q.limits.monetaryPartBan=false) ∧
      q.terms.due=q.f.t.due ∧ separate q.f.bond q.terms=true := by
  obtain ⟨c,o⟩ := m
  simp [permit_iff,LimitsMet,Follows,Divided,o,and_assoc]



structure Conditions where
  departure : Option Cession.Departure := none
  approvals : List Cession.Approval := []
  essential : Bool := false
  consentByLaw : Bool := false
  changeBurden : Bool := false
  contractBan : Bool := false
  prepaymentShort : Nat := 0
  deriving Repr, DecidableEq

def votes (c : Conditions) : Cession.Votes.Facts :=
  {approvals:=c.approvals,essential:=c.essential,byLaw:=c.consentByLaw,burden:=c.changeBurden}



def permission (q : Request) (c : Conditions) : Option Bool :=
  if Cession.borrowed .assignment388 c.departure = .general then
    some (Cession.Votes.permission (title q) (event q).move (votes c) &&
      (Foreign.money q.f.bond.object || (!c.contractBan && c.prepaymentShort==0)))
  else none

def Consent (q : Request) (c : Conditions) :=
  ∃ a ∈ c.approvals, a.transfer=(event q).move ∧ a.voter=q.f.bond.debtor ∧
    a.date.through q.f.act.time=true

def General (c : Conditions) :=
  ∀ e, c.departure=some e → e.target≠.assignment388

def Allowed (q : Request) (c : Conditions) :=
  General c ∧
    (Consent q c ∨ c.essential=false ∧ c.consentByLaw=false ∧
      ((q.f.bond.conduct=.doAct ∧ Money q) ∨ c.changeBurden=false)) ∧
    (Money q ∨ c.contractBan=false ∧ c.prepaymentShort=0)

theorem general_iff (c) :
    Cession.borrowed .assignment388 c.departure=.general ↔ General c := by
  rw [Cession.default_iff,and_iff_right (by decide)]
  rfl

theorem permission_iff (q c) : permission q c=some true ↔ Allowed q c := by
  unfold permission
  have neg (x : Bool) : (!x)=true ↔ x=false := by cases x <;> decide
  split
  · next h =>
    rw [Allowed,and_iff_right ((general_iff c).mp h)]
    simp only [Option.some.injEq,Bool.and_eq_true,Bool.or_eq_true,neg,
      beq_iff_eq,Foreign.money_iff,Cession.Votes.permission_iff]
    rfl
  · next h => simp [Allowed,← general_iff,h]

theorem exception_iff (q c) : permission q c=none ↔ ¬General c := by
  simp [permission,← general_iff]



def verified (b : Book) (q : Request) (v : Voice) (c : Conditions) :=
  if permission q c=some true then claim b q v else none

theorem verified_iff (b q v c p) :
    verified b q v c=some p ↔ Ground b q v ∧ LimitsMet q ∧ Allowed q c ∧
      Content q.f q.limits q.terms q.f.paid p := by
  have e : verified b q v c=some p ↔ Allowed q c ∧ claim b q v=some p := by
    unfold verified
    split <;> rename_i h <;> simp [← permission_iff,h]
  rw [e,claim_iff]
  exact ⟨fun ⟨a,g,m,s⟩ => ⟨g,m,a,(statute_iff (observed g) _).mp s⟩,
    fun ⟨g,m,a,k⟩ => ⟨a,g,m,(statute_iff (observed g) _).mpr k⟩⟩


theorem available_iff (b q v c) :
    (∃ p, verified b q v c=some p) ↔ Ground b q v ∧ LimitsMet q ∧ Allowed q c := by
  simp only [verified_iff]
  exact ⟨fun ⟨_,g,l,a,_⟩ => ⟨g,l,a⟩,fun ⟨g,l,a⟩ =>
    ⟨_,g,l,a,(moved_iff _ _ _ _ _ (paid_bounds _ (observed g).facts.1).2).mp rfl⟩⟩

theorem indivisible (b q v c p) (u : verified b q v c=some p)
    (i : q.f.t.divisible=false ∨ q.f.t.allTogether=true) :
    p.remaining=0 ∧ p.acquired.units=q.f.bond.units := by
  obtain ⟨g,_,_,_,sum,got,_⟩ := (verified_iff ..).mp u
  have h := (observed g).facts
  have eq : q.f.paid=q.f.bond.units := by
    rw [paid _ h.1]
    rcases h.2.1 with k|⟨_,_,s,t⟩
    · exact k
    change q.f.t.divisible=true at s
    change q.f.t.allTogether=false at t
    rcases i with a|a <;> simp_all only [Bool.false_eq_true,Bool.true_eq_false]
  rw [got]
  exact ⟨by omega,eq⟩



def referral (q : Request) (c : Conditions) : Option Bool :=
  if permit q then permission q c else some false

theorem via387 (b q v c p) : verified b q v c=some p ↔
    Ground b q v ∧ ∃ s, Cession.explain (title q)
      (Cession.Third.file q.f q.receipt.uid) q.cut (referral q c) = .shifted s ∧
      s.source=q.receipt.uid ∧ s.atDate=q.receipt.time ∧ Cession.Third.project s=p := by
  have k : referral q c=some true ↔ LimitsMet q ∧ Allowed q c := by
    unfold referral
    split <;> rename_i h <;> simp [← permit_iff,h,permission_iff]
  rw [verified_iff]
  apply and_congr_right
  intro g
  rw [← statute_iff (observed g)]
  simp only [Cession.explain_iff,k,Statutory]
  constructor
  · rintro ⟨l,a,s,m,t⟩
    exact ⟨s,⟨⟨l,a⟩,m⟩,t⟩
  rintro ⟨s,⟨⟨l,a⟩,m⟩,t⟩
  exact ⟨l,a,s,m,t⟩



def holder (q : Request) (p : Portion) : Cession.Mail.State :=
  {first:=p.predecessor,current:=⟨p.acquired,.ordinary,p.terms⟩,history:=[(event q).move]}

abbrev Plea := Cession.TermsAt.PleaSource.Entry

def defence (q : Request) (p : Portion) (box : Cession.Mail.Box)
    (r : Cession.Defence.Reading) (e : Plea) :=
  e.plea.learned.through q.cut &&
  Cession.Defence.reply r (holder q p) box e.plea p.acquired.creditor q.cut

def Timely (q : Request) (p : Portion) (box : Cession.Mail.Box)
    (r : Cession.Defence.Reading) (e : Plea) :=
  let ds := Cession.Defence.arrivals box [(event q).move] q.cut
  e.plea.learned.through q.cut=true ∧ e.plea.key=p.acquired.key ∧
  e.plea.debtor=p.acquired.debtor ∧ e.plea.proved=true ∧
  e.plea.arisen.through e.plea.available=true ∧ e.plea.arisen.through e.plea.learned=true ∧
  e.plea.available.through q.cut=true ∧ q.f.act.time.through q.cut=true ∧
  e.plea.against=p.predecessor ∧ p.predecessor≠p.acquired.creditor ∧
  (∀ d ∈ ds, e.plea.arisen.through d=true) ∧
  (r=.basis ∨ ∀ d ∈ ds, e.plea.available.through d=true)

theorem defence_iff (q p box r e) :
    defence q p box r e=true ↔ Timely q p box r e := by
  simp [defence,Timely,Cession.Defence.reply_iff,Cession.Defence.Existing,holder,and_assoc,
    show (event q).move.date=q.f.act.time from rfl]



def hearing (b : Book) (q : Request) (v : Voice) (c : Conditions)
    (box : Cession.Mail.Box) (r : Cession.Defence.Reading) (e : Plea) := do
  let p ← verified b q v c
  if e.debt==some b.principal && e.demand==p.acquired &&
      Cession.Mail.sequenceOK box (event q).move q.cut
  then some (p,defence q p box r e)
  else none

theorem hearing_iff (b q v c box r e p answer) :
    hearing b q v c box r e=some (p,answer) ↔
    Ground b q v ∧ LimitsMet q ∧ Allowed q c ∧ Content q.f q.limits q.terms q.f.paid p ∧
    e.debt=some b.principal ∧ e.demand=p.acquired ∧
    Cession.Mail.ConsistentDates box (event q).move q.cut ∧
    (answer=true ↔ Timely q p box r e) := by
  have eq : (answer=true ↔ Timely q p box r e) ↔ defence q p box r e=answer := by
    rw [← defence_iff]
    exact ⟨fun k => Bool.eq_iff_iff.mpr k.symm,fun k => by rw [k]⟩
  rw [eq]
  simp only [hearing,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨w,u,f⟩
    split at f
    · next ok =>
      simp only [Bool.and_eq_true,beq_iff_eq,Cession.Mail.sequence_iff] at ok
      obtain ⟨rfl,h⟩ := Prod.mk.inj (Option.some.inj f)
      obtain ⟨g,l,a,x⟩ := (verified_iff ..).mp u
      exact ⟨g,l,a,x,ok.1.1,ok.1.2,ok.2,h⟩
    contradiction
  rintro ⟨g,l,a,x,s,t,d,h⟩
  exact ⟨p,(verified_iff ..).mpr ⟨g,l,a,x⟩,by simp [s,t,h,(Cession.Mail.sequence_iff ..).mpr d]⟩



theorem no_remittance {q : Request} (g : Goods q) (x : Revision.Integrated.Request)
    (start : Moment) (n : Key) (policy : Revision.Integrated.Policy) :
    OutsideRole.matchesTape x q.f start n=false ∧
    FullThird.checkReceipt q.f.t.frame x policy≠.ok true := by
  have bad : ¬ FullThird.Linked q.f.t.frame x.input.story.raw.terms := by
    rintro ⟨_,_,⟨k,m⟩,_⟩
    obtain ⟨_,i⟩ := g
    change q.f.bond.object=.money k at m
    rw [i] at m
    contradiction
  exact ⟨Bool.eq_false_iff.mpr (fun h => bad ((OutsideRole.match_iff ..).mp h).1),
    fun h => bad ((FullThird.receipt_iff ..).mp h).1⟩



def documented (b : Book) (q : Request) (v : Voice) (c : Conditions)
    (i : Competition.Attach.Inventory) : Option Portion := do
  let p ← verified b q v c
  if Competition.Attach.ready q.f q.limits q.terms i &&
    Competition.Attach.checkedRefs p.terms (Competition.Attach.acquired q.f i)
  then some p else none

theorem documented_iff (b q v c i p) : documented b q v c i=some p ↔
    verified b q v c=some p ∧ Competition.Attach.ready q.f q.limits q.terms i=true ∧
    Competition.Attach.checkedRefs p.terms (Competition.Attach.acquired q.f i)=true := by
  simp only [documented,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨s,h,u⟩
    split at u
    · next ok =>
      cases Option.some.inj u
      exact ⟨h,(Bool.and_eq_true ..).mp ok⟩
    contradiction
  rintro ⟨h,k⟩
  exact ⟨p,h,if_pos ((Bool.and_eq_true ..).mpr k)⟩

theorem links (b q v c i p) (u : documented b q v c i=some p) :
    i.debt=b.principal ∧ i.due=p.terms.due ∧
    (∀ s ∈ Competition.Attach.acquired q.f i, s.holder=p.acquired.creditor) ∧
    ∀ k, (p.terms.interestTerms=some k → ∃ s∈Competition.Attach.acquired q.f i,
      s.term.key=k ∧ Cession.Bundle.earns s.kind=true) ∧
      (p.terms.security=some k → ∃ s∈Competition.Attach.acquired q.f i,
        s.term.key=k ∧ Cession.Bundle.secures s.kind=true) := by
  obtain ⟨h,a,d⟩ := (documented_iff ..).mp u
  obtain ⟨g,_,_,_,_,e,t,_⟩ := (verified_iff ..).mp h
  simp only [Competition.Attach.ready,Bool.and_eq_true,beq_iff_eq,and_assoc] at a
  exact ⟨a.2.1.trans (observed g).debt.symm,a.2.2.1.trans t.symm,
    fun s m => by rw [e]; exact (Competition.Attach.owner _ _ s m).1,
    fun k => Competition.Attach.identifies _ _ k d⟩




theorem intake_iff {a q z} (u : receive a q=some z) :
    (z.required=true ↔ Foreign.PartialDefence.assess q.parties q.f.t=.required) ∧
    (Foreign.PartialDefence.assess q.parties q.f.t=.mayRefuse ↔
      ∃ r, Foreign.PartialDefence.Justifies q.f.t r) := by
  obtain ⟨h,_,d,_⟩ := (receive_iff ..).mp u
  obtain ⟨e,s,_,k,i⟩ := h.facts
  have w : Foreign.PartialDefence.Within q.f.t := ⟨k,i,e.1,e.2.1,s⟩
  rw [Foreign.PartialDefence.compulsory_iff,Foreign.required_iff,
    Foreign.PartialDefence.refusal_iff _ _ w]
  exact ⟨d,exists_congr fun _ => Foreign.PartialDefence.objection_iff ..⟩




def fromOffer (b : Book) (q : Request) (offered : Item Delivery) (v : Voice) (c : Conditions) :=
  if {offered with what:={offered.what with units:=q.receipt.what.units}}=q.receipt ∧
    q.receipt.what.units ≤ offered.what.units ∧ offered.what.units ≤ b.principal.units
  then verified b q v c else none

theorem fromOffer_iff (b q offered v c p) :
    fromOffer b q offered v c=some p ↔
      {offered with what:={offered.what with units:=q.receipt.what.units}}=q.receipt ∧
      q.receipt.what.units ≤ offered.what.units ∧ offered.what.units ≤ b.principal.units ∧
      Ground b q v ∧ LimitsMet q ∧ Allowed q c ∧
      Content q.f q.limits q.terms q.f.paid p ∧ p.acquired.units=q.receipt.what.units := by
  unfold fromOffer
  split
  · next h =>
    obtain ⟨a,m,n⟩ := h
    rw [verified_iff,and_iff_right a,and_iff_right m,and_iff_right n]
    constructor
    · rintro ⟨g,l,x,y⟩
      have d := observed g
      exact ⟨g,l,x,y,by rw [y.2.2.1,d.receipt,← paid _ d.facts.1]⟩
    exact fun ⟨g,l,x,y,_⟩ => ⟨g,l,x,y⟩
  · next no =>
    exact ⟨(fun e => by cases e),fun ⟨a,m,n,_⟩ => False.elim (no ⟨a,m,n⟩)⟩

theorem no_price {b q v c p} (g : Goods q) (u : verified b q v c=some p) :
    p.acquired.object=q.f.bond.object ∧ (∀ currency, p.acquired.object≠.money currency) ∧
    p.acquired.debtor=b.principal.debtor ∧ p.acquired.source=b.principal.source ∧
    p.acquired.basis=b.principal.basis ∧ p.acquired.conduct=.doAct := by
  obtain ⟨a,_,_,_,_,x,_⟩ := (verified_iff ..).mp u
  have h := observed a
  have d : b.principal=q.f.bond := h.debt
  rw [x,d]
  have actEq : q.f.bond.conduct=.doAct := h.facts.1.2.1.1.2.2.1.2.2.1
  refine ⟨rfl,?_,rfl,rfl,rfl,actEq⟩
  obtain ⟨i,o⟩ := g
  change ∀ k, q.f.bond.object≠.money k
  simp [o]

end Dogma.ThirdInKind
