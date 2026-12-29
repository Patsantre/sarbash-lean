import Dogma.GiftSeriesStep




set_option autoImplicit false
namespace Dogma.ThirdInKind
open Replacement InnerGift GiftSeries

def supportedObject : Object → Bool
  | .thing _ | .money _ => true
  | _ => false

def Goods (q : Request) := ∃ i, q.f.bond.object = .thing i
def Money (q : Request) := ∃ c, q.f.bond.object = .money c

theorem kinds (q : Request) :
    supportedObject q.f.bond.object = true ↔ Goods q ∨ Money q := by
  unfold Goods Money
  cases q.f.bond.object <;> simp [supportedObject]



def external (q : Request) : Facts := ⟨q.f.t,q.f.received,none,none,0,false⟩

theorem external_iff (q) : Clear (external q) ↔
    Executed q.f ∧ Size q.f ∧ q.f.t.elsewhereDefective=false ∧
    q.f.bond.debtor≠q.f.bond.creditor ∧ q.f.t.frame.intact=true := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2.2.2⟩,?_⟩
  rintro ⟨e,s,w⟩
  exact ⟨e,s,(fun _ k => by cases k),(fun _ k => by cases k),
    Nat.zero_le _,(fun _ k => by cases k),w⟩

def check (a : GiftSeries.Account) (q : Request) :=
  supportedObject q.f.bond.object && a.principal==q.f.bond &&
  q.receipt==q.f.act && q.f.act.time.through q.cut &&
  Trace.ordered (a.history ++ [q.f.act]) &&
  EventKeys.disjoint a.history (Actor.opened q.f.t.frame) && clear (external q)

structure Observed (a : GiftSeries.Account) (q : Request) : Prop where
  kind : Goods q ∨ Money q
  debt : a.principal=q.f.bond
  receipt : q.receipt=q.f.act
  seen : q.f.act.time.through q.cut=true
  history : Trace.Admissible (a.history ++ [q.f.act])
  distinct : ∀ e ∈ a.history, ∀ z ∈ Actor.opened q.f.t.frame, e.uid≠z.uid
  facts : Executed q.f ∧ Size q.f ∧ q.f.t.elsewhereDefective=false ∧
    q.f.bond.debtor≠q.f.bond.creditor ∧ q.f.t.frame.intact=true

theorem check_iff (a q) : check a q=true ↔ Observed a q := by
  simp only [check,Bool.and_eq_true,kinds,beq_iff_eq,Trace.ordered_iff,
    EventKeys.disjoint_iff,clear_iff,external_iff,and_assoc]
  exact ⟨fun ⟨k,d,r,s,h,i,f⟩ => ⟨k,d,r,s,h,i,f⟩,
    fun u => ⟨u.kind,u.debt,u.receipt,u.seen,u.history,u.distinct,u.facts⟩⟩

theorem cash_domain (a q) : GiftSeries.Received a q ↔ Observed a q ∧ Money q := by
  exact ⟨fun h => ⟨⟨.inr h.money,h.debt,h.receipt,h.seen,h.history,h.distinct,
    h.paid,h.size,h.sound,h.different,h.intact⟩,h.money⟩,
    fun ⟨h,m⟩ => ⟨h.debt,h.receipt,h.seen,h.history,h.distinct,m,h.facts.1,
      h.facts.2.1,h.facts.2.2.1,h.facts.2.2.2.1,h.facts.2.2.2.2⟩⟩

variable {a : GiftSeries.Account} {q : Request}

def title (q : Request) := Cession.Third.title q.f q.limits q.terms
def event (q : Request) := Cession.Third.file q.f q.f.act.uid



theorem change_at (h : Observed a q) (ok : Bool) (s : Cession.Share) :
    Cession.change (title q) (event q) q.cut ok = some s ↔
      ok=true ∧ Cession.Split (title q) (event q).move q.f.paid s := by
  have e := h.facts.1
  have g := (Cession.Third.performed q.f q.limits q.terms q.f.act.uid).mpr e
  have n := paid_bounds _ e
  have eq : Cession.count (title q) (event q).cause=q.f.paid := by
    rw [paid _ e] at n ⊢
    exact Nat.min_eq_right n.2
  have tr : Cession.Trigger (title q) (event q).move (event q).cause :=
    (Cession.trigger_iff ..).mp g.1
  have parties : Cession.Matches (title q) (event q).move :=
    ⟨rfl,rfl,rfl,rfl,Ne.symm e.1.2.2,Ne.symm e.1.1,Ne.symm h.facts.2.2.2.1⟩
  rw [Cession.change_iff,Cession.Change,eq]
  refine ⟨fun u => u.2.2.2.2.2.2.2,?_⟩
  exact fun k => ⟨⟨q.f.act.time,rfl,by simp [Cession.Third.move,event,Cession.Third.file,Moment.through],h.seen⟩,
    h.seen,parties,Nat.lt_of_lt_of_le n.1 n.2,rfl,tr,n.1,k⟩

theorem law_content (h : Observed a q) (ok : Bool) (p : Portion) :
    law q ok=some p ↔ ok=true ∧ Content q.f q.limits q.terms q.f.paid p := by
  change (Cession.change (title q) (event q) q.cut ok).map Cession.Third.project = _ ↔ _
  rw [Option.map_eq_some', ← moved_iff _ _ _ _ _ (paid_bounds _ h.facts.1).2]
  simp only [change_at h,← Cession.split_iff]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,v⟩
    exact ⟨u,v⟩
  exact fun ⟨u,v⟩ => ⟨_,⟨u,rfl⟩,v⟩

theorem quoted (h : Observed a q) (z) :
    quote q=z ↔ Quoted q.f q.limits q.terms z := by
  have d (p) : (quote q).detail=some p ↔ PortionOf q.f q.limits q.terms p := by
    simp only [quote,law_content h,permit_iff,PortionOf,LimitsMet,and_assoc]
  exact ⟨fun e => e ▸ (show Quoted q.f q.limits q.terms (quote q) from ⟨rfl,d⟩),
    fun u => sameStatement u.1.symm (sameOption fun p => (d p).trans (u.2 p).symm)⟩



def Statutory (q : Request) (p : Portion) :=
  ∃ s, Cession.Change (title q) (Cession.Third.file q.f q.receipt.uid) q.cut true s ∧
    s.source=q.receipt.uid ∧ s.atDate=q.receipt.time ∧ Cession.Third.project s=p

theorem statute_iff (h : Observed a q) (p) :
    Statutory q p ↔ Content q.f q.limits q.terms q.f.paid p := by
  rw [← (law_content h true p).trans (and_iff_right rfl)]
  unfold Statutory
  rw [h.receipt,law,Option.map_eq_some']
  constructor
  · rintro ⟨s,c,_,_,v⟩
    exact ⟨s,(Cession.change_iff ..).mpr c,v⟩
  rintro ⟨s,u,v⟩
  have c := (Cession.change_iff ..).mp u
  have d := c.2.2.2.2.2.2.2.2
  exact ⟨s,c,d.2.2.1,d.2.2.2,v⟩

def receive (a : GiftSeries.Account) (q : Request) : Option GiftSeries.Receipt :=
  if check a q then some ⟨subtract a q (a.principal.units-q.f.paid),
    Foreign.must q.parties q.f.t,quote q⟩ else none

def Settlement (a : GiftSeries.Account) (q : Request) (z : GiftSeries.Receipt) :=
  Observed a q ∧ (∃ n, n+q.f.paid=a.principal.units ∧ z.after=subtract a q n) ∧
  (z.required=true ↔ Foreign.Proper q.f.t ∧ ∃ r, Foreign.Cause q.parties q.f.t r) ∧
  Quoted q.f q.limits q.terms z.quotation

theorem receive_iff (a q z) : receive a q=some z ↔ Settlement a q z := by
  unfold receive
  split
  · next yes =>
    have h := (check_iff ..).mp yes
    have b : q.f.paid ≤ a.principal.units := h.debt.symm ▸ (paid_bounds _ h.facts.1).2
    constructor
    · rintro e
      cases e
      exact ⟨h,⟨_,Nat.sub_add_cancel b,rfl⟩,Foreign.required_iff ..,(quoted h _).mp rfl⟩
    rintro ⟨_,⟨n,add,e⟩,d,t⟩
    have k : a.principal.units-q.f.paid=n := by omega
    have v := Bool.eq_iff_iff.mpr ((Foreign.required_iff q.parties q.f.t).trans d.symm)
    rw [k,← e,v,(quoted h _).mpr t]
  · next no => simp [Settlement,← check_iff,no]

theorem none_iff (a q) : receive a q=none ↔ ¬ Observed a q := by
  simp [receive,← check_iff]

theorem cash_iff (a q z) : cash a q=some z ↔ receive a q=some z ∧ Money q := by
  rw [GiftSeries.cash_iff,receive_iff,Settled,Settlement,cash_domain]
  exact ⟨fun ⟨⟨u,m⟩,w⟩ => ⟨⟨u,w⟩,m⟩,fun ⟨⟨u,w⟩,m⟩ => ⟨⟨u,m⟩,w⟩⟩

theorem cash_same (a) (m : Money q) : receive a q=cash a q :=
  sameOption fun _ => ((cash_iff ..).trans (and_iff_left m)).symm

theorem goods_not_cash (a) (g : Goods q) : cash a q=none := by
  apply (cash_none ..).mpr
  rintro h
  obtain ⟨i,e⟩ := g
  obtain ⟨c,u⟩ := h.money
  rw [e] at u
  contradiction

theorem independent (a) (q : Request) (own gift comp interest reason benefit) :
    receive a {q with f:={q.f with own,gift,otherCompensation:=comp, independentInterest:=interest},reason,benefit} = receive a q := rfl

variable {z : GiftSeries.Receipt}

theorem transfer_iff (u : receive a q=some z) (p : Portion) :
    z.quotation.detail=some p ↔ LimitsMet q ∧ Statutory q p := by
  obtain ⟨h,_,_,_,d⟩ := (receive_iff ..).mp u
  rw [d,statute_iff h]
  simp only [LimitsMet,PortionOf,and_assoc]

theorem exists_iff (u : receive a q=some z) :
    (∃ p, z.quotation.detail=some p) ↔ LimitsMet q := by
  have h := ((receive_iff ..).mp u).1
  simp only [transfer_iff u,statute_iff h,← moved_iff _ _ _ _ _ (paid_bounds _ h.facts.1).2]
  exact ⟨fun ⟨_,t,_⟩ => t, fun t => ⟨_,t,rfl⟩⟩

theorem actual_receipt (u : receive a q=some z) (place : Key) :
    Instalments.actual (Foreign.parts q.f.t) ⟨q.f.t.frame.asDebtor,place,q.f.received⟩ q.cut =
      Foreign.residual q.f.t q.f.received ∧
    (Foreign.residual q.f.t q.f.received).openAmount=z.after.principal.units ∧
    z.after.principal.units+q.receipt.what.units=a.principal.units ∧
    z.after.history = a.history ++ [q.receipt] := by
  obtain ⟨h,⟨n,k,e⟩,_⟩ := (receive_iff ..).mp u
  have v := k.trans (congrArg Bond.units h.debt)
  rw [e,h.receipt,actual _ h.facts.1 h.facts.2.1,h.seen,if_pos rfl]
  refine ⟨rfl,?_,?_,rfl⟩
  · change q.f.bond.units-q.f.paid=n
    omega
  rw [← paid _ h.facts.1]
  exact k

theorem identity (u : receive a q=some z) {p} (v : z.quotation.detail=some p) :
    p.predecessor=a.principal.creditor ∧ p.remaining=z.after.principal.units ∧
    p.acquired={a.principal with creditor:=q.receipt.what.giver, units:=q.receipt.what.units} ∧
    p.terms.due=q.f.t.due ∧ p.terms.interestTerms=q.terms.interestTerms ∧
    p.terms.security=related q.limits q.terms ∧
    p.remaining+p.acquired.units=a.principal.units ∧
    p.predecessor≠p.acquired.creditor := by
  obtain ⟨h,⟨n,k,e⟩,_,_,d⟩ := (receive_iff ..).mp u
  obtain ⟨_,date,_,who,sum,got,time,rest⟩ := (d p).mp v
  rw [h.debt] at k
  rw [got,h.receipt,h.debt,e,← paid _ h.facts.1]
  exact ⟨who,Nat.add_right_cancel (sum.trans k.symm),rfl,time.trans date,rest.1,rest.2,
    sum,who.symm ▸ h.facts.1.1.2.2.symm⟩

theorem no_replay (u : receive a q=some z) (r : Request) (id : r.f.act.uid=q.receipt.uid) :
    receive z.after r=none := by
  apply (none_iff ..).mpr
  intro h
  have m : q.receipt ∈ z.after.history := by rw [(actual_receipt u 0).2.2.2]; exact Joint.append.mpr (.inr (.head _))
  exact (fresh h.history _ m).1 id.symm

end Dogma.ThirdInKind
