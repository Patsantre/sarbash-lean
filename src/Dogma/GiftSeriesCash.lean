import Dogma.InnerGiftBook




set_option autoImplicit false
namespace Dogma.GiftSeries
open Replacement InnerGift

structure Account where
  principal : Bond
  history : List (Item Delivery)
  deriving DecidableEq, Repr

def outside (b : Book) : Account := ⟨b.principal,b.history⟩



def received (a : Account) (q : Request) :=
  a.principal==q.f.bond && q.receipt==q.f.act && q.f.act.time.through q.cut &&
  Trace.ordered (a.history ++ [q.f.act]) &&
  EventKeys.disjoint a.history (Actor.opened q.f.t.frame) &&
  Foreign.money q.f.bond.object && Foreign.taken q.f.t q.f.received &&
  InnerGift.admissible q.f && q.f.t.elsewhereDefective==false &&
  q.f.bond.debtor != q.f.bond.creditor && q.f.t.frame.intact

structure Received (a : Account) (q : Request) : Prop where
  debt : a.principal=q.f.bond
  receipt : q.receipt=q.f.act
  seen : q.f.act.time.through q.cut=true
  history : Trace.Admissible (a.history ++ [q.f.act])
  distinct : ∀ e ∈ a.history, ∀ z ∈ Actor.opened q.f.t.frame, e.uid≠z.uid
  money : ∃ c, q.f.bond.object=.money c
  paid : Executed q.f
  size : Size q.f
  sound : q.f.t.elsewhereDefective=false
  different : q.f.bond.debtor≠q.f.bond.creditor
  intact : q.f.t.frame.intact=true

theorem received_iff (a q) : received a q=true ↔ Received a q := by
  have taken : Foreign.taken q.f.t q.f.received=true ↔ Executed q.f :=
    Foreign.receipt_iff ..
  simp only [received,Bool.and_eq_true,beq_iff_eq,Trace.ordered_iff,
    EventKeys.disjoint_iff,Foreign.money_iff,taken,
    bne_iff_ne,and_assoc]
  exact ⟨fun ⟨d,r,t,h,k,m,e,s,x,y,i⟩ =>
    ⟨d,r,t,h,k,m,e,(size_iff _ e).mp s,x,y,i⟩,
    fun u => ⟨u.debt,u.receipt,u.seen,u.history,u.distinct,u.money,u.paid,
      (size_iff _ u.paid).mpr u.size,u.sound,u.different,u.intact⟩⟩



def law (q : Request) (permitted : Bool) :=
  (Cession.change (Cession.Third.title q.f q.limits q.terms)
    (Cession.Third.file q.f q.f.act.uid) q.cut permitted).map Cession.Third.project

def permit (q : Request) :=
  ordinary q.limits q.f.bond q.f.paid && q.terms.due==q.f.t.due &&
    separate q.f.bond q.terms

def LimitsMet (q : Request) :=
  Follows q.limits q.f.bond q.f.paid ∧ q.terms.due=q.f.t.due ∧
    separate q.f.bond q.terms=true

theorem permit_iff (q) : permit q=true ↔ LimitsMet q := by
  simp only [permit,LimitsMet,Bool.and_eq_true,Replacement.admissible_iff,
    beq_iff_eq,and_assoc]


def quote (q : Request) : Benefit.Statement := ⟨.entitled q.f.paid,law q (permit q)⟩

theorem law_eq {a q} (h : Received a q) (ok : Bool) :
    law q ok = if ok then some (moved q.f q.limits q.terms q.f.paid) else none := by
  have e := h.paid
  have g := (Cession.Third.performed q.f q.limits q.terms q.f.act.uid).mpr e
  have n := paid_bounds _ e
  have k := paid _ e
  rw [k] at n ⊢
  have test : Cession.inspect (Cession.Third.title q.f q.limits q.terms)
      (Cession.Third.move q.f q.f.act.uid) q.cut=.pass :=
    (Cession.pass_iff ..).mpr ⟨h.seen,
      ⟨rfl,rfl,rfl,rfl,Ne.symm e.1.2.2,Ne.symm e.1.1,Ne.symm h.different⟩,
      Nat.lt_of_lt_of_le n.1 n.2,rfl⟩
  have certain : Cession.certain (Cession.Third.file q.f q.f.act.uid) q.cut=true := by
    have same : q.f.act.time.through q.f.act.time=true := by simp [Moment.through]
    simp [Cession.certain,Cession.Third.file,Cession.Third.move,Option.any,same,h.seen]
  simp only [law,Cession.change,certain]
  cases ok <;>
    simp only [Cession.Third.file,test,g.1,beq_self_eq_true,
      Bool.true_and,Bool.and_true,Bool.and_false,if_true,Bool.false_eq_true,if_false]
  · rfl
  simp [Cession.count,Cession.Third.title,Cession.Third.cause,n.1,Nat.min_eq_right n.2,
    Cession.Third.project,Cession.splitAt,Cession.Third.move,moved,k]

theorem law_iff {a q} (h : Received a q) (ok p) :
    law q ok=some p ↔ ok=true ∧ Content q.f q.limits q.terms q.f.paid p := by
  rw [law_eq h,← moved_iff _ _ _ _ _ (paid_bounds _ h.paid).2]
  cases ok <;> simp

theorem quote_iff {a q} (h : Received a q) (s) :
    quote q=s ↔ Quoted q.f q.limits q.terms s := by
  have eq (p) : (quote q).detail=some p ↔ PortionOf q.f q.limits q.terms p := by
    simp only [quote,law_iff h,permit_iff,LimitsMet,PortionOf,and_assoc]
  exact ⟨fun e => e ▸ (show Quoted q.f q.limits q.terms (quote q) from ⟨rfl,eq⟩),
    fun w => sameStatement w.1.symm (sameOption fun p => (eq p).trans (w.2 p).symm)⟩



theorem quote_origin {a q} (h : Received a q) (p) :
    (quote q).detail=some p ↔ LimitsMet q ∧ ∃ s : Cession.Share,
      Cession.Change (Cession.Third.title q.f q.limits q.terms)
        (Cession.Third.file q.f q.receipt.uid) q.cut true s ∧
      s.source=q.receipt.uid ∧ s.atDate=q.receipt.time ∧ Cession.Third.project s=p := by
  rw [h.receipt]
  have eq : (quote q).detail=some p ↔ LimitsMet q ∧ law q true=some p := by
    simp only [quote,law_iff h,permit_iff,true_and]
  rw [eq,law,Option.map_eq_some']
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨s,u,v⟩
    have c := (Cession.change_iff ..).mp u
    have d := c.2.2.2.2.2.2.2.2
    exact ⟨s,c,d.2.2.1,d.2.2.2,v⟩
  rintro ⟨s,c,_,_,v⟩
  exact ⟨s,(Cession.change_iff ..).mpr c,v⟩

structure Receipt where
  after : Account
  required : Bool
  quotation : Benefit.Statement
  deriving DecidableEq, Repr

def subtract (a : Account) (q : Request) (n : Nat) : Account :=
  ⟨{a.principal with units:=n},a.history++[q.f.act]⟩

def cash (a : Account) (q : Request) : Option Receipt :=
  if received a q then some ⟨subtract a q (a.principal.units-q.f.paid),
    Foreign.must q.parties q.f.t,quote q⟩ else none

def Settled (a : Account) (q : Request) (z : Receipt) :=
  Received a q ∧ (∃ n, n+q.f.paid=a.principal.units ∧ z.after=subtract a q n) ∧
  (z.required=true ↔ Foreign.Proper q.f.t ∧ ∃ r, Foreign.Cause q.parties q.f.t r) ∧
  Quoted q.f q.limits q.terms z.quotation

theorem cash_iff (a q z) : cash a q=some z ↔ Settled a q z := by
  unfold cash
  split
  · next r =>
    have h := (received_iff ..).mp r
    have b : q.f.paid ≤ a.principal.units := h.debt.symm ▸ (paid_bounds _ h.paid).2
    constructor
    · rintro e
      cases e
      exact ⟨h,⟨_,Nat.sub_add_cancel b,rfl⟩,Foreign.required_iff ..,(quote_iff h _).mp rfl⟩
    rintro ⟨_,⟨n,add,e⟩,d,t⟩
    have k : a.principal.units-q.f.paid=n := by omega
    have v := Bool.eq_iff_iff.mpr ((Foreign.required_iff q.parties q.f.t).trans d.symm)
    rw [k,← e,v,(quote_iff h _).mpr t]
  · next r => simp [Settled,← received_iff,r]

theorem cash_none (a q) : cash a q=none ↔ ¬Received a q := by
  simp [cash,← received_iff]

theorem cash_independent (a : Account) (q : Request) (g : Option Generosity)
    (r : InnerGift.Reason) (m : Benefit.Meaning) :
    cash a {q with f:={q.f with gift:=g},reason:=r,benefit:=m}=cash a q := rfl

theorem actual_payment {a q z} (u : cash a q=some z) (place : Key) :
    Foreign.taken q.f.t q.f.received=true ∧
    Instalments.actual (Foreign.parts q.f.t) ⟨q.f.t.frame.asDebtor,place,q.f.received⟩ q.cut =
      Foreign.residual q.f.t q.f.received ∧
    (Foreign.residual q.f.t q.f.received).openAmount=z.after.principal.units ∧
    (Foreign.residual q.f.t q.f.received).extra=0 ∧
    z.after.principal.units+q.receipt.what.units=a.principal.units ∧
    z.after.principal.answer.against≠q.f.person := by
  obtain ⟨h,⟨n,k,e⟩,_⟩ := (cash_iff ..).mp u
  have v := k.trans (congrArg Bond.units h.debt)
  rw [e,h.receipt,actual _ h.paid h.size,h.seen,if_pos rfl]
  refine ⟨(Foreign.receipt_iff ..).mpr h.paid,rfl,?_,?_,?_,?_⟩
  · change q.f.bond.units-q.f.paid=n
    omega
  · change q.f.paid-q.f.bond.units=0
    omega
  · rw [← paid _ h.paid]
    exact k
  · change a.principal.debtor≠q.f.person
    rw [h.debt]
    exact Ne.symm h.paid.1.1



theorem cash_issued {a q z} (u : cash a q=some z) :
    (∀ p, z.quotation.detail=some p ↔ LimitsMet q ∧ Basis q.f q.limits q.terms p) ∧
    ((∃ t, z.quotation.detail=some t) ↔ LimitsMet q) := by
  obtain ⟨h,_,_,v⟩ := (cash_iff ..).mp u
  let atAct := {q with cut:=q.f.act.time}
  have r : Received a atAct := {h with seen:=by simp [atAct,Moment.through]}
  constructor
  · intro p
    have k := law_iff r true p
    rw [law,Option.map_eq_some',and_iff_right rfl] at k
    have eq : Basis q.f q.limits q.terms p ↔ Content q.f q.limits q.terms q.f.paid p := by
      simp only [Basis,← Cession.change_iff]
      exact k
    rw [v.2,eq]
    simp only [PortionOf,LimitsMet,and_assoc]
  constructor
  · rintro ⟨t,d⟩
    obtain ⟨l,e,j,_⟩ := (v.2 t).mp d
    exact ⟨l,e,j⟩
  rintro ⟨l,e,j⟩
  exact ⟨_,(v.2 _).mpr ⟨l,e,j,(moved_iff _ _ _ _ _ (paid_bounds _ h.paid).2).mp rfl⟩⟩

end Dogma.GiftSeries
