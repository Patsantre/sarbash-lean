import Dogma.PaperInterval
import Dogma.DocumentLoss




set_option autoImplicit false

namespace Dogma.RetryPaper
open Redress Redress.Cooperate

structure Offer where
  act : Item Delivery
  site : Nat
  timely : Bool
  ask : Option Receipt.Address
  deriving Repr, DecidableEq

structure Notice where
  denial : Receipt.Denial
  original : Option Key
  deriving Repr, DecidableEq

structure File where
  debt : Bond
  paid : Item Delivery
  policy : Instalments.Policy
  places : List Standard.Rule
  due : Moment
  cut : Moment
  mode : Receipt.Mode
  paper : Option Receipt.DebtPaper
  returnable : Bool
  ready : Bool
  lost : Option Moment
  offers : List Offer
  notices : List Notice
  replies : List Receipt.Reply
  deriving Repr, DecidableEq

abbrev Pair := Offer × Notice

def start (e : Pair) := e.2.denial.address.whenAt
def pairs (f : File) := f.offers.bind fun o => f.notices.map (Prod.mk o)

theorem pairs_iff (f e) :
    e ∈ pairs f ↔ e.1 ∈ f.offers ∧ e.2 ∈ f.notices := by
  cases e
  simp [pairs,Joint.collect,List.mem_map,and_assoc,and_left_comm,and_comm]

def payment (f : File) (u : Moment) : Receipt.Scene :=
  ⟨f.debt,f.paid,true,u,none,f.paper,f.returnable,f.policy⟩



def back (f : File) (r : Receipt.Reply) :=
  f.paper.any fun d =>
    Receipt.physical {payment f f.cut with transfer:={f.paid with time:=d.atTime}} r

def Handover (f : File) (r : Receipt.Reply) :=
  ∃ d, f.paper=some d ∧ f.returnable=true ∧ Receipt.Issued f.debt d d.atTime ∧
    r.address.sender=f.debt.creditor ∧ r.address.recipient=f.debt.debtor ∧
    d.atTime.through r.address.whenAt=true ∧ r.address.whenAt.through f.cut=true ∧
    ∃ z, r.returned=some z ∧ z.original=true ∧ z.number=d.number

theorem back_iff (f r) : back f r=true ↔ Handover f r := by
  cases h : f.paper <;>
    simp [back,Handover,h,Option.any,Receipt.physical_iff,Receipt.Returned,payment,
      and_assoc,and_comm,and_left_comm]

def valid (f : File) :=
  Foreign.cashBond f.debt && (payment f f.cut).proper && Receipt.possible (payment f f.cut) &&
    Trace.ordered (f.paid :: f.offers.map Offer.act) &&
    f.offers.all (fun o => o.act.time.through f.cut) &&
    decide ((f.replies.filter (back f)).length ≤ 1)

def Admissible (f : File) :=
  f.debt.conduct=.doAct ∧ (∃ k, f.debt.object=.money k) ∧
    Receipt.Fit (payment f f.cut) ∧ Receipt.Possible (payment f f.cut) ∧
    Trace.Admissible (f.paid :: f.offers.map Offer.act) ∧
    (∀ o ∈ f.offers, o.act.time.through f.cut=true) ∧
    (f.replies.filter (back f)).length ≤ 1

theorem valid_iff (f) : valid f=true ↔ Admissible f := by
  simp [valid,Admissible,Foreign.cashBond_iff,Receipt.proper_iff,Receipt.possible_iff,
    Trace.ordered_iff,List.all_eq_true,and_assoc]

def names (f : File) (e : Pair) :=
  e.2.original == f.paper.map Receipt.DebtPaper.number &&
    f.paper.all (fun p => Receipt.relates f.debt p e.1.act.time)

def Identified (f : File) (e : Pair) :=
  e.2.original = f.paper.map Receipt.DebtPaper.number ∧
    ∀ d, f.paper=some d → Receipt.Issued f.debt d e.1.act.time

theorem names_iff (f e) : names f e=true ↔ Identified f e := by
  cases h : f.paper <;> simp [names,Identified,h,Option.all,Receipt.issued_iff]

def able (f : File) (u : Moment) :=
  f.ready && f.lost.all (u.earlier ·)

theorem able_iff (f u) : able f u=true ↔
    f.ready=true ∧ ∀ t, f.lost=some t → u.earlier t=true := by
  cases h : f.lost <;> simp [able,h,Option.all]

def tender (f : File) (e : Pair) (u : Moment) (endAt : Option Moment) : Portion.Tender :=
  ⟨f.debt,f.places,[f.paid],⟨e.1.act,e.1.site,false⟩,e.1.timely,
    start e,u,endAt,able f u,false,f.policy⟩

def request (f : File) (e : Pair) : Portion.Request :=
  ⟨e.1.ask,f.paper,f.returnable,some e.2.denial,none⟩

def bare (f : File) (e : Pair) :=
  Portion.checked (tender f e (start e) none) (request f e)



def fixes (f : File) (e : Pair) (r : Receipt.Reply) :=
  match e.2.denial.act with
  | .handBack => back f r
  | _ => corrected (bare f e) r

def Restores (f : File) (e : Pair) (r : Receipt.Reply) :=
  let s := {(bare f e).scene with cut:=r.address.whenAt}
  match e.2.denial.act with
  | .handBack => Handover f r
  | .issue => Receipt.Directed s r.address ∧
      (r.separate=some e.1.act.what.units ∨
       Receipt.Returned s r ∧ ∃ z, r.returned=some z ∧ z.written=some e.1.act.what.units)
  | .explain => Receipt.Directed s r.address ∧ f.returnable=false ∧
      r.separate=some e.1.act.what.units ∧ r.lossMark=true

theorem fixes_iff (f e r) : fixes f e r=true ↔ Restores f e r := by
  have k : corrected (bare f e) r =
      Receipt.curedBy {(bare f e).scene with cut:=r.address.whenAt} r e.2.denial.act := rfl
  cases h : e.2.denial.act <;>
    simp only [fixes,Restores,h,k,back_iff,Receipt.curedBy,Receipt.signed_iff,Receipt.mark_iff]
  all_goals rfl

def first (ok : Receipt.Reply → Bool) (limit : Moment) : List Receipt.Reply → Moment
  | [] => limit
  | r::rs => Portion.restrictTo (first ok limit rs) (if ok r then some r.address.whenAt else none)

theorem earlier_min (t b : Moment) (s : Option Moment) :
    t.earlier (Portion.restrictTo b s)=true ↔ t.earlier b=true ∧
    ∀ u, s=some u → t.earlier u=true := by
  rw [← Portion.Period.right,Portion.upTo,Portion.Period.right]
  cases s <;> simp [Option.all,Portion.Period.right]

theorem first_iff (ok : Receipt.Reply → Bool) (b : Moment) (rs : List Receipt.Reply) (t : Moment) :
    t.earlier (first ok b rs)=true ↔ t.earlier b=true ∧
     ∀ r ∈ rs, ok r=true → t.earlier r.address.whenAt=true := by
  induction rs with
  | nil => simp [first]
  | cons r rs ih =>
    rw [first,earlier_min,ih]
    cases h : ok r <;> simp [h,and_assoc,and_comm,and_left_comm]


def untilPaper (f : File) (e : Pair) :=
  first (fixes f e) (Portion.Period.next f.cut) f.replies

def finish (f : File) (e : Pair) := Portion.restrictTo (untilPaper f e) f.lost

def BeforeEnd (f : File) (e : Pair) (u : Moment) :=
  u.through f.cut=true ∧
    (∀ r ∈ f.replies, Restores f e r → u.earlier r.address.whenAt=true) ∧
    (∀ t, f.lost=some t → u.earlier t=true)

theorem finish_iff (f e u) : u.earlier (finish f e)=true ↔ BeforeEnd f e u := by
  simp only [finish,earlier_min,untilPaper,first_iff,fixes_iff,BeforeEnd,and_assoc]
  rw [← Portion.Period.right,Portion.Period.left]

def facts (f : File) (e : Pair) (u : Moment) :=
  Portion.checked (tender f e u (some (untilPaper f e))) (request f e)

def registered (f : File) (e : Pair) :=
  valid f && decide (e ∈ pairs f)

def Filed (f : File) (e : Pair) :=
  Admissible f ∧ e.1 ∈ f.offers ∧ e.2 ∈ f.notices

theorem registered_iff (f e) : registered f e=true ↔ Filed f e := by
  simp [registered,Filed,valid_iff,pairs_iff]

def Ground (f : File) (e : Pair) :=
  Filed f e ∧ Identified f e ∧ Receipt.Denied (bare f e) f.mode ∧ f.ready=true

def Active (f : File) (e : Pair) (u : Moment) :=
  Ground f e ∧ (start e).through u=true ∧ BeforeEnd f e u

def held (f : File) (e : Pair) (u : Moment) :=
  if registered f e && names f e then Receipt.hold (facts f e u) f.mode else none

theorem denied_iff (f e u) :
    Receipt.Denied (facts f e u) f.mode ↔
      Receipt.Denied (bare f e) f.mode ∧ (start e).through u=true ∧
        u.earlier (untilPaper f e)=true := by
  simp only [Receipt.Denied,Receipt.Fit,Receipt.Supported,Receipt.Connected,Receipt.Directed,
    facts,bare,Portion.checked,Portion.documents,tender,request,Receipt.prior,
    Receipt.Facts.policy,Portion.rest,Portion.paidFirst,Receipt.expect,Receipt.Scene.related,
    Receipt.Scene.request, start]
  simp [Option.some.injEq,exists_eq_left',forall_eq',not_false_eq_true,false_implies,
    implies_true, true_and, and_true, Bool.false_eq_true,if_false]
  have le (x : Moment) : x.through x=true := by simp [Moment.through]
  simp only [le,and_true]
  constructor
  · rintro ⟨⟨x,y,z,_⟩,a,b,c,⟨i,j,k,l,p,q⟩,d⟩
    exact ⟨⟨⟨x,y,z,p⟩,a,b,⟨i,j,k,l,p⟩,d⟩,q,c⟩
  rintro ⟨⟨⟨x,y,z,p⟩,a,b,⟨i,j,k,l,r⟩,d⟩,q,c⟩
  have t : e.1.act.time.through e.2.denial.address.whenAt=true := p
  have v : e.1.act.time.through u=true := by
    rw [Moment.through_iff] at t q ⊢
    omega
  exact ⟨⟨x,y,z,v⟩,a,b,c,⟨i,j,k,l,r,q⟩,d⟩

theorem held_iff (f e u n) :
    held f e u=some n ↔ Active f e u ∧ e.1.act.what.units=n := by
  rw [held,Defects.if_result,Receipt.hold_iff,denied_iff]
  change (_ ∧ _ ∧ able f u=true ∧ false=false ∧ e.1.act.what.units=n) ↔ _
  simp only [Active,Ground,registered_iff,names_iff,Bool.and_eq_true,able_iff,
    ← finish_iff,finish,earlier_min,true_and,and_assoc,and_left_comm,and_comm]

end Dogma.RetryPaper
