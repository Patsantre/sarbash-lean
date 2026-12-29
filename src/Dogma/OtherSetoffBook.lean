import Dogma.OtherSetoff

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Offset.Delegated.Terms

theorem fullOffer (v d cut)
    (ne : d.active.b.creditor≠d.passive.b.debtor)
    (cb : d.active.b.debtor=d.passive.b.creditor) :
    applyTo v d .sent .whole cut=single v d cut := by
  have same (k : Moment) (t : Foreign.Tender) :
      permits v d k .sent .whole t = support v.parties d t :=
    Bool.eq_iff_iff.mpr (ordinarySize v d k t ne cb)
  have eq : eligible v d .sent .whole cut=qualifies v d cut := by
    have neq : (d.active.b.creditor == d.passive.b.debtor)=false := by simp [ne]
    cases g : d.notice.what.received <;> cases w : d.delegated <;>
      simp [eligible,qualifies,address,w,g,Option.any,same,cb,neq,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]
  have k (z) : applyTo v d .sent .whole cut=some z ↔ single v d cut=some z := by
    rw [apply_iff,one_iff,←eligible_iff,eq,qualifies_iff]
  cases e : applyTo v d .sent .whole cut with
  | some z => exact ((k z).mp e).symm
  | none =>
    cases w : single v d cut with
    | none => rfl
    | some z => have r := (k z).mpr w; rw [e] at r; cases r

theorem datedOffer (v d c s cut t k)
    (spec : d.delegated=some t) (heard : d.notice.what.received=some k)
    (date : d.passive.term=.on t.due) (ok : (scenario d k c s t).frame.intact=true) :
    applyTo v d c s cut=account v d c s cut := by
  have j : permits v d k c s t=authority v d k c s t :=
    Bool.eq_iff_iff.mpr (by rw [dated v d k c s t date,ok]; simp)
  simp [applyTo,account,eligible,test,spec,heard,Option.any,j]



structure Book where
  original : Bond
  paid : List (Item Delivery)
  claims : Pair
  deriving Repr,DecidableEq

def Book.cash (b : Book) := volume b.original b.claims.notice.time b.paid

def Review (b : Book) (t : Foreign.Tender) (k : Moment) (c : Clock) (s : Size) :=
  Trace.Admissible b.paid ∧
  (∀ e ∈ b.paid, Qualifies b.original e ∧ e.time.earlier b.claims.notice.time=true) ∧
  b.cash<b.original.units ∧
  b.claims.passive.b={b.original with units:=b.original.units-b.cash} ∧
  EventKeys.Unique (b.paid.map Item.uid ++ paperKeys b.claims (scenario b.claims k c s t))

def check (b : Book) (t : Foreign.Tender) (k : Moment) (c : Clock) (s : Size) :=
  Trace.ordered b.paid &&
  b.paid.all (fun e => b.original.direct e && e.time.earlier b.claims.notice.time) &&
  decide (b.cash<b.original.units) &&
  b.claims.passive.b=={b.original with units:=b.original.units-b.cash} &&
  EventKeys.distinct (b.paid.map Item.uid ++ paperKeys b.claims (scenario b.claims k c s t))

theorem check_iff (b t k c s) : check b t k c s=true ↔ Review b t k c s := by
  simp [check,Review,Trace.ordered_iff,List.all_eq_true,direct_iff,EventKeys.distinct_iff,and_assoc]

structure Answer where
  role : Foreign.Reason
  atDate : Moment
  balance : Bal
  deriving Repr,DecidableEq

def report (v : Reading) (b : Book) (c : Clock) (s : Size) (cut : Moment) : List Answer :=
  let d := b.claims
  match d.delegated,d.notice.what.received,applyTo v d c s cut with
  | some t,some k,some x =>
    if check b t k c s then (reasons v d k c s t).map fun p =>
      ⟨p,operative v d k,{x with cash:=b.cash}⟩
    else []
  | _,_,_ => []

def Finding (v : Reading) (b : Book) (c : Clock) (s : Size) (cut : Moment) (r : Answer) :=
  let d := b.claims
  ∃ t k x, d.delegated=some t ∧ d.notice.what.received=some k ∧
    Review b t k c s ∧ AuthorizedUse v d c s cut ∧ Consumed (sheet d).start x d.notice.what.amount ∧
    Basis v d k c s t r.role ∧ r.atDate=operative v d k ∧ r.balance={x with cash:=b.cash}

theorem reported (v b c s cut r) : r ∈ report v b c s cut ↔ Finding v b c s cut r := by
  have pair (x) : (AuthorizedUse v b.claims c s cut ∧
      Consumed (sheet b.claims).start x b.claims.notice.what.amount) ↔
      applyTo v b.claims c s cut=some x := (apply_iff ..).symm
  have eq : Finding v b c s cut r ↔
      ∃ t k x, b.claims.delegated=some t ∧ b.claims.notice.what.received=some k ∧
        check b t k c s=true ∧ applyTo v b.claims c s cut=some x ∧
        r.role ∈ reasons v b.claims k c s t ∧ r.atDate=operative v b.claims k ∧
        r.balance={x with cash:=b.cash} := by
    simp only [Finding,check_iff,basis_iff,←pair,and_assoc]
  rw [eq]
  cases e : b.claims.delegated with
  | none => simp [report,e]
  | some t =>
    cases h : b.claims.notice.what.received with
    | none => simp [report,e,h]
    | some k =>
      cases j : applyTo v b.claims c s cut with
      | none => simp [report,e,h,j]
      | some x =>
        cases ok : check b t k c s
        · simp [report,e,h,j,ok]
        · rcases r with ⟨p,g,n⟩
          simp [report,e,h,j,ok,List.mem_map]
          constructor
          · rintro ⟨_,a,rfl,rfl,rfl⟩; exact ⟨a,rfl,rfl⟩
          · rintro ⟨a,rfl,rfl⟩; exact ⟨p,a,rfl,rfl,rfl⟩

theorem conserved {v b c s cut r} (h : r ∈ report v b c s cut) :
    r.balance.cash=b.cash ∧ r.balance.net=amount b.claims ∧
    r.balance.left+r.balance.net+r.balance.cash=b.original.units ∧
    r.balance.counter+r.balance.net=b.claims.active.b.units := by
  obtain ⟨_,_,x,_,_,g,p,m,_,_,w⟩ := (reported ..).mp h
  obtain ⟨_,z⟩ := ((numbers ..).mp ((apply_iff ..).mpr ⟨p,m⟩)).2
  have j := g.2.2.2.1
  have e : b.claims.passive.b.units=b.original.units-b.cash := by rw [j]
  have small:=g.2.2.1
  rw [w,z]
  change b.cash=b.cash ∧ amount b.claims=amount b.claims ∧ b.claims.passive.b.units-amount b.claims+amount b.claims+b.cash=b.original.units ∧ b.claims.active.b.units-amount b.claims+amount b.claims=b.claims.active.b.units
  unfold amount
  omega

theorem oneAnswer {v b c s cut} (r u) (h : r ∈ report v b c s cut)
    (j : u ∈ report v b c s cut) : r.balance=u.balance ∧ r.atDate=u.atDate := by
  obtain ⟨_,_,x,_,a,_,p,m,_,e,g⟩ := (reported ..).mp h
  obtain ⟨_,_,y,_,d,_,q,n,_,f,i⟩ := (reported ..).mp j
  have same := Option.some.inj (((apply_iff ..).mpr ⟨p,m⟩).symm.trans ((apply_iff ..).mpr ⟨q,n⟩))
  have k := Option.some.inj (a.symm.trans d)
  rw [g,i,same,e,f,k]
  exact ⟨rfl,rfl⟩

end Dogma.Offset.Delegated.Terms
