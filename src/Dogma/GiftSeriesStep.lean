import Dogma.GiftSeriesCash



set_option autoImplicit false
namespace Dogma.GiftSeries
open Replacement InnerGift



def Offered (f : Facts) (w : Inner.GiftRecord) :=
  Bound f w ∧ w.will.performer=f.person ∧ w.will.beneficiary=f.bond.debtor ∧
  w.will.debt=f.bond.key ∧ w.will.intent=true ∧ w.will.assented=false ∧
  f.own=none ∧ f.otherCompensation=0

def Attempt (q : Request) := ∃ w, q.reason=.gift w ∧ Offered q.f w

def attempt (q : Request) :=
  match q.reason with
  | .gift w => binds q.f w && w.will.performer==q.f.person &&
      w.will.beneficiary==q.f.bond.debtor && w.will.debt==q.f.bond.key &&
      w.will.intent && w.will.assented==false && q.f.own.isNone &&
      q.f.otherCompensation==0
  | _ => false

theorem attempt_iff (q) : attempt q=true ↔ Attempt q := by
  have e : q.f.own.isNone=true ↔ q.f.own=none := by cases q.f.own <;> simp
  cases r : q.reason <;> simp [attempt,Attempt,Offered,r,binds_iff,and_assoc,e]

theorem Offered.invalid {f w} (o : Offered f w) :
    ¬Clear f ∧ InnerGift.fulfills f w=false ∧ Inner.fulfills f w=false ∧
    (∀ v, solution v f=.unreconciled) ∧
    (∀ v l x, statement v f l x=⟨.unreconciled,none⟩) := by
  obtain ⟨b,_,_,_,_,no,_⟩ := o
  have bad : ¬Gift f w.will := fun g => Bool.noConfusion (no.symm.trans g.2.2.2.2)
  have inv : ¬Clear f := fun c => bad (giftOnly _ _ c b.2.2.2.2).1
  have old : consistent f=false := by
    cases e : consistent f with
    | false => rfl
    | true => exact False.elim (bad (((consistent_iff ..).mp e).2.2.1 _ b.2.2.2.2).1)
  have flat : consistent (surface f)=false := by
    cases e : consistent (surface f) with
    | false => rfl
    | true => exact False.elim (bad (((consistent_iff ..).mp e).2.2.1 w.will b.2.2.2.2).1)
  have nc : clear f=false := by
    cases e : clear f with
    | false => rfl
    | true => exact False.elim (inv ((clear_iff ..).mp e))
  exact ⟨inv,by simp [InnerGift.fulfills,nc],by simp [Inner.fulfills,old],
    by simp [solution,old],by simp [statement,issue,solution,flat]⟩

def choose (m : Benefit.Meaning) (q : Request) := {q with benefit:=m}

theorem Attempt.refused {q} (o : Attempt q) (b m) :
    step b (choose m q)=none ∧ solution .quotation q.f=.unreconciled ∧
    Cession.Third.transfer q.f q.limits q.terms q.f.act.uid=none := by
  obtain ⟨w,_,k⟩ := o
  have bad := k.invalid
  have old := bad.2.2.2.1 .quotation
  exact ⟨(rejected ..).mpr fun h => bad.1 h.valid,old,
    by rw [Cession.Third.common,issue,old]⟩

inductive Stage where
  | other | intended | given
  deriving DecidableEq, Repr


def stage (q : Request) : Stage :=
  match q.reason with
  | .gift w => if InnerGift.fulfills q.f w then .given else .intended
  | _ => .other

def qualifies (b : Book) (q : Request) (m : Benefit.Meaning) :=
  received (outside b) q && different b && supported b q.f q.reason &&
    (clear q.f || attempt q) && Benefit.agrees m q.f

structure Admitted (b : Book) (q : Request) (m : Benefit.Meaning) : Prop where
  payment : Received (outside b) q
  positions : Distinct b
  support : Support b q.f q.reason
  kind : Clear q.f ∨ Attempt q
  agrees : Benefit.Compatible m q.f

theorem qualifies_iff (b q m) : qualifies b q m=true ↔ Admitted b q m := by
  simp only [qualifies,Bool.and_eq_true,received_iff,different_iff,support_iff,
    Bool.or_eq_true,clear_iff,attempt_iff,Benefit.agrees_iff,and_assoc]
  exact ⟨fun ⟨a,d,r,k,t⟩ => ⟨a,d,r,k,t⟩,
    fun h => ⟨h.payment,h.positions,h.support,h.kind,h.agrees⟩⟩

variable {b : Book} {q : Request} {m : Benefit.Meaning}

theorem Admitted.ready (h : Admitted b q m) (c : Clear q.f) : Ready b (choose m q) :=
  ⟨h.positions,h.payment.debt,h.payment.receipt,h.payment.seen,h.payment.history,
    h.payment.distinct,c,h.agrees,h.support⟩

theorem fromReady (r : Ready b (choose m q)) (money : ∃ c, q.f.bond.object=.money c) :
    Admitted b q m := by
  obtain ⟨_,_,_,x,d,i⟩ := r.valid.2.2.2
  exact ⟨⟨r.debt,r.receipt,r.seen,r.history,r.distinct,money,r.valid.1,
    r.valid.2.1,x,d,i⟩,r.positions,r.support,.inl r.valid,r.benefit⟩

theorem Admitted.posted (h : Admitted b q m) (a : Book) :
    post b q.f=a ↔ Posted b q.f a := by
  rcases h.kind with c|⟨w,_,o⟩
  · exact post_iff b (choose m q) a (h.ready c)
  have d : debit q.f=0 := by simp [debit,o.2.2.2.2.2.2.1]
  have e : b.principal=q.f.bond := h.payment.debt
  have p : q.f.paid ≤ b.principal.units := by rw [e]; exact (paid_bounds _ h.payment.paid).2
  constructor
  · rintro rfl
    exact ⟨_,_,Nat.sub_add_cancel p,Nat.sub_add_cancel (d ▸ Nat.zero_le _),rfl⟩
  rintro ⟨n,k,s,t,rfl⟩
  have u : b.principal.units-q.f.paid=n := by omega
  have v : face b-debit q.f=k := by omega
  rw [post,u,v]

structure Row extends Result where
  gift : Stage
  split : Benefit.Statement
  indivisible : Benefit.Statement
  deriving DecidableEq, Repr

def Row.cash (z : Row) : Receipt := ⟨outside z.after,z.required,z.quotation⟩

def Row.read (z : Row) : Reading → Benefit.Statement
  | .quotation => z.quotation
  | .explanation => z.explanation
  | .splitAmount => z.split
  | .indivisibleAct => z.indivisible

def inner (q : Request) (v : Reading) := statement v q.f q.limits q.terms



def record (b : Book) (q : Request) (m : Benefit.Meaning) : Option Row :=
  if qualifies b q m then some ⟨⟨post b q.f,Foreign.must q.parties q.f.t,
    quote q,inner q .explanation⟩,stage q,inner q .splitAmount,inner q .indivisibleAct⟩
  else none

def Assessment (q : Request) (s : Benefit.Statement) :=
  (Clear q.f ∧ Explained q.f q.limits q.terms s) ∨
  (Attempt q ∧ s=⟨.unreconciled,none⟩)

theorem Admitted.assess (h : Admitted b q m) (s) :
    inner q .explanation=s ↔ Assessment q s := by
  rcases h.kind with c|a
  · have n : ¬Attempt q := by
      rintro ⟨_,_,o⟩
      exact o.invalid.1 c
    simp only [inner,Assessment,c,n,true_and,false_and,or_false,explained_iff _ _ _ _ c]
  obtain ⟨w,r,o⟩ := a
  have a : Attempt q := ⟨w,r,o⟩
  simp [inner,Assessment,o.invalid.1,a,o.invalid.2.2.2.2,eq_comm]

def Entry (b : Book) (q : Request) (m : Benefit.Meaning) (z : Row) :=
  Admitted b q m ∧ Posted b q.f z.after ∧
  (z.required=true ↔ Foreign.Proper q.f.t ∧ ∃ r, Foreign.Cause q.parties q.f.t r) ∧
  Quoted q.f q.limits q.terms z.quotation ∧ Assessment q z.explanation ∧
  stage q=z.gift ∧ inner q .splitAmount=z.split ∧ inner q .indivisibleAct=z.indivisible

theorem record_iff (b q m z) : record b q m=some z ↔ Entry b q m z := by
  unfold record
  split
  · next yes =>
    have h := (qualifies_iff ..).mp yes
    rcases z with ⟨⟨_,_,_,_⟩,_,_,_⟩
    simp only [Option.some.injEq,Row.mk.injEq,Result.mk.injEq,Entry,and_iff_right h,
      h.posted,quote_iff h.payment,h.assess,← Foreign.required_iff,and_assoc]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun e => by rw [e],fun e => Bool.eq_iff_iff.mpr e.symm⟩
  · next no => simp [Entry,← qualifies_iff,no]

theorem record_none (b q m) : record b q m=none ↔ ¬Admitted b q m := by
  simp [record,← qualifies_iff]

theorem projects {z} (u : record b q m=some z) : cash (outside b) q=some z.cash := by
  have h := ((record_iff ..).mp u).1
  simp only [record,(qualifies_iff ..).mpr h,if_true,Option.some.injEq] at u
  rw [← u,cash,(received_iff ..).mpr h.payment,if_pos rfl]
  rfl


theorem original_iff (b q m r) (money : ∃ c, q.f.bond.object=.money c) :
    step b (choose m q)=some r ↔
    ∃ z, record b q m=some z ∧ Clear q.f ∧ z.toResult=r := by
  constructor
  · intro u
    have a := ((step_iff ..).mp u).1
    have h := fromReady a money
    have t : quote q=inner q .quotation := (quote_iff h.payment _).mpr
      ((quoted_iff _ _ _ _ a.valid).mp rfl)
    simp only [step,(ready_iff ..).mpr a,if_true,Option.some.injEq] at u
    simp only [record,(qualifies_iff ..).mpr h,if_true,Option.some.injEq,t]
    exact ⟨_,rfl,a.valid,u⟩
  rintro ⟨z,u,c,rfl⟩
  obtain ⟨h,p,d,v,x,_⟩ := (record_iff ..).mp u
  apply (step_iff ..).mpr
  exact ⟨h.ready c,p,d,v, (explained_iff _ _ _ _ c).mp ((h.assess _).mpr x)⟩

variable {z : Row}


theorem given_iff (u : record b q m=some z) :
    z.gift=.given ↔ ∃ w, q.reason=.gift w ∧ Bound q.f w ∧ Gift q.f w.will ∧
      covered q.f=0 ∧ q.f.own=none ∧ Coherent q.f ∧ Executed q.f ∧ Size q.f := by
  obtain ⟨_,_,_,_,_,s,_⟩ := (record_iff ..).mp u
  rw [← s]
  cases e : q.reason <;> simp [stage,e,InnerGift.gift_iff]

theorem intended_iff (u : record b q m=some z) : z.gift=.intended ↔ Attempt q := by
  obtain ⟨h,_,_,_,_,s,_⟩ := (record_iff ..).mp u
  rw [← s]
  constructor
  · intro a
    rcases h.kind with c|o
    · have sup := h.support
      cases e : q.reason with
      | gift w =>
        rw [e,Support] at sup
        have done : InnerGift.fulfills q.f w=true :=
          (Bool.and_eq_true ..).mpr ⟨(binds_iff ..).mpr sup,(clear_iff ..).mpr c⟩
        simp [stage,e,done] at a
      | _ => simp [stage,e] at a
    exact o
  rintro ⟨w,e,o⟩
  simp [stage,e,o.invalid.2.1]

theorem complete_iff (u : record b q m=some z) :
    z.gift=.given ∧ z.after.principal.units=0 ↔
      ∃ w, q.reason=.gift w ∧ Inner.fulfills q.f w=true := by
  obtain ⟨h,⟨n,_,eq,_,after⟩,_⟩ := (record_iff ..).mp u
  have k := eq.trans (congrArg Bond.units h.payment.debt)
  have a : z.after.principal.units=n := by rw [after]; rfl
  have done : z.after.principal.units=0 ↔ q.f.paid=q.f.bond.units := by omega
  rw [given_iff u,done]
  simp only [oldGift,InnerGift.gift_iff]
  constructor
  · rintro ⟨⟨w,r,t⟩,e⟩
    exact ⟨w,r,t,e⟩
  rintro ⟨w,r,t,e⟩
  exact ⟨⟨w,r,t⟩,e⟩

theorem read_inner (u : record b q m=some z) (v : Reading) (ne : v≠.quotation) :
    z.read v=inner q v := by
  obtain ⟨h,_,_,_,a,_,s,i⟩ := (record_iff ..).mp u
  cases v with
  | quotation => contradiction
  | explanation => exact ((h.assess _).mpr a).symm
  | splitAmount => exact s.symm
  | indivisibleAct => exact i.symm



def Entitled (f : Facts) (v : Reading) (n : Nat) :=
  (v=.quotation ∧ n=f.paid) ∨
  (Clear f ∧ Uncovered f ∧ Voluntary f ∧
    ((covered f=0 ∧ n=f.paid) ∨
      (v=.splitAmount ∧ covered f≠0 ∧ n=f.paid-covered f)))

theorem right_iff (u : record b q m=some z) (v n) :
    (z.read v).right=.entitled n ↔ Entitled q.f v n := by
  obtain ⟨h,_,_,qt,_⟩ := (record_iff ..).mp u
  by_cases e : v=.quotation
  · subst v
    simp [Row.read,qt.1,Entitled,eq_comm (a:=q.f.paid)]
  rw [read_inner u v e]
  rcases h.kind with c|⟨_,_,o⟩
  · have t : Executed (surface q.f) := c.1
    have same : (surface q.f).paid=q.f.paid := rfl
    have vol : Voluntary (surface q.f) ↔ Voluntary q.f := Iff.rfl
    have will : (surface q.f).gift=q.f.gift := rfl
    simp only [inner,statement,primary,Entitled,Uncovered,c.2.2.2,c,t,vol,same,will,
      coverage,e,false_and,false_or,true_and]
  simp [inner,o.invalid.2.2.2.2,Entitled,e,o.invalid.1]

theorem detail_iff (u : record b q m=some z) (v p) :
    (z.read v).detail=some p ↔ ∃ n, Entitled q.f v n ∧ Follows q.limits q.f.bond n ∧
      q.terms.due=q.f.t.due ∧ separate q.f.bond q.terms=true ∧
      Content q.f q.limits q.terms n p := by
  simp only [← right_iff u]
  by_cases e : v=.quotation
  · subst v
    obtain ⟨_,_,_,qt,_⟩ := (record_iff ..).mp u
    simp [Row.read,qt.1,qt.2,PortionOf]
  rw [read_inner u v e]
  exact issue_iff v (surface q.f) q.limits q.terms p

theorem limits (u : record b q m=some z) (v p) (d : (z.read v).detail=some p) :
    p.remaining=z.after.principal.units ∧ 0<p.acquired.units ∧
    p.acquired.units≤q.receipt.what.units ∧
    p.remaining+p.acquired.units≤b.principal.units ∧
    p.acquired={b.principal with creditor:=q.f.person,units:=p.acquired.units} ∧
    p.terms.due=q.f.t.due ∧ p.terms.interestTerms=q.terms.interestTerms ∧
    p.terms.security=related q.limits q.terms := by
  obtain ⟨h,⟨k,_,eq,_,after⟩,_⟩ := (record_iff ..).mp u
  obtain ⟨n,a,_,due,_,_,sum,who,date,i,s⟩ := (detail_iff u v p).mp d
  have pos := (paid_bounds _ h.payment.paid).1
  have cap : 0<n ∧ n≤q.f.paid := by
    rcases a with ⟨_,e⟩|⟨c,⟨_,ne⟩,_,(⟨_,e⟩|⟨_,_,e⟩)⟩
    · omega
    · omega
    · have le := coverBound _ c
      omega
  have debt : b.principal=q.f.bond := h.payment.debt
  rw [debt] at eq
  rw [after,who,h.payment.receipt,debt,← paid _ h.payment.paid]
  exact ⟨show p.remaining=k by omega,cap.1,cap.2,
    show p.remaining+n≤q.f.bond.units by omega,rfl,date.trans due,i,s⟩

theorem no_assent (u : record b q m=some z) (k : z.gift=.intended) :
    step b (choose m q)=none ∧ solution .quotation q.f=.unreconciled ∧
    Cession.Third.transfer q.f q.limits q.terms q.f.act.uid=none ∧
    z.after.inside=b.inside ∧ z.quotation.right=.entitled q.f.paid ∧
    (∀ v, v≠.quotation → z.read v=⟨.unreconciled,none⟩) := by
  have a := (intended_iff u).mp k
  obtain ⟨r,t,w⟩ := a.refused b m
  obtain ⟨_,_,o⟩ := a
  obtain ⟨h,p,_,qt,_⟩ := (record_iff ..).mp u
  refine ⟨r,t,w,?_,qt.1,fun v ne => (read_inner u v ne).trans (o.invalid.2.2.2.2 ..)⟩
  rw [← (h.posted _).mpr p]
  cases i : b.inside <;> simp [post,balances,face,debit,o.2.2.2.2.2.2.1,i]



theorem conflict (u : record b q m=some z)
    (k : z.gift=.given ∨ covered q.f=q.f.paid) :
    z.quotation.right=.entitled q.f.paid ∧ z.explanation=⟨.noTransfer,none⟩ ∧
    ¬∃ s, Quoted q.f q.limits q.terms s ∧ Explained q.f q.limits q.terms s := by
  obtain ⟨h,_,_,qt,x,_⟩ := (record_iff ..).mp u
  have both : Clear q.f ∧ NoClaim q.f := by
    rcases k with g|c
    · obtain ⟨w,_,b,_,_,_,co,e,s⟩ := (given_iff u).mp g
      exact ⟨((original ..).mp ⟨e,s,co⟩).1,.inl (by simp [b.2.2.2.2])⟩
    rcases h.kind with j|⟨_,_,o⟩
    · exact ⟨j,.inr c⟩
    have pos := (paid_bounds _ h.payment.paid).1
    simp [covered,o.2.2.2.2.2.2.1,o.2.2.2.2.2.2.2] at c
    omega
  have no := noSecond q.f q.limits q.terms both.1 both.2
  refine ⟨qt.1,((h.assess _).mpr x).symm.trans no,?_⟩
  rintro ⟨s,y,e⟩
  have bad := ((explained_iff _ _ _ _ both.1).mpr e).symm.trans no
  have g := y.1
  rw [bad] at g
  contradiction



theorem inventory_iff (u : record b q m=some z) (i p) :
    Competition.Attach.audit .quotation (surface q.f) q.limits q.terms i=some p ↔
      Clear q.f ∧ Competition.Attach.ready q.f q.limits q.terms i=true ∧
      z.quotation.detail=some p ∧
      Competition.Attach.checkedRefs p.terms (Competition.Attach.acquired q.f i)=true := by
  obtain ⟨h,_,_,qt,_⟩ := (record_iff ..).mp u
  rw [InnerGift.inventory _ _ _ _ _ _ h.agrees]
  rcases h.kind with c|⟨_,_,o⟩
  · rw [and_iff_right c,(quoted_iff _ _ _ _ c).mpr qt]
  simp [o.invalid.1,o.invalid.2.2.2.2]

end Dogma.GiftSeries
