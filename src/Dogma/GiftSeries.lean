import Dogma.GiftSeriesStep




set_option autoImplicit false
namespace Dogma.GiftSeries
open Replacement InnerGift


def payments (a : Account) (q r : Request) :=
  (cash a q).bind fun z => (cash z.after r).map fun w => (z,w)

theorem payments_iff (a q r z w) :
    payments a q r=some (z,w) ↔ Settled a q z ∧ Settled z.after r w := by
  simp [payments,Option.bind_eq_some,Option.map_eq_some',← cash_iff]




def stable (q r : Request) :=
  q.parties==r.parties && q.f.t.due==r.f.t.due && q.terms==r.terms &&
    q.limits==r.limits && q.cut.through r.cut

def Stable (q r : Request) :=
  q.parties=r.parties ∧ q.f.t.due=r.f.t.due ∧ q.terms=r.terms ∧
    q.limits=r.limits ∧ q.cut.through r.cut=true

theorem stable_iff (q r) : stable q r=true ↔ Stable q r := by
  simp only [stable,Stable,Bool.and_eq_true,beq_iff_eq,and_assoc]

def run (b : Book) (q r : Request) (m : Benefit.Meaning) :=
  if stable q r then
    (record b q m).bind fun z => (record z.after r m).map fun w => (z,w)
  else none

def Series (b : Book) (q r : Request) (m : Benefit.Meaning) (z w : Row) :=
  Stable q r ∧ Entry b q m z ∧ Entry z.after r m w

theorem run_iff (b q r m z w) :
    run b q r m=some (z,w) ↔ Series b q r m z w := by
  unfold run
  cases t : stable q r <;>
    simp [Series,← stable_iff,t,← record_iff,Option.bind_eq_some,Option.map_eq_some']

def meanings : List Benefit.Meaning := [.someValue,.equivalent]

def versions (b : Book) (q r : Request) :=
  meanings.bind fun m =>
    match run b q r m with
    | some v => [(m,v)]
    | none => []



def inspect (b : Book) (q r : Request) := (payments (outside b) q r,versions b q r)

theorem mem_versions (b q r m z w) :
    (m,z,w) ∈ versions b q r ↔ Series b q r m z w := by
  rw [← run_iff,versions,Joint.collect]
  constructor
  · rintro ⟨k,_,e⟩
    cases h : run b q r k with
    | none => simp [h] at e
    | some y =>
      simp [h] at e
      obtain ⟨rfl,rfl⟩ := e
      exact h
  intro h
  exact ⟨m,by cases m <;> simp [meanings],by simp [h]⟩

theorem empty_iff (b q r) : versions b q r=[] ↔ ¬∃ m z w, Series b q r m z w := by
  constructor
  · rintro e ⟨m,z,w,h⟩
    have k := (mem_versions ..).mpr h
    simp [e] at k
  intro n
  cases e : versions b q r with
  | nil => rfl
  | cons a xs =>
    obtain ⟨m,z,w⟩ := a
    exact False.elim (n ⟨m,z,w,(mem_versions ..).mp (by rw [e]; exact .head _)⟩)



def answers (b : Book) (q r : Request) (v : Reading) :=
  (versions b q r).map fun x => (x.1,x.2.1.read v,x.2.2.read v)

theorem answers_iff (b q r v m s t) :
    (m,s,t) ∈ answers b q r v ↔ ∃ z w, Series b q r m z w ∧ z.read v=s ∧ w.read v=t := by
  rw [answers,List.mem_map]
  constructor
  · rintro ⟨⟨k,z,w⟩,e,p⟩
    obtain ⟨rfl,u,l⟩ := (Prod.mk.inj p).imp_right Prod.mk.inj
    exact ⟨z,w,(mem_versions ..).mp e,u,l⟩
  rintro ⟨z,w,h,rfl,rfl⟩
  exact ⟨(m,z,w),(mem_versions ..).mpr h,rfl⟩

variable {b : Book} {q r : Request} {m k : Benefit.Meaning} {z w : Row}

theorem Series.steps (h : Series b q r m z w) :
    record b q m=some z ∧ record z.after r m=some w :=
  ⟨(record_iff ..).mpr h.2.1,(record_iff ..).mpr h.2.2⟩

theorem Series.payment (h : Series b q r m z w) :
    payments (outside b) q r=some (z.cash,w.cash) :=
  (payments_iff ..).mpr ⟨(cash_iff ..).mp (projects h.steps.1),
    (cash_iff ..).mp (projects h.steps.2)⟩



theorem reuse (u : record b q m=some z) (v : Benefit.Meaning) (x : Row) :
    record b q v=some x ↔ Benefit.Compatible v q.f ∧ x=z := by
  have h := ((record_iff ..).mp u).1
  constructor
  · intro t
    have a := ((record_iff ..).mp t).1
    refine ⟨a.agrees,?_⟩
    simp only [record,(qualifies_iff ..).mpr h,(qualifies_iff ..).mpr a,if_true,
      Option.some.injEq] at u t
    exact t.symm.trans u
  rintro ⟨g,rfl⟩
  have a : Admitted b q v := {h with agrees:=g}
  simp only [record,(qualifies_iff ..).mpr h,(qualifies_iff ..).mpr a,if_true] at u ⊢
  exact u



theorem common_iff (u : record b q m=some z) (t : record z.after r k=some w)
    (v : Benefit.Meaning) (x y : Row) :
    Series b q r v x y ↔ Stable q r ∧ Benefit.Compatible v q.f ∧
      Benefit.Compatible v r.f ∧ x=z ∧ y=w := by
  simp only [Series,← record_iff,reuse u]
  constructor
  · rintro ⟨s,⟨a,rfl⟩,e⟩
    obtain ⟨d,f⟩ := (reuse t ..).mp e
    exact ⟨s,a,d,rfl,f⟩
  rintro ⟨s,a,d,rfl,rfl⟩
  exact ⟨s,⟨a,rfl⟩,(reuse t ..).mpr ⟨d,rfl⟩⟩

theorem no_common_iff (u : record b q m=some z) (t : record z.after r k=some w)
    (s : Stable q r) :
    versions b q r=[] ↔ ¬∃ v, Benefit.Compatible v q.f ∧ Benefit.Compatible v r.f := by
  rw [empty_iff]
  apply not_congr
  constructor
  · rintro ⟨v,x,y,h⟩
    obtain ⟨_,a,d,_⟩ := (common_iff u t ..).mp h
    exact ⟨v,a,d⟩
  rintro ⟨v,a,d⟩
  exact ⟨v,z,w,(common_iff u t ..).mpr ⟨s,a,d,rfl,rfl⟩⟩

def Reported (f : Facts) (e : Evidence) :=
  ∃ a ∈ f.t.assistance, Foreign.Gesture f.t.frame a ∧ a.returnBenefit=e



theorem opposite (a : Reported q.f .yes) (d : Reported r.f .no)
    (low : covered q.f<q.f.paid) (pos : 0<covered r.f) :
    versions b q r=[] := by
  rw [empty_iff]
  rintro ⟨v,x,y,h⟩
  obtain ⟨p,i,j,f⟩ := a
  obtain ⟨s,u,e,t⟩ := d
  have yes := h.2.1.1.agrees p i j
  have no := h.2.2.1.agrees s u e
  cases v with
  | someValue => simp [t,Evidence.allows,Benefit.expects,pos] at no
  | equivalent => simp [f,Evidence.allows,Benefit.expects,Nat.ne_of_lt low] at yes

theorem amounts (u : record b q m=some z) :
    z.after.principal.units+q.f.paid=b.principal.units ∧
    face z.after+debit q.f=face b ∧ z.after.history=b.history++[q.f.act] ∧
    z.after.principal.answer.against≠q.f.person := by
  have h := (record_iff ..).mp u
  obtain ⟨n,l,s,t,e⟩ := h.2.1
  have ne := (actual_payment (projects u) 0).2.2.2.2.2
  refine ⟨by rw [e]; exact s,?_,by rw [e]; rfl,ne⟩
  rw [e]
  cases a : b.inside with
  | none => simp [face,a] at t; simp [face,balances,a]; omega
  | some c => simpa [face,balances,a] using t

theorem Series.sums (h : Series b q r m z w) :
    w.after.principal.units+(q.f.paid+r.f.paid)=b.principal.units ∧
    face w.after+(debit q.f+debit r.f)=face b ∧
    w.after.history=b.history++[q.f.act,r.f.act] ∧
    q.f.act.uid≠r.f.act.uid ∧ q.f.act.time.earlier r.f.act.time=true := by
  obtain ⟨p,x,u,_⟩ := amounts h.steps.1
  obtain ⟨s,y,v,_⟩ := amounts h.steps.2
  have j := fresh h.2.2.1.payment.history q.f.act
    (show q.f.act ∈ z.after.history by rw [u]; exact Joint.append.mpr (.inr (by simp)))
  exact ⟨by omega,by omega,by simp [u,v],j⟩

theorem Series.exhausted (h : Series b q r m z w)
    (x : debit q.f=q.f.paid) (y : debit r.f=r.f.paid) :
    (w.after.principal.units=0 ∧ face w.after=0) ↔
      b.principal.units=q.f.paid+r.f.paid ∧ face b=q.f.paid+r.f.paid := by
  obtain ⟨p,k,_⟩ := h.sums
  omega

theorem Series.shares (h : Series b q r m z w) (v : Reading) (p t)
    (d : (z.read v).detail=some p) (e : (w.read v).detail=some t) :
    w.after.principal.units+(p.acquired.units+t.acquired.units)≤b.principal.units ∧
    p.terms=t.terms ∧ p.acquired.debtor=t.acquired.debtor ∧
    p.acquired.source=t.acquired.source ∧ p.remaining=z.after.principal.units ∧
    t.remaining=w.after.principal.units := by
  obtain ⟨a,_,_,x,who,due,i,s⟩ := limits h.steps.1 v p d
  obtain ⟨c,_,_,y,next,date,j,f⟩ := limits h.steps.2 v t e
  obtain ⟨_,_,_,_,b1⟩ := h.2.1.2.1
  obtain ⟨_,u,l,g,_⟩ := h.1
  refine ⟨by omega,?_,by rw [who,next,b1]; rfl,by rw [who,next,b1]; rfl,a,c⟩
  have k : p.terms.due=t.terms.due := due.trans (u.trans date.symm)
  have o : p.terms.interestTerms=t.terms.interestTerms := by rw [i,j,l]
  have n : p.terms.security=t.terms.security := by rw [s,f,l,g]
  exact (Attributes.mk.injEq ..).mpr ⟨k,o,n⟩




theorem cash_totals {a : Account} {x y : Receipt} (u : payments a q r=some (x,y)) :
    y.after.principal.units+(q.f.paid+r.f.paid)=a.principal.units ∧
    y.after.history=a.history++[q.f.act,r.f.act] ∧
    q.f.act.uid≠r.f.act.uid ∧ q.f.act.time.earlier r.f.act.time=true ∧
    ((∃ p t, x.quotation.detail=some p ∧ y.quotation.detail=some t) ↔
      LimitsMet q ∧ LimitsMet r) ∧
    (∀ p t, x.quotation.detail=some p → y.quotation.detail=some t →
      y.after.principal.units+(p.acquired.units+t.acquired.units)=a.principal.units) := by
  obtain ⟨i,j⟩ := (payments_iff ..).mp u
  have first := (cash_issued ((cash_iff ..).mpr i)).2
  have last := (cash_issued ((cash_iff ..).mpr j)).2
  obtain ⟨_,⟨n,d,e⟩,_,p⟩ := i
  obtain ⟨s,⟨l,f,g⟩,_,t⟩ := j
  have a1 : x.after.principal.units=n := by rw [e]; rfl
  have a2 : y.after.principal.units=l := by rw [g]; rfl
  have order := fresh s.history q.f.act (by rw [e]; exact Joint.append.mpr (.inr (by simp)))
  refine ⟨by omega,by simp [g,e,subtract],order.1,order.2,?_,?_⟩
  · rw [← first,← last]
    exact ⟨fun ⟨v,w,v1,w1⟩ => ⟨⟨v,v1⟩,⟨w,w1⟩⟩,
      fun ⟨⟨v,v1⟩,⟨w,w1⟩⟩ => ⟨v,w,v1,w1⟩⟩
  intro v w v1 w1
  obtain ⟨_,_,_,_,_,k,_⟩ := (p.2 v).mp v1
  obtain ⟨_,_,_,_,_,c,_⟩ := (t.2 w).mp w1
  rw [k,c]
  change y.after.principal.units+(q.f.paid+r.f.paid)=a.principal.units
  omega



theorem own_payment (u : record b q m=some z) (all : debit q.f=q.f.paid) :
    (∃ d, q.f.own=some d ∧ Debit b q.f d ∧ d.amount=q.f.paid ∧
      d.against.debtor=q.f.person ∧ d.against.creditor=q.f.bond.debtor ∧
      face z.after+d.amount=d.against.units) ∧
    q.f.otherCompensation=0 ∧ z.after.principal.answer.against≠q.f.person ∧
    z.quotation.right=.entitled q.f.paid ∧ z.explanation=⟨.noTransfer,none⟩ := by
  have h := ((record_iff ..).mp u).1
  have pos := (paid_bounds _ h.payment.paid).1
  have own : ∃ d, q.f.own=some d ∧ d.amount=q.f.paid := by
    cases a : q.f.own with
    | none => simp [debit,a] at all; omega
    | some d => exact ⟨d,rfl,by simpa [debit,a] using all⟩
  obtain ⟨d,a,p⟩ := own
  have c : Clear q.f := by
    rcases h.kind with g|⟨_,_,o⟩
    · exact g
    have v := o.2.2.2.2.2.2.1
    rw [a] at v
    contradiction
  have old := (original_iff b q m z.toResult h.payment.money).mpr ⟨z,u,c,rfl⟩
  have inside := (internalSource _ _ d (h.ready c) a).1
  have role := c.2.2.1 d a
  have n := (charged _ _ c a).2.2.1
  have no := conflict u (.inr (fullCover _ _ c a p).1)
  exact ⟨⟨d,a,inside,p,role.2.2.1,role.2.2.2.1,(both _ _ _ _ old a).2.2⟩,
    by omega,(amounts u).2.2.2,no.1,no.2.1⟩

end Dogma.GiftSeries
