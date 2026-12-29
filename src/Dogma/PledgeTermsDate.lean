import Dogma.PledgeTermsFacts





set_option autoImplicit false

namespace Dogma.Personal.Volume.PledgeTerms

open Bill (Award Conclusion Decree Findings)
open Backing.Schedule (Plan)
open Promise (Cover Within Suit)

structure Case where
  sale : Plan
  cover : Cover
  date : Moment
  facts : Facts
  continues : Evidence

inductive State where
  | outstanding | retained | ended
  deriving DecidableEq, Repr

structure Answer where
  basis : Combination
  recipient : Person
  state : State
  bill : Conclusion
  deriving DecidableEq, Repr

namespace Case
def balance (w : Case) := Bill.rest w.sale w.cover w.date
def paid (w : Case) := volume w.sale.price w.date w.sale.paid
def state (w : Case) :=
  if w.balance.due=0 then
    if w.continues==.yes then State.retained else .ended
  else .outstanding



def terms (w : Case) : Instrument :=
  if w.state==.ended then {w.cover.guaranty with covers:=fun _ => false}
  else w.cover.guaranty

def afterDefault (p : Plan) (l : Injury.Value.Line) :=
  (Backing.Schedule.file p).defaultAt.any (fun u => u.through l.known)

theorem afterDefault_iff (p l) : afterDefault p l=true ↔
    ∃ u, (Backing.Schedule.file p).defaultAt=some u ∧ u.through l.known=true := by
  cases h : (Backing.Schedule.file p).defaultAt <;> simp [afterDefault,h,Option.any]

def ready (w : Case) :=
  let p := w.sale
  let c := w.cover
  Backing.Schedule.order p w.date && Bill.book p c w.date &&
  c.guaranty.id != p.price.key && c.guaranty.route==.solidary &&
  Promise.eligible (Promise.prepare (Bill.origin c) w.balance w.date) &&
  !Backing.Schedule.onTime p && decide (w.paid+c.spent≤p.price.units) &&
  (decide (0<w.balance.due) || resolved w.continues) &&
  p.last.earlier w.facts.known && p.paid.all (fun e => e.time.through w.facts.known) &&
  w.facts.losses.all (afterDefault p) &&
  w.facts.suit.all (fun j => p.last.earlier j.filed &&
    p.paid.all (fun e => e.time.earlier j.filed))

def History (w : Case) : Prop :=
  Backing.Schedule.order w.sale w.date=true ∧ Bill.book w.sale w.cover w.date=true ∧
  w.cover.guaranty.id≠w.sale.price.key ∧ w.cover.guaranty.route=.solidary ∧
  Within (Bill.origin w.cover) w.balance w.date ∧
  (volume w.sale.price w.sale.first w.sale.paid < w.sale.part ∨
   volume w.sale.price w.sale.last w.sale.paid < w.sale.price.units) ∧
  w.paid+w.cover.spent≤w.sale.price.units ∧
  (0<w.balance.due ∨ w.continues=.yes ∨ w.continues=.no) ∧
  w.sale.last.earlier w.facts.known=true ∧
  (∀ e ∈ w.sale.paid, e.time.through w.facts.known=true) ∧
  (∀ l ∈ w.facts.losses, ∃ u, (Backing.Schedule.file w.sale).defaultAt=some u ∧
    u.through l.known=true) ∧
  (∀ j, w.facts.suit=some j → w.sale.last.earlier j.filed=true ∧
    ∀ e ∈ w.sale.paid, e.time.earlier j.filed=true)

theorem history (w : Case) : w.ready=true ↔ w.History := by
  have late : (!Backing.Schedule.onTime w.sale)=true ↔
      (volume w.sale.price w.sale.first w.sale.paid < w.sale.part ∨
       volume w.sale.price w.sale.last w.sale.paid < w.sale.price.units) := by
    simp [Backing.Schedule.onTime]
  cases m : w.facts.suit <;>
    simp only [ready,History,m,Bool.and_eq_true,Bool.or_eq_true,late,resolved,
      beq_iff_eq,bne_iff_ne,Promise.within_iff,decide_eq_true_eq,Option.all,
      List.all_eq_true,afterDefault_iff,and_assoc] <;> simp

def compute (w : Case) : Option (List Answer) := do
  if !w.ready then none else
    let (k,f) ← assess w.sale.price w.date w.facts
    let rows := options k w.terms w.cover.spent w.balance.due f
    some (rows.map fun r => ⟨k,w.sale.price.creditor,w.state,r⟩)

def check (w : Case) (j : Decree) :=
  if Bill.served w.sale j w.date && w.facts.known.through j.issued &&
     w.facts.suit.all (fun x => x.filed==j.filed)
  then w.compute.map (fun ys => ys.filter (fun a => a.bill.award==j.sums))
  else none

def Shows (out : Option (List Answer)) (a : Answer) :=
  ∃ ys, out=some ys ∧ a ∈ ys

def verified (w : Case) (a : Answer) :=
  w.compute.any fun ys => decide (a ∈ ys)

theorem verified_iff (w : Case) (a : Answer) : w.verified a=true ↔ Shows w.compute a := by
  cases h : w.compute <;> simp [verified,Shows,h,Option.any]

def request (w : Case) (a : Answer) : Option Suit :=
  if !w.verified a || a.bill.recoverable==0 then none else
    some ⟨a.recipient,w.cover.guaranty.surety,w.cover.guaranty.id,w.sale.price.key,
      .money w.sale.currency,a.bill.recoverable⟩



def Permitted (w : Case) (a : Answer) : Prop :=
  w.History ∧ a.recipient=w.sale.price.creditor ∧ a.state=w.state ∧
  (∃ f, BasisOf w.sale.price w.date w.facts a.basis f ∧
    a.bill.law=(w.facts.law==.yes) ∧ a.bill.pact=(w.facts.pact==.yes) ∧
    Lines a.basis w.balance.due f a.bill.law a.bill.pact a.bill.award) ∧
  a.bill.recoverable=payable w.terms w.cover.spent a.bill.award

theorem enumerated (w : Case) (a : Answer) :
    Shows w.compute a ↔ w.History ∧ a.recipient=w.sale.price.creditor ∧ a.state=w.state ∧
      ∃ f, assess w.sale.price w.date w.facts=some (a.basis,f) ∧
        a.bill ∈ options a.basis w.terms w.cover.spent w.balance.due f := by
  cases h : w.ready with
  | false => simp [Shows,compute,← history,h]
  | true =>
    cases m : assess w.sale.price w.date w.facts with
    | none => simp [Shows,compute,← history,h,m,bind]
    | some v =>
      obtain ⟨k,f⟩ := v
      obtain ⟨b,r,s,q⟩ := a
      simp only [Shows,compute,← history,h,m,Bool.not_true, Bool.false_eq_true,if_false,
        bind,Option.bind,Option.some.injEq,exists_eq_left',List.mem_map,Answer.mk.injEq,
        Prod.mk.injEq,true_and]
      constructor
      · rintro ⟨u,g,rfl,rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,f,⟨rfl,rfl⟩,g⟩
      rintro ⟨rfl,rfl,y,⟨rfl,rfl⟩,g⟩
      exact ⟨_,g,rfl,rfl,rfl,rfl⟩

theorem both (w : Case) (a : Answer) : Shows w.compute a ↔ w.Permitted a := by
  rw [enumerated,Permitted]
  obtain ⟨k,r,st,⟨l,p,u,q⟩⟩ := a
  simp only [assessed,entries]
  constructor
  · rintro ⟨h,y,z,f,b,v,g,lines,amt⟩
    obtain ⟨_,n,_,_,_,⟨_,_,_,_,law,pact,_⟩,rfl⟩ := id b
    exact ⟨h,y,z,⟨_,b,(confirmed _ _ law).mp v,(confirmed _ _ pact).mp g,lines⟩,amt⟩
  rintro ⟨h,y,z,⟨f,b,v,g,lines⟩,amt⟩
  obtain ⟨_,n,_,_,_,⟨_,_,_,_,law,pact,_⟩,rfl⟩ := id b
  exact ⟨h,y,z,_,b,(confirmed _ _ law).mpr v,(confirmed _ _ pact).mpr g,lines,amt⟩

def Served (w : Case) (j : Decree) :=
  Bill.served w.sale j w.date=true ∧ w.facts.known.through j.issued=true ∧
  (∀ x, w.facts.suit=some x → x.filed=j.filed)

theorem checked (w : Case) (j : Decree) (a : Answer) :
    Shows (w.check j) a ↔ w.Served j ∧ w.Permitted a ∧ a.bill.award=j.sums := by
  have cond : (Bill.served w.sale j w.date && w.facts.known.through j.issued &&
     w.facts.suit.all (fun x => x.filed==j.filed))=true ↔ w.Served j := by
    cases m : w.facts.suit <;> simp [Served,m,Option.all,and_assoc]
  rw [← both,check,← cond]
  split <;> rename_i h <;> cases m : w.compute <;>
    simp [Shows,h,m,List.mem_filter]




theorem equal (w : Case) (a : Answer) (active : w.state≠.ended)
    (cover : w.cover.guaranty.covers=all) (cap : w.cover.guaranty.totalPaymentLimit=none) :
    Shows w.compute a ↔
    w.History ∧ a.recipient=w.sale.price.creditor ∧ a.state=w.state ∧
    (∃ f, BasisOf w.sale.price w.date w.facts a.basis f ∧
      a.bill.law=(w.facts.law==.yes) ∧ a.bill.pact=(w.facts.pact==.yes) ∧
      Lines a.basis w.balance.due f a.bill.law a.bill.pact a.bill.award) ∧
    a.bill.recoverable=Bill.gross a.bill.award := by
  rw [both,Permitted,show w.terms=w.cover.guaranty from by simp [terms,active],
    (bounds ..).2.2 cover cap]

theorem balanceSheet (w : Case) (ok : w.History) :
    Received w.sale.price w.date w.sale.paid w.paid ∧
    Received (Bill.channel w.sale w.cover) w.date w.sale.paid w.cover.spent ∧
    w.balance.due + w.paid + w.cover.spent = w.sale.price.units ∧
    (∀ e, ¬ (w.sale.price.direct e=true ∧ (Bill.channel w.sale w.cover).direct e=true)) ∧
    (∀ n, w.cover.guaranty.totalPaymentLimit=some n → w.cover.spent≤n) := by
  obtain ⟨_,bk,d,_,_,_,le,_⟩ := ok
  obtain ⟨v,lim,_⟩ := Bill.receipts _ _ _ bk
  refine ⟨(received_iff ..).mp rfl,v,?_,fun e => Bill.separate _ _ e d,lim⟩
  have m : Bill.prior w.sale w.cover w.date=w.cover.spent := (received_iff ..).mpr v
  change w.sale.price.units-(w.paid+Bill.prior w.sale w.cover w.date)+w.paid+
    w.cover.spent=w.sale.price.units
  rw [m]
  omega

theorem dateAmount (w : Case) (a : Answer) (ok : Shows w.compute a) :
    a.recipient=w.sale.price.creditor ∧ a.recipient=w.cover.guaranty.creditor ∧
    a.bill.award.price+w.paid+w.cover.spent=w.sale.price.units ∧
    (a.bill.award.price=0 ↔ w.paid+w.cover.spent=w.sale.price.units) ∧
    a.bill.recoverable≤Bill.gross a.bill.award ∧
    (∀ n, w.cover.guaranty.totalPaymentLimit=some n →
      w.cover.spent+a.bill.recoverable≤n) := by
  obtain ⟨h,y,_,⟨_,_,_,_,lines⟩,amt⟩ := (both ..).mp ok
  obtain ⟨_,_,eq,_,lim⟩ := balanceSheet _ h
  obtain ⟨_,_,_,_,v,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,key,_⟩ := v
  have price := lines.1
  refine ⟨y,y.trans key,by omega,by omega,amt.symm ▸ (bounds ..).1,?_⟩
  intro n cap
  have old := lim n cap
  have tcap : w.terms.totalPaymentLimit=some n := by unfold terms; split <;> exact cap
  have small := (bounds w.terms w.cover.spent a.bill.award).2.1 n tcap
  omega

theorem address (w : Case) (a : Answer) (s : Suit) :
    w.request a=some s ↔
      w.Permitted a ∧ 0<a.bill.recoverable ∧
      s=⟨w.sale.price.creditor,w.cover.guaranty.surety,w.cover.guaranty.id,
        w.sale.price.key,.money w.sale.currency,a.bill.recoverable⟩ := by
  rw [← both,← verified_iff]
  cases v : w.verified a with
  | false => simp [request,v]
  | true =>
    have ok := (verified_iff ..).mp v
    by_cases h : a.bill.recoverable=0 <;>
      simp [request,v,h,(dateAmount _ _ ok).1,eq_comm (b:=s),Nat.pos_iff_ne_zero]



theorem closed (w : Case) (a : Answer) (ok : Shows w.compute a)
    (paid : w.paid+w.cover.spent=w.sale.price.units) :
    a.bill.award.price=0 ∧ w.balance.due=0 ∧ Backing.Schedule.onTime w.sale=false ∧
    Promise.recover w.cover w.balance w.date=none ∧
    (∀ j f, Bill.ruled w.sale w.cover j w.date f=none) ∧
    ((w.continues=.yes ∧ a.state=.retained) ∨
     (w.continues=.no ∧ a.state=.ended ∧ a.bill.recoverable=0 ∧ w.request a=none)) := by
  obtain ⟨h,_,st,⟨_,_,_,_,lines⟩,q⟩ := (both ..).mp ok
  obtain ⟨_,_,_,_,_,late,_,cont,_⟩ := h
  have pr := (dateAmount _ _ ok).2.2.2.1.mpr paid
  have zero := lines.1.symm.trans pr
  refine ⟨pr,zero,?_,Promise.Receipts.zero _ (congrArg some zero),?_,?_⟩
  · simp [Backing.Schedule.onTime]
    omega
  · intro j f
    have bad : Bill.admissible w.sale w.cover j w.date=false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨_,_,_,_,_,_,nonzero⟩ := (Bill.standing ..).mp e
      exact Nat.lt_irrefl 0 (zero ▸ nonzero)
    simp [Bill.ruled,bad]
  · rcases cont with c|c|c
    · omega
    · exact .inl ⟨c,by simp [st,state,zero,c]⟩
    have ended : w.state=.ended := by simp [state,zero,c]
    have nil : a.bill.recoverable=0 := by
      rw [q]
      simp [payable,terms,ended,included,Bill.gross]
    exact .inr ⟨c,st.trans ended,nil,by simp [request,nil]⟩



theorem priorIff (w : Case) (j : Decree) (f : Findings) (r : Conclusion)
    (h : w.History) (v : w.Served j)
    (facts : assess w.sale.price w.date w.facts=some (.offset,f))
    (pos : 0<w.balance.due) :
    Shows (w.check j) ⟨.offset,w.sale.price.creditor,w.state,r⟩ ↔
      ∃ ys, Bill.ruled w.sale w.cover j w.date f=some ys ∧ r ∈ ys := by
  obtain ⟨o,b,d,g,u,_⟩ := id h
  have ad := (Bill.standing w.sale w.cover j w.date).mpr ⟨o,b,v.1,d,g,u,pos⟩
  have ti : w.terms=w.cover.guaranty := by simp [terms,state,Nat.ne_of_gt pos]
  rw [checked,← both,enumerated,Bill.judgment]
  obtain ⟨l,p,a,q⟩ := r
  simp [v,h,facts,ti,offset,Bill.bill,ad,balance,and_assoc]




theorem existsAnswer (w : Case) :
    (∃ a, Shows w.compute a) ↔
    w.History ∧ ∃ k f, BasisOf w.sale.price w.date w.facts k f := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨m,_,_,⟨f,b,_⟩,_⟩ := (both ..).mp h
    exact ⟨m,_,f,b⟩
  rintro ⟨hist,k,f,b⟩
  obtain ⟨_,n,_,_,_,⟨_,_,_,_,law,pact,_⟩,rfl⟩ := id b
  have m := (assessed ..).mpr b
  let x := findings w.facts n
  let l := w.facts.law==.yes
  let p := w.facts.pact==.yes
  let u := Bill.toClaim w.balance.due x (l || p)
  let old := Conclusion.mk l p (Bill.granted u) (Bill.charge w.terms w.cover.spent u)
  have g : old ∈ Bill.possible w.terms w.cover.spent w.balance.due x :=
    (Bill.bill ..).mpr ⟨(confirmed _ _ law).mpr rfl,(confirmed _ _ pact).mpr rfl,rfl,rfl⟩
  exact ⟨⟨k,_,_,applyRule k w.terms w.cover.spent x old⟩,
    (enumerated ..).mpr ⟨hist,rfl,rfl,x,m,(bridge ..).mpr ⟨_,g,rfl⟩⟩⟩

theorem unique (w : Case) (a b : Answer) (x : Shows w.compute a) (y : Shows w.compute b) :
    a=b := by
  obtain ⟨k,r,s,⟨l,p,u,q⟩⟩ := a
  obtain ⟨j,t,z,⟨c,d,v,g⟩⟩ := b
  rw [both] at x y
  simp only [Permitted] at x y
  obtain ⟨_,rfl,rfl,⟨f,h,rfl,rfl,lines⟩,rfl⟩ := x
  obtain ⟨_,rfl,rfl,⟨f',h',rfl,rfl,lines'⟩,rfl⟩ := y
  rw [← assessed] at h h'
  cases Option.some.inj (h.symm.trans h')
  cases u
  cases v
  simp only [Lines] at lines lines'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := lines
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := lines'
  rfl

theorem lostByRuled (w : Case) (j : Decree) (a : Answer) (b : Injury.Selection.Basis)
    (f : Findings) (facts : assess w.sale.price w.date w.facts=some (.above b,f))
    (ok : Shows (w.check j) a) (penalty : 0<a.bill.award.fine) (loss : 0<a.bill.award.rest) :
    ¬ ∃ ys, Bill.ruled w.sale w.cover j w.date f=some ys ∧ ∃ r, r ∈ ys := by
  obtain ⟨_,v,aw⟩ := (checked ..).mp ok
  obtain ⟨_,_,_,g,s,e⟩ := (enumerated ..).mp ((both ..).mpr v)
  rw [facts] at s
  obtain ⟨k,rfl⟩ := Prod.mk.inj (Option.some.inj s)
  rw [← k] at e
  rintro ⟨ys,old,r,mem⟩
  obtain ⟨ad,l,p,u,c,a'⟩ := (Bill.judgment ..).mp ⟨ys,old,mem⟩
  obtain ⟨_,_,_,_,_,_,pos⟩ := (Bill.standing ..).mp ad
  have term : w.terms=w.cover.guaranty := by
    change 0<w.balance.due at pos
    simp [terms,state,Nat.ne_of_gt pos]
  rw [term] at e
  apply lost _ _ _ _ _ _ e penalty loss r _ (a'.trans aw.symm)
  cases r
  exact (Bill.bill ..).mpr ⟨l,p,u,c⟩




theorem reasons (w : Case) (a : Answer) (ok : Shows w.compute a) :
    (0<a.bill.award.interest → w.facts.creditDue=true ∧
      a.bill.award.interest=w.facts.credit) ∧
    (0<a.bill.award.fine → w.facts.liable=.yes ∧
      (w.facts.law=.yes ∨ w.facts.pact=.yes) ∧
      a.bill.award.fine+w.facts.reduction=w.facts.penalty) ∧
    (0<a.bill.award.rest → w.facts.liable=.yes) ∧
    a.bill.award.rest+w.facts.removed≤Injury.Value.total w.facts.losses ∧
    (0<a.bill.award.costs → ∃ j, w.facts.suit=some j ∧ j.due=true ∧
      j.claimant=a.recipient ∧ j.defendant=w.sale.price.debtor ∧
      j.recipient=a.recipient ∧ j.expenses=a.bill.award.costs ∧
      j.costKey ∉ w.facts.losses.map Injury.Value.Line.loss) := by
  obtain ⟨_,recip,_,f,m,u⟩ := (enumerated ..).mp ok
  obtain ⟨_,_,fee,rest,bound⟩ := grounds _ _ _ _ _ _ _ _ _ m u
  obtain ⟨_,sep⟩ := different _ _ _ _ _ m
  obtain ⟨_,_,_,⟨g,e,_,_,l⟩,_⟩ := (both ..).mp ok
  obtain ⟨_,n,_,_,_,⟨_,_,_,_,_,_,suit,_⟩,rfl⟩ := e
  obtain ⟨_,credit,_,_,cost⟩ := l
  refine ⟨?_,fee,rest,bound,?_⟩
  · simp only [credit,findings]
    cases w.facts.creditDue <;> simp
  · change a.bill.award.costs=charges w.facts at cost
    cases h : w.facts.suit with
    | none => simp [cost,charges,h]
    | some j =>
      obtain ⟨c,d,r,_⟩ := suit _ h
      cases v : j.due with
      | false => simp [cost,charges,h,v]
      | true =>
        exact fun _ => ⟨j,rfl,v,c.trans recip.symm,d,r.trans recip.symm,
          by simp [cost,charges,h,v],sep _ h⟩

end Case
end Dogma.Personal.Volume.PledgeTerms
