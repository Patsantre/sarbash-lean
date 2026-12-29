import Dogma.PartnerDealThing





set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.PartnerDeal.OtherAct
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation.Members
open Offset.Register.Audit
open Secondary.Capital (Entry)

def includes (v : Version) (s : Origin) :=
  match v with
  | .summary => s == Secondary.Origin.statute || s == Secondary.Origin.contract
  | .citation => s == Secondary.Origin.statute || s == Secondary.Origin.contract || s == Secondary.Origin.regulation || s == Secondary.Origin.clause

def Includes (v : Version) (s : Origin) :=
  s=.statute ∨ s=.contract ∨ (v=.citation ∧ (s=.regulation ∨ s=.clause))

theorem includes_iff (v s) : includes v s=true ↔ Includes v s := by
  cases v <;> simp [includes,Includes,or_assoc]

def fits (ver : Version) (b : Book) (d : Writ) (x : Case) :=
  let q := d.what.body
  let h := seen x d
  b.full == .yes && aligned b d.time && x.a.right == .yes && x.a.b.debtor == b.company &&
    x.g.link.debt == x.a.b && decide (q.against ∈ b.members) &&
    includes ver x.g.link.basis &&
    x.a.birth.through x.due && x.g.link.opened.through x.h.request.time &&
    q.byWhom == x.a.b.creditor && q.conduct == .doAct && x.a.b.conduct == .doAct &&
    q.object == x.a.b.object && decide (0 < q.quantity) &&
    h.request.what.deadline.isSome && h.answer.all (separate d) &&
    Secondary.applies .citation x.g.link x.due d.time h &&
    decide (x.h.request.what.amount ≤ opening b x d) &&
    EventKeys.distinct (numbers b d) && Trace.ordered (visible b d.time) &&
    (rows b x.a d.time).all (fun e => checked b x.a d.time e && apart x d e)

def select (ver : Version) (b : Book) (d : Writ) : Option Case := do
  let a ← unique (titles b (address d))
  let g ← unique (grounds b d)
  let h ← unique (firstLetters b d)
  let u ← fixed a.claim.term
  let x : Case := ⟨a,g,h,u⟩
  if fits ver b d x then some x else none

def Facts (ver : Version) (b : Book) (d : Writ) (x : Case) :=
  let q := d.what.body
  let h := seen x d
  (b.full=.yes ∧ (∀ m ∈ b.marks, m.atTime.through d.time=true → m.item ∈ visible b d.time)) ∧
  x.a.right=.yes ∧ x.a.b.debtor=b.company ∧
  x.g.link.debt=x.a.b ∧ q.against ∈ b.members ∧
  Includes ver x.g.link.basis ∧
  x.a.birth.through x.due=true ∧ x.g.link.opened.through x.h.request.time=true ∧
  q.byWhom=x.a.b.creditor ∧ q.conduct=.doAct ∧ x.a.b.conduct=.doAct ∧
  q.object=x.a.b.object ∧ 0 < q.quantity ∧
  (∃ t, h.request.what.deadline=some t) ∧ (∀ r, h.answer=some r → separate d r=true) ∧
  Established .citation x.g.link d.time ∧ addressed x.g.link x.due d.time h.request=true ∧
  (∀ r, h.answer=some r → valid h.request r=true) ∧
  x.h.request.what.amount ≤ opening b x d ∧
  EventKeys.Unique (numbers b d) ∧ Trace.Admissible (visible b d.time) ∧
  ∀ e ∈ rows b x.a d.time, Posted b x.a d.time e ∧ apart x d e=true

def Bound (ver : Version) (b : Book) (d : Writ) (x : Case) :=
  titles b (address d)=[x.a] ∧ grounds b d=[x.g] ∧ firstLetters b d=[x.h] ∧
  x.a.claim.term=.on x.due ∧ Facts ver b d x

theorem tested (ver b d x) : fits ver b d x=true ↔ Facts ver b d x := by
  have all (r : Option Answer) (f : Answer → Bool) :
      r.all f=true ↔ ∀ y, r=some y → f y=true := by cases r <;> simp [Option.all]
  have someDate (o : Option Moment) : o.isSome=true ↔ ∃ t, o=some t := by cases o <;> simp
  simp [fits,Facts,includes_iff,alignment,Secondary.applies,all,someDate,source_iff,EventKeys.distinct_iff,
    Trace.ordered_iff,List.all_eq_true,posting,and_assoc]

theorem selected (ver b d x) : select ver b d=some x ↔ Bound ver b d x := by
  have fixDate (q t) : PartnerDeal.fixed q=some t ↔ q=.on t := by cases q <;> simp [fixed]
  have guardCase (y : Case) :
      (if fits ver b d y then some y else none)=some x ↔ y=x ∧ Facts ver b d y := by
    cases k : fits ver b d y <;> simp [←tested,k]
  simp only [select,bind,Option.bind_eq_some,one,fixDate,guardCase]
  constructor
  · rintro ⟨a,s,g,p,h,l,u,m,rfl,f⟩
    exact ⟨s,p,l,m,f⟩
  · rintro ⟨s,p,l,m,f⟩
    exact ⟨_,s,_,p,_,l,_,m,rfl,f⟩

theorem identity {ver b d x} (v : Bound ver b d x) :
    x.a ∈ b.debts ∧ x.a.b.deal=d.deal ∧ x.a.b.key=d.what.key ∧
    x.g ∈ b.grounds ∧ x.g.link.debt=x.a.b ∧ x.g.link.additional=d.what.body.against ∧
    (∀ t, x.g.untilTime=some t → d.time.earlier t=true) ∧
    x.h ∈ b.letters ∧ x.h.request.uid=d.what.first ∧
    x.h.request.deal=d.deal ∧ x.h.request.what.key=d.what.key ∧
    x.h.request.what.creditor=d.what.body.byWhom ∧ x.h.request.what.debtor=b.company ∧
    x.due.through x.h.request.time=true ∧ x.h.request.time.earlier d.time=true := by
  obtain ⟨a,g,h,_,f⟩ := v
  have am : x.a ∈ titles b (address d) := by rw [a]; simp
  have gm : x.g ∈ grounds b d := by rw [g]; simp
  have hm : x.h ∈ firstLetters b d := by rw [h]; simp
  have opt (o : Option Moment) :
      o.all d.time.earlier=true ↔ ∀ u, o=some u → d.time.earlier u=true := by
    cases o <;> simp [Option.all]
  simp [titles,List.mem_filter,Catalog.id,address,and_assoc] at am
  simp [grounds,List.mem_filter,opt,and_assoc] at gm
  simp [firstLetters,List.mem_filter] at hm
  obtain ⟨_,_,co,eq,_,_,_,_,wh,_,_,_,_,_,_,_,first,_⟩ := f
  obtain ⟨de,k,c,p,_,_,m,t,_⟩ := (addressed_iff ..).mp first
  rw [eq] at de k c p
  exact ⟨am.1,am.2.1,am.2.2,gm.1,eq,gm.2.2.1,gm.2.2.2.2,hm.1,hm.2.1,
    de.trans am.2.1,k.trans am.2.2,c.symm.trans wh.symm,p.symm.trans co,m,t⟩

theorem once {ver b d x e f} (v : Bound ver b d x) (he : e ∈ rows b x.a d.time)
    (hf : f ∈ visible b d.time) (h : e.uid=f.uid) : e=f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ord,_⟩ := v.2.2.2.2
  exact Trace.unique_id ord (List.mem_filter.mp he).1 hf h


theorem exactObject {ver v b d x} (ok : Bound ver b d x) (h : Single v b d x) :
    (∃ i, x.a.b.object=.thing i ∧ d.what.body.object=.thing i ∧
      x.g.link.debt.object=.thing i) ∧ x.h.request.what.amount=1 ∧
    (∀ y : Offset.Claim, Offset.sameKind x.a.claim y=false) ∧
    (∀ f : Bank, correct x.a.b f=false) := by
  obtain ⟨_,⟨i,m⟩,nf,u,_,_,_⟩ := h
  obtain ⟨_,_,_,lk,_,_,_,_,_,_,_,obj,_,_,_,_,first,_⟩ := ok.2.2.2.2
  have a : x.a.b.object=.thing i := obj.symm.trans m
  have addr := (addressed_iff ..).mp first
  have pos : 0 < x.h.request.what.amount := addr.2.2.2.2.1
  have am : x.h.request.what.amount ≤ x.g.link.debt.units := addr.2.2.2.2.2.1
  rw [lk,u] at am
  refine ⟨⟨i,a,m,by rw [lk,a]⟩,by omega,?_,?_⟩
  · intro y
    apply Bool.eq_false_iff.mpr
    intro e
    have z : x.a.claim.b.object=.thing i := a
    simpa [z,nf] using ((Offset.kind_iff ..).mp e).2
  · intro f
    simp [correct,a]

theorem singleReceipt {ver v b d x} (ok : Bound ver b d x) (h : Single v b d x) :
    rows b x.a d.time=[] ∨
    ∃ e, rows b x.a d.time=[e] ∧ e.what.units=1 ∧ e.deal=d.deal ∧
      e.what.forKey=d.what.key ∧ e.what.object=d.what.body.object ∧
      e.what.recipient=d.what.body.byWhom ∧ e.time.earlier d.time=true ∧ Posted b x.a d.time e := by
  have lim := h.2.2.2.2.2.2
  have id := identity ok
  obtain ⟨_,_,_,_,_,_,_,_,wh,_,_,obj,_,_,_,_,_,_,_,_,_,post⟩ := ok.2.2.2.2
  unfold paid at lim
  cases k : rows b x.a d.time with
  | nil => exact Or.inl rfl
  | cons e es =>
    have em : e ∈ rows b x.a d.time := by rw [k];simp
    have p := (post e em).1
    have j := (entered ..).mp em
    have pos := p.2.2.1
    rw [k,Presentation.Members.Receipts.total] at lim
    cases es with
    | nil =>
      exact .inr ⟨e,rfl,by omega,j.2.2.1.trans id.2.1,j.2.2.2.trans id.2.2.1,
        p.2.1.trans obj.symm,p.1.trans wh.symm,p.2.2.2.2.1,p⟩
    | cons f fs =>
      have m := (post f (by rw [k];simp)).1.2.2.1
      rw [Presentation.Members.Receipts.total] at lim
      omega


end Dogma.PartnerDeal.OtherAct
