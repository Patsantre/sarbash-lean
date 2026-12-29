import Dogma.OtherActThing


set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.PartnerDeal.OtherAct.Response
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation.Members
open Offset.Register.Audit

def decisive (b : Book) (d : Writ) (x : Case) :=
  let h := seen x d
  h.request.what.deadline.isSome || decide (0 < denied h.answer d.time) ||
    !(rows b x.a d.time).isEmpty

def Dated (x : Case) := ∃ t, x.h.request.what.deadline=some t

def Refusal (x : Case) (d : Writ) :=
  ∃ r u, (seen x d).answer=some r ∧ r.what.received=some u ∧
    u.earlier d.time=true ∧ 1 ≤ r.what.refused

def Decisive (b : Book) (d : Writ) (x : Case) :=
  Dated x ∨ Refusal x d ∨ rows b x.a d.time ≠ []

theorem decisive_iff (b d x) : decisive b d x=true ↔ Decisive b d x := by
  have dates : (seen x d).request.what.deadline.isSome=true ↔ Dated x := by
    change x.h.request.what.deadline.isSome=true ↔ _
    unfold Dated
    cases x.h.request.what.deadline <;> simp
  have early : 0 < denied (seen x d).answer d.time ↔ Refusal x d :=
    denial_iff _ _ 1 (by decide)
  have missing : (!(rows b x.a d.time).isEmpty)=true ↔ rows b x.a d.time ≠ [] := by
    cases rows b x.a d.time <;> simp [List.isEmpty]
  simp only [decisive,Decisive,Bool.or_eq_true,decide_eq_true_eq,dates,early,missing,or_assoc]

def fits (ver : Version) (b : Book) (d : Writ) (x : Case) :=
  let q := d.what.body
  let h := seen x d
  b.full == .yes && aligned b d.time && x.a.right == .yes && x.a.b.debtor == b.company &&
    x.g.link.debt == x.a.b && decide (q.against ∈ b.members) &&
    includes ver x.g.link.basis &&
    x.a.birth.through x.due && x.g.link.opened.through x.h.request.time &&
    q.byWhom == x.a.b.creditor && q.conduct == .doAct && x.a.b.conduct == .doAct &&
    q.object == x.a.b.object && decide (0 < q.quantity) &&
    decisive b d x && h.answer.all (separate d) &&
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
  Decisive b d x ∧ (∀ r, h.answer=some r → separate d r=true) ∧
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
  simp [fits,Facts,includes_iff,alignment,Secondary.applies,all,decisive_iff,source_iff,EventKeys.distinct_iff,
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


theorem oldCase (ver b d x) :
    OtherAct.Bound ver b d x ↔ Bound ver b d x ∧ Dated x := by
  unfold OtherAct.Bound OtherAct.Facts Bound Facts
  constructor
  · rintro ⟨a,g,h,u,r,w,c,k,m,o,p,t,y,n,v,j,q,time,z⟩
    exact ⟨⟨a,g,h,u,r,w,c,k,m,o,p,t,y,n,v,j,q,Or.inl time,z⟩,time⟩
  · rintro ⟨⟨a,g,h,u,r,w,c,k,m,o,p,t,y,n,v,j,q,_,z⟩,time⟩
    exact ⟨a,g,h,u,r,w,c,k,m,o,p,t,y,n,v,j,q,time,z⟩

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

theorem sizes {ver b d x} (v : Bound ver b d x) :
    0 < d.what.body.quantity ∧ window x d ≤ x.h.request.what.amount ∧
    x.h.request.what.amount ≤ opening b x d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pos,_,_,_,_,reply,le,_⟩ := v.2.2.2.2
  refine ⟨pos,?_,le⟩
  unfold window schedule
  split
  · exact Nat.le_refl _
  unfold denied
  cases h : (seen x d).answer with
  | none => exact Nat.zero_le _
  | some r =>
    have lim := ((valid_iff ..).mp (reply r h)).2.2.2.2.2.1
    change (if _ then r.what.refused else 0) ≤ _
    split
    · exact lim
    · exact Nat.zero_le _

theorem sequence {ver b d x} (v : Bound ver b d x) :
    d.what.body.quantity ≤ window x d ↔
    d.what.body.quantity ≤ x.h.request.what.amount ∧ Trigger x d d.what.body.quantity := by
  have s := sizes v
  have f (m : d.what.body.quantity ≤ x.h.request.what.amount) :
      d.what.body.quantity ≤ window x d ↔ Trigger x d d.what.body.quantity :=
    schedule_iff .receipt (seen x d) d.time _ m s.1
  exact ⟨fun h => let m := Nat.le_trans h s.2.1; ⟨m,(f m).mp h⟩,
    fun h => (f h.1).mpr h.2⟩

def transfer (ver : Version) (v : Division) (b : Book) (d : Writ) : Option Bool := do
  let x ← select ver b d
  if whole v b d x then
    some (decide (0 < window x d) && (rows b x.a d.time).isEmpty)
  else none

theorem transfer_iff (ver v b d q) : transfer ver v b d=some q ↔
    ∃ x, Bound ver b d x ∧ Single v b d x ∧
      (q=true ↔ Trigger x d 1 ∧ rows b x.a d.time=[]) := by
  have step (x : Case) (u : Bound ver b d x) (s : Single v b d x) :
      (decide (0 < window x d) && (rows b x.a d.time).isEmpty)=q ↔
      (q=true ↔ Trigger x d 1 ∧ rows b x.a d.time=[]) := by
    have eq := sequence u
    rw [s.2.2.2.2.2.1,(exactObject u s).2.1] at eq
    have free : (rows b x.a d.time).isEmpty=true ↔ rows b x.a d.time=[] := by
      cases rows b x.a d.time <;> simp [List.isEmpty]
    rw [eq_comm,Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,free]
    have a : 0 < window x d ↔ Trigger x d 1 := by simpa using eq
    rw [a]
  simp only [transfer,bind,Option.bind_eq_some,selected]
  apply exists_congr
  intro x
  apply and_congr_right
  intro u
  cases k : whole v b d x with
  | false => simp [←indivisible,k]
  | true =>
    have s := (indivisible ..).mp k
    simp only [if_true,Option.some.injEq,step x u s,and_iff_right s]

theorem delivered {ver v b d x} (ok : Bound ver b d x) (h : Single v b d x)
    (got : ∃ e, e ∈ rows b x.a d.time) : transfer ver v b d=some false := by
  obtain ⟨e,m⟩ := got
  refine (transfer_iff ..).mpr ⟨x,ok,h,?_⟩
  have ne : rows b x.a d.time ≠ [] := by intro t; rw [t] at m; cases m
  simp [ne]



end Dogma.PartnerDeal.OtherAct.Response
