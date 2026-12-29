import Dogma.MercyEvent



set_option autoImplicit false
namespace Dogma.MercyEvent
open Forfeit.Court

theorem pact_iff (h p xs z) :
    (evaluate h (.express p xs)=some z ∧ z.way=.pact p.signed) ↔
    Ready h ∧ h.claim.missed.earlier p.signed=true ∧
    (∀ e ∈ h.payments, e.uid≠p.id ∧ e.time.earlier p.signed=true) ∧
    Mercy.Agreement .contract p (fee h) (cut h) xs ∧
    Balance h (.pact p.signed) h.claim.original 0 p.remission z := by
  rw [evaluate_iff]
  constructor
  · rintro ⟨⟨r,t,a,_,b⟩,w⟩
    rcases b with ⟨m,g⟩|⟨_,_,g⟩
    · exact ⟨r,t,a,m,g⟩
    · cases w.symm.trans g.1
  · rintro ⟨r,t,a,m,g⟩
    refine ⟨⟨r,t,a,?_,Or.inl ⟨m,g⟩⟩,g.1⟩
    obtain ⟨_,n,k,_,u,b,d⟩ := g
    have eq : paid h=z.received := (received_iff ..).mpr k
    omega

theorem pactEffect (h p xs z) (ok : evaluate h (.express p xs)=some z)
    (w : z.way=.pact p.signed) :
    p.debtorYes=true ∧ h.claim.page.incident.file.breach.event.earlier p.signed=true ∧
    Mercy.amount .contract p (fee h) (cut h) xs=z.forgiven ∧
    z.forgiven=p.remission ∧ paid h+p.remission+z.due=h.claim.original := by
  obtain ⟨r,t,_,m,_,n,k,c,u,b,_⟩ := (pact_iff ..).mp ⟨ok,w⟩
  have yes := m.2.2.2.2.2.2.1.resolve_left (by decide)
  have time := (originalFacts _ r.1).2.1
  have eq : paid h=z.received := (received_iff ..).mpr k
  have base : (fee h).units=h.claim.original := rfl
  refine ⟨yes,time ▸ t,?_,u,by omega⟩
  rw [Mercy.amount,if_pos ((Mercy.agreement ..).mpr m),base]
  omega

theorem silence_iff (h a t z) :
    (evaluate h (.notice a)=some z ∧ z.way=.silent t) ↔
    Ready h ∧ Postal h a ∧ Forgiveness.Effective (portion h a) a.paper (cut h) t ∧
    Balance h (.silent t) h.claim.original 0 a.amount z := by
  rw [evaluate_iff]
  constructor
  · rintro ⟨⟨r,m,f,e,b⟩,w⟩
    have same := b.1.symm.trans w
    cases f <;> simp [letterWay] at same
    subst t
    exact ⟨r,m,e,b⟩
  · rintro ⟨r,m,e,b⟩
    exact ⟨⟨r,m,.discharged t,e,b⟩,b.1⟩


theorem noticeEffect (h a t z) (ok : evaluate h (.notice a)=some z)
    (w : z.way=.silent t) :
    a.paper.delivery=some t ∧ ¬ Forgiveness.Timely (portion h a) a.paper (cut h) ∧
    z.forgiven=a.amount ∧ paid h+a.amount+z.due=h.claim.original ∧
    Book.release (fee h) h.claim.missed a.amount a (cut h)=some (paid h+z.due) := by
  obtain ⟨_,⟨title,time,_,_,pos,_,_⟩,e,_,n,k,c,u,b,_⟩ := (silence_iff ..).mp ⟨ok,w⟩
  have eq : paid h=z.received := (received_iff ..).mpr k
  have base : (fee h).units=h.claim.original := rfl
  refine ⟨e.2.1,e.2.2.2.2.1,u,by omega,(Book.released ..).mpr ?_⟩
  exact ⟨title.symm,rfl,time,pos,by omega,⟨t,e⟩,by omega⟩

theorem amounts (h a z) (ok : evaluate h (.amount a)=some z) :
    z.forgiven=0 ∧ z.received=paid h ∧
    (z.way=.advance a.signed → z.adjusted=0 ∧ z.received+z.due=z.arose) ∧
    (z.way=.total a.signed → z.arose=h.claim.original ∧ z.received+z.due=target a) ∧
    (z.way=.rest a.signed → z.arose=h.claim.original ∧ z.due=target a) := by
  obtain ⟨_,adr,g⟩ := (evaluate_iff ..).mp ok
  have lt := adr.2.2.2.2.2.2.2.2.1
  rcases g with ⟨_,_,_,_,_,_,_,b⟩ | ⟨_,_,_,s⟩
  · obtain ⟨w,_,k,c,u,r,_⟩ := b
    exact ⟨u,((received_iff ..).mpr k).symm,fun _ => ⟨c,by omega⟩,by simp [w],by simp [w]⟩
  rcases s with ⟨_,b⟩|⟨_,_,b⟩|⟨_,_,l,b⟩
  · obtain ⟨w,_,k,_,u,_⟩ := b
    exact ⟨u,((received_iff ..).mpr k).symm,by simp [w]⟩
  · obtain ⟨w,n,k,c,u,r,_⟩ := b
    exact ⟨u,((received_iff ..).mpr k).symm,by simp [w],fun _ => ⟨n,by omega⟩,by simp [w]⟩
  · obtain ⟨w,n,k,c,u,r,_⟩ := b
    have eq : paid h=z.received := (received_iff ..).mpr k
    exact ⟨u,eq.symm,by simp [w],by simp [w],fun _ => ⟨n,by omega⟩⟩

def failed : Way → Bool
  | .refused _ | .opposed => true
  | _ => false



def collect (h : History) (x : Event) :=
  (evaluate h x).bind fun z => if failed z.way then some z.due else none

def Failure (h : History) (x : Event) (n : Nat) :=
  ∃ z, Permitted h x z ∧ ((∃ t, z.way=.refused t) ∨ z.way=.opposed) ∧ z.due=n

theorem collect_iff (h x n) : collect h x=some n ↔ Failure h x n := by
  have f (w) : failed w=true ↔ (∃ t, w=.refused t) ∨ w=.opposed := by
    cases w <;> simp [failed]
  simp only [collect,Failure,Option.bind_eq_some,evaluate_iff,Defects.if_result,
    Option.some.injEq,f]

theorem collectAmount (h x n) (ok : collect h x=some n) :
    paid h+n=h.claim.original ∧ 0<n := by
  obtain ⟨z,⟨_,v⟩,w,rfl⟩ := (collect_iff ..).mp ok
  have money (u) (b : Balance h u h.claim.original 0 0 z) :
      paid h+z.due=h.claim.original ∧ 0<z.due := by
    obtain ⟨_,j,k,c,d,r,l⟩ := b
    have eq : paid h=z.received := (received_iff ..).mpr k
    omega
  cases x with
  | amount a =>
    rcases v with ⟨_,⟨_,_,_,_,_,_,_,b⟩|⟨_,_,_,⟨_,b⟩|⟨_,_,b⟩|⟨_,_,_,b⟩⟩⟩
    · simp [b.1] at w
    · exact money _ b
    · simp [b.1] at w
    · simp [b.1] at w
  | express p xs =>
    rcases v with ⟨_,_,_,⟨_,b⟩|⟨_,_,b⟩⟩
    · simp [b.1] at w
    · exact money _ b
  | notice a =>
    obtain ⟨_,r,_,b⟩ := v
    cases r <;> simp [b.1,letterWay] at w
    exact money _ b




def beforeSuit (h : History) : Event → Bool
  | .amount a => a.signed.earlier h.claim.filed
  | .express p _ => p.signed.earlier h.claim.filed
  | .notice a => a.paper.mailed.any fun r => Forgiveness.replies (portion h a) a.paper r &&
      r.time.through a.paper.limit && r.time.earlier h.claim.filed

def Precedes (h : History) : Event → Prop
  | .amount a => a.signed.earlier h.claim.filed=true
  | .express p _ => p.signed.earlier h.claim.filed=true
  | .notice a => ∃ r ∈ a.paper.mailed, r.deal=(fee h).deal ∧
      r.what.letter=a.paper.message.uid ∧ r.what.fromWhom=(fee h).debtor ∧
      r.what.forWhom=(fee h).creditor ∧ r.time.through a.paper.limit=true ∧
      r.time.earlier h.claim.filed=true

theorem beforeSuit_iff (h x) : beforeSuit h x=true ↔ Precedes h x := by
  cases x <;> simp [beforeSuit,Precedes,List.any_eq_true,Forgiveness.replies,portion,and_assoc]



def matter (h : History) (n : Nat) : Matter :=
  let c := h.claim
  let f := c.page.incident.file.facts
  ⟨c.docket,c.penalty,c.principal.debtor,c.principal.creditor,c.origin,
    f.businessPerson,f.inBusiness,n⟩

def suit (h : History) (x : Event) (e : Proofs) :=
  (collect h x).bind fun n =>
    if beforeSuit h x && Bench.timed h.claim e && sameMatter (matter h n) e
    then some n else none

def Heard (h : History) (x : Event) (e : Proofs) (n : Nat) :=
  Failure h x n ∧ Precedes h x ∧ cut h=e.heard ∧
    h.claim.page.calendar.due.earlier h.claim.filed=true ∧ h.claim.filed.through e.heard=true ∧
    e.about.docket=h.claim.docket ∧ e.about.penalty=h.claim.penalty ∧
    e.about.debtor=h.claim.principal.debtor ∧ e.about.creditor=h.claim.principal.creditor ∧
    h.claim.principal.debtor≠h.claim.principal.creditor

theorem suit_iff (h x e n) : suit h x e=some n ↔ Heard h x e n := by
  simp only [suit,Option.bind_eq_some,Defects.if_result,Option.some.injEq,collect_iff,
    Bool.and_eq_true,beforeSuit_iff,Bench.timed,beq_iff_eq,sameMatter_iff,Heard,cut,matter,and_assoc]
  constructor
  · rintro ⟨_,a,b,c,d,f,g,i,j,k,l,rfl⟩
    exact ⟨a,b,c,d,f,g,i,j,k,l⟩
  · rintro ⟨a,b,c,d,f,g,i,j,k,l⟩
    exact ⟨n,a,b,c,d,f,g,i,j,k,l,rfl⟩

def authority (h : History) (x : Event) (e : Proofs) :=
  (suit h x e).map fun n => power text (matter h n) (Bench.record h.claim e)

theorem authority_iff (h x e) : authority h x e=some true ↔
    ∃ n, Heard h x e n ∧ Can text (matter h n) (Bench.record h.claim e) := by
  simp only [authority,Option.map_eq_some',suit_iff,power_iff]

theorem entrepreneur (h x e n) (s : suit h x e=some n)
    (biz : h.claim.page.incident.file.facts.businessPerson=true)
    (src : h.claim.origin=.contract) :
    authority h x e=some true ↔
      let r := Bench.record h.claim e
      Redress.Fault.visible r.obvious r.heard=.yes ∧ Filed text (matter h n) r ∧
      Redress.Fault.visible r.extraordinary r.heard=.yes ∧
      Redress.Fault.visible r.danger r.heard=.yes := by
  have same : sameMatter (matter h n) (Bench.record h.claim e)=true :=
    (sameMatter_iff ..).mpr ((suit_iff ..).mp s).2.2.2.2.2
  simp only [authority,s,Option.map,Option.some.injEq,special (matter h n) (Bench.record h.claim e) biz src,same,true_and]

theorem personal (h x e n) (s : suit h x e=some n)
    (biz : h.claim.page.incident.file.facts.businessPerson=false) :
    authority h x e=some true ↔
      Redress.Fault.visible (Bench.record h.claim e).obvious e.heard=.yes := by
  have same : sameMatter (matter h n) (Bench.record h.claim e)=true :=
    (sameMatter_iff ..).mpr ((suit_iff ..).mp s).2.2.2.2.2
  simp only [authority,s,Option.map,Option.some.injEq,Forfeit.Court.personal (matter h n) (Bench.record h.claim e) biz,same,true_and]
  rfl


def permits (k : Minimum) (h : History) (x : Event) (e : Proofs) (order : Nat) :=
  (suit h x e).any fun n => accepted text k (matter h n) (Bench.record h.claim e) order

theorem permits_iff (k h x e order) : permits k h x e order=true ↔
    ∃ n, Heard h x e n ∧ (order=n ∨ (Can text (matter h n) (Bench.record h.claim e) ∧
      order<n ∧ (k=.allowZero ∨ 0<order))) := by
  simp only [← suit_iff]
  cases s : suit h x e <;> simp [permits,Option.any,s,result,matter]

theorem discretion (k h x e n) (s : suit h x e=some n) :
    paid h+n=h.claim.original ∧ permits k h x e n=true ∧
    (∀ u, u<n → (permits k h x e u=true ↔
      authority h x e=some true ∧ (k=.allowZero ∨ 0<u))) := by
  refine ⟨(collectAmount h x n ((collect_iff ..).mpr ((suit_iff ..).mp s).1)).1,
    (permits_iff ..).mpr ⟨n,(suit_iff ..).mp s,Or.inl rfl⟩,?_⟩
  intro u lt
  simp [permits,Option.any,authority,s,result,power_iff,matter,lt,Nat.ne_of_lt lt]

def eventDate : Event → Moment
  | .amount a => a.signed
  | .express p _ => p.signed
  | .notice a => a.paper.message.time



def illustration (h : History) (x : Event) (signs : Redress.Fault.Finding) :=
  if h.claim.missed.earlier signs.atTime &&
      Redress.Fault.visible signs (eventDate x)==Evidence.yes
  then evaluate h x else none

theorem illustration_iff (h x s z) : illustration h x s=some z ↔
    h.claim.missed.earlier s.atTime=true ∧ s.atTime.through (eventDate x)=true ∧
    s.fact=.yes ∧ Permitted h x z := by
  cases t : s.atTime.through (eventDate x) <;>
    simp [illustration,Defects.if_result,Redress.Fault.visible,t,evaluate_iff,and_assoc]




theorem comparison (h a p xs)
    (r : Ready h) (d : Addressed h a) (yes : a.offer.debtor.accepts=true)
    (consent : Mercy.Agreement .contract p (fee h) (cut h) xs)
    (date : a.signed=p.signed) (key : a.id=p.id)
    (late : h.claim.missed.earlier p.signed=true)
    (earlier : ∀ e ∈ h.payments, e.uid≠p.id ∧ e.time.earlier p.signed=true)
    (size : p.remission+target a=h.claim.original)
    (low : paid h<target a) (high : paid h+target a<h.claim.original) :
    evaluate h (.amount {a with meaning:=.total})=
      some ⟨.total p.signed,h.claim.original,paid h,p.remission,0,target a-paid h⟩ ∧
    evaluate h (.express p xs)=
      some ⟨.pact p.signed,h.claim.original,paid h,0,p.remission,target a-paid h⟩ ∧
    evaluate h (.amount {a with meaning:=.rest})=
      some ⟨.rest p.signed,h.claim.original,paid h,p.remission-paid h,0,target a⟩ := by
  have time := consent.2.2.2.2.2.2.2.1
  have no : p.signed.earlier h.claim.missed=false := by
    rw [← Bool.not_eq_true]
    intro g
    have k := Moment.trans g late
    simp [Moment.before_iff] at k
  have same (v : Meaning) : addressed h {a with meaning:=v,id:=p.id,signed:=p.signed}=true := (addressed_iff h a).mpr d
  have inc (v : Meaning) : target {a with meaning:=v,id:=p.id,signed:=p.signed}=target a := rfl
  have m := (prior_iff ..).mpr earlier
  have c := (Mercy.agreement ..).mpr consent
  have b := (valid_iff ..).mpr r
  simp only [evaluate,b,if_true,negotiate,same,date,no,Bool.false_eq_true,if_false,after,
    late,time,key,m,Bool.and_self,yes,Bool.not_true,inc,high,bargain,c,close]
  simp only [Defects.if_result,Option.some.injEq,Report.mk.injEq,Bool.and_eq_true,true_and,decide_eq_true_eq]
  omega

end Dogma.MercyEvent
