import Dogma.AfterBurdenCash



set_option autoImplicit false
namespace Dogma.Guarantee.Main.AfterBurden
open Initiative (Outlay)

def entries (s : Moment) (f : Item Outlay) (b r : Item Refund) : Events :=
  ⟨some s,some f,some b,some r⟩

def complete (h : History) (t : Moment) := do
  let z ← evaluate h t
  let w := window h.events t
  let s ← w.filing
  let f ← w.fee
  let b ← w.back
  let r ← w.recovery
  return (z,s,f,b,r)

structure Route (o : Opening) (a : Position) (t s : Moment)
    (f : Item Outlay) (b r : Item Refund) : Prop where
  payment : Paid o t
  parties : Addresses o a
  target : a.payment = o.payment.uid
  distinct : EventKeys.Unique [r.uid,f.uid,o.claim.uid,o.payment.uid,b.uid,a.uid]
  later : o.payment.time.earlier s = true
  filedBy : s.through t = true
  cost : Fee o a t (some s) f
  back : backOK o t b = true
  returned : Returned o t b r

private theorem subset_ids (u v c p b a : Key)
    (h : EventKeys.Unique [u,v,c,p,b,a]) :
    EventKeys.Unique [c,p,a] ∧ EventKeys.Unique [c,p,b,a] ∧
    EventKeys.Unique [v,c,p,b,a] := by
  simp only [← EventKeys.distinct_iff, EventKeys.distinct, List.all_cons, List.all_nil,
    Bool.and_eq_true, bne_iff_ne] at *
  exact ⟨⟨⟨h.2.2.1.1,h.2.2.1.2.2.1,trivial⟩,⟨h.2.2.2.1.2.1,trivial⟩,trivial,trivial⟩,
    h.2.2,h.2⟩

theorem route_iff (o a t s f b r) :
    Valid o a t (entries s f b r) ↔ Route o a t s f b r := by
  simp only [Valid, entries, Option.some.injEq, forall_eq', exists_eq_left']
  constructor
  · rintro ⟨p,q,k,d,x,y,i,j⟩
    obtain ⟨_,_,_,_,l,e⟩ := (filed_iff ..).mp x
    exact ⟨p,q,k,d,l,e,y,i,j⟩
  · intro u
    exact ⟨u.payment,u.parties,u.target,u.distinct,
      (filed_iff ..).mpr ⟨u.payment,u.parties,u.target,(subset_ids _ _ _ _ _ _ u.distinct).1,
        u.later,u.filedBy⟩,u.cost,u.back,u.returned⟩

private theorem complete_view (h t z s f b r) :
    complete h t = some (z,s,f,b,r) ↔ evaluate h t = some z ∧
      (window h.events t).filing = some s ∧ (window h.events t).fee = some f ∧
      (window h.events t).back = some b ∧ (window h.events t).recovery = some r := by
  simp [complete, Option.bind_eq_some, and_assoc, and_left_comm, and_comm]

private theorem eq_entries {w : Events} {s f b r}
    (hs : w.filing = some s) (hf : w.fee = some f) (hb : w.back = some b)
    (hr : w.recovery = some r) : w = entries s f b r := by
  change Events.mk w.filing w.fee w.back w.recovery = _
  rw [hs,hf,hb,hr]
  rfl

theorem full_iff (h t z s f b r) : complete h t = some (z,s,f,b,r) ↔
    h.events.filing = some s ∧ h.events.fee = some f ∧ h.events.back = some b ∧
    h.events.recovery = some r ∧ Route h.opening h.position t s f b r ∧
    Describes h t (entries s f b r) z := by
  rw [complete_view,report_iff]
  obtain ⟨m,n,i,j⟩ := window_iff h.events t s f b r
  constructor
  · rintro ⟨⟨v,d⟩,hs,hf,hb,hr⟩
    have e := eq_entries hs hf hb hr
    rw [e] at v d
    exact ⟨(m.mp hs).1,(n.mp hf).1,(i.mp hb).1,(j.mp hr).1,(route_iff ..).mp v,d⟩
  · rintro ⟨hs,hf,hb,hr,u,d⟩
    obtain ⟨_,_,_,_,pf,_,_,tf,_⟩ := u.cost
    obtain ⟨_,_,_,_,_,_,pb,_,tb,_⟩ := (reimbursed_iff _).mp u.back
    obtain ⟨_,_,_,_,_,pr,_,tr,_⟩ := u.returned
    have a1 := m.mpr ⟨hs,u.filedBy⟩
    have a2 := n.mpr ⟨hf,pf,tf⟩
    have a3 := i.mpr ⟨hb,pb,tb⟩
    have a4 := j.mpr ⟨hr,pr,tr⟩
    refine ⟨?_,a1,a2,a3,a4⟩
    have e := eq_entries a1 a2 a3 a4
    rw [e]
    exact ⟨(route_iff ..).mpr u,d⟩



theorem full_course {h t z s f b r} (run : complete h t = some (z,s,f,b,r)) :
    let o := h.opening
    let a := h.position
    o.payment.what.received = true ∧ o.payment.what.guarantor = o.g.parties.guarantor ∧
    o.payment.what.beneficiary = o.g.parties.named ∧
    z.transfer.bearer = a.claimant ∧ z.transfer.against = a.respondent ∧
    a.claimant = o.g.parties.principal ∧ a.respondent = o.g.parties.named ∧
    a.claimant ≠ a.respondent ∧
    f.what.byWhom = a.claimant ∧ f.what.paid = true ∧ z.initiation = f.what.amount ∧
    b.what.fromParty = a.claimant ∧ b.what.toParty = o.payment.what.guarantor ∧
    r.what.fromParty = a.respondent ∧ r.what.toParty = a.claimant ∧
    b.what.received = true ∧ r.what.received = true ∧
    z.bank + b.what.amount = o.payment.what.units ∧
    r.what.amount + z.remaining = b.what.amount ∧
    z.bank + r.what.amount + z.remaining = o.payment.what.units ∧
    (0 < z.remaining ↔ r.what.amount < b.what.amount) := by
  obtain ⟨_,_,_,_,u,d⟩ := (full_iff ..).mp run
  obtain ⟨p,q,g,y,receipt,_,ne,_⟩ := payment_parties u.payment
  obtain ⟨_,_,a,c⟩ := u.parties
  obtain ⟨_,_,byP,_,paidFee,_⟩ := u.cost
  obtain ⟨_,_,_,fromP,toG,_,got,_⟩ := (reimbursed_iff _).mp u.back
  obtain ⟨_,_,fromB,toP,_,has,_⟩ := u.returned
  have p' := a.trans p
  have c' := c.trans q
  have bp : b.what.fromParty = h.position.claimant := fromP.trans p'.symm
  have bank : z.bank + b.what.amount = h.opening.payment.what.units := by
    have e := d.bank
    rw [d.back] at e
    exact e
  have left : r.what.amount + z.remaining = b.what.amount := by
    have e := d.principal
    rw [d.back,d.refund] at e
    exact e
  exact ⟨receipt,g,y.trans q,by rw [d.shift]; exact p'.symm,
    by rw [d.shift]; exact y.trans c.symm,p',c',by rw [a,c]; exact ne,
    byP,paidFee,d.fee,bp,toG.trans g.symm,fromB.trans (y.trans c.symm),toP.trans bp,
    got,has,bank,left,by omega,by omega⟩



theorem legacy {h t z s f b r} (run : complete h t = some (z,s,f,b,r))
    (finding : h.finding = some .unjustifiedCall) :
    let m := motion h.position b s
    let xs := h.finding.map (course h.opening b t)
    (xs.any (fun x => Initiative.start x m) = true ↔ b.time.earlier s = true) ∧
    (xs.any (fun x => Initiative.spent x m f) = true ↔ b.time.earlier f.time = true) := by
  obtain ⟨_,_,_,_,u,_⟩ := (full_iff ..).mp run
  obtain ⟨j,k⟩ := linked ((route_iff ..).mpr u) (b := b) rfl
  obtain ⟨d,l,p,q⟩ := u.parties
  obtain ⟨_,ms,fs⟩ := subset_ids _ _ _ _ _ _ u.distinct
  obtain ⟨m,c,y,w,i,n,_,_,jfee⟩ := u.cost
  have before := jfee s rfl
  simp only [finding, Option.map, Option.any]
  have old : Initiative.start (course h.opening b t .unjustifiedCall)
      (motion h.position b s) = true ↔ b.time.earlier s = true :=
    ⟨fun v => ((Initiative.start_iff ..).mp v).2.2.1,
     fun e => (Initiative.start_iff ..).mpr ⟨j,k,e,u.filedBy,d,rfl,l,p,q,rfl,ms⟩⟩
  refine ⟨old,fun v => ((Initiative.spent_iff ..).mp v).2.2.2.2.2.2.2.1,fun e => ?_⟩
  have later : b.time.earlier s = true := by
    rw [Moment.before_iff] at e ⊢
    rw [Moment.through_iff] at before
    omega
  exact (Initiative.spent_iff ..).mpr ⟨old.mpr later,m,c,y,w,i,n,e,before,fs⟩




theorem same_loss {h t z s f b r} (run : complete h t = some (z,s,f,b,r))
    {law : Rule} {cost : Funding}
    (l : h.rule = some law) (k : h.funding = some cost) :
    let m := (motion h.position b s).what
    ((h.finding.bind fun v =>
        possible (course h.opening b t v) m h.rule h.funding r.what.amount) =
      some ⟨z.bank,r.what.amount,z.remaining,extra cost⟩ ↔
      h.finding = some .unjustifiedCall ∧ law.kind = h.opening.kind ∧ law.breach = .unjustifiedCall ∧
      law.relief = h.position.relief ∧ cost.refund = b.uid ∧
      cost.principal = h.opening.g.parties.principal ∧ r.what.amount ≤ law.available) := by
  obtain ⟨_,_,_,_,u,d⟩ := (full_iff ..).mp run
  obtain ⟨j,back⟩ := linked ((route_iff ..).mpr u) (b := b) rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,le⟩ := u.returned
  obtain ⟨deal,key,a,c⟩ := u.parties
  have bank : z.bank = h.opening.payment.what.units - b.what.amount := by
    have e := d.bank
    rw [d.back] at e
    change z.bank + b.what.amount = _ at e
    omega
  have left : z.remaining = b.what.amount - r.what.amount := by
    have e := d.principal
    rw [d.back,d.refund] at e
    change r.what.amount + z.remaining = b.what.amount at e
    omega
  cases hv : h.finding with
  | none => simp
  | some v =>
    cases v with
    | lateDelivery => simp [result, facts, belongs, course]
    | unjustifiedCall =>
        simp only [Option.bind, true_and]
        rw [result,l,k]
        unfold backOK at back
        simp only [Option.some.injEq, exists_eq_left, facts, j, back, true_and, rule_iff]
        simp [course,motion,deal,key,a,c,le,bank,left,and_assoc]

theorem paid_at {o t} (p : Paid o t) (cut : Moment) :
    paid o cut = true ↔ o.payment.time.through cut = true := by
  obtain ⟨i,g,m,d,c,v,e,k,q,n⟩ := p
  obtain ⟨a,b,l,u,r,x,_,y,z⟩ := (Ledger.post_iff ..).mp q
  rw [paid_iff]
  exact ⟨fun h => (payment_parties h).2.2.2.2.2.1,
    fun byCut => ⟨i,g,m,d,c,v,e,k,(Ledger.post_iff ..).mpr ⟨a,b,l,u,r,x,byCut,y,z⟩,n⟩⟩



theorem phases {h t z s f b r} (run : complete h t = some (z,s,f,b,r)) (cut : Moment) :
    (shift h.opening cut = some z.transfer ↔ h.opening.payment.time.through cut = true) ∧
    (mayDefend h.opening h.position cut = true ↔
      h.opening.payment.time.through cut = true ∧ h.position.plea.source = .main ∧
      h.position.plea.principalPlea = true ∧ h.position.disputes = true) ∧
    ((window h.events cut).filing = some s ↔ s.through cut = true) ∧
    ((window h.events cut).fee = some f ↔ f.time.through cut = true) ∧
    ((window h.events cut).back = some b ↔ b.time.through cut = true) ∧
    ((window h.events cut).recovery = some r ↔ r.time.through cut = true) := by
  obtain ⟨hs,hf,hb,hr,u,d⟩ := (full_iff ..).mp run
  obtain ⟨_,_,_,_,pf,_⟩ := u.cost
  obtain ⟨_,_,_,_,_,_,pb,_⟩ := (reimbursed_iff _).mp u.back
  obtain ⟨_,_,_,_,_,pr,_⟩ := u.returned
  change b.what.received = true at pb
  obtain ⟨m,n,i,j⟩ := window_iff h.events cut s f b r
  rw [shift_iff, defense_iff, m, n, i, j]
  simp only [Opportunity, ← paid_iff, paid_at u.payment, d.shift, u.target, u.parties,
    hs,hf,hb,hr,pf,pb,pr, true_and, and_true]

private theorem portion {α : Type} {x : Option α} {a : α} (p : α → Bool)
    (e : x = some a) : visible p x = none ∨ visible p x = some a := by
  cases h : p a <;> simp [visible,e,h]

private theorem fewer_keys {o a t s f b r} (route : Route o a t s f b r)
    {w : Events} (hf : w.fee = none ∨ w.fee = some f)
    (hb : w.back = none ∨ w.back = some b)
    (hr : w.recovery = none ∨ w.recovery = some r) :
    EventKeys.Unique (ids o a w) := by
  have d := (EventKeys.distinct_iff _).mpr route.distinct
  simp [EventKeys.distinct] at d
  obtain ⟨⟨r1,r2,r3,r4,r5⟩,⟨f1,f2,f3,f4⟩,⟨c1,c2,c3⟩,⟨p1,p2⟩,b1⟩ := d
  rw [← EventKeys.distinct_iff]
  rcases hf with hf|hf <;> rcases hb with hb|hb <;> rcases hr with hr|hr <;>
    simp [ids,EventKeys.opt,hf,hb,hr,EventKeys.distinct,
      r1,r2,r3,r4,r5,f1,f2,f3,f4,c1,c2,c3,p1,p2,b1]



theorem every_cut {h t z s f b r} (run : complete h t = some (z,s,f,b,r)) (cut : Moment) :
    (∃ y, evaluate h cut = some y) ↔ h.opening.payment.time.through cut = true := by
  obtain ⟨hs,hf,hb,hr,u,_⟩ := (full_iff ..).mp run
  rw [← paid_at u.payment,paid_iff]
  constructor
  · rintro ⟨y,m⟩
    exact ((evaluation ..).mp m).1.1
  · intro p
    refine ⟨_,(evaluation ..).mpr ⟨?_,rfl⟩⟩
    refine ⟨p,u.parties,u.target,?_,?_,?_,?_,?_⟩
    · exact fewer_keys u (portion _ hf) (portion _ hb) (portion _ hr)
    · intro i hi
      obtain ⟨e,time⟩ := (visible_iff _ h.events.filing i).mp hi
      rw [hs] at e
      cases e
      exact (filed_iff ..).mpr ⟨p,u.parties,u.target,(subset_ids _ _ _ _ _ _ u.distinct).1,
        u.later,time⟩
    · intro i hi
      obtain ⟨e,time⟩ := (visible_iff _ h.events.fee i).mp hi
      rw [hf] at e
      cases e
      obtain ⟨m,c,y,w,k,n,l,_,byFiling⟩ := u.cost
      refine ⟨m,c,y,w,k,n,l,(Bool.and_eq_true ..).mp time |>.2,?_⟩
      intro j hj
      have e := ((visible_iff _ h.events.filing j).mp hj).1
      rw [hs] at e
      exact byFiling j e
    · intro i hi
      obtain ⟨e,time⟩ := (visible_iff _ h.events.back i).mp hi
      rw [hb] at e
      cases e
      obtain ⟨a,c,d,m,n,q,y,l,_,k⟩ := (reimbursed_iff _).mp u.back
      exact (reimbursed_iff _).mpr ⟨a,c,d,m,n,q,y,l,(Bool.and_eq_true ..).mp time |>.2,k⟩
    · intro i hi
      obtain ⟨e,time⟩ := (visible_iff _ h.events.recovery i).mp hi
      rw [hr] at e
      cases e
      obtain ⟨a,c,d,m,n,q,l,_,k⟩ := u.returned
      have tr : r.time.through cut = true := ((Bool.and_eq_true ..).mp time).2
      have tb : b.time.through cut = true := by
        rw [Moment.before_iff] at l
        rw [Moment.through_iff] at tr ⊢
        omega
      exact ⟨b,((phases run cut).2.2.2.2.1).mpr tb,a,c,d,m,n,q,l,tr,k⟩

end Dogma.Guarantee.Main.AfterBurden
