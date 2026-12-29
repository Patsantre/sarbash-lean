import Dogma.PriorNoticeRecourse




set_option autoImplicit false

namespace Dogma.PriorNotice
open Assumption.Takeover Secondary Secondary.Triangle

structure EarlierRight where
  asOf : Moment
  fact : Opposition.Objection

def defend (x : Case) (s : Order.Sources) (v : Warning.Horizon) (p : Payment)
    (a : Notice.File) (g : Source) (q : Filing) (m : EarlierRight) :=
  if matchesBill x p a g q && m.asOf.earlier p.actual.time then
    Order.reply x s v p a g.doc q.request m.fact
  else none



theorem response_iff (x s v p a g q m e) :
    defend x s v p a g q m = some (.ordinary (some (.defence e))) ↔
    (∃ n, assess x s p a g q = some (.ordinary (.within n))) ∧
    m.asOf.earlier p.actual.time = true ∧ Opposition.Earlier p m.fact ∧
    ∃ b, Notice.Attendance.acts v p a = some b ∧ Opposition.power b m.fact.heldThen = e := by
  unfold defend
  constructor
  · intro h
    split at h
    · rename_i guard
      simp only [Bool.and_eq_true] at guard
      obtain ⟨law,k⟩ := (Order.generalReply ..).mp h
      obtain ⟨_,_,yes,w⟩ := (Return.review ..).mp k
      obtain ⟨f,l,r⟩ := Option.bind_eq_some.mp w
      obtain ⟨_,address,earlier,ans⟩ := (Opposition.lawful ..).mp r
      have cap := (ceiling_iff p f.used).mp (Option.map_eq_some'.mpr ⟨f,l,rfl⟩)
      exact ⟨⟨_,(within_iff ..).mpr ⟨(recorded_iff ..).mpr ⟨law,guard.1⟩,yes,cap,
        ((amount_iff ..).mp address).2⟩⟩,guard.2,earlier,ans⟩
    · contradiction
  · rintro ⟨⟨n,ok⟩,time,old,ans⟩
    obtain ⟨info,yes,cap,size⟩ := (within_iff ..).mp ok
    have check := ((recorded_iff ..).mp info).2
    obtain ⟨law,ch,same,_,_,formal⟩ := info
    obtain ⟨f,l,rfl⟩ := Option.map_eq_some'.mp ((ceiling_iff ..).mpr cap)
    rw [if_pos (by simp [check,time]), Order.generalReply, Return.review]
    refine ⟨law,ch,same,yes,Option.bind_eq_some.mpr ⟨f,l, (Opposition.lawful ..).mpr
      ⟨?_,(amount_iff ..).mpr ⟨formal,size⟩,old,ans⟩⟩⟩
    rw [ch.2.1]; rfl

def joinLimit (v : Warning.Horizon) (p : Payment) :=
  match v with
  | .paid => p.actual.time
  | .review => next p.cut

def Missing (r : Warning.Process) (u : Notice.File) (pay stop : Moment) :=
  (¬ Warned r u.letters pay) ∨ (∃ i d, r.suit = some (i,d) ∧ d.earlier stop = true ∧
    ¬ ∃ e ∈ u.joins, Warning.Proper r e i d stop)

theorem missing_iff (r u pay stop) :
    Missing r u pay stop ↔
    (Warning.informed r pay u.letters && Warning.joined r stop u.joins) = false := by
  have either (x y : Bool) : (x && y) = false ↔ (¬ x = true) ∨ (¬ y = true) := by
    cases x <;> cases y <;> decide
  rw [either, warned_iff, involved_iff]
  cases k : r.suit with
  | none => simp [Missing, Involved, k]
  | some z =>
    obtain ⟨i,t⟩ := z
    cases j : t.earlier stop <;> simp [Missing, Involved, k, j, and_assoc]

def Procedural (v : Warning.Horizon) (p : Payment) (a : Notice.File) :=
  let u := Notice.seen a p.cut
  let r := Notice.relation p.x u
  u.complete = .yes ∧ Notice.Attributed p.x u ∧ Notice.apart p u = true ∧
  Proper p ∧ Notice.Attendance.Incoming p.x.file.relation p.x.demand ∧
  p.actual.time.through p.cut = true ∧
  ∀ i t, r.suit = some (i,t) → r.called.through t = true ∧ (v = .paid → t ≠ p.actual.time)

def Breach (v : Warning.Horizon) (p : Payment) (a : Notice.File) :=
  let u := Notice.seen a p.cut
  Missing (Notice.relation p.x u) u p.actual.time (joinLimit v p)

theorem breach_iff (v p a) : Notice.Attendance.acts v p a = some false ↔
    Procedural v p a ∧ Breach v p a := by
  have review (r : Warning.Process) (t c : Moment) (ls js : List Warning.DeliveryRecord) :
      Warning.observed .review r t c ls js = some false ↔
      t.through c = true ∧ (∀ i d, r.suit = some (i,d) → r.called.through d = true) ∧
      (Warning.informed r t ls && Warning.joined r (next c) js) = false := by
    cases k : r.suit with
    | none => cases e : t.through c <;> simp [Warning.observed,k,e,Option.all,next]
    | some z =>
      obtain ⟨i,d⟩ := z
      cases e : t.through c <;> cases j : r.called.through d <;>
        simp [Warning.observed,k,e,j,Option.all,next]
  cases v <;> simp [Notice.Attendance.afterPay, Procedural, Breach, missing_iff, joinLimit,
    Warning.prior, Warning.duties, review, and_assoc]

theorem defence_iff (x s v p a g q m) :
    defend x s v p a g q m = some (.ordinary (some (.defence .yes))) ↔
    (∃ n, assess x s p a g q = some (.ordinary (.within n))) ∧
    m.asOf.earlier p.actual.time = true ∧ Opposition.Earlier p m.fact ∧
    m.fact.heldThen = .yes ∧ Procedural v p a ∧ Breach v p a := by
  rw [response_iff, ←breach_iff]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨b,h,ok⟩
    cases b
    · exact ⟨ok,h⟩
    · contradiction
  · exact fun ⟨k,h⟩ => ⟨false,h,k⟩

def Waiting (z : Duties) :=
  z.warn.done = false ∨ ∃ d, z.involve = some d ∧ d.done = false

theorem waiting_iff {c u t z} (h : Expected c u t z) :
    Waiting z ↔ Missing (Notice.relation c u) u (next t) (next t) := by
  have either (x y : Bool) : (x && y) = false ↔ x = false ∨ y = false := by
    cases x <;> cases y <;> decide
  rw [← (expected_iff ..).mp h, missing_iff, either]
  cases e : u.suit <;> simp [Waiting, showDuties, status, task, e]
  simp [Warning.joined, Notice.relation, process, e, Option.all]




theorem atPayment {x s} {p : Payment} {a g q} {m : EarlierRight} {t z n}
    (early : before x s p.x a t = some (.ordinary z))
    (bill : assess x s p a g q = some (.ordinary (.within n)))
    (prior : m.asOf.earlier p.actual.time = true ∧ Opposition.Earlier p m.fact ∧
      m.fact.heldThen = .yes)
    (step : p.actual.time = next t)
    (same : Notice.seen a p.cut = Notice.seen a t)
    (free : Notice.apart p (Notice.seen a p.cut) = true) :
    defend x s .paid p a g q m = some (.ordinary (some (.defence .yes))) ↔ Waiting z := by
  obtain ⟨⟨_,_,_,full,attr,inc⟩,state⟩ := (before_iff ..).mp early
  obtain ⟨_,_,⟨ok,_⟩,_⟩ := (within_iff ..).mp bill
  have paid := ((Warning.paid_iff ..).mp ok.2.1).2.1
  have proc : Procedural .paid p a := by
    rw [same] at free
    simp only [Procedural, same]
    refine ⟨full,attr,free,ok,inc,paid,?_⟩
    intro i d k
    obtain ⟨e,hs,r⟩ := Option.map_eq_some'.mp k
    cases Prod.mk.inj r with
    | intro _ eqd =>
      subst d
      have ds := (attr.1 e hs).2.2
      have vis := visibleSuit hs
      simp only [Notice.relation, process, step, next, Moment.before_iff, Moment.through_iff]
        at ds vis ⊢
      constructor
      · omega
      · intro _ contra
        have hd := congrArg Moment.day contra
        have hp := congrArg Moment.pos contra
        simp only at hd hp
        omega
  have yes : ∃ k, assess x s p a g q = some (.ordinary (.within k)) := ⟨n,bill⟩
  rw [defence_iff, waiting_iff state]
  simp only [yes,prior.1,prior.2.1,prior.2.2,proc,true_and]
  simp only [Breach,same,joinLimit,step]



theorem route {x s p a g q n} (file : Recorded x s p a g q) (book : Accounted p n) :
    let f := p.x.file.history.request
    let d := p.x.demand
    let r := q.request.bill
    let b := x.text.ref
    (b.original ≠ b.creditor ∧ b.original ≠ b.incoming ∧ b.creditor ≠ b.incoming) ∧
    f.what.creditor = b.creditor ∧ f.what.debtor = b.incoming ∧
    f.time.earlier d.time = true ∧ d.what.principalCall = f.uid ∧
    d.what.sender = b.creditor ∧ d.what.against = b.original ∧
    d.what.debt = b.debt ∧ d.time.earlier p.actual.time = true ∧
    p.actual.what.giver = b.original ∧ p.actual.what.recipient = b.creditor ∧
    g.key = q.cites ∧ g.call = d.uid ∧ g.doc.text = x.text ∧
    g.doc.who = b.original ∧ g.doc.against = b.incoming ∧ g.doc.paid = p.actual ∧
    p.actual.time.through g.doc.assessed = true ∧ g.doc.assessed.through r.time = true ∧
    p.actual.time.through p.cut = true ∧ p.cut.earlier r.time = true ∧
    r.what.creditor = b.original ∧ r.what.debtor = b.incoming ∧
    r.what.debt = b.debt ∧ r.what.paid = p.actual.uid ∧ r.what.start = p.actual.time ∧
    0 < r.what.amount ∧ n ≤ p.actual.what.units := by
  obtain ⟨_,ch,⟨tx,who,other,paid,dt,whenB,_⟩,key,call,_,_,titleEq,pos,_,later,_⟩ := file
  obtain ⟨pr,⟨_,h,_⟩,amount⟩ := book
  obtain ⟨_,beforeD,db,cr,agt,sdr,debt,same,id,_⟩ :=
    addressedTo _ _ _ ((path ..).mpr ⟨ch,h⟩)
  obtain ⟨t,limit,⟨_,_,⟨giver,recipient,_⟩,_⟩,_⟩ := (Warning.paid_iff ..).mp pr.2.1
  obtain ⟨one,two,_,_,_,_,k⟩ := identity ((hearing ..).mpr h)
  have nRole := (follows _ _ _ ((started ..).mpr ch.1)).2.1
  have newRole : p.x.file.relation.debt.debtor = x.text.ref.incoming := by
    rw [ch.2.1]; exact nRole
  refine ⟨distinct x p.x ch,cr,db,beforeD,id,sdr,agt,same.trans debt,t,
    giver.symm.trans (two.symm.trans agt),recipient.symm.trans (one.symm.trans sdr),
    key,call,tx,who,other,paid,dt,whenB,limit,later,?_,?_,?_,?_,?_,pos,?_⟩
  · rw [titleEq]; exact two.symm.trans agt
  · rw [titleEq]; exact newRole
  · rw [titleEq]; exact k.symm.trans (same.trans debt)
  · rw [titleEq]; rfl
  · rw [titleEq]; rfl
  · omega

theorem objectionParties {x s v p a g q m e}
    (h : defend x s v p a g q m = some (.ordinary (some (.defence e)))) :
    m.fact.holder = x.text.ref.incoming ∧ m.fact.opponent = x.text.ref.creditor ∧
    m.fact.debt = x.text.ref.debt ∧ m.fact.previous = p.x.demand.uid ∧
    m.asOf.earlier p.actual.time = true := by
  obtain ⟨⟨_,k⟩,prior,⟨holder,opponent,_,key,previous⟩,_⟩ := (response_iff ..).mp h
  have ch := ((within_iff ..).mp k).1.2.1
  obtain ⟨_,db,cr,_⟩ := follows _ _ _ ((started ..).mpr ch.1)
  rw [ch.2.1] at holder opponent key
  exact ⟨holder.trans db,opponent.trans cr,key.trans ch.1.2.1.1.1,previous,prior⟩



theorem nonJoinder_iff {x s v p a g q} {m : EarlierRight} {n i d}
    (bill : assess x s p a g q = some (.ordinary (.within n)))
    (old : m.asOf.earlier p.actual.time = true ∧ Opposition.Earlier p m.fact ∧
      m.fact.heldThen = .yes)
    (ok : Procedural v p a)
    (warn : Warned (Notice.relation p.x (Notice.seen a p.cut))
      (Notice.seen a p.cut).letters p.actual.time)
    (suit : (Notice.relation p.x (Notice.seen a p.cut)).suit = some (i,d))
    (filed : d.earlier (joinLimit v p) = true) :
    defend x s v p a g q m = some (.ordinary (some (.defence .yes))) ↔
    ¬ ∃ j ∈ (Notice.seen a p.cut).joins,
      Warning.Proper (Notice.relation p.x (Notice.seen a p.cut)) j i d (joinLimit v p) := by
  have yes : ∃ k, assess x s p a g q = some (.ordinary (.within k)) := ⟨n,bill⟩
  rw [defence_iff]
  simp only [yes,old.1,old.2.1,old.2.2,ok,true_and]
  simp [Breach, Missing, warn, suit, filed, and_assoc]

end Dogma.PriorNotice
