import Dogma.GoodsAtOnce



set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Dogma.Plural.GoodsAtOnce
open Active External External.Schedule HolderCoincidence ShareBack.Contract
open External.Schedule.Expense (Request names duty size unit othersDue)
open BurdenSeveral.Portions (holders)
open RecourseGoods (Review now)
open Dogma.Cession.Policy.Insurance.Batch (Perm)

private theorem stampsDistinct {xs : List Wire} (s : Trace.Admissible xs) :
    Many.Distinct (stamps xs) := by
  induction s with
  | nil => exact .nil
  | cons x xs _ before ih =>
    refine .cons ?_ ih
    intro m
    obtain ⟨u,k,e⟩ := List.mem_map.mp m
    have t := (Moment.before_iff ..).mpr (before u k).2
    rw [e,Moment.before_iff] at t
    omega

theorem strictFit {b} (d : Exact.Dated b) (s : Trace.Admissible (rows b.r)) : Fit b := by
  apply (check_iff _).mp
  change (Exact.header b && (Payout.rights b.r).all
    (fun k => safe (BurdenSeveral.Portions.due b.r k) (groupRows b.r (rows b.r) k))) = true
  exact (Bool.and_eq_true ..).mpr ⟨(Exact.header_iff _).mpr d,
    List.all_eq_true.mpr fun k _ => (safe_iff ..).mpr
      (.inr (stampsDistinct (Trace.ordered_subset s (atRight b.r k))))⟩



theorem strictPayment {b} (d : Exact.Dated b) (s : Trace.Admissible (rows b.r)) :
    (∀ ys, Within (rows b.r) ys → Paid b.r ys) ↔ Payout.Performance b.r := by
  have g := strictFit d s
  have e := congrArg (Option.map Payout.Answer.external) (old g s)
  have l : Payout.ledger b.r = some (book b.r (rows b.r)) := by
    cases u : Payout.ledger b.r <;>
      simp [inspect,(check_iff _).mpr g,Payout.run,u,answer] at e ⊢
    exact e.symm
  rw [←Payout.performance_iff,l,Option.some.injEq]
  constructor
  · intro all
    have t := (Exact.full_iff d _).mpr (all _ (original _))
    have c := Exact.conserved d (rows b.r)
    dsimp only at c
    apply (Payout.Ledger.mk.injEq ..).mpr
    exact ⟨rfl,t,show (book b.r (rows b.r)).byOthers = 0 by omega,
      show (book b.r (rows b.r)).unpaid = 0 by omega⟩
  intro k ys w
  exact (Exact.full_iff d ys).mp (by rw [← invariant g w,k]; rfl)

theorem strictFacts {v : Review} {t k es} (d : Exact.Dated ⟨v.r,t,k,es⟩)
    (s : Trace.Admissible (rows v.r)) :
    Facts (ofReview v t k es) ↔ RecourseGoods.Grounds v := by
  have p := strictPayment d s
  constructor
  · intro h
    have a := h.inside
    exact ⟨p.mp h.payment,a.kind,a.divisible,a.uniform,a.own,a.complete,
      a.dates,a.closed,a.ordered,a.separate,a.initial,a.general⟩
  intro a
  exact ⟨d,⟨a.goods,a.divisible,a.uniform,a.outlay,a.complete,a.dates,a.closed,
    a.ordered,a.separate,a.clean,a.ordinary⟩,p.mpr a.performance⟩

theorem prior {v : Review} {t k es} (d : Exact.Dated ⟨v.r,t,k,es⟩)
    (s : Trace.Admissible (rows v.r)) (p : Person) :
    recourse (ofReview v t k es) p = RecourseGoods.portion v p := by
  have eq (q) : recourse (ofReview v t k es) p = some q ↔
      RecourseGoods.portion v p = some q := by
    rw [recourse_iff,RecourseGoods.portion_iff,strictFacts d s]
    rfl
  cases a : recourse (ofReview v t k es) p with
  | some q => exact ((eq q).mp a).symm
  | none =>
    cases u : RecourseGoods.portion v p with
    | none => rfl
    | some q => rw [←(eq q).mpr u,a]



theorem priorBoundary {v : Review} {t k es} (d : Exact.Dated ⟨v.r,t,k,es⟩) (p q) :
    RecourseGoods.portion v p = some q ↔
      recourse (ofReview v t k es) p = some q ∧ Trace.Admissible (rows v.r) := by
  constructor
  · intro a
    have s : Trace.Admissible (rows v.r) :=
      ((RecourseGoods.portion_iff ..).mp a).1.performance.valid.2.2.2.2.2.1
    exact ⟨(prior d s p).trans a,s⟩
  rintro ⟨a,s⟩
  exact (prior d s p).symm.trans a

theorem priorBurden {v : Review} {t k es} (d : Exact.Dated ⟨v.r,t,k,es⟩)
    (s : Trace.Admissible (rows v.r)) (p q) :
    recourse (ofReview v t k es) p = some q ↔
      RecourseGoods.Burden.share v p = some q ∧
      (∃ n, (duty v.r).object = .thing n) ∧ wholeThing (group v.r.x.c) = false ∧
      v.fungible = .yes := by
  rw [prior d s,←and_assoc,←RecourseGoods.Burden.goods,RecourseGoods.portion_iff,
    RecourseGoods.Magnitude.characterize,RecourseGoods.Magnitude.share_iff]
  constructor
  · rintro ⟨⟨a,b,c⟩,m⟩
    exact ⟨⟨a,m⟩,b,c⟩
  rintro ⟨⟨a,m⟩,b,c⟩
  exact ⟨⟨a,b,c⟩,m⟩



theorem priorExact {i z} (a : run i = some z) :
    (Exact.read i.b = some ⟨z.ledger,none⟩ ↔ Exact.Stable i.r) ∧
    Exact.Shares.allocation i.b = none ∧ Exact.allocation i.b = none := by
  obtain ⟨h,rfl⟩ := (run_iff ..).mp a
  obtain ⟨n,thing⟩ := h.inside.kind
  change (duty i.b.r).object = .thing n at thing
  have no : ¬ ∃ m, (duty i.b.r).object = .money m := by simp [thing]
  have stop : Exact.Shares.allocation i.b = none := by
    cases e : Exact.Shares.allocation i.b with
    | none => rfl
    | some u => exact (no ((Exact.Shares.allocation_iff ..).mp e).1.2.2.1).elim
  refine ⟨?_,stop,?_⟩
  · constructor
    · intro g
      have ok : Exact.consistent i.b = true := ((ite_some_none_eq_some ..).mp g).1
      exact ((Exact.consistent_iff ..).mp ok).2
    intro st
    have ok := (Exact.consistent_iff _).mpr ⟨h.dated,st⟩
    have f : book i.b.r (rows i.b.r) = Payout.filled i.b.r := ledger h (original _)
    simp [Exact.read,ok,answer,f,Payout.settle,Payout.ready,thing,Foreign.money,Input.r]
  cases e : Exact.allocation i.b with
  | none => rfl
  | some u =>
    have b := ((Exact.Shares.strict ..).mp e).1
    rw [stop] at b
    contradiction



theorem atHolder {i : Input} (h : Facts i) {ys} (w : Within (rows i.r) ys)
    {k} (a : k ∈ holders i.r) :
    ∃ n, ticks i.r.x.c i.r.payer k = some n ∧
      Portion.amount (Payout.own i.r) allIn n (groupRows i.r ys k) = n := by
  have g := h.dated
  have funded (j) (m : j ∈ Payout.rights i.r) :
      taken i.r ys (Payout.own i.r) j = BurdenSeveral.Portions.due i.r j := by
    have p := h.payment _ w _ m
    have c : taken i.r ys (Payout.own i.r) j + taken i.r ys (foreignPart i.r) j +
        (BurdenSeveral.Portions.due i.r j - value allIn (groupRows i.r ys j)) = BurdenSeveral.Portions.due i.r j := conservation ..
    simpa only [p.2,Nat.sub_eq_zero_of_le p.1,Nat.add_zero] using c
  cases e : toAll i.r.x.c with
  | false =>
    have m : k ∈ Payout.rights i.r := by simpa [Payout.rights,e] using a
    exact ⟨_,g.amounts _ m,funded _ m⟩
  | true =>
    have m : i.r.holder ∈ Payout.rights i.r := by simp [Payout.rights,e]
    have t := (sameHolders i.r.x.c i.r.payer k i.r.holder e
      ((endpoints ..).mpr ⟨g.payer,a⟩) ((endpoints ..).mpr ⟨g.payer,g.holder⟩)).2
    have u : groupRows i.r ys k = groupRows i.r ys i.r.holder := by
      apply congrArg (fun f => ys.filter f)
      funext x
      simp [atRight,External.pool,e]
    rw [t,u]
    exact ⟨_,g.amounts _ m,funded _ m⟩

theorem uniquePayer {i j z u} (a : run i = some z) (b : run j = some u)
    (same : j.r.x.c = i.r.x.c) (w : Within (rows i.r) (rows j.r)) :
    i.r.payer = j.r.payer := by
  have h := ((run_iff ..).mp a).1
  have g := ((run_iff ..).mp b).1
  apply Classical.byContradiction
  intro ne
  have zero (k) (m : k ∈ Payout.rights i.r) : BurdenSeveral.Portions.due i.r k = 0 := by
    have member : k ∈ holders i.r := by
      unfold Payout.rights at m
      split at m
      · simp at m
        exact m.symm ▸ h.dated.holder
      exact m
    have ok : about i.r.x.c j.r.payer k = true := by
      rw [←same]
      exact (endpoints ..).mpr ⟨g.dated.payer,by
        change k ∈ (External.file j.r.x.c).group.holders.ids
        rw [same]; exact member⟩
    obtain ⟨n,t,x⟩ := atHolder h w member
    obtain ⟨l,s,y⟩ := atHolder g (original _) ((endpoints ..).mp
      (show about j.r.x.c j.r.payer k = true by rw [same]; exact ok)).2
    have cap := (samePayers i.r.x.c i.r.payer j.r.payer k h.dated.solidary
      ((endpoints ..).mpr ⟨h.dated.payer,member⟩) ok).2
    rw [same,←cap] at s
    obtain rfl := Option.some.inj (s.symm.trans t)
    have poolEq : groupRows j.r (rows j.r) k = groupRows i.r (rows j.r) k := by
      apply congrArg (fun f => (rows j.r).filter f)
      funext x
      simp [atRight,External.pool,same,show fromAll i.r.x.c = true from h.dated.solidary]
    rw [poolEq] at y
    have bound := Payout.twoPayers ne allIn l (groupRows i.r (rows j.r) k)
    unfold Payout.own at x y
    rw [x,y] at bound
    rw [Option.some.inj ((h.dated.amounts _ m).symm.trans t)]
    omega
  have pos : 0 < size i.r := Nat.mul_pos h.frame.2.2.2 h.dated.scale
  exact Nat.ne_of_gt pos (h.dated.total.symm.trans ((Payout.zeroSum ..).mpr zero))

def withRows (i : Input) (ws : List Wire) : Input := {i with b := relist i.b ws}

private theorem flip {xs ys : List Wire} (w : Perm xs ys) : Perm ys xs := by
  induction w with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap => exact .swap ..
  | trans _ _ a b => exact .trans b a

private theorem filters (xs : List Wire) (f g : Wire → Bool) :
    xs.filter f = xs.filter g ↔ ∀ x ∈ xs, f x = g x := by
  constructor
  · intro e x m
    exact Bool.eq_iff_iff.mpr (by
      have iff : x ∈ xs.filter f ↔ x ∈ xs.filter g := by rw [e]
      simpa [List.mem_filter,m] using iff)
  intro h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter,h x (.head _),ih (fun y m => h y (.tail _ m))]

private theorem closedAgain {i : Input} {ws} (p : Perm i.r.x.cash ws)
    (h : wires (now i.review).x = wires i.r.x) :
    wires (now (withRows i ws).review).x = wires (withRows i ws).r.x := by
  have merge (xs : List Wire) (f g : Wire → Bool) :
      (xs.filter f).filter g = xs.filter (fun x => f x && g x) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases e : f x <;> simp [List.filter,e,ih]
  simp only [wires,Trace.snapshot,merge,now,BurdenSeveral.termsAt,Input.review,filters] at h ⊢
  exact fun w m => h w ((p.mem _).mpr m)

private theorem carry {i : Input} {ws} (p : Perm i.r.x.cash ws)
    (w : Within (rows i.r) (rows (withRows i ws).r)) (h : Facts i) :
    Facts (withRows i ws) := by
  let j := withRows i ws
  have d := h.dated
  have a := h.inside
  have e : Perm (External.ids i.r.x) (External.ids j.r.x) :=
    idsPerm (b:=i.b) (ws:=ws) w
  have later : Perm (wires (now i.review).x) (wires (now j.review).x) := by
    rw [a.closed,closedAgain p a.closed]
    exact w.perm
  have ids : Perm (External.ids (now i.review).x) (External.ids (now j.review).x) :=
    (Perm.refl ((letters (now i.review).x).map (fun u : Mail.Packet => u.notice.uid))).append
      (later.map Item.uid)
  refine ⟨⟨d.time,d.known,fun k m => (causal w k).mp (d.links _ m),d.solidary,
    d.payer,d.holder,d.amounts,d.total,d.complete,d.scale,d.mail,
    (Many.distinct_iff _).mp (e.distinct.mp ((Many.distinct_iff _).mpr d.ids)),
    ?_,fun x m => d.receipts x ((w.perm.mem _).mpr m)⟩,
    ⟨a.kind,a.divisible,a.uniform,a.own,a.complete,a.dates,closedAgain p a.closed,a.ordered,
     ?_,a.initial,a.general⟩,?_⟩
  · change Dogma.Cession.Policy.Insurance.Batch.Ordered (stamps (rows j.r))
    rw [←w.same]
    exact d.ordered
  · intro x m t
    have f := a.separate _ m t
    exact ⟨fun b => f.1 ((ids.mem _).mpr b),f.2⟩
  intro ys v
  exact h.payment ys ⟨.trans w.perm v.perm,w.same.trans v.same⟩



theorem rerun {i : Input} {ws} (p : Perm i.r.x.cash ws)
    (w : Within (rows i.r) (rows (withRows i ws).r)) :
    run i = run (withRows i ws) := by
  let j := withRows i ws
  have e : Facts i ↔ Facts j := ⟨carry p w,fun h =>
    carry (i:=j) (ws:=i.r.x.cash) (flip p) ⟨flip w.perm,w.same.symm⟩ h⟩
  have f : Payout.filled i.r = Payout.filled j.r :=
    (Payout.Ledger.mk.injEq ..).mpr ⟨sameValue w.perm (Payout.own i.r),rfl,rfl,rfl⟩
  have eq (z) : run i = some z ↔ run j = some z := by
    rw [run_iff,run_iff,e,f]
    rfl
  change run i = run j
  cases b : run i with
  | some z => exact ((eq z).mp b).symm
  | none =>
    cases c : run j with
    | none => rfl
    | some z => rw [←(eq z).mpr c,b]




def inKindAccount (i : Input) (p : Person) : Option RecourseGoods.Line :=
  (recourse i p).bind fun q =>
    if i.r.internal.all (RecourseGoods.accepts i.review (duty i.r).object) then
      some ⟨(duty i.r).object,q,
        settle q.total (RecourseGoods.paid i.cut p i.r.internal * q.count)⟩
    else none

def outstanding (i : Input) (p : Person) :=
  (inKindAccount i p).bind fun l =>
    if 0 < l.account.openAmount then some (l.object,Ratio.mk l.account.openAmount l.share.count)
    else none

theorem account_iff (i p o q b) : inKindAccount i p = some ⟨o,q,b⟩ ↔
    Facts i ∧ p ∈ names i.r ∧ p ≠ i.r.payer ∧ o = (duty i.r).object ∧
    q.total = (duty i.r).face ∧ q.count = (names i.r).length ∧
    RecourseGoods.Returns i.review o ∧
    ∃ n, RecourseGoods.Tally i.cut p i.r.internal n ∧ Balances q.total (n*q.count) b := by
  simp only [inKindAccount,Option.bind_eq_some,recourse_iff,ite_some_none_eq_some,
    RecourseGoods.Line.mk.injEq,←RecourseGoods.tally_iff,←settle_iff]
  constructor
  · rintro ⟨q',⟨f,m,k,t,c⟩,u,rfl,rfl,rfl⟩
    exact ⟨f,m,k,rfl,t,c,(RecourseGoods.returns_iff ..).mp u,_,rfl,rfl⟩
  rintro ⟨f,m,k,rfl,t,c,h,n,rfl,rfl⟩
  exact ⟨q,⟨f,m,k,t,c⟩,(RecourseGoods.returns_iff ..).mpr h,rfl,rfl,rfl⟩

theorem outstanding_iff (i p o q) : outstanding i p = some (o,q) ↔
    Facts i ∧ p ∈ names i.r ∧ p ≠ i.r.payer ∧ o = (duty i.r).object ∧
    0 < q.total ∧ q.count = (names i.r).length ∧ RecourseGoods.Returns i.review o ∧
    ∃ n, RecourseGoods.Tally i.cut p i.r.internal n ∧
      q.total + n*q.count = (duty i.r).face := by
  simp only [outstanding,Option.bind_eq_some,ite_some_none_eq_some,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,v,b⟩,a,pos,rfl,rfl⟩
    obtain ⟨h,m,k,rfl,t,c,u,n,vn,f,g,l⟩ := (account_iff ..).mp a
    refine ⟨h,m,k,rfl,pos,c,u,n,vn,?_⟩
    change 0 < b.openAmount at pos
    change b.openAmount + n*v.count = _
    omega
  rintro ⟨h,m,k,rfl,pos,c,u,n,vn,f⟩
  have bal : Balances (duty i.r).face (n*q.count) ⟨n*q.count,q.total,0⟩ :=
    ⟨(Nat.add_comm ..).trans f,Nat.add_zero _,.inr rfl⟩
  exact ⟨⟨_,⟨(duty i.r).face,q.count⟩,⟨n*q.count,q.total,0⟩⟩,
    (account_iff ..).mpr ⟨h,m,k,rfl,rfl,c,u,n,vn,bal⟩,pos,rfl,
    BurdenSeveral.ratio rfl rfl⟩

theorem priorAccount {v : Review} {t k es} (d : Exact.Dated ⟨v.r,t,k,es⟩)
    (s : Trace.Admissible (rows v.r)) (p : Person) :
    inKindAccount (ofReview v t k es) p = RecourseGoods.account v .inKind p ∧
    outstanding (ofReview v t k es) p = RecourseGoods.claim v .inKind p := by
  have a : inKindAccount (ofReview v t k es) p = RecourseGoods.account v .inKind p := by
    have same : RecourseGoods.accepts (ofReview v t k es).review = RecourseGoods.accepts v := rfl
    rw [inKindAccount,prior d s,same]
    simp only [ofReview,Input.review,Input.r,RecourseGoods.portion,RecourseGoods.account,
      RecourseGoods.select,RecourseGoods.resolve,Option.bind,RecourseGoods.row,RecourseGoods.nominal,
      RecourseGoods.accepts,Expense.unit,Nat.mul_one]
    cases RecourseGoods.eligible v <;> by_cases m : p ∈ othersDue v.r <;> simp [m]
    all_goals split <;> simp
  exact ⟨a,by rw [outstanding,a]; rfl⟩

end Dogma.Plural.GoodsAtOnce
