import Dogma.DeliveryConsensusAgreement
set_option autoImplicit false

namespace Dogma.DeliveryConsensus
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open AmountQuality (Input money ByReceipt)
open CommonReading

open AmountQuality (resolve)

theorem instruction_more {x : Input} (more : x.f.order.claim.units < x.f.goods.act.what.units) :
    instruction x = x.u := by simp [instruction,more]

private theorem askMap {α β γ : Type} [DecidableEq γ] (xs : List α) (f : α → β)
    (g : β → Option γ) :
    ask (xs.map f) g = ask xs (fun a => g (f a)) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have eq (h : β → Bool) : (ys.map f).all h = ys.all (fun a => h (f a)) := by
      rw [Bool.eq_iff_iff]
      simp [List.all_eq_true]
    simp only [List.map_cons,ask,eq]



theorem unchanged {x} (d : AmountQuality.Domain x) (w : Accepted.View) :
    views x = AmountQuality.views x ∧ cash x = AmountQuality.cash x ∧
    run x w = AmountQuality.run x w ∧ remaining x w = AmountQuality.remaining x w := by
  have ok := (AmountQuality.check_iff _).mpr d
  obtain ⟨bound,pos,more,fr,k,_,site,j⟩ := d
  have g : Domain x := ⟨pos,.inl ⟨more,bound⟩,.inr ((PlaceRelease.place_yes_iff ..).mp site),
    fr,k,j⟩
  have v : views x = AmountQuality.views x := by
    simp only [views,AmountQuality.views,(check_iff ..).mpr g,ok,if_true,terms,instruction_more more]
    rfl
  have a : aligned x = AmountQuality.aligned x := by rw [aligned,v]; rfl
  have rec : record x w = AmountQuality.record x w := by rw [record,instruction_more more]; rfl
  refine ⟨v,?_,?_,?_⟩
  · rw [cash,v,instruction_more more]; rfl
  · rw [run,a,rec]; rfl
  · rw [remaining,run,a,rec,askMap]; rfl



def replay (x : Input) (w : Accepted.View) (v : Version) :=
  Quantity.run x.ss w x.s (resolve x v).u (resolve x v).f x.t

private theorem fixedReceipt (x : Input) (v : Version) (r : Bool) :
    (resolve x v).f.decision.what.finalReceipt.allows r = true ↔ r = v.receipt := by
  change (Evidence.ofOption (some v.receipt)).allows r = true ↔ _
  cases v.receipt <;> cases r <;> decide

theorem replay_iff {x : Input} (more : x.f.order.claim.units < x.f.goods.act.what.units)
    (wrong : PlaceRelease.WrongPlace x.f) (w v a) :
    (v,a) ∈ run x w ↔ Possible x v ∧ (v.pact,a) ∈ replay x w v := by
  rw [generated,Same,and_assoc]
  apply and_congr_right
  intro p
  let y := resolve x v
  let t := applies y.u y.f v.pact
  have eq : terms x v.pact = t := by rw [terms,instruction_more more]; rfl
  have sc (e : Bool) : t.scope.allows e = true ↔ e = v.scope := by
    rw [← eq,scope_iff p.1,← p.2.2.1,← Bool.eq_iff_iff]
  have cover : t.scope ≠ .conflict := by
    have h := (sc _).mpr rfl
    intro off
    rw [off] at h
    contradiction
  have taken : Taken y.u.onAccount y.f ↔ v.receipt = v.account := by
    simp only [Taken,y,resolve]
    cases v.receipt <;> cases v.account <;> decide
  have bad : PlaceRelease.Deviation y.f := .inr wrong
  have old : ¬New x.ss w x.s y.u y.f x.t v.pact a := by
    intro m
    have impossible := (additional m).2.1
    rw [(PlaceRelease.grade_no_iff ..).mpr bad] at impossible
    contradiction
  have rec : record x w v = make w x.s t y.f x.t v.receipt v.scope := by
    rw [record,instruction_more more]; rfl
  rw [replay,Quantity.run_iff,or_iff_left old,Extra.extra_iff _ _ _ (resolve x v).f _ _ _ more,
    and_iff_right (show (resolve x v).u.clause.pact.existsForParties.allows v.pact = true from p.2.1),
    ← Extra.allow_iff,Extra.generated,rec]
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨pos,_,_,fr,o,ass⟩ := p.1
    exact ⟨⟨pos,more,fr,o,bad,ass,cover,taken.mpr k⟩,_,_,(fixedReceipt ..).mpr rfl,
      (sc _).mpr rfl,rfl⟩
  · rintro ⟨ok,r,e,hr,he,h⟩
    rw [(fixedReceipt ..).mp hr,(sc _).mp he] at h
    exact ⟨taken.mp ok.2.2.2.2.2.2.2,h⟩



theorem even_iff {x} (d : Domain x) (eq : x.f.order.claim.units = x.f.goods.act.what.units)
    (w b) (pb : (pact x).allows b = true) (a) :
    (∃ v : Version, v.pact = b ∧ (v,a) ∈ run x w) ↔
      a ∈ (Later.review w x.s (terms x b) x.f x.t).cases ∧
      x.u.onAccount.allows a.current.tender.act.finalReceipt = true := by
  rw [generated_iff]
  constructor
  · rintro ⟨v,rfl,m⟩
    obtain ⟨⟨p,k⟩,rfl⟩ := (generated ..).mp m
    have hs := (scope_iff d _ _).mpr p.2.2.1
    have nc {u : Evidence} {z} (h : u.allows z = true) : u ≠ .conflict := by
      rintro rfl
      contradiction
    have bad := (d.2.1.resolve_left (fun g => Nat.ne_of_lt g.1 eq)).2
    obtain ⟨_,_,_,fr,o,j⟩ := d
    exact ⟨⟨⟨⟨fr,Nat.le_of_eq eq.symm⟩,o,.inr bad,j,nc hs,nc p.2.2.2.1⟩,
      _,_,p.2.2.2.1,hs,rfl⟩,show x.u.onAccount.allows v.receipt = true by
        rw [k]; exact p.2.2.2.2⟩
  · rintro ⟨⟨_,r,e,hr,he,rfl⟩,ha⟩
    exact ⟨⟨b,e,r,r⟩,rfl,(generated ..).mpr
      ⟨⟨⟨d,pb,(scope_iff d b e).mp he,hr,ha⟩,rfl⟩,rfl⟩⟩



theorem place_iff {x} (d : Domain x) (fr : Accepted.Frame x.f x.t)
    (w b) (pb : (pact x).allows b = true) (openAccount : x.u.onAccount = .unknown)
    (s : JointAnswer.Terms) (charges : x.s = two s) (rule : terms x b = standard s) (z) :
    (∃ v : Version, ∃ a, v.pact = b ∧ (v,a) ∈ run x w ∧ a.initial.tender = z) ↔
      z ∈ (PlaceRelease.review w (some s) x.f x.t).joint.cases := by
  have j : SpecifiedAt s x.f x.t := (assignedTwo ..).mp (charges ▸ d.2.2.2.2.2)
  rw [← project_iff w s x.f x.t z fr j,← charges,← rule]
  have link (a : Answer) := even_iff d fr.2.1.symm w b pb a
  constructor
  · rintro ⟨v,a,h,k,rfl⟩
    exact ⟨a,((link a).mp ⟨v,h,k⟩).1,rfl⟩
  · rintro ⟨a,g,rfl⟩
    obtain ⟨v,h,k⟩ := (link a).mpr ⟨g,by rw [openAccount]; rfl⟩
    exact ⟨v,a,h,k,rfl⟩




structure Row where
  version : Version
  quotation : Answer
  acceptance : Answer
  quality : Answer
  deriving Repr, DecidableEq

structure Report where
  order : Quality.Order
  goods : Quality.Event
  faulty : Bool
  inspection : Quality.Report
  extra : Nat
  decision : Item Accepted.Decision
  asOf : Moment
  supported : Bool
  lines : List Line
  payments : List (Version × (Bool × Bool))
  commonCash : Verdict (Bool × Bool)
  cases : List Row
  quotation : Verdict Nat
  acceptance : Verdict Nat
  quality : Verdict Nat
  deriving Repr, DecidableEq

def report (x : Input) : Report :=
  ⟨x.f.order,x.f.goods,x.f.faulty,Quality.inspect .alternative x.f.order x.f.goods,
    surplus x.f,x.f.decision,x.t,check x,if check x then statement x.s x.f x.t else [],
    (views x).map (fun v => (v,money (record x .quotation v))),cash x,
    (aligned x).map (fun v => ⟨v,record x .quotation v,record x .acceptance v,
        record x .qualitySurvives v⟩),
    remaining x .quotation,remaining x .acceptance,remaining x .qualitySurvives⟩

theorem payments_iff (x v m) : (v,m) ∈ (report x).payments ↔ Possible x v ∧ Amounts x v m := by
  simp only [report,List.mem_map,Prod.mk.injEq,views_iff]
  constructor
  · rintro ⟨_,p,rfl,rfl⟩
    exact ⟨p,(amount_iff p _).mp rfl⟩
  · rintro ⟨p,h⟩
    exact ⟨_,p,rfl,Option.some.inj ((amount_iff p m).mpr h)⟩

theorem report_iff (x v q a k) :
    Row.mk v q a k ∈ (report x).cases ↔
      Law x .quotation v q ∧ Law x .acceptance v a ∧ Law x .qualitySurvives v k ∧
      (v,money q) ∈ (report x).payments ∧ money q = money a ∧ money a = money k := by
  simp only [report,List.mem_map,Row.mk.injEq,aligned_iff,← run_iff,generated,
    Prod.mk.injEq,views_iff]
  constructor
  · rintro ⟨_,p,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨p,rfl⟩,⟨p,rfl⟩,⟨p,rfl⟩,⟨_,p.1,rfl,rfl⟩,rfl,rfl⟩
  · rintro ⟨⟨h,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,_⟩
    exact ⟨_,h,rfl,rfl,rfl,rfl⟩

theorem inspection_iff (x) :
    ((report x).inspection.partiesObject = true ↔ Qualifies x.f.order.claim x.f.goods.act) ∧
    ((report x).inspection.quantity = true ↔ x.f.goods.act.what.units = x.f.order.claim.units) ∧
    ((report x).inspection.place = .no ↔ PlaceRelease.WrongPlace x.f) ∧
    ((report x).inspection.place = .unknown ↔ x.f.order.atPlace = []) ∧
    ((report x).inspection.place = .conflict ↔ x.f.order.atPlace ≠ [] ∧
      ¬∃ n, Standard.Allowed .alternative x.f.order.atPlace n) ∧
    (report x).faulty = x.f.faulty ∧ (report x).inspection.receipt = x.f.goods.received :=
  ⟨direct_iff ..,beq_iff_eq _ _,PlaceRelease.place_no_iff _,PlaceRelease.place_unknown_iff _,
    PlaceRelease.place_conflict_iff _,rfl,rfl⟩

theorem lines_iff (x l) : l ∈ (report x).lines ↔
    Domain x ∧ l.bill ∈ x.s.bills ∧
    Balances l.bill.face (receivedOn x.s x.f x.f.decision.time l.bill) l.initial ∧
    l.added = Accepted.total (later x.s x.f x.t l.bill) ∧
    Balances l.bill.face (receivedOn x.s x.f x.t l.bill) l.current := by
  by_cases h : Domain x <;> simp [report,check_iff,h,statement_iff]



theorem partialPayment {x l} (m : l ∈ (report x).lines) (p : 0 < l.current.openAmount) :
    ¬MayReplace x ∧ (MoneyLive x → cash x = .one (false,false)) := by
  obtain ⟨d,h,_,_,bal⟩ := (lines_iff ..).mp m
  have shortfall : ¬ Full x.s x.f x.t := by
    intro g
    have paid := g.2 _ h
    rw [← settle_iff] at bal
    rw [← bal,(exhausted_iff ..).mpr paid] at p
    contradiction
  have no (b : Bool) : ¬Instead x b := by
    rintro ⟨_,_,full⟩
    have cut : x.f.decision.time.through x.t = true := d.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    cases eq : x.u.clause.payUntil <;> rw [eq] at full
    · exact shortfall (carried _ _ _ cut full)
    · exact shortfall full
  refine ⟨fun g => no _ g.2,fun ok => (cash_iff ..).mpr
    ⟨(moneyLive_iff ..).mpr ok,fun v _ => ?_⟩⟩
  exact ⟨iff_of_false Bool.false_ne_true (fun g => shortfall g.2.2),
    iff_of_false Bool.false_ne_true (no v.pact)⟩

end Dogma.DeliveryConsensus
