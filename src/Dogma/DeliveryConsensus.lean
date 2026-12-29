import Dogma.AmountQualityBridge
set_option autoImplicit false

namespace Dogma.DeliveryConsensus
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open AmountQuality (Input money ByReceipt)
open CommonReading





def check (x : Input) : Bool :=
  let f := x.f
  decide (0 < f.order.claim.units) &&
  ((decide (f.order.claim.units < f.goods.act.what.units) &&
     Separate.measure x.ss f == .exact) ||
   (f.order.claim.units == f.goods.act.what.units && PlaceRelease.grade f == .no)) &&
  (PlaceRelease.place f == .no || PlaceRelease.place f == .yes) &&
  Accepted.entered (portion (Accepted.Back.roll f x.t)) x.t &&
  !f.otherGround && matched x.s f x.t

def Domain (x : Input) : Prop :=
  0 < x.f.order.claim.units ∧
  ((x.f.order.claim.units < x.f.goods.act.what.units ∧
    Bound x.ss x.f ∧ Separate.minimum x.ss x.f = false) ∨
   (x.f.order.claim.units = x.f.goods.act.what.units ∧ PlaceRelease.Deviation x.f)) ∧
  (PlaceRelease.WrongPlace x.f ∨
    Standard.Allowed .alternative x.f.order.atPlace x.f.goods.place) ∧
  Accepted.Frame (portion (Accepted.Back.roll x.f x.t)) x.t ∧
  x.f.otherGround = false ∧ Assigned x.s x.f x.t

theorem check_iff (x) : check x = true ↔ Domain x := by
  simp [check,Domain,Separate.exact_iff,PlaceRelease.grade_no_iff,PlaceRelease.place_no_iff,
    PlaceRelease.place_yes_iff,Accepted.entered_iff,matched_iff,and_assoc]

theorem supplied {x} (h : Domain x) : x.f.order.claim.units ≤ x.f.goods.act.what.units :=
  h.2.1.elim (fun k => Nat.le_of_lt k.1) (fun k => Nat.le_of_eq k.1)

theorem physical {x} (d : Domain x) :
    Qualifies x.f.order.claim x.f.goods.act ∧ x.f.goods.received = true ∧
    surplus x.f + x.f.order.claim.units = x.f.goods.act.what.units ∧
    ¬Accepted.Proper x.f := by
  have fr := d.2.2.2.1
  refine ⟨?_,fr.2.2.1,Nat.sub_add_cancel (supplied d),?_⟩
  · rw [← direct_iff]
    have direct := (direct_iff ..).mpr fr.1
    exact direct
  · rcases d.2.1 with h|h
    · exact fun a => Nat.ne_of_gt h.1 a.1.2.1
    · intro a
      rcases h.2 with (t|q)|p
      · have k := a.1.2.2.1
        rw [Moment.before_iff] at t
        omega
      · exact Bool.false_ne_true (a.2.2.symm.trans q)
      · exact p.2 a.1.2.2.2



def instruction (x : Input) : Instruction :=
  {x.u with surplus := if x.f.order.claim.units < x.f.goods.act.what.units then x.u.surplus
     else x.u.clause.pact.patterns}

def terms (x : Input) (b : Bool) := applies (instruction x) x.f b

def Covers (x : Input) (b : Bool) : Prop :=
  b = true ∧ x.u.clause.pact.deal = x.f.order.claim.deal ∧
  x.u.clause.pact.debt = x.f.order.claim.key ∧
  PlaceRelease.Pattern.mk (PlaceRelease.place x.f == .no) (Accepted.late x.f) x.f.faulty ∈
    (if x.f.order.claim.units < x.f.goods.act.what.units then x.u.surplus
      else x.u.clause.pact.patterns)

theorem scope_iff {x} (d : Domain x) (b e : Bool) :
    (terms x b).scope.allows e = true ↔ (e = true ↔ Covers x b) := by
  have n := Nat.not_lt.mpr (supplied d)
  have k (a : Bool) :
      a ∈ (PlaceRelease.place x.f).options ↔ a = !(PlaceRelease.place x.f == .no) := by
    rw [Evidence.option_iff]
    rcases d.2.2.1 with w|p
    · rw [(PlaceRelease.place_no_iff ..).mpr w]; cases a <;> decide
    · rw [(PlaceRelease.place_yes_iff ..).mpr p]; cases a <;> decide
  cases b
  · cases e <;> simp [terms,applies,Clause.policy,byPact,PlaceRelease.Pact.terms,
      Covers,Evidence.allows]
  · simp only [terms,applies,Clause.policy,byPact,applicablePact,short,decide_eq_true_eq,
      if_neg n,PlaceRelease.Pact.terms,if_true,PlaceRelease.Pact.scope,Evidence.conclude_iff,
      k,exists_eq_left,Bool.not_not,Covers,true_and]
    rw [Bool.eq_iff_iff]
    by_cases h : x.f.order.claim.units < x.f.goods.act.what.units <;>
      simp [instruction,h,and_assoc,iff_comm]

def pact (x : Input) := x.u.clause.pact.existsForParties
def receipt (x : Input) := x.f.decision.what.finalReceipt
def shared (x : Input) := (receipt x).meet x.u.onAccount


def views (x : Input) : List Version :=
  if check x then
    (pact x).options.bind fun b =>
      (terms x b).scope.options.bind fun e =>
        (receipt x).options.bind fun r => x.u.onAccount.options.map fun a => ⟨b,e,r,a⟩
  else []

def Possible (x : Input) (v : Version) :=
  Domain x ∧ (pact x).allows v.pact = true ∧ (v.scope = true ↔ Covers x v.pact) ∧
  (receipt x).allows v.receipt = true ∧ x.u.onAccount.allows v.account = true

theorem views_iff (x v) : v ∈ views x ↔ Possible x v := by
  unfold views
  split
  · next ok =>
    have d := (check_iff _).mp ok
    simp only [Joint.collect,List.mem_map,Evidence.option_iff,scope_iff d,Possible,d,true_and]
    constructor
    · rintro ⟨_,hb,_,he,_,hr,_,ha,rfl⟩
      exact ⟨hb,he,hr,ha⟩
    · rintro ⟨hb,he,hr,ha⟩
      exact ⟨_,hb,_,he,_,hr,_,ha,rfl⟩
  · next bad => simp [Possible,← check_iff,bad]

def aligned (x : Input) := (views x).filter fun v => v.receipt == v.account
def Same (x : Input) (v : Version) := Possible x v ∧ v.receipt = v.account

theorem aligned_iff (x v) : v ∈ aligned x ↔ Same x v := by
  simp only [aligned,Same,List.mem_filter,beq_iff_eq,views_iff]

def cash (x : Input) :=
  ask (views x) (Separate.amount x.s (instruction x) x.f x.t)

def record (x : Input) (w : Accepted.View) :=
  Separate.recorded w x.s (instruction x) x.f x.t

def run (x : Input) (w : Accepted.View) :=
  (aligned x).map fun v => (v,record x w v)

def remaining (x : Input) (w : Accepted.View) :=
  ask (run x w) (fun z => z.2.current.units)

theorem generated (x w v a) :
    (v,a) ∈ run x w ↔ Same x v ∧ record x w v = a := by
  simp only [run,List.mem_map,Prod.mk.injEq,aligned_iff]
  constructor
  · rintro ⟨_,h,rfl,k⟩
    exact ⟨h,k⟩
  · exact fun h => ⟨v,h.1,rfl,h.2⟩

def Instead (x : Input) (b : Bool) :=
  Covers x b ∧ Elected x.u.clause.mode x.f ∧
  Full x.s x.f (x.u.clause.payUntil.time x.f x.t)

theorem entitled_iff {x v} (p : Possible x v) :
    right (terms x v.pact) v.scope = true ↔ Covers x v.pact := by
  rw [right,Bool.and_eq_true,beq_iff_eq,p.2.2.1]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [h.1]
  rfl

theorem route_iff {x v} (p : Possible x v) :
    choice (terms x v.pact) x.f v.scope = .value ↔
    Covers x v.pact ∧ Elected x.u.clause.mode x.f := by
  rw [← entitled_iff p,choice_iff,Authorized,right,Bool.and_eq_true,beq_iff_eq,and_assoc]
  rfl

theorem payment_iff {x v} (p : Possible x v) :
    (Authorized (terms x v.pact) x.f v.scope ∧
      Full x.s x.f ((terms x v.pact).payUntil.time x.f x.t)) ↔ Instead x v.pact := by
  rw [← choice_iff,route_iff p,and_assoc]
  rfl



def Law (x : Input) (w : Accepted.View) (v : Version) (a : Answer) :=
  Same x v ∧ a.scope = v.scope ∧
  (a.entitled = true ↔ Covers x v.pact) ∧
  (a.route = .value ↔ Covers x v.pact ∧ Elected x.u.clause.mode x.f) ∧
  Recorded w x.s (terms x v.pact) x.f x.f.decision.time v.receipt v.scope a.initial ∧
  Recorded w x.s (terms x v.pact) x.f x.t v.receipt v.scope a.current

theorem run_iff (x w v a) : (v,a) ∈ run x w ↔ Law x w v a := by
  rw [generated,Law]
  apply and_congr_right
  intro s
  rw [← recorded_iff,← recorded_iff,← route_iff s.1,← entitled_iff s.1]
  constructor
  · rintro rfl
    exact ⟨rfl,Iff.rfl,Iff.rfl,rfl,rfl⟩
  · rcases a with ⟨e,i,c,j,k⟩
    dsimp only
    rintro ⟨rfl,hi,hc,rfl,rfl⟩
    have g : c = choice (terms x v.pact) x.f v.scope := by
      cases c <;> cases q : choice (terms x v.pact) x.f v.scope <;> simp [q] at hc ⊢
    rw [Bool.eq_iff_iff.mpr hi,g]
    rfl

def Amounts (x : Input) (v : Version) (m : Bool × Bool) :=
  (m.1 = true ↔ BothPaid x.s x.f x.t) ∧ (m.2 = true ↔ Instead x v.pact)

theorem amount_iff {x v} (h : Possible x v) (m : Bool × Bool) :
    Separate.amount x.s (instruction x) x.f x.t v = some m ↔ Amounts x v m := by
  rw [Separate.amount_iff]
  exact and_congr Iff.rfl (iff_congr Iff.rfl (payment_iff h))

theorem joint_iff (x w v a m) :
    ((v,a) ∈ run x w ∧ money a = m) ↔ Law x w v a ∧ Amounts x v m := by
  rw [← run_iff]
  apply and_congr_right
  intro h
  obtain ⟨p,rfl⟩ := (generated ..).mp h
  rw [← amount_iff p.1]
  exact Option.some.injEq .. |>.symm |> Eq.to_iff

theorem cash_iff (x m) : cash x = .one m ↔
    (∃ v, Possible x v) ∧ ∀ v, Possible x v → Amounts x v m := by
  simp only [cash,one,views_iff]
  exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun h => amount_iff h m)

end Dogma.DeliveryConsensus
