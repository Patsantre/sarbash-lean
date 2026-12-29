import Dogma.SurplusMoneyProof





set_option autoImplicit false

namespace Dogma.AmountQuality
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open CommonReading

structure Input where
  ss : Signatures
  s : Sheet
  u : Instruction
  f : Accepted.File
  t : Moment

def check (x : Input) :=
  Separate.measure x.ss x.f == .exact &&
  decide (0 < x.f.order.claim.units ∧ x.f.order.claim.units < x.f.goods.act.what.units) &&
  Accepted.entered (portion (Accepted.Back.roll x.f x.t)) x.t && !x.f.otherGround &&
  !Accepted.late x.f && PlaceRelease.place x.f == .yes && matched x.s x.f x.t

def Domain (x : Input) : Prop :=
  (Bound x.ss x.f ∧ Separate.minimum x.ss x.f = false) ∧
  0 < x.f.order.claim.units ∧ x.f.order.claim.units < x.f.goods.act.what.units ∧
  Accepted.Frame (portion (Accepted.Back.roll x.f x.t)) x.t ∧ x.f.otherGround = false ∧
  Accepted.late x.f = false ∧ PlaceRelease.place x.f = .yes ∧ Assigned x.s x.f x.t

theorem check_iff (x) : check x = true ↔ Domain x := by
  simp [check,Domain,Separate.exact_iff,Accepted.entered_iff,matched_iff,and_assoc]



theorem physical {x} (d : Domain x) :
    0 < surplus x.f ∧ surplus x.f + x.f.order.claim.units = x.f.goods.act.what.units ∧
    x.f.goods.received = true ∧ ¬Accepted.Proper x.f ∧
    (PlaceRelease.grade x.f = .no ↔ x.f.faulty = true) := by
  obtain ⟨_,_,lt,fr,_,l,k,_⟩ := d
  refine ⟨by unfold surplus; omega,by unfold surplus; omega,fr.2.2.1,
    fun g => (Nat.ne_of_gt lt) g.1.2.1,?_⟩
  simp [PlaceRelease.grade,l,k]

def policy (x : Input) (v : Version) := applies x.u x.f v.pact


def Covers (x : Input) (b : Bool) : Prop :=
  b = true ∧ x.u.clause.pact.deal = x.f.order.claim.deal ∧
  x.u.clause.pact.debt = x.f.order.claim.key ∧
  PlaceRelease.Pattern.mk false false x.f.faulty ∈ x.u.surplus

theorem scope_iff {x} (d : Domain x) (b e : Bool) :
    (applies x.u x.f b).scope.allows e = true ↔ (e = true ↔ Covers x b) := by
  obtain ⟨_,_,lt,_,_,time,site,_⟩ := d
  have small := Nat.not_lt.mpr (Nat.le_of_lt lt)
  cases b
  · cases e <;> simp [Covers,applies,Clause.policy,byPact,PlaceRelease.Pact.terms,Evidence.allows]
  · simp only [applies,Clause.policy,byPact,applicablePact,short,decide_eq_true_eq,
      if_neg small,PlaceRelease.Pact.terms,if_true,PlaceRelease.Pact.scope,site,time,
      Evidence.conclude_iff]
    have only (k : Bool) : k ∈ Evidence.yes.options ↔ k = true := by
      rw [Evidence.option_iff]; rfl
    simp only [only,exists_eq_left,Bool.not_true,Covers,true_and]
    rw [Bool.eq_iff_iff]
    simp [and_assoc,iff_comm]

def views (x : Input) : List Version :=
  if check x then
    x.u.clause.pact.existsForParties.options.bind fun b =>
      (applies x.u x.f b).scope.options.bind fun e =>
        x.f.decision.what.finalReceipt.options.bind fun r =>
          x.u.onAccount.options.map fun a => ⟨b,e,r,a⟩
  else []

def Possible (x : Input) (v : Version) : Prop :=
  Domain x ∧ x.u.clause.pact.existsForParties.allows v.pact = true ∧
  (v.scope = true ↔ Covers x v.pact) ∧
  x.f.decision.what.finalReceipt.allows v.receipt = true ∧
  x.u.onAccount.allows v.account = true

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
  next bad => simp [Possible,← check_iff,bad]

def aligned (x : Input) := (views x).filter fun v => v.receipt == v.account
def Same (x : Input) (v : Version) := Possible x v ∧ v.receipt = v.account

theorem aligned_iff (x v) : v ∈ aligned x ↔ Same x v := by
  simp only [aligned,Same,List.mem_filter,beq_iff_eq,views_iff]

def cash (x : Input) := ask (views x) (Separate.amount x.s x.u x.f x.t)
def record (x : Input) (w : Accepted.View) := Separate.recorded w x.s x.u x.f x.t
def remaining (x : Input) (w : Accepted.View) :=
  ask (aligned x) fun v => (record x w v).current.units

def run (x : Input) (w : Accepted.View) :=
  (aligned x).map fun v => (v,record x w v)

def money (a : Answer) := (a.current.tender.act.paidBoth,a.current.tender.paymentReleases)



def Text (x : Input) (w : Accepted.View) (v : Version) (a : Answer) :=
  Same x v ∧ a.scope = v.scope ∧
  (a.entitled = true ↔ Covers x v.pact) ∧
  (a.route = .value ↔ Authorized (policy x v) x.f v.scope) ∧
  Recorded w x.s (policy x v) x.f x.f.decision.time v.receipt v.scope a.initial ∧
  Recorded w x.s (policy x v) x.f x.t v.receipt v.scope a.current

theorem generated (x w v a) :
    (v,a) ∈ run x w ↔ Same x v ∧ record x w v = a := by
  simp only [run,List.mem_map,Prod.mk.injEq,aligned_iff]
  constructor
  · rintro ⟨_,h,rfl,k⟩
    exact ⟨h,k⟩
  · exact fun h => ⟨v,h.1,rfl,h.2⟩

theorem run_iff (x w v a) : (v,a) ∈ run x w ↔ Text x w v a := by
  rw [generated]
  have title (h : Same x v) : right (policy x v) v.scope = true ↔ Covers x v.pact := by
    have g := h.1.2.2.1
    simp only [right,Bool.and_eq_true,beq_iff_eq,g]
    exact ⟨And.right,fun k => ⟨by
      simp [policy,applies,Clause.policy,byPact,PlaceRelease.Pact.terms,k.1],k⟩⟩
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,rfl,title h,choice_iff ..,(recorded_iff ..).mp rfl,(recorded_iff ..).mp rfl⟩
  · rcases a with ⟨e,b,c,i,j⟩
    simp only [Text,← recorded_iff,← choice_iff]
    rintro ⟨h,rfl,hb,hc,rfl,rfl⟩
    have hb' := Bool.eq_iff_iff.mpr (hb.trans (title h).symm)
    have hc' : c = choice (policy x v) x.f v.scope := by
      cases c <;> cases u : choice (policy x v) x.f v.scope <;> simp_all
    rw [hb',hc']
    exact ⟨h,rfl⟩


theorem joint_iff (x w v a m) :
    ((v,a) ∈ run x w ∧ money a = m) ↔
    Text x w v a ∧ Separate.States x.s x.u x.f x.t v m := by
  rw [← run_iff,← Separate.amount_iff]
  apply and_congr_right
  intro h
  rw [← ((generated ..).mp h).2]
  change money (record x w v) = m ↔ some (money (record x w v)) = some m
  simp

theorem cash_iff (x m) : cash x = .one m ↔
    (∃ v, Possible x v) ∧ ∀ v, Possible x v → Separate.States x.s x.u x.f x.t v m := by
  simp only [cash,one,views_iff,Separate.amount_iff]

theorem remaining_iff (x w n) : remaining x w = .one n ↔
    (∃ v a, Text x w v a) ∧ ∀ v a, Text x w v a → a.current.units = some n := by
  simp only [remaining,one,aligned_iff,← run_iff,generated]
  constructor
  · rintro ⟨⟨v,g⟩,h⟩
    exact ⟨⟨v,_,g,rfl⟩,by rintro k _ ⟨m,rfl⟩; exact h k m⟩
  rintro ⟨⟨v,_,g,_⟩,h⟩
  exact ⟨⟨v,g⟩,fun k r => h k _ ⟨r,rfl⟩⟩

def Live (x : Input) :=
  Domain x ∧ x.u.clause.pact.existsForParties ≠ .conflict ∧
  x.f.decision.what.finalReceipt ≠ .conflict ∧ x.u.onAccount ≠ .conflict

def JointLive (x : Input) :=
  Domain x ∧ x.u.clause.pact.existsForParties ≠ .conflict ∧
  x.f.decision.what.finalReceipt.meet x.u.onAccount ≠ .conflict

theorem accepts {x} (d : Domain x) {b r a}
    (hb : x.u.clause.pact.existsForParties.allows b = true)
    (hr : x.f.decision.what.finalReceipt.allows r = true)
    (ha : x.u.onAccount.allows a = true) :
    ∃ e, Possible x ⟨b,e,r,a⟩ := by
  by_cases h : Covers x b
  · exact ⟨true,d,hb,iff_of_true rfl h,hr,ha⟩
  · exact ⟨false,d,hb,iff_of_false Bool.false_ne_true h,hr,ha⟩

private theorem consistent {e : Evidence} {z} (a : e.allows z = true) : e ≠ .conflict := by
  rintro rfl
  contradiction

theorem live_iff (x) : (∃ v, Possible x v) ↔ Live x := by
  constructor
  · rintro ⟨_,d,b,_,r,a⟩
    exact ⟨d,consistent b,consistent r,consistent a⟩
  · rintro ⟨d,h,k,l⟩
    obtain ⟨b,hb⟩ := PlaceRelease.possible _ h
    obtain ⟨r,hr⟩ := PlaceRelease.possible _ k
    obtain ⟨a,ha⟩ := PlaceRelease.possible _ l
    obtain ⟨e,p⟩ := accepts d hb hr ha
    exact ⟨_,p⟩

theorem together_iff (x) : (∃ v, Same x v) ↔ JointLive x := by
  constructor
  · rintro ⟨v,⟨d,b,_,r,a⟩,eq⟩
    rw [eq] at r
    exact ⟨d,consistent b,consistent ((Evidence.meet_iff ..).mpr ⟨r,a⟩)⟩
  · rintro ⟨d,h,k⟩
    obtain ⟨b,hb⟩ := PlaceRelease.possible _ h
    obtain ⟨r,hr⟩ := PlaceRelease.possible _ k
    obtain ⟨i,j⟩ := (Evidence.meet_iff ..).mp hr
    obtain ⟨e,p⟩ := accepts d hb i j
    exact ⟨_,p,rfl⟩

private theorem noMember {α : Type} (xs : List α) : xs = [] ↔ ¬∃ v, v ∈ xs := by
  cases xs with
  | nil => simp
  | cons a xs => exact iff_of_false (by simp) (fun h => h ⟨a,.head _⟩)

theorem cash_empty (x) : cash x = .empty ↔ ¬Live x := by
  simp only [cash,empty,noMember,views_iff,live_iff]

theorem remaining_empty (x w) : remaining x w = .empty ↔ ¬JointLive x := by
  simp only [remaining,empty,noMember,aligned_iff,together_iff]

theorem missing_iff (x w) : remaining x w = .missing ↔
    ∃ v a, Text x w v a ∧ a.current.units = none := by
  simp only [remaining,missing,Complete,aligned_iff,← run_iff,generated]
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact h fun v p m => k ⟨v,_,⟨p,rfl⟩,m⟩
  · rintro ⟨v,_,⟨h,rfl⟩,m⟩ k
    exact k v h m

theorem differs_iff (x w) : remaining x w = .differs ↔
    (∀ v, Same x v → (record x w v).current.units ≠ none) ∧
    ∃ v z, Same x v ∧ Same x z ∧
      (record x w v).current.units ≠ (record x w z).current.units := by
  simp only [remaining,differs,Complete,aligned_iff]
  exact and_congr_right fun _ =>
    ⟨fun ⟨v,h,z,k,m⟩ => ⟨v,z,h,k,m⟩,fun ⟨v,z,h,k,m⟩ => ⟨v,h,z,k,m⟩⟩



theorem sameMoney {x} (h : JointLive x) (w : Accepted.View) (m : Bool × Bool) :
    (∃ v, Possible x v ∧ Separate.States x.s x.u x.f x.t v m) ↔
      ∃ v a, (v,a) ∈ run x w ∧ money a = m := by
  constructor
  · obtain ⟨z,p,e⟩ := (together_iff _).mpr h
    rintro ⟨v,⟨d,b,g,_⟩,u⟩
    let y := Version.mk v.pact v.scope z.receipt z.account
    have k : Same x y := ⟨⟨d,b,g,p.2.2.2⟩,e⟩
    exact ⟨y,_,(joint_iff ..).mpr ⟨(run_iff ..).mp ((generated ..).mpr ⟨k,rfl⟩),u⟩⟩
  · rintro ⟨v,a,g⟩
    have r := (joint_iff ..).mp g
    exact ⟨v,r.1.1.1,r.2⟩

end Dogma.AmountQuality
