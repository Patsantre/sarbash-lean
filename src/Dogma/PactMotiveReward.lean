import Dogma.PactMotiveOutcome




set_option autoImplicit false
namespace Dogma.PactMotive
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)




structure Reward where
  deed : Key
  principal : Key
  payment : Item Delivery
  deriving Repr, DecidableEq

def External (w : Writing) (p : Plan) (t : Moment) (x : Reward) : Prop :=
  let e := x.payment
  x.deed = (basis w).deed ∧ x.principal = p.price.key ∧
  e.what.forKey ≠ x.deed ∧ e.what.forKey ≠ p.price.key ∧ e.what.forKey ≠ p.goods.key ∧
  e.what.giver ≠ p.price.creditor ∧ e.what.giver ≠ (basis w).third ∧
  e.what.recipient = (basis w).third ∧ e.what.object = .money p.currency ∧
  0 < e.what.units ∧ e.time.through t = true ∧
  ∀ v ∈ p.delivered :: p.paid, e.uid ≠ v.uid ∧ e.time ≠ v.time


def outside (w : Writing) (p : Plan) (t : Moment) (x : Option Reward) :=
  x.filter fun r =>
    let e := r.payment
    r.deed == (basis w).deed && r.principal == p.price.key &&
    e.what.forKey != r.deed && e.what.forKey != p.price.key && e.what.forKey != p.goods.key &&
    e.what.giver != p.price.creditor && e.what.giver != (basis w).third &&
    e.what.recipient == (basis w).third && e.what.object == .money p.currency &&
    decide (0 < e.what.units) && e.time.through t &&
    (p.delivered :: p.paid).all fun v => e.uid != v.uid && e.time != v.time

theorem outside_iff (w p t x u) :
    outside w p t x = some u ↔ x = some u ∧ External w p t u := by
  cases x with
  | none => simp [outside,Option.filter]
  | some v =>
    by_cases eq : v = u
    · subst v
      simp [outside,Option.filter,External,List.all_eq_true,and_assoc]
    · simp [outside,Option.filter,eq]



def Share (w : Writing) (p : Plan) (x : Fee) (n : Nat) : Prop :=
    x.betweenK = p.price.creditor ∧ x.betweenD = p.price.debtor ∧
      ((x.promised = 0 ∧ n = 0) ∨
       (0 < x.promised ∧
        ((n = 0 ∧ (x.recipient = none ∨ x.recipient = some p.price.creditor)) ∨
         (n = x.promised ∧ (x.recipient = none ∨ x.recipient = some (basis w).third)))))

theorem side_iff (w p t) (h : Signed w p t) (x : Fee) (n : Nat) :
    n ∈ extra (instrument w) x ↔ Share w p x n := by
  unfold Share
  obtain ⟨_,a,_,_,_,_,_,_,d,k,s,_⟩ := h
  have diff : distinct p.price.debtor p.price.creditor (basis w).third = true := by
    simp [distinct,d,k,s]
  by_cases u : x.betweenK = p.price.creditor
  · by_cases v : x.betweenD = p.price.debtor
    · by_cases z : x.promised = 0
      · simp [extra,instrument,a,diff,u,v,z]
      have pos := Nat.pos_of_ne_zero z
      cases r : x.recipient with
      | none => simp [extra,instrument,a,diff,u,v,z,pos,r]
      | some q =>
        by_cases e : q = (basis w).third
        · simp [extra,instrument,a,diff,u,v,z,pos,r,e,Ne.symm k]
        by_cases f : q = p.price.creditor <;> simp [extra,instrument,a,diff,u,v,z,pos,r,e,f,k]
    · simp [extra,instrument,a,v]
  · simp [extra,instrument,a,u]

structure Report where
  term : Charge
  side : Option (List Nat)
  reward : Option Reward
  outcome : Bool × Receipts.View
  deriving Repr, DecidableEq



def examine (w : Writing) (p : Plan) (t : Moment) (x : Option Reward := none) :=
  (creditor w p t).map fun z => Report.mk (charge w) (fee w) (outside w p t x) z

theorem examine_iff (w p t x c a e b z) :
    examine w p t x = some ⟨c,a,e,(b,z)⟩ ↔
      Ready w p t ∧ Written w p c ∧ fee w = a ∧ outside w p t x = e ∧
        Outcome w p t b z := by
  simp only [examine, Option.map_eq_some', Report.mk.injEq]
  constructor
  · rintro ⟨_,hz,hc,ha,he,rfl⟩
    obtain ⟨ok,res⟩ := (creditor_iff ..).mp hz
    exact ⟨ok,(charge_iff _ _ _ ok.1 _).mp hc,ha,he,res⟩
  · rintro ⟨ok,hc,ha,he,res⟩
    exact ⟨_,(creditor_iff ..).mpr ⟨ok,res⟩,(charge_iff _ _ _ ok.1 _).mpr hc,ha,he,rfl⟩

theorem reportSide_iff (w p t x i) (h : examine w p t x = some i) (n : Nat) :
    (∃ ys, i.side = some ys ∧ n ∈ ys) ↔ ∃ f, w.side = some f ∧ Share w p f n := by
  obtain ⟨c,a,e,b,z⟩ := i
  obtain ⟨ok,_,ha,_,_⟩ := (examine_iff ..).mp h
  subst a
  cases s : w.side <;> simp [fee,s,side_iff w p t ok.1]

theorem reports_iff (w p t x c) :
    (∃ a, examine w p t x = some a ∧ a.term = c) ↔ Ready w p t ∧ Written w p c := by
  constructor
  · rintro ⟨⟨c',a,e,b,z⟩,h,rfl⟩
    have g := (examine_iff ..).mp h
    exact ⟨g.1,g.2.1⟩
  · rintro ⟨ok,hc⟩
    obtain ⟨b,z,h⟩ := (ready_iff ..).mpr ok
    exact ⟨⟨c,fee w,outside w p t x,b,z⟩,
      (examine_iff ..).mpr ⟨ok,hc,rfl,rfl,((creditor_iff ..).mp h).2⟩,rfl⟩



theorem reward_iff (w p t x c u) :
    (∃ a, examine w p t x = some a ∧ a.term = c ∧ a.reward = some u) ↔
      Ready w p t ∧ Written w p c ∧ x = some u ∧ External w p t u := by
  constructor
  · rintro ⟨⟨c',a,e,b,z⟩,h,rfl,he⟩
    obtain ⟨ok,hc,_,eq,_⟩ := (examine_iff ..).mp h
    exact ⟨ok,hc,(outside_iff ..).mp (eq.trans he)⟩
  · rintro ⟨ok,hc,hx,ext⟩
    obtain ⟨b,z,h⟩ := (ready_iff ..).mpr ok
    exact ⟨⟨c,fee w,some u,b,z⟩,
      (examine_iff ..).mpr ⟨ok,hc,rfl,(outside_iff ..).mpr ⟨hx,ext⟩,
        ((creditor_iff ..).mp h).2⟩,rfl,rfl⟩

theorem asCreditor (w p t x) : (examine w p t x).map Report.outcome = creditor w p t := by
  unfold examine
  cases creditor w p t <;> rfl

theorem motiveOnly (w : Writing) (p t x) (m : Motive) :
    examine {w with motive := m} p t x = examine w p t x := rfl



theorem common (w p t x y n a) (h : basis w = w.giver.terms) :
    (examine {w with motive := .request} p t x).map Report.outcome =
    (examine {withFee w n with motive := .family, side := a} p t y).map Report.outcome := by
  rw [asCreditor,asCreditor,motives (withFee w n),sameCreditor _ _ _ _ h]
  rfl



theorem commonClaim_iff (w : Writing) (p t x y c r) :
    (∃ i j, examine {w with motive := .request} p t x = some i ∧
      examine {w with motive := .family} p t y = some j ∧
      i.term = c ∧ j.term = c ∧ i.outcome = j.outcome ∧ i.outcome.2.request = some r) ↔
    Ready w p t ∧ Written w p c ∧ OwesUnder w p t r := by
  simp only [motiveOnly]
  constructor
  · rintro ⟨⟨c',a,e,b,z⟩,_,h,_,rfl,_,_,d⟩
    obtain ⟨ok,hc,_,_,res⟩ := (examine_iff ..).mp h
    exact ⟨ok,hc,(res.2.2 r).mp d⟩
  · rintro ⟨ok,hc,owes⟩
    obtain ⟨b,z,h,d⟩ := (claim_iff ..).mpr ⟨ok,owes⟩
    have res := ((creditor_iff ..).mp h).2
    exact ⟨⟨c,fee w,outside w p t x,b,z⟩,⟨c,fee w,outside w p t y,b,z⟩,
      (examine_iff ..).mpr ⟨ok,hc,rfl,rfl,res⟩,
      (examine_iff ..).mpr ⟨ok,hc,rfl,rfl,res⟩,rfl,rfl,rfl,d⟩

end Dogma.PactMotive
