import Dogma.StageMaturitySelection

set_option autoImplicit false
namespace Dogma.Exchange.Batch.StageMaturity
open ServiceStage
open StagePrices (Piece visible)




structure Episode where
  file : File
  side : Side
  willing : Bool
  offer : Item Piece
  reply : Item Refusal



structure Signal where
  debt : Key
  customer : Person
  units : Nat
  cause : Accident
  deriving Repr, DecidableEq

abbrev News := Option (Item Signal)

def fresh {α : Type} (f : File) (t : Moment) (u : Item α) :=
  (visible f.xs t).all fun x => x.uid != u.uid && x.time != u.time

def Separate {α : Type} (f : File) (t : Moment) (u : Item α) :=
  ∀ x ∈ visible f.xs t, x.uid ≠ u.uid ∧ x.time ≠ u.time

theorem fresh_iff {α : Type} (f t) (u : Item α) :
    fresh f t u = true ↔ Separate f t u := by simp [fresh,Separate,List.all_eq_true]

def refused (e : Episode) (t : Moment) :=
  let u := e.reply
  u.time.through t && fresh e.file t u &&
    decide (0 < e.offer.what.delivery.units ∧
      e.offer.what.delivery.units < (TierPrice.own e.file.a e.side).units) &&
    lead e.file e.side e.willing e.offer == some (TierPrice.route e.file.a e.side) &&
    response e.file u.time e.offer (some u) == some (.declined u.uid)

def Refused (e : Episode) (t : Moment) :=
  e.reply.time.through t = true ∧ Separate e.file t e.reply ∧
  0 < e.offer.what.delivery.units ∧
  e.offer.what.delivery.units < (TierPrice.own e.file.a e.side).units ∧
  First e.file e.side e.willing e.offer ∧
  Declined e.file e.reply.time e.offer (some e.reply) e.reply.uid

theorem refused_iff (e t) : refused e t = true ↔ Refused e t := by
  simp [refused,Refused,fresh_iff,lead_iff,declined_iff,and_assoc]

theorem atRefusal {e t} (h : refused e t = true) (s n) :
    court e.file e.reply.time (TierPrice.demand e.file.a s n) ≠ some .pass :=
  (refusalBarrier ((declined_iff ..).mpr ((refused_iff ..).mp h).2.2.2.2.2) s n).2

theorem namedAtRefusal {e t} (h : refused e t = true) (ids) :
    ask e.file e.reply.time ids ≠ some .pass := by
  obtain ⟨_,_,_,_,_,_,⟨w,hw,eq⟩,_⟩ := (refused_iff ..).mp h
  have zero : w.z = ⟨0,0⟩ := congrArg StagePrices.Sheet.z eq
  intro yes
  have pos := ownCover hw yes
  rw [zero] at pos
  exact Nat.not_lt_zero _ pos



def signal (e : Episode) (t : Moment) (v : Item Signal) :=
  let b := e.file.a.order.lot
  v.time.through t && e.reply.time.earlier v.time && e.reply.uid != v.uid &&
    fresh e.file t v && v.deal == b.deal && v.what.debt == b.key &&
    v.what.customer == b.creditor && v.what.units == b.units && apparent v.what.cause &&
    ((read e.file v.time).any fun w =>
      w.z.taken == 0 && w.rest.all fun r => v.time.earlier r.dates.supply)

def Whole (e : Episode) (t : Moment) (v : Item Signal) :=
  let b := e.file.a.order.lot
  v.time.through t = true ∧ e.reply.time.earlier v.time = true ∧ e.reply.uid ≠ v.uid ∧
  Separate e.file t v ∧ v.deal = b.deal ∧ v.what.debt = b.key ∧
  v.what.customer = b.creditor ∧ v.what.units = b.units ∧
  v.what.cause.uniqueEquipment = true ∧ v.what.cause.destroyed = true ∧
  v.what.cause.notReplaceableInTime = true ∧ v.what.cause.knownToCustomer = true ∧
  ∃ w, Facts e.file v.time w ∧ w.z.taken = 0 ∧
    ∀ r ∈ w.rest, v.time.earlier r.dates.supply = true

def warned (e : Episode) (t : Moment) (news : News) := news.any (signal e t)

theorem warned_iff (e t news) :
    warned e t news = true ↔ ∃ v, news = some v ∧ Whole e t v := by
  cases news with
  | none => simp [warned,Option.any]
  | some v =>
    cases eq : read e.file v.time <;>
      simp [warned,Option.any,signal,Whole,← read_iff,eq,fresh_iff,apparent_iff,
        List.all_eq_true,and_assoc]

theorem noBackdating (e : Episode) (news : News) :
    warned e e.reply.time news = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v,_,le,lt,_⟩ := (warned_iff ..).mp h
  rw [Moment.through_iff] at le
  rw [Moment.before_iff] at lt
  omega



theorem atWarning {e t v} (h : Whole e t v) (ids n) :
    ask e.file v.time ids ≠ some .pass ∧
    court e.file v.time (priceClaim e.file.a.order n) ≠ some .pass := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,hw,z,future⟩ := h
  exact ⟨beforeDates hw future ids,noGoods hw z n⟩




def later (w : View) (t : Moment) :=
  charge (fun r => moneyPast t r && !lotPast t r) w.rest (prepaid w)

theorem later_iff (w t n) : later w t = n ↔
    Charged (fun r => r.dates.money.earlier t = true ∧ r.dates.supply.earlier t ≠ true)
      w.rest (w.z.paid - TierPrice.total w.sheet.kept) n := by
  exact charge_iff (pick := fun r => moneyPast t r && !lotPast t r)
    (by intro r; simp [moneyPast,lotPast]) _ _ _

theorem splitPrice (a w t) (gate : Released a w .seller) :
    scheduled a w t = earned a w t + (moneyGap w t + later w t) := by
  rw [scheduled_split _ _ _ gate,moneyGap,later]
  apply congrArg (earned a w t + ·)
  generalize w.rest = rs
  generalize prepaid w = m
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [charge,charge,charge,ih]
    cases p : moneyPast t r <;> cases q : lotPast t r <;>
      simp [bothPast,p,q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]



def exposed (w : View) (t : Moment) (risk : Bool) :=
  moneyGap w t + if risk then later w t else 0

theorem priceBound {f : File} {w t} (h : Facts f t w)
    (cal : f.a.order.sequence = .calendar) (risk : Bool) :
    earned f.a w t + exposed w t risk ≤ scheduled f.a w t ∧
    scheduled f.a w t ≤ f.a.face - w.z.paid ∧
    (risk = true → earned f.a w t + exposed w t risk = scheduled f.a w t) := by
  have eq := splitPrice f.a w t (.inl (by simp [cal]))
  have le := (ceilings h 1).2.2.2
  cases risk <;> simp [exposed] <;> omega

theorem paidNoRoom {f : File} {w t} (h : Facts f t w) (paid : w.z.paid = f.a.face)
    (risk : Bool) (n : Nat) :
    exposed w t risk = 0 ∧ court f t (priceClaim f.a.order n) ≠ some .pass := by
  have sum := (sound h).price
  have gone : TierPrice.total (w.rest.map Row.price) ≤ prepaid w := by
    change TierPrice.total w.sheet.rest ≤ w.z.paid - TierPrice.total w.sheet.kept
    omega
  have gap : moneyGap w t = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_trans (charge_le ..) (Nat.le_of_eq (Nat.sub_eq_zero_of_le gone)))
  have fut : later w t = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_trans (charge_le ..) (Nat.le_of_eq (Nat.sub_eq_zero_of_le gone)))
  have lim := ceilings h 1
  simp only [exposed,gap,fut,ite_self,Nat.zero_add,Ne,seller h]
  exact ⟨trivial,by omega⟩





structure Report where
  forecastWhole : Bool
  allSupplyPast : Bool
  unpaidDue : Nat
  earnedDue : Nat
  pastGap : Nat
  futureAtRisk : Nat
  eligible : List Nat
  buyer : Answer
  seller : Answer
  deriving Repr, DecidableEq

def report (f : File) (w : View) (t : Moment) (risk : Bool) (ids : List Nat) (price : Nat) : Report :=
  ⟨risk,w.z.taken == 0 && w.rest.all (lotPast t),scheduled f.a w t,earned f.a w t,
   if released f.a w .seller then moneyGap w t else 0,
   if released f.a w .seller && risk then later w t else 0,collect f w t,
   decideIds f w t (goodsClaim f.a.order ids.length) ids,
   hearing f.a w t (priceClaim f.a.order price)⟩



def evaluate (e : Episode) (t : Moment) (news : News) (ids : List Nat) (price : Nat) :=
  if refused e t then
    (read e.file t).map fun w => report e.file w t (warned e t news) ids price
  else none

theorem evaluate_iff (e t news ids price y) :
    evaluate e t news ids price = some y ↔
    Refused e t ∧ ∃ w, Facts e.file t w ∧
      (y.forecastWhole = true ↔ ∃ v, news = some v ∧ Whole e t v) ∧
      (y.allSupplyPast = true ↔ w.z.taken = 0 ∧ ∀ r ∈ w.rest, r.dates.supply.earlier t = true) ∧
      y.unpaidDue = scheduled e.file.a w t ∧ y.earnedDue = earned e.file.a w t ∧
      y.pastGap = (if released e.file.a w .seller then moneyGap w t else 0) ∧
      y.futureAtRisk = (if released e.file.a w .seller && y.forecastWhole then later w t else 0) ∧
      y.eligible = collect e.file w t ∧
      Grounds e.file w t (goodsClaim e.file.a.order ids.length) ids y.buyer ∧
      hearing e.file.a w t (priceClaim e.file.a.order price) = y.seller := by
  cases a : refused e t with
  | false => simp [evaluate,← refused_iff,a]
  | true =>
    cases b : read e.file t with
    | none => simp [evaluate,a,← read_iff,b]
    | some w =>
      have h := (read_iff ..).mp b
      cases y
      simp only [evaluate,a,if_true,← refused_iff,← read_iff,b,Option.map,Option.some.injEq,
        exists_eq_left',true_and,← warned_iff,← decision_iff h,report,Report.mk.injEq]
      have past : (w.z.taken == 0 && w.rest.all (lotPast t)) = true ↔
          w.z.taken = 0 ∧ ∀ r ∈ w.rest, r.dates.supply.earlier t = true := by
        simp [List.all_eq_true,lotPast]
      simp only [← past,← Bool.eq_iff_iff]
      constructor <;> rintro ⟨rfl,rfl,rfl,rfl,rfl,g,rfl,rfl,rfl⟩ <;>
        exact ⟨rfl,rfl,rfl,rfl,rfl,g.symm,rfl,rfl,rfl⟩

theorem reportBound {e t news ids price y} (ok : evaluate e t news ids price = some y) :
    ∃ w, Facts e.file t w ∧
      y.earnedDue + (y.pastGap + y.futureAtRisk) ≤ y.unpaidDue ∧
      y.unpaidDue ≤ e.file.a.face - w.z.paid ∧
      (y.forecastWhole = true → y.earnedDue + (y.pastGap + y.futureAtRisk) = y.unpaidDue) := by
  obtain ⟨_,w,h,_,_,s,b,p,r,_⟩ := (evaluate_iff ..).mp ok
  refine ⟨w,h,?_⟩
  rw [s,b,p,r]
  have lim := (ceilings h 1).2.2.2
  cases g : released e.file.a w .seller with
  | false => simp [g,scheduled,earned]
  | true =>
    have eq := splitPrice e.file.a w t ((released_iff ..).mp g)
    cases y.forecastWhole <;> simp [g] <;> omega

theorem joint_iff (e t news ids price) :
    (∃ y, evaluate e t news ids price = some y ∧ y.forecastWhole = true ∧ y.buyer = .pass) ↔
    Refused e t ∧ (∃ v, news = some v ∧ Whole e t v) ∧
    ∃ w, Facts e.file t w ∧ permits e.file w t (goodsClaim e.file.a.order ids.length) ids := by
  cases a : refused e t <;> cases b : read e.file t <;>
    simp [evaluate,a,b,← refused_iff,← warned_iff,← read_iff,report]
  exact fun _ => decision_iff ((read_iff ..).mp b) _ _ .pass

theorem seller_iff (e t news ids price) :
    (∃ y, evaluate e t news ids price = some y ∧ y.seller = .pass) ↔
    Refused e t ∧ ∃ w, Facts e.file t w ∧
      (divisible e.file.a.order = true ∨ price = e.file.a.face) ∧
      0 < price ∧ price ≤ earned e.file.a w t := by
  cases a : refused e t <;> cases b : read e.file t <;>
    simp [evaluate,a,b,← refused_iff,← read_iff,report]
  simpa only [court,b,Option.map,Option.some.injEq] using seller ((read_iff ..).mp b) price

theorem noAcceleration (e t news ids price) :
    (evaluate e t news ids price).map (fun r => (r.allSupplyPast,r.unpaidDue,r.earnedDue,r.pastGap,r.eligible,r.buyer,r.seller)) =
    (evaluate e t none ids price).map (fun r => (r.allSupplyPast,r.unpaidDue,r.earnedDue,r.pastGap,r.eligible,r.buyer,r.seller)) := by
  cases a : refused e t <;> cases b : read e.file t <;> simp [evaluate,a,b,report]

end Dogma.Exchange.Batch.StageMaturity
