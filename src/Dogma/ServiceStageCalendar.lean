import Dogma.ServiceStageLedger

set_option autoImplicit false
namespace Dogma.Exchange.Batch.ServiceStage
open TierPrice (Table total)
variable {f : File} {t : Moment} {w : View}




def charge (pick : Row → Bool) : List Row → Nat → Nat
  | [], _ => 0
  | r::rs, m => (if pick r then r.price - m else 0) + charge pick rs (m-r.price)



inductive Charged (due : Row → Prop) : List Row → Nat → Nat → Prop
  | nil (m) : Charged due [] m 0
  | add {r : Row} {rs m q} {b : Account} : Balances r.price m b → due r →
      Charged due rs b.extra q → Charged due (r::rs) m (b.openAmount+q)
  | skip {r : Row} {rs m q} {b : Account} : Balances r.price m b → ¬due r →
      Charged due rs b.extra q → Charged due (r::rs) m q

theorem charge_iff {pick : Row → Bool} {due : Row → Prop}
    (crit : ∀ r, pick r = true ↔ due r) (rs m n) :
    charge pick rs m = n ↔ Charged due rs m n := by
  constructor
  · rintro rfl
    induction rs generalizing m with
    | nil => exact .nil _
    | cons r rs ih =>
      have bal := (settle_iff r.price m _).mp rfl
      rw [charge]
      split
      next h => exact .add bal ((crit r).mp h) (ih _)
      next h => rw [Nat.zero_add]; exact .skip bal (mt (crit r).mpr h) (ih _)
  · intro h
    induction h with
    | nil => rfl
    | add b d _ ih =>
      rw [← settle_iff] at b
      cases b
      rw [charge,if_pos ((crit _).mpr d)]
      simp only [settle] at *
      rw [ih]
    | skip b d _ ih =>
      rw [← settle_iff] at b
      cases b
      rw [charge,if_neg (mt (crit _).mp d),Nat.zero_add]
      exact ih

theorem charge_le (pick rs m) :
    charge pick rs m ≤ total (rs.map Row.price) - m := by
  induction rs generalizing m with
  | nil => simp [charge]
  | cons r rs ih =>
    have := ih (m-r.price)
    simp only [charge,List.map_cons,total]
    split <;> omega

theorem charge_full (pick rs m) (h : ∀ r ∈ rs, pick r = true) :
    charge pick rs m = total (rs.map Row.price) - m := by
  induction rs generalizing m with
  | nil => simp [charge,total]
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at h
    rw [charge,if_pos h.1,ih _ h.2,List.map_cons,total]
    omega

theorem charge_mono (p q : Row → Bool) (h : ∀ r, p r = true → q r = true) (rs m) :
    charge p rs m ≤ charge q rs m := by
  induction rs generalizing m with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [charge,charge]
    apply Nat.add_le_add _ (ih _)
    split
    next x => rw [if_pos (h _ x)]; exact Nat.le_refl _
    next => exact Nat.zero_le _

theorem charge_append (pick l r m) :
    charge pick (l ++ r) m = charge pick l m + charge pick r (m-total (l.map Row.price)) := by
  induction l generalizing m with
  | nil => simp [charge,total]
  | cons x xs ih =>
    change charge pick (x :: (xs ++ r)) m = _
    rw [charge,ih,charge,List.map_cons,total,Nat.sub_sub,Nat.add_assoc]

def moneyPast (t : Moment) (r : Row) := r.dates.money.earlier t
def lotPast (t : Moment) (r : Row) := r.dates.supply.earlier t

def Released (a : Table) (w : View) : Side → Prop
  | .seller => a.order.sequence ≠ .afterAll ∨ w.z.taken = a.qty
  | .buyer => a.order.sequence ≠ .advance ∨
      0 < w.z.paid ∧ (a.order.awaitWhole = false ∨ w.z.paid = a.face)

def released (a : Table) (w : View) : Side → Bool
  | .seller => a.order.sequence != .afterAll || w.z.taken == a.qty
  | .buyer => a.order.sequence != .advance ||
      (decide (0 < w.z.paid) && (!a.order.awaitWhole || w.z.paid == a.face))

theorem released_iff (a w s) : released a w s = true ↔ Released a w s := by
  cases s <;> simp [released,Released]

def value (w : View) := total w.sheet.kept
def balance (w : View) := value w - w.z.paid
def prepaid (w : View) := w.z.paid - value w


def scheduled (a : Table) (w : View) (t : Moment) :=
  if released a w .seller then charge (moneyPast t) (w.kept ++ w.rest) w.z.paid else 0


def earned (a : Table) (w : View) (t : Moment) :=
  if released a w .seller then charge (moneyPast t) w.kept w.z.paid else 0

def specific (a : Table) (w : View) (t : Moment) (i : Nat) :=
  if released a w .seller then
    charge (fun r => r.number == i && moneyPast t r) w.kept w.z.paid else 0

theorem earned_iff (a w t n) : earned a w t = n ↔
    (Released a w .seller ∧ Charged (fun r => r.dates.money.earlier t = true) w.kept w.z.paid n) ∨
    (¬Released a w .seller ∧ n = 0) := by
  have e := @charge_iff (moneyPast t) (fun r => r.dates.money.earlier t = true) (fun _ => Iff.rfl)
  cases k : released a w .seller <;> simp [earned,← released_iff,k,e,eq_comm (a:=n)]

theorem scheduled_iff (a w t n) : scheduled a w t = n ↔
    (Released a w .seller ∧ Charged (fun r => r.dates.money.earlier t = true)
      (w.kept ++ w.rest) w.z.paid n) ∨ (¬Released a w .seller ∧ n = 0) := by
  have e := @charge_iff (moneyPast t) (fun r => r.dates.money.earlier t = true) (fun _ => Iff.rfl)
  cases k : released a w .seller <;> simp [scheduled,← released_iff,k,e,eq_comm (a:=n)]

theorem specific_iff (a w t i n) (g : Released a w .seller) : specific a w t i = n ↔
    Charged (fun r => r.number = i ∧ r.dates.money.earlier t = true) w.kept w.z.paid n := by
  rw [specific,if_pos ((released_iff ..).mpr g)]
  exact charge_iff (by intro r; simp [moneyPast]) _ _ _

theorem scheduled_split (a w t) (g : Released a w .seller) :
    scheduled a w t = earned a w t + charge (moneyPast t) w.rest (prepaid w) := by
  rw [scheduled,earned,if_pos ((released_iff ..).mpr g),if_pos ((released_iff ..).mpr g),
    charge_append]
  rfl

theorem ceilings (h : Facts f t w) (i : Nat) :
    specific f.a w t i ≤ earned f.a w t ∧ earned f.a w t ≤ balance w ∧
    earned f.a w t ≤ scheduled f.a w t ∧ scheduled f.a w t ≤ f.a.face - w.z.paid := by
  by_cases g : Released f.a w .seller
  · have add := scheduled_split f.a w t g
    have pv := (sound h).price
    simp only [specific,earned,scheduled,if_pos ((released_iff ..).mpr g)] at add ⊢
    refine ⟨charge_mono _ _ (fun _ k => (Bool.and_eq_true _ _).mp k |>.2) _ _,
      charge_le ..,?_,?_⟩
    · exact Nat.le.intro add.symm
    · have c := charge_le (moneyPast t) (w.kept ++ w.rest) w.z.paid
      rw [List.map_append,StagePrices.totalAppend] at c
      rw [← pv]
      exact c
  · simp [specific,scheduled,earned,released_iff,g]



structure Bill where
  old : TierPrice.Statement
  calendarDebt : Option Bond
  earnedDebt : Option Bond
  deriving Repr, DecidableEq

def bill (a : Table) (w : View) (t : Moment) : Bill :=
  ⟨TierPrice.account (w.sheet.table a) w.z,TierPrice.pendingDebt a.order.cash (scheduled a w t),
    TierPrice.pendingDebt a.order.cash (earned a w t)⟩

theorem bill_iff (h : Facts f t w) (b : Bill) :
    bill f.a w t = b ↔ StagePrices.Accounted f.a w.sheet b.old ∧
    b.calendarDebt = TierPrice.pendingDebt f.a.order.cash (scheduled f.a w t) ∧
    b.earnedDebt = TierPrice.pendingDebt f.a.order.cash (earned f.a w t) := by
  cases b
  simp only [bill,Bill.mk.injEq,← StagePrices.account_iff (sound h)]
  simp [View.sheet,eq_comm]

def ready (a : Table) (w : View) (t : Moment) (x : Claim) :=
  match x.side with
  | .seller => decide (x.amount ≤ earned a w t)
  | .buyer => released a w .buyer && (w.rest.take x.amount).all (lotPast t)

def Timely (a : Table) (w : View) (t : Moment) (x : Claim) :=
  match x.side with
  | .seller => x.amount ≤ earned a w t
  | .buyer => Released a w .buyer ∧ ∀ r ∈ w.rest.take x.amount, r.dates.supply.earlier t = true

theorem ready_iff (a w t x) : ready a w t x = true ↔ Timely a w t x := by
  cases k : x.side <;> simp [ready,Timely,k,released_iff,List.all_eq_true,lotPast]



def hearing (a : Table) (w : View) (t : Moment) (x : Claim) : Answer :=
  if !allowedClaim a.order x then .wrongParty
  else if ¬(divisible a.order = true ∨ x.amount = (sued a.order x.side).units) ∨
      x.amount = 0 ∨ (sued a.order x.side).units - TierPrice.credited w.z x.side < x.amount
    then .amount
  else if !TierPrice.backed (w.sheet.table a) w.z x then .insufficient
  else if ready a w t x then .pass else .early

def court (f : File) (t : Moment) (x : Claim) := (read f t).map fun w => hearing f.a w t x

def Suit (a : Table) (w : View) (t : Moment) (x : Claim) :=
  TierPrice.addressed a x ∧ (divisible a.order = true ∨ x.amount = (sued a.order x.side).units) ∧
    TierPrice.Within a w.z x ∧
    StagePrices.Cover w.sheet x.side x.amount ∧ Timely a w t x

theorem hearing_iff (h : Facts f t w) (x) :
    hearing f.a w t x = .pass ↔ Suit f.a w t x := by
  have addr : allowedClaim f.a.order x = true ↔ TierPrice.addressed f.a x := by
    simp [allowedClaim,TierPrice.addressed,and_assoc]
  have amt : (x.amount = 0 ∨
      (sued f.a.order x.side).units - TierPrice.credited w.z x.side < x.amount) ↔
      ¬TierPrice.Within f.a w.z x := by unfold TierPrice.Within; omega
  by_cases scope : divisible f.a.order = true ∨ x.amount = (sued f.a.order x.side).units
  case neg => cases who : allowedClaim f.a.order x <;> simp [hearing,Suit,scope,who]
  by_cases k : TierPrice.Within f.a w.z x
  · have backed := StagePrices.backed_iff (sound h) x k.1
    change TierPrice.backed (w.sheet.table f.a) w.z x = true ↔ _ at backed
    cases who : allowedClaim f.a.order x <;> cases cov : TierPrice.backed (w.sheet.table f.a) w.z x <;>
      simp [hearing,Suit,scope,← addr,amt,k,← backed,who,cov,ready_iff]
  · cases who : allowedClaim f.a.order x <;> simp [hearing,Suit,scope,amt,k,who]

theorem court_iff (f t x) :
    court f t x = some .pass ↔ ∃ w, Facts f t w ∧ Suit f.a w t x := by
  cases e : read f t with
  | none => simp [court,← read_iff,e]
  | some w => simp [court,← read_iff,e,hearing_iff ((read_iff ..).mp e)]

theorem seller (h : Facts f t w) (n) :
    court f t (priceClaim f.a.order n) = some .pass ↔
      (divisible f.a.order = true ∨ n = f.a.face) ∧ 0 < n ∧ n ≤ earned f.a w t := by
  have e := (ceilings h 1).2.1
  have p := (sound h).price
  change _ ≤ total w.sheet.kept - w.z.paid at e
  simp only [court,(read_iff ..).mpr h,Option.map,Option.some.injEq,hearing_iff h]
  simp [Suit,TierPrice.addressed,priceClaim,sued,TierPrice.Within,TierPrice.credited,
    StagePrices.Cover,Timely,show w.sheet.z = w.z from rfl,show f.a.order.cash.units = f.a.face from rfl]
  omega

theorem buyer (h : Facts f t w) (n) :
    court f t (goodsClaim f.a.order n) = some .pass ↔
      (divisible f.a.order = true ∨ n = f.a.qty) ∧ 0 < n ∧ n ≤ w.sheet.rest.length ∧
      value w + total (w.sheet.rest.take n) ≤ w.z.paid ∧ Released f.a w .buyer ∧
      ∀ r ∈ w.rest.take n, r.dates.supply.earlier t = true := by
  have sz := StagePrices.quantities (sound h)
  change w.z.taken + w.sheet.rest.length = f.a.qty at sz
  simp only [court,(read_iff ..).mpr h,Option.map,Option.some.injEq,hearing_iff h]
  simp [Suit,TierPrice.addressed,goodsClaim,sued,TierPrice.Within,TierPrice.credited,
    StagePrices.Cover,Timely,show w.sheet.z = w.z from rfl,show f.a.order.lot.units = f.a.qty from rfl,value,and_assoc]
  intro _ _ bound _ _ _
  omega

def stageBalance (w : View) (i : Nat) :=
  charge (fun r => r.number == i) w.kept w.z.paid

def onStage (f : File) (t : Moment) (i n : Nat) :=
  (read f t).map fun w =>
    let ans := hearing f.a w t (priceClaim f.a.order n)
    if (ans == .pass || ans == .early) && decide (stageBalance w i < n) then Answer.insufficient
    else if ans == .pass && decide (specific f.a w t i < n) then Answer.early else ans

theorem stage_iff (h : Facts f t w) (i n) :
    onStage f t i n = some .pass ↔
      (divisible f.a.order = true ∨ n = f.a.face) ∧ 0 < n ∧ n ≤ specific f.a w t i := by
  have ok := seller h n
  rw [court,(read_iff ..).mpr h] at ok
  have bound := (ceilings h i).1
  have smaller : specific f.a w t i ≤ stageBalance w i := by
    unfold specific stageBalance
    split
    · exact charge_mono _ _ (fun _ k => ((Bool.and_eq_true _ _).mp k).1) _ _
    · exact Nat.zero_le _
  cases a : hearing f.a w t (priceClaim f.a.order n) <;>
    simp [onStage,(read_iff ..).mpr h,a] at ok ⊢
  · obtain ⟨sc,pos,_⟩ := ok
    simp [sc,pos]
    split <;> simp <;> omega
  case early => split <;> simp <;> exact fun scope pos => Nat.lt_of_le_of_lt bound (ok scope pos)
  all_goals exact fun scope pos => Nat.lt_of_le_of_lt bound (ok scope pos)

def Expired (f : File) (t : Moment) :=
  ∀ i, (f.dates i).money.earlier t = true ∧ (f.dates i).supply.earlier t = true

theorem elapsed (h : Facts f t w) (done : Expired f t) :
    (∀ r ∈ w.kept, moneyPast t r = true ∧ lotPast t r = true) ∧
    (∀ r ∈ w.rest, moneyPast t r = true ∧ lotPast t r = true) := by
  have aux {i ps l r} (a : Assigned f.dates (StagePrices.Retained f.xs t) i ps l r) :
      (∀ x ∈ l, moneyPast t x = true ∧ lotPast t x = true) ∧
      (∀ x ∈ r, moneyPast t x = true ∧ lotPast t x = true) := by
    induction a with
    | nil => simp
    | received _ _ ih =>
      rw [List.forall_mem_cons]
      exact ⟨⟨done _,ih.1⟩,ih.2⟩
    | missing _ _ ih =>
      rw [List.forall_mem_cons]
      exact ⟨ih.1,done _,ih.2⟩
  exact aux h.2.2.2.2.2

theorem oldFacts (h : Facts f t w) (old : ∀ i, f.a.order.lot.object ≠ .service i) :
    StagePrices.Facts f.a (.named f.ps f.xs) t w.sheet := by
  rw [← StagePrices.read_iff,← legacyRead f t old,(read_iff ..).mpr h]
  rfl

theorem legacyCourt (h : Facts f t w) (old : ∀ i, f.a.order.lot.object ≠ .service i)
    (done : Expired f t) (date : f.a.order.due.earlier t = true) (s n) :
    court f t (TierPrice.demand f.a s n) = some .pass ↔
      StagePrices.court f.a (.named f.ps f.xs) t (TierPrice.demand f.a s n) = some .pass := by
  have prev := oldFacts h old
  obtain ⟨l,r⟩ := elapsed h done
  cases s with
  | seller =>
    rw [TierPrice.demand,seller h,StagePrices.seller prev,earned,
      charge_full _ _ _ (fun x k => (l x k).1)]
    change _ ↔ _ ∧ _ ∧ mature f.a.order w.z t = true ∧ w.z.paid+n ≤ total (w.kept.map Row.price)
    have e : mature f.a.order w.z t = released f.a w .seller := by
      simp [mature,released,date,Table.qty]
    rw [e]
    cases released f.a w .seller <;> simp <;> omega
  | buyer =>
    have taken (xs : List Row) (all : ∀ x ∈ xs, lotPast t x = true) (m : Nat) :
        ∀ x ∈ xs.take m, x.dates.supply.earlier t = true := by
      induction xs generalizing m with
      | nil => simp
      | cons x xs ih =>
        cases m with
        | zero => simp
        | succ m =>
          rw [List.forall_mem_cons] at all
          simp only [List.take,List.forall_mem_cons]
          exact ⟨all.1,ih all.2 m⟩
    have e : input f.a.order .buyer w.sheet.z t = released f.a w .buyer := by
      simp [input,released,date,Table.face,View.sheet]
    rw [TierPrice.demand,buyer h,StagePrices.buyer prev,e,released_iff]
    simp only [taken _ (fun x k => (r x k).2) n, and_true, value,
      show w.sheet.z = w.z from rfl]
    simp [and_assoc,and_left_comm,and_comm]
    intro _ _ _ _ _; exact taken _ (fun x k => (r x k).2) n

theorem charge_eq (p q : Row → Bool) (xs m) (e : ∀ x ∈ xs, p x = q x) :
    charge p xs m = charge q xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at e
    rw [charge,charge,e.1,ih _ e.2]

theorem charge_zero (p : Row → Bool) (xs m) (e : ∀ x ∈ xs, p x = false) :
    charge p xs m = 0 := by
  induction xs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at e
    simp [charge,e.1,ih _ e.2]




theorem numbered_iff (h : Facts f t w) (i n) :
    onStage f t i n = some .pass ↔
      (divisible f.a.order = true ∨ n = f.a.face) ∧ 0 < n ∧
      StagePrices.Retained f.xs t i ∧ Released f.a w .seller ∧
      (f.dates i).money.earlier t = true ∧ n ≤ stageBalance w i := by
  have kept := h.2.2.2.2.2
  have gate (x : Row) (m : x ∈ w.kept) (eq : x.number = i) :
      StagePrices.Retained f.xs t i ∧ x.dates = f.dates i := eq ▸ kept.kept x m
  rw [stage_iff h]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro pos
  by_cases g : Released f.a w .seller
  · rw [specific,if_pos ((released_iff ..).mpr g)]
    by_cases k : StagePrices.Retained f.xs t i ∧ (f.dates i).money.earlier t = true
    · have e : ∀ x ∈ w.kept, (x.number == i && moneyPast t x) = (x.number == i) := by
        intro x m
        by_cases u : x.number = i
        · simp [moneyPast,(gate x m u).2,k.2,u]
        · simp [u]
      rw [charge_eq _ (fun r => r.number == i) _ _ e]
      simp [k.1,g,k.2,stageBalance]
    · have e : ∀ x ∈ w.kept, (x.number == i && moneyPast t x) = false := by
        intro x m
        by_cases u : x.number = i
        · obtain ⟨a,b⟩ := gate x m u
          have no := fun v => k ⟨a,v⟩
          simp [u,moneyPast,b]; cases tm : (f.dates i).money.earlier t
          · rfl
          · exact False.elim (no tm)
        · simp [u]
      rw [charge_zero _ _ _ e]
      exact iff_of_false (by omega) (fun q => k ⟨q.1,q.2.2.1⟩)
  · simp [specific,released_iff,g,Nat.ne_of_gt pos]

theorem afterReturn {xs : StagePrices.Tape} {id deal k : Nat} {stamp : Moment}
    (h : Facts f t w)
    (last : StagePrices.visible f.xs t = xs ++ [⟨id,deal,stamp,.returned k⟩]) (i n) :
    onStage f t i n = some .pass ↔
      (divisible f.a.order = true ∨ n = f.a.face) ∧ 0 < n ∧
      (∃ e, (StagePrices.Live e xs ∧ e.uid ≠ k) ∧ i ∈ e.what.ids) ∧
      Released f.a w .seller ∧ (f.dates i).money.earlier t = true ∧ n ≤ stageBalance w i := by
  simp only [numbered_iff h,StagePrices.Retained,last,liveAfterReturn]

end Dogma.Exchange.Batch.ServiceStage
