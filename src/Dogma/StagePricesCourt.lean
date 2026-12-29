import Dogma.StagePricesRights

set_option autoImplicit false
namespace Dogma.Exchange.Batch.StagePrices
open TierPrice (Table cost total Statement Bound)

variable {a : Table} {b : History} {t : Moment} {y : Sheet}



def Cover (y : Sheet) (s : Side) (n : Nat) :=
  match s with
  | .seller => y.z.paid + n ≤ total y.kept
  | .buyer => n ≤ y.rest.length ∧ total y.kept + total (y.rest.take n) ≤ y.z.paid

theorem coverage_iff (h : Sound a y) (s n) :
    TierPrice.Coverage (y.table a) y.z s n ↔ Cover y s n := by
  have sz := quantities h
  cases s with
  | seller =>
    simp only [Cover,TierPrice.Coverage,← (TierPrice.cut _ _).1,keptCost h]
  | buyer =>
    simp only [Cover,TierPrice.Coverage,← (TierPrice.cut _ _).1,faceCost h,
      show (y.table a).qty = a.qty from rfl]
    omega

theorem backed_iff (h : Sound a y) (x : Claim) (p : 0 < x.amount) :
    TierPrice.backed (y.table a) y.z x = true ↔ Cover y x.side x.amount := by
  cases s : x.side with
  | seller =>
    simp only [TierPrice.backed,s,TierPrice.account,settle,Cover,decide_eq_true_eq,keptCost h]
    omega
  | buyer =>
    rw [← coverage_iff h]
    simp only [TierPrice.backed,s,TierPrice.account,decide_eq_true_eq,TierPrice.Coverage,
      ← (TierPrice.cut _ _).1,show (y.table a).qty = (y.table a).prices.length from h.length.symm,
      ← TierPrice.bought_iff]
    omega

def Suit (a : Table) (y : Sheet) (t : Moment) (x : Claim) :=
  (divisible a.order = true ∨ x.amount = (sued a.order x.side).units) ∧
  TierPrice.addressed a x ∧ 0 < x.amount ∧ input a.order x.side y.z t = true ∧
  Cover y x.side x.amount



def trial (a : Table) (y : Sheet) (t : Moment) (x : Claim) : Option Answer :=
  if divisible a.order || x.amount == (sued a.order x.side).units
  then some (TierPrice.hearing (y.table a) y.z t x) else none

def Judgment (a : Table) (y : Sheet) (t : Moment) (x : Claim) : Option Answer → Prop
  | none => divisible a.order ≠ true ∧ x.amount ≠ (sued a.order x.side).units
  | some w => (divisible a.order = true ∨ x.amount = (sued a.order x.side).units) ∧
      TierPrice.Grounds (y.table a) y.z t x w

theorem judgment_iff (h : Sound a y) (t x w) :
    trial a y t x = w ↔ Judgment a y t x w := by
  have casesOf (u : Answer) : TierPrice.hearing (y.table a) y.z t x = u ↔
      TierPrice.Grounds (y.table a) y.z t x u := by
    have addr : TierPrice.addressed (y.table a) x ↔
        allowedClaim (y.table a).order x = true := by
      simp [TierPrice.addressed,allowedClaim,and_assoc]
    have amt : (x.amount = 0 ∨
        (sued (y.table a).order x.side).units - TierPrice.credited y.z x.side < x.amount) ↔
        ¬TierPrice.Within (y.table a) y.z x := by unfold TierPrice.Within; omega
    by_cases fit : TierPrice.Within (y.table a) y.z x
    · have paid := (backed_iff h x fit.1).trans (coverage_iff h _ _).symm
      cases who : allowedClaim (y.table a).order x <;>
        cases due : input (y.table a).order x.side y.z t <;>
        cases cover : TierPrice.backed (y.table a) y.z x <;> cases u <;>
        simp [TierPrice.hearing,TierPrice.Grounds,addr,amt,fit,← paid,who,due,cover]
    · cases who : allowedClaim (y.table a).order x <;> cases u <;>
        simp [TierPrice.hearing,TierPrice.Grounds,addr,amt,fit,who]
  cases w <;> simp [trial,Judgment,casesOf,not_or]

theorem trial_iff (h : Sound a y) (t x) :
    trial a y t x = some .pass ↔ Suit a y t x := by
  have extra : Cover y x.side x.amount →
      TierPrice.credited y.z x.side + x.amount ≤ (sued a.order x.side).units := by
    cases x.side with
    | seller =>
      change y.z.paid + x.amount ≤ total y.kept → y.z.paid + x.amount ≤ a.face
      have := h.price
      omega
    | buyer =>
      change _ → y.z.taken + x.amount ≤ a.qty
      intro c
      have := quantities h
      have size := c.1
      omega
  simp only [judgment_iff h,Judgment,TierPrice.Grounds,coverage_iff h]
  constructor
  · rintro ⟨scope,who,amt,d,c⟩
    exact ⟨scope,who,amt.1,d,c⟩
  · rintro ⟨scope,who,pos,d,c⟩
    exact ⟨scope,who,⟨pos,extra c⟩,d,c⟩

def court (a : Table) (b : History) (t : Moment) (x : Claim) :=
  (read a b t).bind fun y => trial a y t x

theorem court_iff (a b t x) :
    court a b t x = some .pass ↔ ∃ y, Facts a b t y ∧ Suit a y t x := by
  cases e : read a b t with
  | none => simp [court,← read_iff,e]
  | some y => simp [court,← read_iff,e,trial_iff (facts_sound ((read_iff ..).mp e))]

theorem seller (f : Facts a b t y) (n) :
    court a b t (priceClaim a.order n) = some .pass ↔
      (divisible a.order = true ∨ n = a.face) ∧ 0 < n ∧
      mature a.order y.z t = true ∧ y.z.paid+n ≤ total y.kept := by
  rw [court_iff]
  simp [← read_iff,(read_iff ..).mpr f,Suit,priceClaim,TierPrice.addressed,sued,input,Cover,
    Table.face]

theorem buyer (f : Facts a b t y) (n) :
    court a b t (goodsClaim a.order n) = some .pass ↔
      (divisible a.order = true ∨ n = a.qty) ∧ 0 < n ∧
      input a.order .buyer y.z t = true ∧ n ≤ y.rest.length ∧
      total y.kept + total (y.rest.take n) ≤ y.z.paid := by
  rw [court_iff]
  simp [← read_iff,(read_iff ..).mpr f,Suit,goodsClaim,TierPrice.addressed,sued,Cover,Table.qty]

theorem opposite (a b t m n) :
    ¬(court a b t (priceClaim a.order m) = some .pass ∧
      court a b t (goodsClaim a.order n) = some .pass) := by
  rintro ⟨p,q⟩
  obtain ⟨y,f,_⟩ := (court_iff ..).mp p
  obtain ⟨_,pos,_,pay⟩ := (seller f m).mp p
  obtain ⟨_,_,_,_,work⟩ := (buyer f n).mp q
  omega

theorem beforeReceipt (f : Facts a b t y) (s n)
    (zero : (if s = Side.seller then y.z.taken else y.z.paid) = 0) :
    court a b t (TierPrice.demand a s n) ≠ some .pass := by
  have h := facts_sound f
  intro yes
  cases s with
  | seller =>
    obtain ⟨_,pos,_,le⟩ := (seller f n).mp yes
    simp only [if_true] at zero
    rw [← keptCost h,zero,TierPrice.cost_zero] at le
    omega
  | buyer =>
    obtain ⟨_,pos,_,le,pay⟩ := (buyer f n).mp yes
    change y.z.paid = 0 at zero
    have size : y.z.taken+n ≤ (y.kept ++ y.rest).length := by
      rw [List.length_append,h.count]; omega
    have gt := TierPrice.strictCost _ h.positive 0 _ (by omega) size
    rw [TierPrice.cost_zero] at gt
    rw [← faceCost h] at pay
    change 0 < cost (y.table a).prices (y.z.taken+n) at gt
    omega

theorem wholePrice (f : Facts a b t y) (full : y.z.taken = a.qty) (n) :
    court a b t (priceClaim a.order n) = some .pass ↔
      (divisible a.order = true ∨ n = a.face) ∧ 0 < n ∧
      a.order.due.earlier t = true ∧ y.z.paid+n ≤ a.face := by
  have h := facts_sound f
  have empty : y.rest = [] := List.length_eq_zero.mp (by have := quantities h; omega)
  have val := h.price
  simp [empty,total] at val
  rw [seller f,ready_iff,val]
  simp [full,Table.qty]

theorem wholeWork (f : Facts a b t y) (full : y.z.paid = a.face) (n) :
    court a b t (goodsClaim a.order n) = some .pass ↔
      (divisible a.order = true ∨ n = a.qty) ∧ 0 < n ∧
      a.order.due.earlier t = true ∧ y.z.taken+n ≤ a.qty := by
  have h := facts_sound f
  have price := h.price
  have size := quantities h
  have part := (TierPrice.cut y.rest n).2
  rw [(TierPrice.cut _ _).1] at part
  have enough : total y.kept + total (y.rest.take n) ≤ y.z.paid := by omega
  have ok : input a.order .buyer y.z t = a.order.due.earlier t := by
    simp [input,full,h.pricePos,show a.order.cash.units = a.face from rfl]
  rw [buyer f,ok]
  simp only [enough,and_true,show n ≤ y.rest.length ↔ y.z.taken+n ≤ a.qty by omega]

structure Review where
  statement : Statement
  moneyRoom : Nat
  suspend : Option Bound
  abandon : Option Bound
  status : Option Answer
  deriving Repr, DecidableEq

def Review.test (w : Review) (r : Remedy) (n : Nat) :=
  (match r with | .suspend => w.suspend | .abandon => w.abandon).map (fun (d : Bound) => d.test n)

def evaluate (a : Table) (b : History) (t : Moment) (actor : Side) (v : Reading) (x : Claim) :=
  (read a b t).map fun y => Review.mk
    (TierPrice.account (y.table a) y.z) (room a y)
    (bound a t y actor v .suspend) (bound a t y actor v .abandon) (trial a y t x)

def Measure (a : Table) (y : Sheet) (t : Moment) (actor : Side) (v : Reading)
    (r : Remedy) : Option Bound → Prop
  | none => ¬Scope a y actor
  | some k => Scope a y actor ∧
      TierPrice.limit (TierPrice.basis (y.table a) y.z t) v r (cap a.order.rules r) = k

theorem measure_iff (a y t actor v r k) :
    bound a t y actor v r = k ↔ Measure a y t actor v r k := by
  cases k <;> cases g : inScope a y actor <;>
    simp [bound_eq,Measure,← scope_iff,g]

theorem evaluate_iff (a b t actor v x w) :
    evaluate a b t actor v x = some w ↔
    ∃ y, Facts a b t y ∧ Accounted a y w.statement ∧
      (y.z.paid + w.moneyRoom ≤ a.face ∧ total y.kept + w.moneyRoom ≤ a.face ∧
        (y.z.paid + w.moneyRoom = a.face ∨ total y.kept + w.moneyRoom = a.face)) ∧
      Measure a y t actor v .suspend w.suspend ∧ Measure a y t actor v .abandon w.abandon ∧
      Judgment a y t x w.status := by
  cases e : read a b t with
  | none => simp [evaluate,← read_iff,e]
  | some y =>
    have h := facts_sound ((read_iff ..).mp e)
    cases w
    simp [evaluate,← read_iff,e,← account_iff h,← room_iff h,← judgment_iff h,← measure_iff]


theorem joint_iff (a b t actor v x r n s k) :
    (∃ w, evaluate a b t actor v x = some w ∧ w.statement = s ∧ w.moneyRoom = k ∧
      w.status = some .pass ∧ w.test r n = some .allowed) ↔
    ∃ y, Facts a b t y ∧ Accounted a y s ∧
      (y.z.paid + k ≤ a.face ∧ total y.kept + k ≤ a.face ∧
        (y.z.paid + k = a.face ∨ total y.kept + k = a.face)) ∧
      Suit a y t x ∧ Right a y t actor v r n := by
  cases e : read a b t with
  | none => simp [evaluate,← read_iff,e]
  | some y =>
    have h := facts_sound ((read_iff ..).mp e)
    cases r <;> cases g : inScope a y actor <;>
      simp [evaluate,← read_iff,e,Review.test,account_iff h,room_iff h,trial_iff h,
        Right,← scope_iff,bound_eq,g,(TierPrice.bounds_iff ..).1]



def proposal (x : Item Piece) : Item Act := ⟨x.uid,x.deal,x.time,.handed x.what⟩

def lead (a : Table) (ps : List Instalments.Piece) (xs : Tape) (s : Side)
    (risk : Bool) (x : Item Piece) :=
  let e := entry x
  if risk && (visible xs x.time == [proposal x]) &&
      (read a (.named ps xs) x.time == some (sequential a ⟨0,0⟩)) &&
      (TierPrice.own a s).direct e && offerable a.order [] e &&
      (!a.order.cash.direct e || Instalments.mustTake (cashPolicy a ps) a.order.cash e) &&
      withinDay a.order [e] x.time && decide (e.what.units ≤ (TierPrice.own a s).units)
  then some (TierPrice.route a s) else none

def Initiative (a : Table) (ps : List Instalments.Piece) (xs : Tape) (s : Side)
    (risk : Bool) (x : Item Piece) :=
  let e := entry x
  risk = true ∧ visible xs x.time = [proposal x] ∧
    Facts a (.named ps xs) x.time (sequential a ⟨0,0⟩) ∧
    Qualifies (TierPrice.own a s) e ∧ offerable a.order [] e = true ∧
    (Qualifies a.order.cash e → Instalments.Due (cashPolicy a ps) a.order.cash e) ∧
    Daily a.order [e] x.time ∧ e.what.units ≤ (TierPrice.own a s).units

theorem lead_iff (a ps xs s risk x q) :
    lead a ps xs s risk x = some q ↔
      Initiative a ps xs s risk x ∧ TierPrice.route a s = q := by
  unfold lead
  dsimp only
  cases h : a.order.cash.direct (entry x) <;>
    simp [Initiative,← direct_iff,← Instalments.must_iff,h,and_assoc,read_iff,calendar_iff]

theorem reversal {ps xs s risk x}
    (start : lead a ps xs s risk x = some .reversed) (n : Nat) :
    (s = .seller ∧ a.order.sequence = .advance ∨
      s = .buyer ∧ a.order.sequence ≠ .advance) ∧
    court a (.named ps xs) x.time (TierPrice.demand a s n) ≠ some .pass := by
  obtain ⟨⟨_,_,f,_⟩,route⟩ := (lead_iff ..).mp start
  refine ⟨?_,beforeReceipt f s n ?_⟩
  · cases s <;> simpa [TierPrice.route,firstOwed] using route
  · cases s <;> rfl




def parts (a : Table) (xs : Entries) (t : Moment) :=
  if divisible a.order then read a (.ordered xs) t else none

def inspectParts (a : Table) (xs : Entries) (t : Moment) (v : Reading) :=
  (parts a xs t).map (fun y => TierPrice.report (y.table a) y.z t v)

def oldFormat (a : Table) (xs : Entries) (t : Moment) (v : Reading)
    (e : EvidenceAtTrial) (x : Claim) : Option TierPrice.Result := do
  if !EventKeys.distinct (trialKeys xs e none t) then none else
  let rep ← inspectParts a xs t v
  some ⟨rep,TierPrice.showing a xs t x.side e,TierPrice.hearing a rep.statement.received t x⟩

theorem legacyValid (a : Table) (nw : ∀ i, a.order.lot.object ≠ .work i) :
    (valid a && divisible a.order) = TierPrice.valid a := by
  have shape : kind a.order.lot.object a.order.cash.object =
      TierPrice.shape a.order.lot.object a.order.cash.object := by
    cases h : a.order.lot.object <;> cases a.order.cash.object <;>
      first | rfl | exact False.elim (nw _ h)
  simp only [valid,TierPrice.valid,shape]
  simp [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem legacyRead (a : Table) (xs t) (nw : ∀ i, a.order.lot.object ≠ .work i) :
    parts a xs t = (TierPrice.read a xs t).map (sequential a) := by
  cases d : divisible a.order <;> cases v : valid a <;>
    simp [parts,read,wholeCheck,TierPrice.read,← legacyValid a nw,d,v]

theorem legacyInspect (a : Table) (xs t v) (nw : ∀ i, a.order.lot.object ≠ .work i) :
    inspectParts a xs t v = TierPrice.inspect a xs t v := by
  rw [inspectParts,legacyRead _ _ _ nw,TierPrice.inspect]
  cases TierPrice.read a xs t <;> simp [back,sequential,Sheet.table,List.take_append_drop]

theorem legacyEvaluate (a : Table) (xs t v e x) (nw : ∀ i, a.order.lot.object ≠ .work i) :
    oldFormat a xs t v e x = TierPrice.evaluate a xs t v e x := by
  unfold oldFormat TierPrice.evaluate
  rw [legacyInspect _ _ _ _ nw]

theorem legacyChoice {xs : Entries} {z : Totals} (h : TierPrice.Facts a xs t z)
    (actor v r n) (which : Scope a (sequential a z) actor) :
    choose a (.ordered xs) t actor v r n = TierPrice.choice a xs t v r n := by
  obtain ⟨i,_,k,_⟩ := h.1.2.1
  have nw : ∀ j, a.order.lot.object ≠ .work j := by simp [k]
  have same := legacyRead a xs t nw
  rw [parts,if_pos h.1.2.2.1,(TierPrice.read_iff ..).mpr h] at same
  rw [choose,same,TierPrice.choice,TierPrice.inspect,(TierPrice.read_iff ..).mpr h]
  simp only [Option.map,Option.bind,bound,if_pos ((scope_iff ..).mpr which),back]
  rfl

theorem legacyCourt {xs : Entries} {z : Totals} (h : TierPrice.Facts a xs t z) (x) :
    court a (.ordered xs) t x = TierPrice.court a xs t {} x := by
  obtain ⟨i,_,k,_⟩ := h.1.2.1
  have nw : ∀ j, a.order.lot.object ≠ .work j := by simp [k]
  have same := legacyRead a xs t nw
  rw [parts,if_pos h.1.2.2.1,(TierPrice.read_iff ..).mpr h] at same
  rw [court,same,TierPrice.court,TierPrice.trial h,
    (EventKeys.distinct_iff _).mpr (TierPrice.clean h)]
  simp [trial,h.1.2.2.1,back,sequential,Sheet.table,List.take_append_drop]

end Dogma.Exchange.Batch.StagePrices
