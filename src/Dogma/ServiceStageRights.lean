import Dogma.ServiceStageCalendar

set_option autoImplicit false
namespace Dogma.Exchange.Batch.ServiceStage
open TierPrice (Table total Basis Bound Verdict)
open StagePrices (Sheet Tape Piece visible proposal)
variable {f : File} {t : Moment} {w : View}





def bothPast (t : Moment) (r : Row) := moneyPast t r && lotPast t r

def moneyGap (w : View) (t : Moment) := charge (bothPast t) w.rest (prepaid w)


def untouched (w : View) :=
  w.rest.drop (TierPrice.touched (w.sheet.kept ++ w.sheet.rest) w.z.paid - w.z.taken)

def unitsGap (w : View) (t : Moment) := ((untouched w).filter (bothPast t)).length

def basis (a : Table) (w : View) (t : Moment) : Basis :=
  if a.order.sequence == .advance then
    ⟨a.order.lot,(w.rest.filter (lotPast t)).length,unitsGap w t,
      if w.z.paid == a.face then .complete
      else if !a.order.awaitWhole && decide (0 < scheduled a w t) then .short else .waiting⟩
  else
    ⟨a.order.cash,scheduled a w t,moneyGap w t,
      if w.z.taken == a.qty then .complete
      else if a.order.sequence == .calendar && w.rest.any (lotPast t)
        then .short else .waiting⟩

def bound (a : Table) (w : View) (t : Moment) (s : Side) (v : Reading) (r : Remedy) :=
  if StagePrices.inScope a w.sheet s then
    some (TierPrice.limit (basis a w t) v r (cap a.order.rules r))
  else none

def choose (f : File) (t : Moment) (s : Side) (v : Reading) (r : Remedy) (n : Nat) :=
  (read f t).bind fun w => (bound f.a w t s v r).map (fun b => b.test n)

def Right (a : Table) (w : View) (t : Moment) (s : Side) (v : Reading) (r : Remedy) (n : Nat) :=
  StagePrices.Scope a w.sheet s ∧ TierPrice.Entitled (basis a w t) v r (cap a.order.rules r) n

theorem choice_iff (f t s v r n) :
    choose f t s v r n = some .allowed ↔ ∃ w, Facts f t w ∧ Right f.a w t s v r n := by
  cases e : read f t with
  | none => simp [choose,← read_iff,e]
  | some w =>
    cases k : StagePrices.inScope f.a w.sheet s <;>
      simp [choose,← read_iff,e,bound,k,Right,← StagePrices.scope_iff,(TierPrice.bounds_iff ..).1]

theorem unresolved_iff (h : Facts f t w) (s v r n) :
    choose f t s v r n = some .unresolved ↔
    StagePrices.Scope f.a w.sheet s ∧ TierPrice.Outer (basis f.a w t) (cap f.a.order.rules r) n ∧
      TierPrice.Unknown v r (cap f.a.order.rules r) := by
  cases k : StagePrices.inScope f.a w.sheet s <;>
    simp [choose,(read_iff ..).mpr h,bound,k,← StagePrices.scope_iff,(TierPrice.bounds_iff ..).2]

theorem excluded_iff (h : Facts f t w) (s v r n) :
    choose f t s v r n = some .excluded ↔
    StagePrices.Scope f.a w.sheet s ∧ ¬Right f.a w t s v r n ∧
      choose f t s v r n ≠ some .unresolved := by
  cases k : StagePrices.inScope f.a w.sheet s <;>
    simp [choose,(read_iff ..).mpr h,bound,k,Right,← StagePrices.scope_iff,TierPrice.excluded_iff,
      (TierPrice.bounds_iff ..).2]



theorem protection (cal : f.a.order.sequence = .calendar) (w t) :
    earned f.a w t + moneyGap w t ≤ scheduled f.a w t := by
  have g : Released f.a w .seller := .inl (by simp [cal])
  rw [scheduled_split _ _ _ g]
  exact Nat.add_le_add_left (charge_mono _ _ (fun _ k => ((Bool.and_eq_true _ _).mp k).1) _ _) _

def ShortSupply (a : Table) (w : View) (t : Moment) :=
  divisible a.order = true ∧ 0 < w.z.taken ∧ w.z.taken < a.qty ∧
    ∃ x ∈ w.rest, x.dates.supply.earlier t = true

theorem gap_iff (w t n) : moneyGap w t = n ↔
    Charged (fun r => r.dates.money.earlier t = true ∧ r.dates.supply.earlier t = true)
      w.rest (w.z.paid - total w.sheet.kept) n := by
  exact charge_iff (pick := bothPast t) (by intro r; simp [bothPast,moneyPast,lotPast]) _ _ _

theorem money_iff (h : Facts f t w) (cal : f.a.order.sequence = .calendar)
    (r n) (plain : cap f.a.order.rules r = {}) :
    choose f t .buyer .author r n = some .allowed ↔
      ShortSupply f.a w t ∧ 0 < n ∧ n ≤ moneyGap w t := by
  have sz := StagePrices.quantities (sound h)
  change w.z.taken + w.sheet.rest.length = f.a.qty at sz
  have lim := protection cal w t
  rw [choice_iff]
  simp only [← read_iff,(read_iff ..).mpr h,Option.some.injEq,exists_eq_left']
  have ph : (basis f.a w t).phase = .short ↔ w.z.taken < f.a.qty ∧
      ∃ x ∈ w.rest, x.dates.supply.earlier t = true := by
    by_cases k : w.z.taken = f.a.qty
    · simp [basis,cal,k]
    · have lt : w.z.taken < f.a.qty := by omega
      simp [basis,cal,lt,k,List.any_eq_true,lotPast]
  have miss : (basis f.a w t).missing = moneyGap w t := by simp [basis,cal]
  have rest : (basis f.a w t).remaining = scheduled f.a w t := by simp [basis,cal]
  cases r <;>
    simp [Right,StagePrices.Scope,cal,show w.sheet.z = w.z from rfl,ShortSupply,
      TierPrice.Entitled,TierPrice.Outer,TierPrice.Unknown,ph,rest,miss,plain,and_assoc] <;>
    intro _ _ _ _ _ _ <;> omega

theorem advance_iff (h : Facts f t w) (pre : f.a.order.sequence = .advance)
    (r n) (plain : cap f.a.order.rules r = {}) :
    choose f t .seller .author r n = some .allowed ↔
      divisible f.a.order = true ∧ 0 < w.z.paid ∧ w.z.paid < f.a.face ∧
      f.a.order.awaitWhole = false ∧ 0 < scheduled f.a w t ∧
      0 < n ∧ n ≤ (w.rest.filter (lotPast t)).length ∧ n ≤ unitsGap w t := by
  have p : w.z.paid ≤ f.a.face := (sound h).paid
  have ph : (basis f.a w t).phase = .short ↔ w.z.paid < f.a.face ∧
      f.a.order.awaitWhole = false ∧ 0 < scheduled f.a w t := by
    by_cases k : w.z.paid = f.a.face
    · simp [basis,pre,k]
    · have lt : w.z.paid < f.a.face := by omega
      simp [basis,pre,k,lt]; omega
  have miss : (basis f.a w t).missing = unitsGap w t := by simp [basis,pre]
  have rest : (basis f.a w t).remaining = (w.rest.filter (lotPast t)).length := by
    simp [basis,pre]
  rw [choice_iff]
  simp only [← read_iff,(read_iff ..).mpr h,Option.some.injEq,exists_eq_left']
  cases r <;>
    simp [Right,StagePrices.Scope,pre,show w.sheet.z = w.z from rfl,TierPrice.Entitled,
      TierPrice.Outer,TierPrice.Unknown,ph,miss,rest,plain,and_assoc]



theorem readings (h : Facts f t w) (cal : f.a.order.sequence = .calendar)
    (act : ShortSupply f.a w t) (plain : f.a.order.rules = {}) (n : Nat) :
    (choose f t .buyer .narrow .abandon n = some .allowed ↔ 0 < n ∧ n ≤ moneyGap w t) ∧
    (choose f t .buyer .narrow .suspend n = some .unresolved ↔
      0 < n ∧ n ≤ scheduled f.a w t) ∧
    choose f t .buyer .narrow .suspend n ≠ some .allowed ∧
    (choose f t .buyer .plusFull .suspend n = some .allowed ↔
      0 < n ∧ n ≤ scheduled f.a w t) := by
  have lim := protection cal w t
  obtain ⟨d,u,v,j⟩ := act
  have ok := (StagePrices.scope_iff f.a w.sheet .buyer).mpr
    ⟨d,.inr ⟨rfl,by simp [cal],u⟩⟩
  have hit := (List.any_eq_true ..).mpr (show ∃ x ∈ w.rest, lotPast t x = true from j)
  have ap : (basis f.a w t).phase = .short := by simp [basis,cal,hit,Nat.ne_of_lt v]
  have rest : (basis f.a w t).remaining = scheduled f.a w t := by simp [basis,cal]
  have miss : (basis f.a w t).missing = moneyGap w t := by simp [basis,cal]
  simp only [choose,(read_iff ..).mpr h,Option.bind,bound,if_pos ok,Option.map,
    Ne,Option.some.injEq,(TierPrice.bounds_iff ..).1,(TierPrice.bounds_iff ..).2]
  simp [TierPrice.Entitled,TierPrice.Outer,TierPrice.Unknown,ap,rest,miss,cap,plain]
  omega

theorem alternatives (h : Facts f t w) (cal : f.a.order.sequence = .calendar)
    (act : ShortSupply f.a w t) (r) (plain : cap f.a.order.rules r = {}) :
    let k := moneyGap w t
    bound f.a w t .buyer .author r = some (.fixed k) ∧
    earned f.a w t ≤ (exercise r (scheduled f.a w t) k).kept ∧
    (exercise .suspend (scheduled f.a w t) k).postponed = k ∧
    (exercise .abandon (scheduled f.a w t) k).extinguished = k ∧
    (choose f t .buyer .author r k = some .allowed ↔ 0 < k) ∧
    choose f t .buyer .author r (k+1) = some .excluded := by
  have lim := protection cal w t
  obtain ⟨d,u,v,j⟩ := act
  have ok := (StagePrices.scope_iff f.a w.sheet .buyer).mpr
    ⟨d,.inr ⟨rfl,by simp [cal],u⟩⟩
  have hit := (List.any_eq_true ..).mpr (show ∃ x ∈ w.rest, lotPast t x = true from j)
  have eq : bound f.a w t .buyer .author r = some (.fixed (moneyGap w t)) := by
    cases r <;>
      simp [bound,ok,TierPrice.limit,basis,cal,Nat.ne_of_lt v,hit,plain,ceiling,
        Nat.min_eq_right (show moneyGap w t ≤ scheduled f.a w t by omega)]
  refine ⟨eq,?_,rfl,rfl,?_,?_⟩
  · cases r <;> simp only [exercise] <;> omega
  · simp [choose,(read_iff ..).mpr h,eq,TierPrice.Bound.test]; omega
  · simp [choose,(read_iff ..).mpr h,eq,TierPrice.Bound.test]

structure Report where
  cost : Bill
  suspend : Option Bound
  abandon : Option Bound
  answer : Answer
  deriving Repr, DecidableEq

def evaluate (f : File) (t : Moment) (s : Side) (v : Reading) (x : Claim) : Option Report :=
  (read f t).map fun w =>
    ⟨bill f.a w t,bound f.a w t s v .suspend,bound f.a w t s v .abandon,
      hearing f.a w t x⟩

def test (out : Report) (r : Remedy) (n : Nat) :=
  (match r with | .suspend => out.suspend | .abandon => out.abandon).map (fun (k : Bound) => k.test n)

theorem joint_iff (f t s v x r n b) :
    (∃ out, evaluate f t s v x = some out ∧ out.cost = b ∧ out.answer = .pass ∧
      test out r n = some .allowed) ↔
    ∃ w, Facts f t w ∧ StagePrices.Accounted f.a w.sheet b.old ∧
      b.calendarDebt = TierPrice.pendingDebt f.a.order.cash (scheduled f.a w t) ∧
      b.earnedDebt = TierPrice.pendingDebt f.a.order.cash (earned f.a w t) ∧
      Suit f.a w t x ∧ Right f.a w t s v r n := by
  cases e : read f t with
  | none => simp [evaluate,← read_iff,e]
  | some w =>
    have h := (read_iff ..).mp e
    cases r <;> cases k : StagePrices.inScope f.a w.sheet s <;>
      simp [evaluate,← read_iff,e,test,bill_iff h,hearing_iff h,bound,k,Right,
        ← StagePrices.scope_iff,(TierPrice.bounds_iff ..).1,and_assoc]



def clipped (b : Basis) := {b with missing := min b.remaining b.missing}

theorem clip_limit (b v r l) :
    TierPrice.limit (clipped b) v r l = TierPrice.limit b v r l := by
  simp only [TierPrice.limit,clipped]
  cases b.phase with
  | complete | waiting => rfl
  | short =>
    by_cases k : (v == Reading.plusFull && r == Remedy.suspend) = true
    · simp only [if_pos k]
    · simp only [if_neg k]
      have eq : min b.remaining (ceiling l (min b.remaining b.missing)) =
          min b.remaining (ceiling l b.missing) := by
        cases ha : l.agreed <;> cases hm : l.mandatory <;> simp [ceiling,ha,hm] <;> omega
      rw [eq]

theorem paidCalendar (h : Facts f t w) (done : Expired f t) (ord : f.a.order.sequence ≠ .afterAll) :
    scheduled f.a w t = f.a.face - w.z.paid ∧ moneyGap w t = StagePrices.room f.a w.sheet := by
  obtain ⟨l,r⟩ := elapsed h done
  have g : Released f.a w .seller := .inl ord
  have all : ∀ x ∈ w.kept ++ w.rest, moneyPast t x = true := by
    have join (xs ys : List Row) (p : ∀ x ∈ xs, moneyPast t x = true)
        (q : ∀ x ∈ ys, moneyPast t x = true) : ∀ x ∈ xs ++ ys, moneyPast t x = true := by
      induction xs with
      | nil => exact q
      | cons x xs ih =>
        rw [List.forall_mem_cons] at p
        exact (List.forall_mem_cons ..).mpr ⟨p.1,ih p.2⟩
    exact join _ _ (fun x u => (l x u).1) (fun x u => (r x u).1)
  have both : ∀ x ∈ w.rest, bothPast t x = true :=
    fun x u => (Bool.and_eq_true ..).mpr (r x u)
  rw [scheduled,if_pos ((released_iff ..).mpr g),charge_full _ _ _ all,
    List.map_append,StagePrices.totalAppend,moneyGap,charge_full _ _ _ both]
  have eq := (sound h).price
  change total (w.kept.map Row.price) + total (w.rest.map Row.price) = f.a.face at eq
  simp only [StagePrices.room,prepaid,value,View.sheet]
  omega

theorem filterAll (p : Row → Bool) (xs : List Row) (h : ∀ x ∈ xs, p x = true) :
    xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    simp [List.filter,h.1,ih h.2]

theorem unitsExpired (h : Facts f t w) (done : Expired f t) :
    unitsGap w t = min (f.a.qty - w.z.taken)
      (f.a.qty - TierPrice.touched (w.sheet.table f.a).prices w.z.paid) := by
  have r := (elapsed h done).2
  have sub (n : Nat) (xs : List Row) : ∀ x ∈ xs.drop n, x ∈ xs := by
    induction xs generalizing n with
    | nil => simp
    | cons y ys ih =>
      cases n with
      | zero => simp
      | succ n => exact fun x k => List.mem_cons_of_mem y (ih n x k)
  have all : ∀ x ∈ untouched w, bothPast t x = true :=
    fun x k => (Bool.and_eq_true ..).mpr (r x (sub _ _ x k))
  rw [unitsGap,filterAll _ _ all,untouched,List.length_drop]
  have sz := StagePrices.quantities (sound h)
  simp only [View.sheet,List.length_map] at sz
  simp only [StagePrices.Sheet.table]
  omega

theorem legacyBasis (h : Facts f t w) (done : Expired f t) (date : f.a.order.due.earlier t = true)
    (ord : f.a.order.sequence ≠ .afterAll) :
    basis f.a w t = clipped (TierPrice.basis (w.sheet.table f.a) w.z t) := by
  have sz := StagePrices.quantities (sound h)
  simp only [View.sheet,List.length_map] at sz
  obtain ⟨billEq,gap⟩ := paidCalendar h done ord
  have o : (w.sheet.table f.a).order = f.a.order := rfl
  have q : (w.sheet.table f.a).qty = f.a.qty := rfl
  have a : (w.sheet.table f.a).face = f.a.face := rfl
  have p : w.z.paid ≤ f.a.face := (sound h).paid
  have tail := (elapsed h done).2
  cases s : f.a.order.sequence with
  | afterAll => exact False.elim (ord s)
  | advance =>
    have units := filterAll (lotPast t) w.rest (fun x u => (tail x u).2)
    have counts : w.rest.length = f.a.qty - w.z.taken := by omega
    by_cases k : w.z.paid = f.a.face
    · simp [basis,TierPrice.basis,clipped,s,units,counts,unitsExpired h done,
        o,q,a,TierPrice.timing,k,date]
    · have pos : 0 < f.a.face - w.z.paid := by omega
      cases hold : f.a.order.awaitWhole <;>
        simp [basis,TierPrice.basis,clipped,s,units,counts,unitsExpired h done,
          o,q,a,TierPrice.timing,k,date,billEq,pos,hold,Nat.ne_of_gt pos]
  | calendar =>
    have price : f.a.face - TierPrice.cost (w.sheet.table f.a).prices w.z.taken =
        total w.sheet.rest := (StagePrices.balance (sound h)).2
    have gate : mature f.a.order w.z t = true := by simp [mature,s,date]
    by_cases k : w.z.taken = f.a.qty
    · rw [k] at price
      simp [basis,TierPrice.basis,clipped,s,billEq,gap,StagePrices.room,
        o,q,a,TierPrice.timing,k,price,gate,show w.sheet.z = w.z from rfl]
    · have hit : w.rest.any (lotPast t) = true := by
        apply (List.any_eq_true ..).mpr
        cases r : w.rest with
        | nil => simp [r] at sz; exact False.elim (k sz)
        | cons x xs =>
          have hx : x ∈ w.rest := by simp [r]
          exact ⟨x,by simp,(tail x hx).2⟩
      simp [basis,TierPrice.basis,clipped,s,billEq,gap,StagePrices.room,
        o,q,a,TierPrice.timing,k,price,gate,hit,show w.sheet.z = w.z from rfl]

theorem legacyChoice (h : Facts f t w) (old : ∀ i, f.a.order.lot.object ≠ .service i)
    (done : Expired f t) (date : f.a.order.due.earlier t = true)
    (ord : f.a.order.sequence ≠ .afterAll) (s v r n) :
    choose f t s v r n = StagePrices.choose f.a (.named f.ps f.xs) t s v r n := by
  simp [choose,StagePrices.choose,(read_iff ..).mpr h,(StagePrices.read_iff ..).mpr (oldFacts h old),
    bound,StagePrices.bound_eq,legacyBasis h done date ord,clip_limit,show w.sheet.z = w.z from rfl]




def untouchedBook (f : File) (t : Moment) :=
  (read f t).map View.sheet == some (StagePrices.sequential f.a ⟨0,0⟩)

def EmptyAt (f : File) (t : Moment) :=
  ∃ w, Facts f t w ∧ w.sheet = StagePrices.sequential f.a ⟨0,0⟩

theorem empty_iff (f t) : untouchedBook f t = true ↔ EmptyAt f t := by
  cases e : read f t <;> simp [untouchedBook,EmptyAt,← read_iff,e]

def lead (f : File) (s : Side) (risk : Bool) (x : Item Piece) :=
  let e := StagePrices.entry x
  if risk && (visible f.xs x.time == [proposal x]) && untouchedBook f x.time &&
      (TierPrice.own f.a s).direct e && offerable f.a.order [] e &&
      (!f.a.order.cash.direct e ||
        Instalments.mustTake (StagePrices.cashPolicy f.a f.ps) f.a.order.cash e) &&
      withinDay f.a.order [e] x.time && decide (e.what.units ≤ (TierPrice.own f.a s).units)
  then some (TierPrice.route f.a s) else none

def First (f : File) (s : Side) (risk : Bool) (x : Item Piece) :=
  let e := StagePrices.entry x
  risk = true ∧ visible f.xs x.time = [proposal x] ∧ EmptyAt f x.time ∧
    Qualifies (TierPrice.own f.a s) e ∧ offerable f.a.order [] e = true ∧
    (Qualifies f.a.order.cash e →
      Instalments.Due (StagePrices.cashPolicy f.a f.ps) f.a.order.cash e) ∧
    Daily f.a.order [e] x.time ∧ e.what.units ≤ (TierPrice.own f.a s).units

theorem lead_iff (f s risk x q) :
    lead f s risk x = some q ↔ First f s risk x ∧ TierPrice.route f.a s = q := by
  cases h : f.a.order.cash.direct (StagePrices.entry x) <;>
    simp [lead,First,← direct_iff,← Instalments.must_iff,h,and_assoc,empty_iff,calendar_iff]

def forecast (f : File) (s : Side) (risk : Bool) (x : Item Piece) :=
  if visible f.xs x.time == [] && untouchedBook f x.time then
    lead {f with xs := [proposal x]} s risk x else none

theorem forecast_iff (f s risk x q) :
    forecast f s risk x = some q ↔ visible f.xs x.time = [] ∧ EmptyAt f x.time ∧
      First {f with xs := [proposal x]} s risk x ∧ TierPrice.route f.a s = q := by
  unfold forecast
  split <;> rename_i k <;> simp only [Bool.and_eq_true,beq_iff_eq,empty_iff] at k
  · simp [lead_iff,k.1,k.2]
  · simp; exact fun p e => False.elim (k ⟨p,e⟩)

theorem legacyLead (f s risk x) (old : ∀ i, f.a.order.lot.object ≠ .service i) :
    lead f s risk x = StagePrices.lead f.a f.ps f.xs s risk x := by
  simp only [lead,untouchedBook,legacyRead f _ old,StagePrices.lead]

theorem beforeReceipt (z : EmptyAt f t) (s n) :
    court f t (TierPrice.demand f.a s n) ≠ some .pass := by
  obtain ⟨w,h,eq⟩ := z
  have zero : w.z = ⟨0,0⟩ := congrArg Sheet.z eq
  cases s with
  | seller =>
    have lim := (ceilings h 1).2.1
    simp [balance,value,eq,StagePrices.sequential,total] at lim
    simp only [Ne,TierPrice.demand,seller h]
    omega
  | buyer =>
    simp only [Ne,TierPrice.demand,buyer h]
    rintro ⟨_,pos,sz,pay,_⟩
    have p := (sound h).positive
    simp [value,eq,zero,StagePrices.sequential,total] at pay sz p
    cases a : f.a.prices with
    | nil => simp [a] at sz; omega
    | cons x xs =>
      have gt := p x (by simp [a])
      cases n with
      | zero => omega
      | succ m => simp [a,List.take,total] at pay; omega

theorem reversal {s risk x} (start : lead f s risk x = some .reversed) (n : Nat) :
    (s = .seller ∧ f.a.order.sequence = .advance ∨
      s = .buyer ∧ f.a.order.sequence ≠ .advance) ∧
    court f x.time (TierPrice.demand f.a s n) ≠ some .pass := by
  obtain ⟨⟨_,_,z,_⟩,route⟩ := (lead_iff ..).mp start
  exact ⟨by cases s <;> simpa [TierPrice.route,firstOwed] using route,beforeReceipt z s n⟩

theorem hypothetical {s risk x q} (can : forecast f s risk x = some q) (n) :
    lead f s risk x = none ∧ court f x.time (TierPrice.demand f.a s n) ≠ some .pass := by
  obtain ⟨nil,z,_⟩ := (forecast_iff ..).mp can
  exact ⟨by simp [lead,nil],beforeReceipt z s n⟩




structure Refusal where
  offer : Key
  byWhom : Person
  deriving Repr, DecidableEq

inductive Reaction where
  | pending
  | declined (event : Key)
  deriving Repr, DecidableEq

def checkRefusal (x : Item Piece) (u : Item Refusal) :=
  x.uid != u.uid && x.deal == u.deal && x.time.earlier u.time &&
    u.what.offer == x.uid && u.what.byWhom == x.what.delivery.recipient

def response (f : File) (t : Moment) (x : Item Piece)
    (evidence : Option (Item Refusal)) : Option Reaction :=
  if visible f.xs t == [proposal x] && untouchedBook f t then
    match evidence with
    | none => some .pending
    | some u =>
      if u.time.through t then
        if checkRefusal x u then some (.declined u.uid) else none
      else some .pending
  else none

def Declined (f : File) (t : Moment) (x : Item Piece) (evidence : Option (Item Refusal)) (k : Key) :=
  visible f.xs t = [proposal x] ∧ EmptyAt f t ∧
    ∃ u, evidence = some u ∧ u.time.through t = true ∧
      x.uid ≠ u.uid ∧ x.deal = u.deal ∧ x.time.earlier u.time = true ∧
      u.what.offer = x.uid ∧ u.what.byWhom = x.what.delivery.recipient ∧ u.uid = k

theorem declined_iff (f t x evidence k) :
    response f t x evidence = some (.declined k) ↔ Declined f t x evidence k := by
  cases evidence with
  | none => simp [response,Declined]
  | some u =>
    by_cases p : visible f.xs t = [proposal x] <;> cases a : untouchedBook f t <;>
      cases tm : u.time.through t <;> simp [response,Declined,p,← empty_iff,a,tm,checkRefusal,and_assoc]

theorem pending_iff (f t x e) : response f t x e = some .pending ↔
    visible f.xs t = [proposal x] ∧ EmptyAt f t ∧
    (e = none ∨ ∃ u, e = some u ∧ u.time.through t = false) := by
  cases e with
  | none => simp [response,empty_iff]
  | some u =>
    cases k : u.time.through t <;> cases v : checkRefusal x u <;>
      simp [response,k,v,empty_iff,and_assoc]

theorem refusalBarrier {x e k} (h : response f t x e = some (.declined k)) (s n) :
    e ≠ none ∧ court f t (TierPrice.demand f.a s n) ≠ some .pass := by
  obtain ⟨_,empty,_,rfl,_⟩ := (declined_iff ..).mp h
  exact ⟨by simp,beforeReceipt empty s n⟩

end Dogma.Exchange.Batch.ServiceStage
