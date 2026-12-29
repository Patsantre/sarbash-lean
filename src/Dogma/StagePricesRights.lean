import Dogma.StagePrices

set_option autoImplicit false
namespace Dogma.Exchange.Batch.StagePrices
open TierPrice (Table total cost bought touched Statement Bound Verdict)

variable {a : Table} {b : History} {t : Moment} {y : Sheet}

theorem costAppend (l r : List Nat) (n : Nat) :
    cost (l ++ r) (l.length+n) = total l + total (r.take n) := by
  induction l with
  | nil => simp [total,(TierPrice.cut _ _).1]
  | cons p ps ih => simp [Nat.succ_add,cost,total,ih,Nat.add_assoc]

theorem faceCost (h : Sound a y) (n : Nat) :
    cost (y.table a).prices (y.z.taken+n) = total y.kept + total (y.rest.take n) := by
  rw [← h.count]; exact costAppend ..

theorem keptCost (h : Sound a y) : cost (y.table a).prices y.z.taken = total y.kept := by
  simpa [total] using faceCost h 0

theorem totalAppend (l r : List Nat) : total (l ++ r) = total l + total r := by
  induction l <;> simp [total, *,Nat.add_assoc]

theorem allPrices (h : Sound a y) : total (y.table a).prices = a.face :=
  (totalAppend ..).trans h.price

theorem quantities (h : Sound a y) : y.z.taken + y.rest.length = a.qty := by
  rw [← h.count,← List.length_append,h.length]



def room (a : Table) (y : Sheet) := min (a.face - y.z.paid) (total y.rest)

theorem room_iff (h : Sound a y) (k : Nat) :
    room a y = k ↔
    y.z.paid + k ≤ a.face ∧ total y.kept + k ≤ a.face ∧
    (y.z.paid + k = a.face ∨ total y.kept + k = a.face) := by
  have := h.paid
  have := h.price
  unfold room
  omega

theorem balance (h : Sound a y) :
    (TierPrice.account (y.table a) y.z).payment.openAmount + room a y = a.face-y.z.paid ∧
    (TierPrice.account (y.table a) y.z).missingPrice = total y.rest := by
  have := h.price
  have := h.paid
  simp only [TierPrice.account,settle,keptCost h,room]
  change _ ∧ a.face - total y.kept = _
  omega

def Accounted (a : Table) (y : Sheet) (s : Statement) :=
  s.received = y.z ∧ s.acceptedPrice = total y.kept ∧ s.missingPrice = total y.rest ∧
  Balances (total y.kept) y.z.paid s.payment ∧
  (∀ n, n ≤ s.covered ↔ n ≤ a.qty ∧ total ((y.kept ++ y.rest).take n) ≤ y.z.paid) ∧
  s.moneyDue = TierPrice.pendingDebt a.order.cash (total y.kept-y.z.paid) ∧
  s.goodsDue = TierPrice.pendingDebt a.order.lot (s.covered-y.z.taken)

theorem account_iff (h : Sound a y) (s : Statement) :
    TierPrice.account (y.table a) y.z = s ↔ Accounted a y s := by
  have maxCount (n : Nat) : n ≤ TierPrice.bought (y.table a).prices y.z.paid ↔
      n ≤ a.qty ∧ total ((y.kept ++ y.rest).take n) ≤ y.z.paid := by
    rw [TierPrice.bought_iff,(TierPrice.cut _ _).1]
    simp only [Sheet.table,h.length]
  constructor
  · rintro rfl
    refine ⟨rfl,keptCost h,(balance h).2,?_,maxCount,?_,rfl⟩
    · rw [← settle_iff,← keptCost h]; rfl
    · rw [← keptCost h]; rfl
  · rcases s with ⟨z,u,v,p,k,m,l⟩
    simp only [Accounted,← settle_iff,← maxCount]
    rintro ⟨rfl,rfl,rfl,rfl,e,rfl,rfl⟩
    have eq := Nat.le_antisymm ((e k).mp (Nat.le_refl k)) ((e _).mpr (Nat.le_refl _))
    have rest : (y.table a).face - total y.kept = total y.rest := by
      change a.face - total y.kept = _
      have := h.price
      omega
    simp only [TierPrice.account,keptCost h,rest,eq]
    rfl



def inScope (a : Table) (y : Sheet) (actor : Side) :=
  divisible a.order && firstOwed a.order actor &&
    decide (0 < if a.order.sequence = .advance then y.z.paid else y.z.taken)

def Scope (a : Table) (y : Sheet) (actor : Side) :=
  divisible a.order = true ∧
    ((actor = .seller ∧ a.order.sequence = .advance ∧ 0 < y.z.paid) ∨
     (actor = .buyer ∧ a.order.sequence ≠ .advance ∧ 0 < y.z.taken))

theorem scope_iff (a y actor) : inScope a y actor = true ↔ Scope a y actor := by
  cases actor <;> by_cases s : a.order.sequence = .advance <;>
    simp [inScope,Scope,firstOwed,s]

def bound (a : Table) (t : Moment) (y : Sheet) (actor : Side) (v : Reading) (r : Remedy) :=
  if inScope a y actor then some ((TierPrice.report (y.table a) y.z t v).bound r)
  else none

def choose (a : Table) (b : History) (t : Moment) (actor : Side) (v : Reading)
    (r : Remedy) (n : Nat) :=
  ((read a b t).bind fun y => bound a t y actor v r).map (fun k => k.test n)

def Right (a : Table) (y : Sheet) (t : Moment) (actor : Side) (v : Reading)
    (r : Remedy) (n : Nat) :=
  Scope a y actor ∧ TierPrice.Entitled (TierPrice.basis (y.table a) y.z t) v r
    (cap a.order.rules r) n

theorem bound_eq (a t y actor v r) :
    bound a t y actor v r = if inScope a y actor then
      some (TierPrice.limit (TierPrice.basis (y.table a) y.z t) v r (cap a.order.rules r))
    else none := by cases r <;> rfl

theorem choice_iff (a b t actor v r n) :
    choose a b t actor v r n = some .allowed ↔ ∃ y, Facts a b t y ∧ Right a y t actor v r n := by
  cases e : read a b t with
  | none => simp [choose,← read_iff,e]
  | some y =>
    cases g : inScope a y actor <;>
      simp [choose,← read_iff,e,Right,← scope_iff,bound_eq,g,(TierPrice.bounds_iff ..).1]

theorem unresolved_iff (h : Facts a b t y) (actor v r n) :
    choose a b t actor v r n = some .unresolved ↔ Scope a y actor ∧
      TierPrice.Outer (TierPrice.basis (y.table a) y.z t) (cap a.order.rules r) n ∧
      TierPrice.Unknown v r (cap a.order.rules r) := by
  cases g : inScope a y actor <;>
    simp [choose,(read_iff ..).mpr h,← scope_iff,bound_eq,g,(TierPrice.bounds_iff ..).2]



def MoneyFacts (a : Table) (y : Sheet) (t : Moment) (n : Nat) :=
  divisible a.order = true ∧ a.order.sequence = .calendar ∧ a.order.due.earlier t = true ∧
  0 < y.z.taken ∧ y.z.taken < a.qty ∧ 0 < n ∧
  y.z.paid + n ≤ a.face ∧ total y.kept + n ≤ a.face

theorem moneyRight_iff (h : Sound a y) (plain : a.order.rules = {}) (r n) :
    Right a y t .buyer .author r n ↔ MoneyFacts a y t n := by
  have le : y.z.taken ≤ a.qty := by have := quantities h; omega
  have p := h.paid
  have eq := keptCost h
  change cost (y.kept ++ y.rest) y.z.taken = total y.kept at eq
  cases seq : a.order.sequence <;> cases r <;>
    simp [Right,Scope,MoneyFacts,TierPrice.Entitled,TierPrice.Outer,TierPrice.Unknown,
      TierPrice.basis,Sheet.table,TierPrice.timing,seq,mature,plain,cap,eq,
      show (⟨a.base,y.kept ++ y.rest⟩ : Table).order = a.order from rfl,
      show (⟨a.base,y.kept ++ y.rest⟩ : Table).qty = a.qty from rfl,
      show (⟨a.base,y.kept ++ y.rest⟩ : Table).face = a.face from rfl] <;>
    split <;> simp_all [and_assoc,show a.order.lot.units = a.qty from rfl] <;>
    (try cases divisible a.order <;> simp) <;> omega

theorem money_iff (a b t r n) (plain : a.order.rules = {}) :
    choose a b t .buyer .author r n = some .allowed ↔
      ∃ y, Facts a b t y ∧ MoneyFacts a y t n := by
  rw [choice_iff]
  exact exists_congr fun _ => and_congr_right fun h => moneyRight_iff (facts_sound h) plain r n

def Occasion (a : Table) (y : Sheet) (t : Moment) :=
  divisible a.order = true ∧ a.order.sequence = .calendar ∧ a.order.due.earlier t = true ∧
  0 < y.z.taken ∧ y.z.taken < a.qty

theorem moneyTest (f : Facts a b t y) (plain : a.order.rules = {}) (r n) :
    choose a b t .buyer .author r n = some .allowed ↔
      Occasion a y t ∧ 0 < n ∧ n ≤ room a y := by
  have h := (facts_sound f).price
  rw [money_iff _ _ _ _ _ plain]
  simp only [← read_iff,(read_iff ..).mpr f,Option.some.injEq,exists_eq_left',
    MoneyFacts,Occasion,room,and_assoc,Nat.le_min]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => by omega



def Maximum (a : Table) (b : History) (t : Moment) (r : Remedy) (k : Nat) :=
  choose a b t .buyer .author r k = some .allowed ∧
  choose a b t .buyer .author r (k+1) ≠ some .allowed

theorem maximum_iff (a b t r k) (plain : a.order.rules = {}) :
    Maximum a b t r k ↔ ∃ y, Facts a b t y ∧ Occasion a y t ∧ 0 < k ∧
      y.z.paid+k ≤ a.face ∧ total y.kept+k ≤ a.face ∧
      (y.z.paid+k = a.face ∨ total y.kept+k = a.face) := by
  constructor
  · rintro ⟨yes,no⟩
    obtain ⟨y,f,_⟩ := (choice_iff ..).mp yes
    obtain ⟨d,pos,le⟩ := (moneyTest f plain r k).mp yes
    refine ⟨y,f,d,pos,(room_iff (facts_sound f) k).mp ?_⟩
    have lt : ¬ k+1 ≤ room a y :=
      fun h => no ((moneyTest f plain r _).mpr ⟨d,by omega,h⟩)
    omega
  · rintro ⟨y,f,d,pos,rest⟩
    have e := (room_iff (facts_sound f) k).mpr rest
    exact ⟨(moneyTest f plain r _).mpr ⟨d,pos,by omega⟩,fun h =>
      (by have := ((moneyTest f plain r _).mp h).2.2; omega)⟩

theorem exactPrice (f : Facts a b t y) (plain : a.order.rules = {})
    (act : Occasion a y t) (paid : y.z.paid ≤ total y.kept) (r k) :
    Maximum a b t r k ↔ 0 < k ∧ total y.kept + k = a.face := by
  rw [maximum_iff _ _ _ _ _ plain]
  simp only [← read_iff,(read_iff ..).mpr f,Option.some.injEq,exists_eq_left',act,true_and]
  omega

theorem alternatives (f : Facts a b t y) (plain : a.order.rules = {})
    (act : Occasion a y t) (r : Remedy) :
    let k := room a y
    bound a t y .buyer .author r = some (.fixed k) ∧
    (exercise r (a.face-y.z.paid) k).kept = total y.kept-y.z.paid ∧
    (exercise .suspend (a.face-y.z.paid) k).postponed = k ∧
    (exercise .abandon (a.face-y.z.paid) k).extinguished = k := by
  obtain ⟨div,seq,due,pos,lt⟩ := act
  have h := facts_sound f
  have gate := (scope_iff a y .buyer).mpr
    ⟨div,.inr ⟨rfl,by rw [seq]; decide,pos⟩⟩
  have price : (y.table a).face - cost (y.table a).prices y.z.taken = total y.rest :=
    (balance h).2
  have ok : mature a.order y.z t = true := by simp [mature,due,seq]
  have r₁ := h.price
  have r₂ := h.paid
  dsimp only
  refine ⟨?_,?_,rfl,rfl⟩
  · rw [bound_eq,if_pos gate]
    cases r <;>
      simp [TierPrice.basis,TierPrice.limit,TierPrice.timing,price,
        show (y.table a).order = a.order from rfl,show (y.table a).qty = a.qty from rfl,
        seq,ok,Nat.ne_of_lt lt,plain,cap,ceiling,room] <;> rfl
  · cases r <;> simp only [exercise,room] <;> omega



def WorkFacts (a : Table) (y : Sheet) (t : Moment) (n : Nat) :=
  divisible a.order = true ∧ a.order.sequence = .advance ∧ a.order.due.earlier t = true ∧
  a.order.awaitWhole = false ∧ 0 < y.z.paid ∧ y.z.paid < a.face ∧
  0 < n ∧ n ≤ y.rest.length ∧
  y.z.paid ≤ total y.kept + total (y.rest.take (y.rest.length-n))

theorem tail_iff (h : Sound a y) (n : Nat) :
    (n ≤ a.qty-y.z.taken ∧ n ≤ a.qty-touched (y.table a).prices y.z.paid ∧ 0 < n) ↔
    (0 < n ∧ n ≤ y.rest.length ∧
      y.z.paid ≤ total y.kept + total (y.rest.take (y.rest.length-n))) := by
  have q := quantities h
  have p : y.z.paid ≤ total (y.table a).prices := by rw [allPrices h]; exact h.paid
  rw [← faceCost h,← TierPrice.touched_iff _ _ _ p]
  omega

theorem workRight_iff (h : Sound a y) (plain : a.order.rules = {}) (r n) :
    Right a y t .seller .author r n ↔ WorkFacts a y t n := by
  have p := h.paid
  have same := tail_iff h n
  cases seq : a.order.sequence with
  | calendar | afterAll => simp [Right,Scope,WorkFacts,seq]
  | advance =>
    simp only [WorkFacts,← same]
    clear same
    cases d : a.order.due.earlier t <;> cases w : a.order.awaitWhole <;> cases r <;>
      simp [Right,Scope,TierPrice.Entitled,TierPrice.Outer,TierPrice.Unknown,
        TierPrice.basis,TierPrice.timing,seq,d,w,plain,cap,
        show (y.table a).order = a.order from rfl,show (y.table a).qty = a.qty from rfl,
        show (y.table a).face = a.face from rfl] <;>
      by_cases full : y.z.paid = a.face <;> simp [full,and_assoc] <;>
      (try cases divisible a.order <;> simp) <;> omega

theorem work_iff (a b t r n) (plain : a.order.rules = {}) :
    choose a b t .seller .author r n = some .allowed ↔
      ∃ y, Facts a b t y ∧ WorkFacts a y t n := by
  rw [choice_iff]
  exact exists_congr fun _ => and_congr_right fun h => workRight_iff (facts_sound h) plain r n

end Dogma.Exchange.Batch.StagePrices
