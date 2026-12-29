import Dogma.PackagePublic

set_option autoImplicit false
namespace Dogma.Exchange.Batch.TierPrice




structure Table where
  base : Package.Contract
  prices : List Nat
  deriving Repr, DecidableEq


def Table.book (a : Table) : Package.Contract := {a.base with conversion := .uniform}
def Table.order (a : Table) := Package.details a.book
def Table.qty (a : Table) := a.order.lot.units
def Table.face (a : Table) := a.order.cash.units

def total : List Nat → Nat
  | [] => 0
  | p::ps => p + total ps

def cost : List Nat → Nat → Nat
  | [], _ => 0
  | _::_, 0 => 0
  | p::ps, n+1 => p + cost ps n

theorem cost_zero (ps) : cost ps 0 = 0 := by cases ps <;> rfl

theorem cut (ps : List Nat) (n : Nat) :
    cost ps n = total (ps.take n) ∧ cost ps n + total (ps.drop n) = total ps := by
  induction ps generalizing n with
  | nil => cases n <;> exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    cases n with
    | zero => exact ⟨rfl,Nat.zero_add _⟩
    | succ n =>
      obtain ⟨h,k⟩ := ih n
      exact ⟨congrArg (p + ·) h, (Nat.add_assoc ..).trans (congrArg (p + ·) k)⟩

theorem segment (left middle right : List Nat) :
    cost (left ++ middle ++ right) (left.length + middle.length) =
      cost (left ++ middle ++ right) left.length + total middle := by
  induction left with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.zero_add,cost_zero]
    induction middle with
    | nil => exact cost_zero _
    | cons p ps ih => exact congrArg (p + ·) ih
  | cons p ps ih =>
    rw [List.length_cons,Nat.succ_add]
    exact (congrArg (p + ·) ih).trans (Nat.add_assoc ..).symm



def bought : List Nat → Nat → Nat
  | [], _ => 0
  | p::ps, m => if p ≤ m then bought ps (m-p) + 1 else 0

def touched : List Nat → Nat → Nat
  | [], _ => 0
  | p::ps, m => if m = 0 then 0 else touched ps (m-p) + 1

theorem bought_iff (ps : List Nat) (m n : Nat) :
    n ≤ bought ps m ↔ n ≤ ps.length ∧ cost ps n ≤ m := by
  induction ps generalizing m n with
  | nil => simp [bought,cost]
  | cons p ps ih =>
    cases n with
    | zero => simp [cost]
    | succ n =>
      simp only [bought,List.length_cons,cost]
      split
      · rw [Nat.succ_le_succ_iff,ih]
        omega
      · omega

theorem touched_iff (ps : List Nat) (m n : Nat) (ok : m ≤ total ps) :
    touched ps m ≤ n ↔ m ≤ cost ps n := by
  induction ps generalizing m n with
  | nil => simp only [total] at ok; simp [touched,cost,ok]
  | cons p ps ih =>
    simp only [total] at ok
    cases n with
    | zero => simp [touched,cost]
    | succ n =>
      have step := ih (m-p) n (by omega)
      simp only [touched,cost]
      split
      · omega
      · rw [Nat.succ_le_succ_iff,step]
        omega

theorem strictCost (ps : List Nat) (pos : ∀ p ∈ ps, 0 < p) (i j : Nat)
    (lt : i < j) (le : j ≤ ps.length) : cost ps i < cost ps j := by
  induction ps generalizing i j with
  | nil => simp at le; omega
  | cons p ps ih =>
    simp only [List.length_cons] at le
    obtain ⟨hp,hps⟩ := List.forall_mem_cons.mp pos
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => simp only [cost]; omega
      | succ i =>
        exact Nat.add_lt_add_left (ih hps i j (by omega) (by omega)) _

def shape (g p : Object) : Bool :=
  match g,p with
  | .thing _,.money _ => true
  | _,_ => false

def valid (a : Table) : Bool :=
  a.base.conversion == .unknown && shape a.order.lot.object a.order.cash.object &&
  divisible a.order && a.prices.length == a.qty && total a.prices == a.face &&
  a.prices.all (fun p => decide (0 < p))

def Valid (a : Table) :=
  a.base.conversion = .unknown ∧ (∃ i j, a.order.lot.object = .thing i ∧
    a.order.cash.object = .money j) ∧ divisible a.order = true ∧
    a.prices.length = a.qty ∧ total a.prices = a.face ∧ ∀ p ∈ a.prices, 0 < p

theorem valid_iff (a) : valid a = true ↔ Valid a := by
  have sh (g p : Object) : shape g p = true ↔ ∃ i j, g = .thing i ∧ p = .money j := by
    cases g <;> cases p <;> simp [shape]
  simp [valid,Valid,sh,List.all_eq_true,and_assoc]

def read (a : Table) (xs : Entries) (t : Moment) :=
  if valid a then Package.read a.book xs t else none

def Facts (a : Table) (xs : Entries) (t : Moment) (z : Totals) :=
  Valid a ∧ Package.Journal a.book xs t z

theorem read_iff (a xs t z) : read a xs t = some z ↔ Facts a xs t z := by
  unfold read
  cases q : valid a <;> simp [Facts,← valid_iff,Package.read_iff,q]

variable {a : Table} {xs : Entries} {t : Moment} {z : Totals}

theorem sizes (h : Facts a xs t z) :
    z.taken ≤ a.prices.length ∧ z.paid ≤ total a.prices ∧
    0 < a.prices.length ∧ 0 < total a.prices := by
  obtain ⟨_,_,_,len,tot,_⟩ := h.1
  rw [len,tot]
  have p := Package.allocated h.2
  exact ⟨h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2,p.1,p.2.1⟩

def pendingDebt (b : Bond) (n : Nat) : Option Bond :=
  if n = 0 then none else some {b with units := n}

structure Statement where
  received : Totals
  acceptedPrice : Nat
  missingPrice : Nat
  payment : Account
  covered : Nat
  moneyDue : Option Bond
  goodsDue : Option Bond
  deriving Repr, DecidableEq


def account (a : Table) (z : Totals) : Statement :=
  let v := cost a.prices z.taken
  let p := settle v z.paid
  let k := bought a.prices z.paid
  ⟨z,v,a.face-v,p,k,pendingDebt a.order.cash p.openAmount,
    pendingDebt a.order.lot (k-z.taken)⟩

def Corresponds (a : Table) (z : Totals) (y : Statement) :=
  y.received = z ∧ y.acceptedPrice = total (a.prices.take z.taken) ∧
  y.missingPrice = total (a.prices.drop z.taken) ∧
  Balances y.acceptedPrice z.paid y.payment ∧
  (∀ n, n ≤ y.covered ↔ n ≤ a.prices.length ∧ total (a.prices.take n) ≤ z.paid) ∧
  y.moneyDue = pendingDebt a.order.cash (y.acceptedPrice-z.paid) ∧
  y.goodsDue = pendingDebt a.order.lot (y.covered-z.taken)

theorem account_iff (h : Facts a xs t z) (y : Statement) :
    account a z = y ↔ Corresponds a z y := by
  have rem : a.face-cost a.prices z.taken = total (a.prices.drop z.taken) := by
    rw [← h.1.2.2.2.2.1]
    have := (cut a.prices z.taken).2
    omega
  have mx (n : Nat) : n ≤ bought a.prices z.paid ↔
      n ≤ a.prices.length ∧ total (a.prices.take n) ≤ z.paid := by
    rw [bought_iff,(cut _ _).1]
  constructor
  · rintro rfl
    refine ⟨rfl,(cut _ _).1,rem,(settle_iff ..).mp rfl,mx,rfl,rfl⟩
  · rcases y with ⟨s,v,d,p,k,b,g⟩
    simp only [Corresponds,← (cut _ _).1,← rem,← settle_iff,← bought_iff]
    rintro ⟨rfl,rfl,rfl,rfl,e,rfl,rfl⟩
    have eq := Nat.le_antisymm ((e k).mp (Nat.le_refl k)) ((e _).mpr (Nat.le_refl _))
    rw [eq]; rfl

theorem conserve (h : Facts a xs t z) :
    let y := account a z
    y.acceptedPrice + y.missingPrice = a.face ∧
    y.payment.openAmount + min (a.face-z.paid) y.missingPrice = a.face-z.paid ∧
    (y.moneyDue ≠ none ↔ z.paid < y.acceptedPrice) ∧
    (y.goodsDue ≠ none ↔ z.taken < y.covered) := by
  have face := h.1.2.2.2.2.1
  have k := (cut a.prices z.taken).2
  have p := (sizes h).2.1
  have op (b : Bond) (n : Nat) : pendingDebt b n ≠ none ↔ n ≠ 0 := by
    unfold pendingDebt
    split <;> simp_all
  simp only [account,settle,op]
  omega

theorem due_iff (h : Facts a xs t z) (b : Bond) :
    ((account a z).moneyDue = some b ↔
      ∃ n, 0 < n ∧ z.paid + n = total (a.prices.take z.taken) ∧
        b = {a.order.cash with units := n}) ∧
    ((account a z).goodsDue = some b ↔
      ∃ n, 0 < n ∧ z.taken + n = (account a z).covered ∧
        b = {a.order.lot with units := n}) := by
  have step (q : Bond) (u v : Nat) :
      pendingDebt q (u-v) = some b ↔
      ∃ n, 0 < n ∧ v+n=u ∧ b={q with units:=n} := by
    unfold pendingDebt
    constructor
    · split
      · simp
      next ne =>
        intro e
        exact ⟨u-v,by omega,by omega,(Option.some.inj e).symm⟩
    · rintro ⟨n,p,e,rfl⟩
      rw [show u-v=n by omega,if_neg (Nat.ne_of_gt p)]
  have eq := ((account_iff h _).mp rfl).2.1
  rw [← eq]
  exact ⟨step ..,step ..⟩

end Dogma.Exchange.Batch.TierPrice
