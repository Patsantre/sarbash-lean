import Dogma.PersonChecks
set_option autoImplicit false
namespace Dogma.Rank.Series
inductive Measure where | account | payment
  deriving Repr, DecidableEq




structure Entry where
  cash : Item Delivery
  fromReceipt : Option Key
  deriving Repr, DecidableEq

def live (c : Pact) := quoted c && !c.debtorAssent && Foreign.money c.junior.object &&
  decide (0<c.junior.units ∧ 0<c.senior.units)

theorem current (c) : live c=true ↔
    BankPair c ∧ c.debtorAssent=false ∧ (∃ n, c.junior.object=.money n) ∧
    0<c.junior.units ∧ 0<c.senior.units := by
  simp [live,quoted_iff,Foreign.money_iff,and_assoc]

def bank (c : Pact) (i : Key) : Bond :=
  ⟨c.serial,c.serial,i,.agreement,c.junior.creditor,c.senior.creditor,.doAct,
    c.junior.object,c.senior.units⟩

def good (c : Pact) (e : Entry) :=
  match e.fromReceipt with
  | none => c.junior.direct e.cash
  | some i => (bank c i).direct e.cash

def Within (c : Pact) (e : Entry) :=
  (e.fromReceipt=none ∧ Qualifies c.junior e.cash) ∨
   ∃ i, e.fromReceipt=some i ∧ Qualifies (bank c i) e.cash

theorem named (c e) : good c e=true ↔ Within c e := by
  cases k : e.fromReceipt <;> simp [good,Within,k,direct_iff]




def addDue (v : Measure) (s : Split) (before amount : Nat) :=
  match v with
  | .payment => s.owed amount
  | .account => s.owed (before+amount)-s.owed before

theorem rises (s : Split) (legal : s.legal=true) (x y : Nat) (h : x≤y) :
    s.owed x≤s.owed y := by
  cases s with
  | priority n => simp only [Split.owed];omega
  | fraction n d =>
    have pos := (of_decide_eq_true legal).1
    simp only [Split.owed]
    have w : x*n/d*d≤x*n := (Nat.le_div_iff_mul_le pos).mp (Nat.le_refl _)
    exact (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans w (Nat.mul_le_mul_right n h))

theorem bound (s : Split) (legal : s.legal=true) (x : Nat) : s.owed x≤x := by
  cases s with
  | priority k => exact Nat.min_le_right _ _
  | fraction n d =>
    have w : 0<d ∧ n≤d := of_decide_eq_true legal
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm d x]
    exact Nat.mul_le_mul_left x w.2

theorem exactQuota (s : Split) (legal : s.legal=true) (p n : Nat) :
    s.owed p+addDue .account s p n=s.owed (p+n) := by
  have q := rises s legal p (p+n) (Nat.le_add_right ..)
  simp only [addDue]
  omega




structure Book where
  paid : Nat
  reserved : Nat
  moved : Nat
  limit : Key → Nat
  drawn : Key → Nat

def zero : Book := ⟨0,0,0,fun _ => 0,fun _ => 0⟩
def more (k n : Nat) (g : Key → Nat) (i : Key) := g i + if k=i then n else 0

def enter (v : Measure) (c : Pact) (b : Book) (e : Entry) :=
  let n := e.cash.what.units
  match e.fromReceipt with
  | none =>
    let d := addDue v c.terms b.paid n
    Book.mk (b.paid+n) (b.reserved+d) b.moved (more e.cash.uid d b.limit) b.drawn
  | some i => {b with moved:=b.moved+n,drawn:=more i n b.drawn}

def enough (c : Pact) (b : Book) (e : Entry) :=
  let n := e.cash.what.units
  match e.fromReceipt with
  | none => decide (b.paid+n≤c.junior.units)
  | some i => decide (b.moved+n≤c.senior.units ∧ b.drawn i+n≤b.limit i ∧ b.moved+n≤b.reserved)

def Admissible (c : Pact) (b : Book) (e : Entry) :=
  Within c e ∧ match e.fromReceipt with
    | none => b.paid+e.cash.what.units≤c.junior.units
    | some i => b.moved+e.cash.what.units≤c.senior.units ∧
        b.drawn i+e.cash.what.units≤b.limit i ∧ b.moved+e.cash.what.units≤b.reserved

theorem mayEnter (c b e) : (good c e && enough c b e)=true ↔ Admissible c b e := by
  cases h : e.fromReceipt <;> simp [Admissible,named,enough,h]

def consume (v : Measure) (c : Pact) (b : Book) : List Entry → Option Book
  | [] => some b
  | e::es => if good c e && enough c b e then consume v c (enter v c b e) es else none

inductive Sequence (v : Measure) (c : Pact) : Book → List Entry → Book → Prop
  | done (b : Book) : Sequence v c b [] b
  | next {b e es out} (ok : Admissible c b e)
      (h : Sequence v c (enter v c b e) es out) : Sequence v c b (e::es) out

theorem sequence_iff (v c b es out) :
    consume v c b es=some out ↔ Sequence v c b es out := by
  constructor
  · induction es generalizing b with
    | nil => simp [consume];rintro rfl;exact .done _
    | cons e es ih =>
      rw [consume];split
      · next h => exact fun p => .next ((mayEnter ..).mp h) (ih _ p)
      · intro k;cases k
  · intro h
    induction h with
    | done => rfl
    | next ok _ ih => simp [consume,(mayEnter ..).mpr ok,ih]

def visible (es : List Entry) (t : Moment) := es.filter fun e => e.cash.time.through t
def read (v : Measure) (c : Pact) (es : List Entry) (t : Moment) :=
  let xs := visible es t
  if live c && Trace.ordered (xs.map Entry.cash) then consume v c zero xs else none

theorem read_iff (v c es t out) :
    read v c es t=some out ↔ live c=true ∧ Trace.Admissible ((visible es t).map Entry.cash) ∧
      Sequence v c zero (visible es t) out := by
  simp only [read,←sequence_iff,←Trace.ordered_iff]
  cases live c <;> cases Trace.ordered ((visible es t).map Entry.cash) <;> simp
end Dogma.Rank.Series
