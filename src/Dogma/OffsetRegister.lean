import Dogma.OffsetPortions
set_option autoImplicit false
namespace Dogma.Offset.Register
open Portions



structure Copy where
  act : Key
  text : Statement
  deriving Repr, DecidableEq
structure Registry where
  rights : Key → Option Claim
  born : Key → Option Moment
  acts : Key → Option Hearing.File
  copies : Key → Option Copy
structure Policy where
  law : Hearing.Policy := {}
  volume : Portions.Reading := .capped
  deriving Repr, DecidableEq
inductive Row where
  | delivery (paper : Key) (receivedBy : Person)
  | payment (e : Delivery)
  deriving Repr, DecidableEq
abbrev Event := Item Row

structure Ledger where
  money : Key → Nat := fun _ => 0
  offset : Key → Nat := fun _ => 0
  seen : Key → Bool := fun _ => false
def used (s : Ledger) (x : Key) := s.money x+s.offset x
def room (s : Ledger) (a : Claim) := a.b.units-used s a.b.key
def left (r : Registry) (s : Ledger) (id : Key) :=
  (r.rights id).map fun x => room s x
def Lawful (r : Registry) (s : Ledger) :=
  ∀ i c, r.rights i=some c → used s i ≤ c.b.units

inductive Change where
  | ignored | duplicate
  | paid (id n : Key)
  | stop (act : Key)
  | net (act active passive : Key) (n : Nat)
  deriving Repr, DecidableEq
def apply (s : Ledger) : Change → Ledger
  | .ignored | .duplicate => s
  | .paid k n => {s with money:=fun j => s.money j + if j=k then n else 0}
  | .stop i => {s with seen:=fun j => s.seen j || j==i}
  | .net i a b n =>
    {s with offset:=fun j => s.offset j + if j=a ∨ j=b then n else 0,seen:=fun j => s.seen j || j==i}

def recorded (r : Registry) (a : Claim) (start : Moment) :=
  r.rights a.b.key == some a && r.born a.b.key == some start &&
    match a.term with | .on u => start.through u | _ => true

def Recorded (r : Registry) (a : Claim) (start : Moment) :=
  r.rights a.b.key=some a ∧ r.born a.b.key=some start ∧
    ∀ u, a.term=.on u → start.through u=true

theorem recorded_iff (r a start) : recorded r a start=true ↔ Recorded r a start := by
  cases g : a.term <;> simp [recorded,Recorded,g,and_assoc]

theorem oneDate (r a b x y) (first : Recorded r a x) (second : Recorded r b y)
    (same : a.b.key=b.b.key) : a=b ∧ x=y := by
  obtain ⟨p,q,_⟩ := first
  rw [same] at p q
  exact ⟨Option.some.inj (p.symm.trans second.1),Option.some.inj (q.symm.trans second.2.1)⟩



def decideAct (p : Policy) (s : Ledger) (e : Event)
    (c : Copy) (who : Person) (f : Hearing.File) : Option Change := do
  let d := f.d
  let a := d.active
  let b := d.passive
  if c.act ≠ d.notice.uid ∨ c.text ≠ d.notice.what ∨ e.deal ≠ d.notice.deal ∨
      d.notice.what.received ≠ none ∨ d.notice.time.through e.time ≠ true then return ← none
  if who ≠ c.text.toParty then return .ignored
  if s.seen c.act then return .duplicate
  if p.law.view.early ≠ .whenReceived then return ← none
  let stamp := changeNotice d {c.text with received:=some e.time}
  let result := Hearing.verdict p.law {f with d:=stamp} e.time
  match result with
  | .no => return .stop c.act
  | .unknown | .conflict => none
  | .yes =>
    match decideOn p.volume (room s a) (room s b) c.text.amount with
    | .undecided => none
    | .posted n => return .net c.act a.b.key b.b.key n
    | _ => return .stop c.act

def delivered (r : Registry) (p : Policy) (s : Ledger) (e : Event)
    (paper : Key) (who : Person) : Option Change := do
  let c ← r.copies paper
  let f ← r.acts c.act
  if recorded r f.d.active f.bornActive && recorded r f.d.passive f.bornPassive then
    decideAct p s e c who f
  else none

theorem delivered_iff (r p s e paper who delta) :
    delivered r p s e paper who=some delta ↔
    ∃ c f, r.copies paper=some c ∧ r.acts c.act=some f ∧
      Recorded r f.d.active f.bornActive ∧ Recorded r f.d.passive f.bornPassive ∧
      decideAct p s e c who f=some delta := by
  simp only [delivered,bind,Option.bind_eq_some,Bool.and_eq_true,recorded_iff]
  apply exists_congr; intro c
  rw [exists_and_left]
  apply and_congr_right; intro _
  apply exists_congr; intro f
  apply and_congr_right; intro _
  split <;> rename_i h <;> simp only [Bool.and_eq_true,recorded_iff] at h
  · simp [h.1,h.2]
  · constructor
    · intro k; cases k
    · exact fun k => (h ⟨k.1,k.2.1⟩).elim

def cash (r : Registry) (s : Ledger) (e : Event) (msg : Delivery) : Option Change := do
  let a ← r.rights msg.forKey
  let start ← r.born msg.forKey
  if recorded r a start && start.through e.time &&
     a.b.direct ⟨e.uid,e.deal,e.time,msg⟩ && decide (msg.units ≤ room s a)
  then some (.paid msg.forKey msg.units) else none

theorem cash_iff (r s e msg delta) : cash r s e msg=some delta ↔
    ∃ a start, r.rights msg.forKey=some a ∧ r.born msg.forKey=some start ∧
      Recorded r a start ∧ start.through e.time=true ∧
      Qualifies a.b ⟨e.uid,e.deal,e.time,msg⟩ ∧ msg.units ≤ room s a ∧
      delta=.paid msg.forKey msg.units := by
  simp only [cash,bind,Option.bind_eq_some,Bool.and_eq_true,recorded_iff,direct_iff,decide_eq_true_eq]
  apply exists_congr; intro a
  rw [exists_and_left]
  apply and_congr_right; intro _
  apply exists_congr; intro start
  apply and_congr_right; intro _
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true,recorded_iff,direct_iff,decide_eq_true_eq] at h
  · simp [h.1.1.1,h.1.1.2,h.1.2,h.2,eq_comm]
  · constructor
    · intro k; cases k
    · exact fun k => (h ⟨⟨⟨k.1,k.2.1⟩,k.2.2.1⟩,k.2.2.2.1⟩).elim

def inspect (r : Registry) (p : Policy) (s : Ledger) (e : Event) : Option Change :=
  match e.what with
  | .delivery paper who => delivered r p s e paper who
  | .payment msg => cash r s e msg



def within (r : Registry) (s : Ledger) (k n : Nat) :=
  (r.rights k).any fun c => decide (0<n ∧ used s k+n ≤ c.b.units)
def safe (r : Registry) (s : Ledger) : Change → Bool
  | .ignored | .duplicate => true
  | .paid k n => within r s k n
  | .stop i => !s.seen i
  | .net i a b n => !s.seen i && a != b && within r s a n && within r s b n

def Sound (r : Registry) (s : Ledger) (k n : Nat) :=
  0<n ∧ ∃ c, r.rights k=some c ∧ used s k+n ≤ c.b.units
theorem within_iff (r : Registry) (s : Ledger) (k n : Nat) :
    within r s k n=true ↔ Sound r s k n := by
  cases h : r.rights k <;> simp [within,Sound,h,Option.any]

def step (r : Registry) (p : Policy) (s : Ledger) (e : Event) : Option Change := do
  let delta ← inspect r p s e
  if safe r s delta then some delta else none

theorem step_iff (r : Registry) (p : Policy) (s : Ledger) (e : Event) (c : Change) :
    step r p s e=some c ↔ inspect r p s e=some c ∧ safe r s c=true := by
  cases h : inspect r p s e <;> simp [step,h]
  rename_i a
  cases k : safe r s a <;> simp [k]
  all_goals intro g; subst c; simp [k]

def run (r : Registry) (p : Policy) : Ledger → List Event → Option Ledger
  | s,[] => some s
  | s,e::es => (step r p s e).bind fun c => run r p (apply s c) es

def through (xs : List Event) (t : Moment) := xs.filter fun e => e.time.through t
def report (r : Registry) (p : Policy) (xs : List Event) (t : Moment) :=
  let ys := through xs t
  if Trace.ordered ys then run r p {} ys else none

inductive Sequence (r : Registry) (p : Policy) : Ledger → List Event → Ledger → Prop where
  | nil (s) : Sequence r p s [] s
  | cons {s e es c z} (valid : inspect r p s e=some c) (check : safe r s c=true)
      (tail : Sequence r p (apply s c) es z) : Sequence r p s (e::es) z

theorem runs (r : Registry) (p : Policy) (s : Ledger) (ys : List Event) (z : Ledger) :
    run r p s ys=some z ↔ Sequence r p s ys z := by
  induction ys generalizing s with
  | nil =>
    constructor
    · intro h;cases Option.some.inj h; exact .nil _
    · intro h;cases h; rfl
  | cons e es ih =>
    rw [run,Option.bind_eq_some]
    constructor
    · rintro ⟨c,h,k⟩
      obtain ⟨a,b⟩ := (step_iff ..).mp h
      exact .cons a b ((ih _).mp k)
    · intro h;cases h with
      | cons a b g => exact ⟨_,(step_iff ..).mpr ⟨a,b⟩,(ih _).mpr g⟩

theorem report_iff (r : Registry) (p : Policy) (xs : List Event) (t : Moment) (z : Ledger) :
    report r p xs t = some z ↔ Trace.Admissible (through xs t) ∧ Sequence r p {} (through xs t) z := by
  rw [← Trace.ordered_iff,← runs]
  cases h : Trace.ordered (through xs t) <;> simp [report,h]
end Dogma.Offset.Register
