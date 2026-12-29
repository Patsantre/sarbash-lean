import Dogma.Quality
import Dogma.First



set_option autoImplicit false
namespace Dogma.Timing

inductive Basis where
  | contract | legislation | custom | ordinary | nature
  deriving DecidableEq, Repr
inductive UnitOfTime where | years | months | weeks | days | hours
  deriving DecidableEq, Repr

inductive Form where
  | date
  | duration (scale : UnitOfTime)
  | event (inevitable : Bool)
  | dependent (scale : UnitOfTime)
  | unscheduled
  | demand
  deriving DecidableEq, Repr

inductive Kind where | definite | condition | combined | callable
  deriving DecidableEq, Repr

def kind : Form → Kind
  | .date | .duration _ | .event true => .definite
  | .event false => .condition
  | .dependent _ => .combined
  | .unscheduled | .demand => .callable

theorem pure_iff (f : Form) :
    kind f = .definite ↔ f = .date ∨ (∃ u, f = .duration u) ∨ f = .event true := by
  cases f <;> simp [kind]
  next b => cases b <;> simp [kind]

theorem other_iff (f : Form) :
    (kind f = .condition ↔ f = .event false) ∧
    (kind f = .combined ↔ ∃ u, f = .dependent u) ∧
    (kind f = .callable ↔ f = .unscheduled ∨ f = .demand) := by
  cases f <;> simp [kind]
  next b => cases b <;> simp [kind]

structure Window where
  start : Nat
  last : Nat
  deriving DecidableEq, Repr

def day (n : Nat) : Window := ⟨n,n⟩
def after (n k : Nat) : Window := ⟨n+1,n+k⟩
def includes (w : Window) (x : Moment) := decide (w.start ≤ x.day ∧ x.day ≤ w.last)

theorem exactly (w : Window) (x : Moment) :
    includes w x = true ↔ w.start ≤ x.day ∧ x.day ≤ w.last := by
  simp [includes]
theorem only_day (n : Nat) (x : Moment) :
    includes (day n) x = true ↔ x.day = n := by
  rw [exactly]
  change n ≤ x.day ∧ x.day ≤ n ↔ _
  omega
theorem after_iff (n k : Nat) (x : Moment) :
    includes (after n k) x = true ↔ n < x.day ∧ x.day ≤ n+k := by
  rw [exactly]
  rfl

structure Clause where
  basis : Basis
  form : Form
  fixed : Option Window
  deriving Repr, DecidableEq

inductive View where | waiting | demand | wrong | before | now | past
  deriving Repr, DecidableEq

def phase (r : Clause) (x : Moment) : View :=
  match r.fixed with
  | none => if kind r.form == .callable then View.demand else .waiting
  | some w =>
    if w.last < w.start then .wrong
    else if x.day < w.start then .before
    else if w.last < x.day then .past else .now

theorem now_iff (r : Clause) (x : Moment) :
    phase r x = .now ↔ ∃ w, r.fixed = some w ∧ w.start ≤ x.day ∧ x.day ≤ w.last := by
  cases h : r.fixed with
  | none => simp [phase,h]; split <;> simp
  | some w =>
    simp [phase,h]
    repeat' first | split | simp | omega

theorem demand_iff (r : Clause) (x : Moment) :
    phase r x = .demand ↔ r.fixed = none ∧ (r.form = .unscheduled ∨ r.form = .demand) := by
  cases h : r.fixed with
  | none => by_cases z : r.form = .unscheduled
            · simp [phase,h,z,kind]
            · simp [phase,h,(other_iff _).2.2,z]
  | some w => simp [phase,h]; repeat' first | split | simp



def order (b : Bond) (rules : List Standard.Rule) (w : Window) (e : Quality.Event) :
    Quality.Order := ⟨b,⟨w.last,e.act.time.pos⟩,rules⟩

def timelyTender (v : Standard.Reading) (b : Bond) (rules : List Standard.Rule)
    (w : Window) (e : Quality.Event) :=
  includes w e.act.time && (Quality.inspect v (order b rules w e) e).conforms

theorem tender_iff (v : Standard.Reading) (b : Bond) (rules : List Standard.Rule)
    (w : Window) (e : Quality.Event) :
    timelyTender v b rules w e = true ↔
    w.start ≤ e.act.time.day ∧ e.act.time.day ≤ w.last ∧ Qualifies b e.act ∧
      e.act.what.units = b.units ∧ Standard.Allowed v rules e.place := by
  rw [timelyTender,Bool.and_eq_true,exactly,Quality.conformity_iff]
  simp [Quality.Exact,order,and_assoc]
  intros
  omega

def machine (paid elapsed limit : Nat) (issuedAt : Option Nat) :=
  decide (0 < paid ∧ limit < elapsed) && !issuedAt.any (fun n => decide (n ≤ limit))

theorem machine_iff (paid elapsed limit : Nat) (issuedAt : Option Nat) :
    machine paid elapsed limit issuedAt = true ↔
    0 < paid ∧ limit < elapsed ∧ ∀ m, issuedAt = some m → limit < m := by
  cases issuedAt <;> simp [machine,Option.any,and_assoc]

theorem half_hour (limit : Nat) (short : limit < 30) :
    machine 1 30 limit none = true := by simp [machine,short,Option.any]

theorem examples :
    phase ⟨.contract,.date,some (day 3)⟩ ⟨3,30⟩ = .now ∧
    phase ⟨.legislation,.duration .days,some ⟨2,4⟩⟩ ⟨3,0⟩ = .now ∧
    phase ⟨.ordinary,.duration .days,some ⟨2,4⟩⟩ ⟨2,0⟩ = .now ∧
    phase ⟨.custom,.duration .days,some ⟨2,4⟩⟩ ⟨4,1⟩ = .now ∧
    phase ⟨.custom,.duration .days,some ⟨2,4⟩⟩ ⟨1,1⟩ = .before ∧
    phase ⟨.custom,.duration .days,some ⟨2,4⟩⟩ ⟨5,0⟩ = .past ∧
    phase ⟨.contract,.dependent .days,none⟩ ⟨9,0⟩ = .waiting ∧
    phase ⟨.contract,.unscheduled,none⟩ ⟨9,0⟩ = .demand ∧
    phase ⟨.contract,.event true,none⟩ ⟨9,0⟩ = .waiting ∧
    kind (.event false) = .condition ∧ machine 1 3 3 none = false ∧
    machine 1 30 3 (some 3) = false ∧ machine 1 30 3 (some 4) = true := by decide

end Dogma.Timing
