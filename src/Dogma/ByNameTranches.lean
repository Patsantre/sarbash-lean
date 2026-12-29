import Dogma.OpenTranchesClaims



set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches.Named
open Book Book.Account
def assign (v : Form) :=
  let ids := v.parts.map Part.who
  (!v.limited && v.parts.isEmpty) ||
    (EventKeys.distinct ids &&
      ids.all (fun i => decide (i ∈ v.header.members)) &&
      v.header.members.all (fun i => decide (i ∈ ids)))
def Layout (v : Form) :=
  0 < v.header.debt.units ∧ sum Part.face v.parts ≤ v.header.debt.units ∧
  ((v.limited=false ∧ v.parts=[]) ∨
    (EventKeys.Unique (v.parts.map Part.who) ∧
      ∀ i, i ∈ v.parts.map Part.who ↔ i ∈ v.header.members)) ∧
  (v.limited=true → ∀ z ∈ v.parts, 0<z.face)
def fits (v : Form) :=
  decide (0<v.header.debt.units) && decide (sum Part.face v.parts≤v.header.debt.units) &&
    assign v && (!v.limited || v.parts.all (fun z => decide (0<z.face)))
theorem fits_iff (v) : fits v=true ↔ Layout v := by
  have empty : v.parts.isEmpty=true ↔ v.parts=[] := by cases v.parts <;> simp [List.isEmpty]
  have pair (a b : List Person) : ((∀ i ∈ a, i ∈ b) ∧ (∀ i ∈ b, i ∈ a)) ↔
      (∀ i, i ∈ a ↔ i ∈ b) := by
    constructor
    · exact fun h i => ⟨h.1 i,h.2 i⟩
    · exact fun h => ⟨fun i => (h i).mp,fun i => (h i).mpr⟩
  unfold Layout
  rw [←pair]
  cases e : v.limited <;> simp [fits,assign,e,empty,EventKeys.distinct_iff,
    List.all_eq_true,and_assoc]
structure Opening where
  birth : Moment
  prepayment : Key → Evidence
def timely (o : Opening) (c : File) (e : Line) :=
  c.start.earlier e.time ||
    (e.time.earlier c.start && e.what.delivery.giver==c.v.header.debt.debtor &&
       o.prepayment e.uid==.yes)
def Recorded (o : Opening) (c : File) (r : Rule) (e : Line) :=
  Posted (ledger c.v) r o.birth e ∧
    (c.start.earlier e.time=true ∨
      (e.time.earlier c.start=true ∧ e.what.delivery.giver=c.v.header.debt.debtor ∧
        o.prepayment e.uid=.yes))
def valid (o : Opening) (c : File) (r : Rule) :=
  o.birth.through c.start && c.start.through c.stop && Cession.onMoney c.v.header.debt &&
    Trace.ordered (past c.lines c.stop) &&
    EventKeys.disjoint (c.signs.filter fun s => s.time.through c.start) (past c.lines c.stop) &&
    (receipts c.lines c.stop).all (fun e =>
      belongs (ledger c.v) r o.birth e && timely o c e)
def Dated (o : Opening) (c : File) (r : Rule) :=
  o.birth.through c.start=true ∧ c.start.through c.stop=true ∧
  Cession.onMoney c.v.header.debt=true ∧ Trace.Admissible (past c.lines c.stop) ∧
  (∀ x ∈ c.signs, x.time.through c.start=true → ∀ e ∈ c.lines,
    e.time.through c.stop=true → x.uid≠e.uid) ∧
  ∀ e ∈ receipts c.lines c.stop, Recorded o c r e
theorem trace (o c r) : valid o c r=true ↔ Dated o c r := by
  simp [valid,Dated,Recorded,timely,Trace.ordered_iff,EventKeys.disjoint_iff,List.all_eq_true,
    past,List.mem_filter,Book.Account.posted,and_assoc]
structure Basis (o : Opening) (c : File) (r : Rule) : Prop where
  current : Current c.v c.signs c.start c.force
  layout : Layout c.v
  mode : Mode c.v r
  dated : Dated o c r
  correct : ∀ e ∈ receipts c.lines c.stop, Allocation.Correct (ledger c.v) r c.sheet e
  bounded : ∀ z ∈ (ledger c.v).parts, posted c z.who ≤ z.face
def ready (o : Opening) (c : File) (r : Rule) (ask : List Person) :=
  selected c.v c.signs c.start c.force && fits c.v && valid o c r &&
  (receipts c.lines c.stop).all (Allocation.valid (ledger c.v) r c.sheet) &&
  (ledger c.v).parts.all (fun z => decide (posted c z.who ≤ z.face)) &&
  !ask.isEmpty && ask.all fun i => decide (i ∈ c.v.header.debt.debtor :: c.v.header.members)
def run (o : Opening) (c : File) (ask : List Person) : Option Nat :=
  (read c.v).bind fun r =>
    if ready o c r ask then
      some (capacity r c.v.header.debt.debtor ask (posted c) (ledger c.v).parts)
    else none
theorem ready_iff (o c r ask) :
    read c.v = some r ∧ ready o c r ask = true ↔ Basis o c r ∧ Eligible c.v ask := by
  have ne : (!ask.isEmpty) = true ↔ ask ≠ [] := by cases ask <;> simp [List.isEmpty]
  simp only [mode_iff, ready, Bool.and_eq_true, selected_iff, fits_iff, trace,
    List.all_eq_true, Allocation.correct_iff, decide_eq_true_eq, ne, Eligible, and_assoc]
  constructor
  · rintro ⟨m, a, f, k, j, b, h⟩
    exact ⟨⟨a, f, m, k, j, b⟩, h⟩
  · rintro ⟨⟨a, f, m, k, j, b⟩, h⟩
    exact ⟨m, a, f, k, j, b, h⟩
theorem capacity_iff (o c ask n) :
    run o c ask = some n ↔ ∃ r, Basis o c r ∧ Eligible c.v ask ∧
      n = capacity r c.v.header.debt.debtor ask (posted c) (ledger c.v).parts := by
  simp only [run, Option.bind_eq_some]
  constructor
  · rintro ⟨r, m, e⟩
    split at e
    · have a := (ready_iff ..).mp ⟨m, by assumption⟩
      exact ⟨r, a.1, a.2, (Option.some.inj e).symm⟩
    · cases e
  · rintro ⟨r, f, g, rfl⟩
    have a := (ready_iff ..).mpr ⟨f, g⟩
    exact ⟨r, a.1, if_pos a.2⟩
end Dogma.Personal.Team.OpenTranches.Named
