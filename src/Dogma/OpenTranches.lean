import Dogma.TeamAllocationAll





set_option autoImplicit false

namespace Dogma.Personal.Team.OpenTranches
open Book Book.Account


def signed (v : Form) (s : List Sign) (u : Moment) :=
  Act.common v.header (s.map project) u &&
    (v.header.debt.creditor :: v.header.members).all (accepts v s u)

def Consent (v : Form) (s : List Sign) (u : Moment) :=
  Act.Given v.header (s.map project) u ∧
  ∀ i ∈ v.header.debt.creditor :: v.header.members,
    ∃ x ∈ s, x.time.through u = true ∧ x.deal = v.header.debt.deal ∧ x.what = (i,v)

theorem signed_iff (v s u) : signed v s u = true ↔ Consent v s u := by
  simp only [signed, Consent, Bool.and_eq_true, Act.common_iff, List.all_eq_true,
    accepts, List.any_eq_true, beq_iff_eq, and_assoc]



def selected (v : Form) (s : List Sign) (u : Moment) (force : Option Form) :=
  signed v s u &&
    match force with
    | some w => w == v
    | none => s.all fun x =>
      let w := x.what.2
      if Edition.key w = Edition.key v ∧ signed w s u = true then w == v else true

def Current (v : Form) (s : List Sign) (u : Moment) (force : Option Form) :=
  Consent v s u ∧
    match force with
    | some w => w = v
    | none => ∀ w, Edition.key w = Edition.key v → Consent w s u → w = v

theorem selected_iff (v s u f) : selected v s u f = true ↔ Current v s u f := by
  cases f with
  | some w => simp [selected, Current, signed_iff]
  | none =>
    simp only [selected, Current, Bool.and_eq_true, signed_iff, List.all_eq_true]
    apply and_congr_right
    intro _
    constructor
    · intro all w key hw
      obtain ⟨x, hx, _, _, e⟩ := hw.2 w.header.debt.creditor (by simp)
      simpa [e, key, (signed_iff ..).mpr hw] using all x hx
    · intro unique x _
      split
      · rename_i h
        exact (beq_iff_eq ..).mpr (unique _ h.1 ((signed_iff ..).mp h.2))
      · rfl


def unlimited (a : Act.Terms) : Form := ⟨a, [], false, .silent⟩




def Shape (v : Form) :=
  0 < v.header.debt.units ∧ sum Part.face v.parts ≤ v.header.debt.units ∧
  ((v.limited = false ∧ v.parts = []) ∨ v.parts.map Part.who = v.header.members) ∧
  (v.limited = true → ∀ z ∈ v.parts, 0 < z.face)

def fits (v : Form) :=
  decide (0 < v.header.debt.units) &&
  decide (sum Part.face v.parts ≤ v.header.debt.units) &&
  ((!v.limited && v.parts.isEmpty) || v.parts.map Part.who == v.header.members) &&
  (!v.limited || v.parts.all fun z => decide (0 < z.face))

theorem fits_iff (v) : fits v = true ↔ Shape v := by
  cases v with
  | mk a zs l change =>
    cases l <;> cases zs <;> simp [fits, Shape, List.all_eq_true, List.isEmpty, and_assoc]

theorem noParts (a : Act.Terms) : Shape (unlimited a) ↔ 0 < a.debt.units := by
  simp [Shape, unlimited, sum]




def gap (v : Form) := v.header.debt.units - sum Part.face v.parts

def ledger (v : Form) : Form :=
  if sum Part.face v.parts = v.header.debt.units then v
  else {v with parts := ⟨v.header.debt.debtor, gap v⟩ :: v.parts}

structure File where
  v : Form
  signs : List Sign
  start : Moment
  stop : Moment
  lines : List Line
  force : Option Form := none
  sheet : Allocation.Sheet := Allocation.single

def posted (c : File) := Allocation.amount c.sheet c.lines c.stop
def received (c : File) := total (fun _ => true) (receipts c.lines c.stop)

def Eligible (v : Form) (ask : List Person) :=
  ask ≠ [] ∧ ∀ i ∈ ask, i ∈ v.header.debt.debtor :: v.header.members

def Mode (v : Form) : Rule → Prop
  | .all => v.limited = false ∧ v.change = .silent
  | .each => v.limited = true ∧ v.change = .silent
  | .overlap p => v.limited = true ∧ v.change = .common p ∧ p ∈ v.header.members ∧
      ∀ z ∈ v.parts, ∀ y ∈ v.parts, z.face = y.face

theorem mode_iff (v r) : read v = some r ↔ Mode v r := by
  cases r with
  | all => exact defaultFull _
  | each => exact defaultParts _
  | overlap p => exact exception _ _


structure Facts (c : File) (r : Rule) : Prop where
  current : Current c.v c.signs c.start c.force
  shape : Shape c.v
  mode : Mode c.v r
  fair : Fair (ledger c.v) c.signs c.start c.stop r c.lines
  correct : ∀ e ∈ receipts c.lines c.stop, Allocation.Correct (ledger c.v) r c.sheet e
  bounded : ∀ z ∈ (ledger c.v).parts, posted c z.who ≤ z.face

def ready (c : File) (r : Rule) (ask : List Person) :=
  selected c.v c.signs c.start c.force && fits c.v &&
  checks (ledger c.v) c.signs c.start c.stop r c.lines &&
  (receipts c.lines c.stop).all (Allocation.valid (ledger c.v) r c.sheet) &&
  (ledger c.v).parts.all (fun z => decide (posted c z.who ≤ z.face)) &&
  !ask.isEmpty && ask.all fun i => decide (i ∈ c.v.header.debt.debtor :: c.v.header.members)

def run (c : File) (ask : List Person) : Option Nat :=
  (read c.v).bind fun r =>
    if ready c r ask then
      some (capacity r c.v.header.debt.debtor ask (posted c) (ledger c.v).parts)
    else none

theorem ready_iff (c r ask) :
    read c.v = some r ∧ ready c r ask = true ↔ Facts c r ∧ Eligible c.v ask := by
  have ne : (!ask.isEmpty) = true ↔ ask ≠ [] := by cases ask <;> simp [List.isEmpty]
  simp only [mode_iff, ready, Bool.and_eq_true, selected_iff, fits_iff, fair_iff,
    List.all_eq_true, Allocation.correct_iff, decide_eq_true_eq, ne, Eligible, and_assoc]
  constructor
  · rintro ⟨m, a, f, k, j, b, h⟩
    exact ⟨⟨a, f, m, k, j, b⟩, h⟩
  · rintro ⟨⟨a, f, m, k, j, b⟩, h⟩
    exact ⟨m, a, f, k, j, b, h⟩

theorem capacity_iff (c ask n) :
    run c ask = some n ↔ ∃ r, Facts c r ∧ Eligible c.v ask ∧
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

theorem exclusive {a b : File} {xs ys n m} (h : run a xs = some n) (k : run b ys = some m)
    (s : a.signs = b.signs) (u : a.start = b.start) (w : a.force = b.force)
    (key : Edition.key a.v = Edition.key b.v) : a.v = b.v := by
  obtain ⟨_, f, _⟩ := (capacity_iff ..).mp h
  obtain ⟨_, g, _⟩ := (capacity_iff ..).mp k
  have p := f.current
  have q := g.current
  rw [s,u,w] at p
  cases e : b.force <;> rw [e] at p q
  · exact q.2 _ key p.1
  · exact p.2.symm.trans q.2

theorem noJoint {c : File} (missing : Act.common c.v.header (c.signs.map project) c.start = false)
    (ask) : run c ask = none := by
  cases h : run c ask with
  | none => rfl
  | some n =>
    obtain ⟨_, f, _⟩ := (capacity_iff ..).mp h
    have common := (Act.common_iff ..).mpr f.current.1.1
    simp [missing] at common

end Dogma.Personal.Team.OpenTranches
