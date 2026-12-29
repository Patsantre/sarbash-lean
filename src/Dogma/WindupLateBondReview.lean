import Dogma.WindupLateBond





set_option autoImplicit false
namespace Dogma.Windup.Duty.LateBond

structure Grant where
  archive : Document.Archive
  permission : Evidence

abbrev Grant.bond (g : Grant) := g.archive.deed.promise

variable (x : Packet) (c s : Moment) (g : Grant)



def issued :=
  let p := g.bond
  Document.admissible g.archive x.debt s &&
  x.debt.key == p.debt && p.lender == x.debt.creditor &&
  p.guarantor != x.debt.creditor && p.guarantor != x.debt.debtor &&
  p.warranty != x.debt.key && decide (0 < p.cap) &&
  x.sheet.opening.when.earlier p.opens && p.opens.through p.closes && p.opens.through c

def Issued : Prop :=
  let p := g.bond
  Document.Refers g.archive x.debt s ∧
  x.debt.key = p.debt ∧ p.lender = x.debt.creditor ∧
  p.guarantor ≠ x.debt.creditor ∧ p.guarantor ≠ x.debt.debtor ∧
  p.warranty ≠ x.debt.key ∧ 0 < p.cap ∧
  x.sheet.opening.when.earlier p.opens = true ∧
  p.opens.through p.closes = true ∧ p.opens.through c = true

theorem issued_iff : issued x c s g = true ↔ Issued x c s g := by
  simp [issued, Issued, Document.refers_iff, and_assoc]

def Full : Prop := Counts x c ∧ x.pay.what.units = x.debt.units




def arises :=
  issued x c s g && g.permission == .yes &&
  !(x.target == x.debt && (posting x).through g.bond.opens &&
    x.pay.what.units == x.debt.units)

def Arises : Prop :=
  Issued x c s g ∧ g.permission = .yes ∧ ¬ Full x g.bond.opens

theorem arises_iff : arises x c s g = true ↔ Arises x c s g := by
  simp only [arises, Arises, Full, Counts, Bool.and_eq_true, issued_iff, beq_iff_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, posting_iff, and_assoc]

def InTerm : Prop := Arises x c s g ∧ c.through g.bond.closes = true

structure Report where
  account : Row
  creditedAt : Option Moment
  issuedAt : Option Moment
  permission : Evidence
  aroseAt : Option Moment
  guarantee : Option Answer
  deriving Repr, DecidableEq



def Report.lapsedAt (r : Report) : Option Moment :=
  if r.guarantee.map Answer.effect == some .paid then r.creditedAt else none

def report : Report :=
  let f := posted x c
  let r := row f c x.debt
  let u := g.archive.file
  ⟨r, if 0 < r.paid then some (posting x) else none,
   if issued x c s g then some g.bond.opens else none, g.permission,
   if arises x c s g then some g.bond.opens else none,
   if arises x c s g && c.through g.bond.closes then
     some ⟨r, stake f c x.debt u, effect f c s x.debt u⟩
   else none⟩

def read : Option Report :=
  if valid x c s then some (report x c s g) else none


def Settled (r : Row) : Prop :=
  ((Counts x c ∧ r.paid = x.pay.what.units) ∨ (¬ Counts x c ∧ r.paid = 0)) ∧
  r.paid + r.gap = x.debt.units ∧
  (if r.paid < x.debt.units then r.duty = some {x.debt with units := r.gap}
   else r.duty = none)

def Date (p : Prop) (t : Moment) (v : Option Moment) : Prop :=
  (p ∧ v = some t) ∨ (¬p ∧ v = none)

def Explains (r : Row) (z : Answer) : Prop :=
  z.account = r ∧ z.stakeBeforeLiquidation = min g.bond.cap r.gap ∧
  ((Full x c ∧ z.effect = .paid) ∨ (¬ Full x c ∧ z.effect = .inProcess))

def Spec (r : Report) : Prop :=
  Admissible x c s ∧ Settled x c r.account ∧
  Date (Counts x c) (posting x) r.creditedAt ∧
  Date (Issued x c s g) g.bond.opens r.issuedAt ∧ r.permission = g.permission ∧
  Date (Arises x c s g) g.bond.opens r.aroseAt ∧
  ((InTerm x c s g ∧ ∃ z, r.guarantee = some z ∧ Explains x c g r.account z) ∨
   (¬ InTerm x c s g ∧ r.guarantee = none))

variable {x c s g}

theorem settled_iff (k : Admissible x c s) (r : Row) :
    row (posted x c) c x.debt = r ↔ Settled x c r := by
  obtain ⟨a,m,o⟩ := postedFacts k
  rw [row_eq a m, Accounted, receipt_iff k, Settled, o]
  simp

theorem positive_iff (k : Admissible x c s) :
    0 < (row (posted x c) c x.debt).paid ↔ Counts x c := by
  have pos := k.direct.2.2.2
  rcases ((settled_iff k _).mp rfl).1 with ⟨u,e⟩ | ⟨u,e⟩ <;> simp [u,e,pos]

theorem full_iff (k : Admissible x c s) :
    (row (posted x c) c x.debt).gap = 0 ↔ Full x c := by
  have pos := (k.raw.started.debt k.debt).2.2.2.2
  obtain ⟨got,total,_⟩ := (settled_iff k _).mp rfl
  unfold Full
  rcases got with ⟨u,e⟩ | ⟨u,e⟩ <;> simp [u] <;> omega

theorem purpose_iff (k : Admissible x c s) (i : InTerm x c s g) :
    stake (posted x c) c x.debt g.archive.file = 0 ↔ Full x c := by
  have pos : 0 < g.archive.file.surety.cap := i.1.1.2.2.2.2.2.2.1
  rw [stake_eq, ← full_iff k]
  omega

private theorem date_iff {b : Bool} {p : Prop} (h : b = true ↔ p) (t : Moment)
    (v : Option Moment) :
    (if b then some t else none) = v ↔ Date p t v := by
  cases b <;> simp [Date, ← h, eq_comm]

private theorem guarantee_iff (k : Admissible x c s) (g : Grant) (v : Option Answer) :
    (report x c s g).guarantee = v ↔
    (InTerm x c s g ∧ ∃ z, v = some z ∧
        Explains x c g (row (posted x c) c x.debt) z) ∨
    (¬ InTerm x c s g ∧ v = none) := by
  have gate : (arises x c s g && c.through g.bond.closes) = true ↔ InTerm x c s g := by
    rw [Bool.and_eq_true, arises_iff, InTerm]
  by_cases i : InTerm x c s g
  · have o := (postedFacts k).2.2
    have size := stake_eq (posted x c) c x.debt g.archive.file
    have eq : g.archive.file.surety.cap = g.bond.cap := rfl
    cases v with
    | none => simp [report, gate, i]
    | some z =>
      obtain ⟨r,n,w⟩ := z
      by_cases h : Full x c
      · simp only [report, if_pos (gate.mpr i), effect, if_pos ((purpose_iff k i).mpr h)]
        simp [Explains, i, h, size, eq, eq_comm (a := r), eq_comm (a := n), eq_comm (a := w)]
      have nz := mt (purpose_iff k i).mp h
      simp only [report, if_pos (gate.mpr i), effect, if_neg nz, o]
      simp [Explains, i, h, size, eq, eq_comm (a := r), eq_comm (a := n), eq_comm (a := w)]
  simp only [report, if_neg (mt gate.mp i), i, false_and, not_false_eq_true, true_and,
    false_or, eq_comm (a := v)]



theorem read_iff (x : Packet) (c s : Moment) (g : Grant) (r : Report) :
    read x c s g = some r ↔ Spec x c s g r := by
  by_cases k : Admissible x c s
  · have amount : (decide (0 < (row (posted x c) c x.debt).paid)) = true ↔ Counts x c :=
      (decide_eq_true_iff _).trans (positive_iff k)
    have credit (t : Option Moment) :
        (report x c s g).creditedAt = t ↔ Date (Counts x c) (posting x) t := by
      simpa only [report, decide_eq_true_eq] using date_iff amount (posting x) t
    cases r with
    | mk row' paid made permission attached result =>
      simp only [read, if_pos ((valid_iff ..).mpr k), Option.some.injEq, Spec, k,
        true_and, ← settled_iff k, ← credit, ← date_iff (issued_iff x c s g),
        ← date_iff (arises_iff x c s g)]
      by_cases a : row (posted x c) c x.debt = row'
      · subst row'
        rw [← guarantee_iff k]
        simp only [report, Report.mk.injEq, true_and, eq_comm (a := permission)]
      simp [report, a]
  simp [read, valid_iff, Spec, k]

end Dogma.Windup.Duty.LateBond
