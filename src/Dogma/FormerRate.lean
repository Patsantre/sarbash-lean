import Dogma.AmendLater




set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate

structure Price where
  principal : Nat
  percent : Nat
  due : Nat
  deriving DecidableEq, Repr


def Price.total (p : Price) := 100*p.principal + p.principal*p.percent
def Price.terms (p : Price) : Terms := ⟨p.total, p.due⟩

theorem pricing (p : Price) :
    p.total = p.principal*(100+p.percent) ∧ 100*p.principal ≤ p.total := by
  simp only [Price.total, Nat.mul_add, Nat.mul_comm p.principal 100]
  exact ⟨trivial, Nat.le_add_right ..⟩


def Price.conditions (p : Price) (d : Obligations.Surety.Deadline.Date) :
    Obligations.Surety.Change.Conditions := ⟨p.principal, 100*p.percent, .fixed d⟩

theorem basisPoints (p : Price) (d : Obligations.Surety.Deadline.Date) :
    let a := p.conditions d
    100*p.total = 10000*a.principal + a.principal*a.annualBps := by
  simp only [Price.conditions, Price.total, Nat.mul_add, ← Nat.mul_assoc,
    Nat.mul_comm p.principal 100]

structure Edition where
  key : Key
  day : Nat
  price : Price
  deriving DecidableEq, Repr




structure Loan where
  link : Chain.Parties
  first : Edition
  cut : Nat
  known : Nat
  cap : Nat
  advance : Advance := {}
  view : Chain.Later.View := .final

def Loan.file (f : Loan) : Chain.File :=
  ⟨f.link, f.first.day, f.first.price.terms,
    {f.advance with maxAmount := f.advance.maxAmount.map (100*·)}, f.cut, f.known⟩

structure Letter where
  link : Chain.Parties
  item : Specific
  exact : Price
  clear : Evidence

structure Update where
  link : Chain.Parties
  version : Edition
  timeRisk : Bool := false
  otherHarm : Bool := false
  letter : Option Letter := none

def Update.change (x : Update) : Change :=
  ⟨x.version.key, x.version.day, x.version.price.terms, x.timeRisk, x.otherHarm⟩



def Update.erase (x : Update) (yes : Bool) : Chain.Edit :=
  ⟨x.link, x.change, match yes, x.letter with
    | true, some w => [⟨w.link, w.item, w.exact.terms, .yes⟩]
    | _, _ => []⟩

def valid (f : Loan) (n : Nat) (x : Update) :=
  Chain.regular f.file n (x.erase false) && x.letter.all fun w =>
    w.link == f.link && w.item.key == x.version.key && w.exact == x.version.price &&
      decide (f.first.day ≤ w.item.received ∧ f.first.day ≤ w.item.coversFrom)

def Valid (f : Loan) (n : Nat) (x : Update) :=
  x.link = f.link ∧ n < x.version.day ∧ x.version.day ≤ f.cut ∧
  x.version.day ≤ x.version.price.due ∧ 0 < x.version.price.principal ∧
  ∀ w, x.letter = some w → w.link = f.link ∧ w.item.key = x.version.key ∧
    w.exact = x.version.price ∧ f.first.day ≤ w.item.received ∧ f.first.day ≤ w.item.coversFrom

theorem positive (p : Price) : 0 < p.total ↔ 0 < p.principal := by
  rw [(pricing p).1, Nat.mul_pos_iff_of_pos_right (by omega)]

theorem valid_iff (f n x) : valid f n x = true ↔ Valid f n x := by
  cases h : x.letter <;>
    simp [valid, Valid, Chain.regular, Loan.file, Update.erase, Update.change, Price.terms,
      h, positive, Option.all, and_assoc]



def endOf (f : Loan) (xs : List Update) : Option Nat :=
  match f.view, xs with
  | .beforeNext, y::_ => some y.version.day
  | _, _ => none

def vote (f : Loan) (stop : Option Nat) (x : Update) : Evidence :=
  match x.letter with
  | none => .no
  | some w =>
    if w.item.received ≤ f.known ∧ w.item.coversFrom ≤ f.cut ∧
        stop.all (fun d => decide (w.item.received < d ∧ w.item.coversFrom < d)) = true
    then w.clear else .no

def Timely (f : Loan) (stop : Option Nat) (w : Letter) :=
  w.item.received ≤ f.known ∧ w.item.coversFrom ≤ f.cut ∧
  ∀ d, stop = some d → w.item.received < d ∧ w.item.coversFrom < d

def Choice (f : Loan) (stop : Option Nat) (x : Update) (b : Bool) :=
  (x.letter = none ∧ b = false) ∨
  ∃ w, x.letter = some w ∧
    ((Timely f stop w ∧ w.clear.allows b = true) ∨ (¬ Timely f stop w ∧ b = false))

theorem vote_iff (f stop x b) : b ∈ (vote f stop x).options ↔ Choice f stop x b := by
  rw [Evidence.option_iff]
  cases h : x.letter with
  | none => cases b <;> simp [vote, h, Choice, Evidence.allows]
  | some w =>
    have t : stop.all (fun d => decide (w.item.received < d ∧ w.item.coversFrom < d)) = true ↔
        ∀ d, stop = some d → w.item.received < d ∧ w.item.coversFrom < d := by
      cases stop <;> simp [Option.all]
    simp only [vote, h, t]
    split
    · next u => have ok : Timely f stop w := u
                simp [Choice, h, ok]
    · next u => have late : ¬ Timely f stop w := u
                cases b <;> simp [Choice, h, late, Evidence.allows]

inductive Reason where
  | opening | specific | within | retained
  deriving DecidableEq, Repr



structure Position where
  debt : Edition
  basis : Edition
  room : Nat
  reason : Reason
  deriving DecidableEq, Repr

def start (f : Loan) : Position := ⟨f.first, f.first, f.first.price.total, .opening⟩
def Position.prior (s : Position) : Terms := ⟨s.room, s.basis.price.due⟩
def Position.erase (s : Position) : Chain.State := (s.debt.price.terms, s.prior)
def Position.payable (s : Position) (f : Loan) := min s.room (100*f.cap)

def step (f : Loan) (s : Position) (x : Update) (b : Bool) : Position :=
  if b then ⟨x.version, x.version, x.version.price.total, .specific⟩
  else if stays s.prior x.change f.file.advance then
    ⟨x.version, x.version, x.version.price.total, .within⟩
  else ⟨x.version, s.basis, min s.room x.version.price.total, .retained⟩



def Rule (f : Loan) (s : Position) (x : Update) (b : Bool) (z : Position) :=
  z.debt = x.version ∧
  (((b = true ∧ z.reason = .specific ∨
      b = false ∧ Safe s.prior x.change f.file.advance ∧ z.reason = .within) ∧
    z.basis = x.version ∧ z.room = x.version.price.total) ∨
   (b = false ∧ ¬ Safe s.prior x.change f.file.advance ∧ z.reason = .retained ∧
    z.basis = s.basis ∧ z.room = min s.room x.version.price.total))

theorem step_iff (f s x b z) : step f s x b = z ↔ Rule f s x b z := by
  cases z
  cases b <;> cases h : stays s.prior x.change f.file.advance <;>
    simp [step, Rule, ← scope_iff, h, eq_comm, and_comm, and_left_comm, and_assoc]

theorem freedom (f s x b) : (step f s x b).debt = x.version :=
  ((step_iff ..).mp rfl).1

theorem retained_iff (f s x b) :
    (step f s x b).reason = .retained ↔
    b = false ∧ ¬ Safe s.prior x.change f.file.advance := by
  cases b <;> cases h : stays s.prior x.change f.file.advance <;>
    simp [step, ← scope_iff, h]

def Adverse (s : Position) (x : Update) :=
  s.room < x.version.price.total ∨ x.timeRisk = true ∨ x.otherHarm = true

theorem adverse_iff (s x) : ¬ Safe s.prior x.change {} ↔ Adverse s x := by
  cases t : x.timeRisk <;> cases o : x.otherHarm <;>
    simp [Adverse, Safe, DateRange, Position.prior, Update.change, Price.terms, t, o] <;> omega

theorem former_iff (f s x b) (blank : f.advance = {}) :
    (step f s x b).reason = .retained ↔ b = false ∧ Adverse s x := by
  rw [retained_iff]
  have u : f.file.advance = {} := by simp [Loan.file, blank]
  rw [u, adverse_iff]

theorem former_terms (f s x b z) (blank : f.advance = {})
    (no : b = false) (harm : Adverse s x) :
    step f s x b = z ↔ z.debt = x.version ∧ z.basis = s.basis ∧
      z.room = min s.room x.version.price.total ∧ z.reason = .retained := by
  have h := ((retained_iff ..).mp ((former_iff f s x b blank).mpr ⟨no, harm⟩)).2
  rw [step_iff]
  simp [Rule, no, h, and_comm, and_left_comm, and_assoc]

end Dogma.Personal.Amend.FormerRate
