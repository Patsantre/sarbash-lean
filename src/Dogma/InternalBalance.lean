import Dogma.Possession



set_option autoImplicit false
namespace Dogma.Replacement
open Actor Foreign

structure DebtCredit where
  against : Bond
  amount : Nat
  allocation : Key
  deriving DecidableEq, Repr

structure Generosity where
  performer : Person
  beneficiary : Person
  debt : Key
  intent : Bool
  assented : Bool
  deriving DecidableEq, Repr

structure Facts where
  t : Tender
  received : Bool
  own : Option DebtCredit := none
  gift : Option Generosity := none
  otherCompensation : Nat := 0
  independentInterest : Bool := false
  deriving DecidableEq, Repr

def Facts.bond (f : Facts) := f.t.frame.principal
def Facts.act (f : Facts) := f.t.frame.proposal
def Facts.person (f : Facts) := f.act.what.giver
def Facts.paid (f : Facts) := if taken f.t f.received then f.act.what.units else 0

def off (f : Facts) (d : DebtCredit) :=
  (!f.t.frame.assigned || Actor.internal f.t.frame d.against) &&
  d.against.debtor == f.person && d.against.creditor == f.bond.debtor &&
  d.against.key != f.bond.key && d.against.object == f.bond.object &&
  d.against.conduct == .doAct && d.allocation == f.act.uid && decide (0 < d.amount) &&
  decide (d.amount ≤ d.against.units)

def Own (f : Facts) (d : DebtCredit) :=
  (¬ Commissioned f.t.frame ∨ Triangle f.t.frame d.against) ∧
  d.against.debtor = f.person ∧ d.against.creditor = f.bond.debtor ∧
  d.against.key ≠ f.bond.key ∧ d.against.object = f.bond.object ∧
  d.against.conduct = .doAct ∧ d.allocation = f.act.uid ∧ 0 < d.amount ∧
  d.amount ≤ d.against.units

theorem own_iff (f : Facts) (d : DebtCredit) : off f d = true ↔ Own f d := by
  simp [off,Own,← assigned_iff,triangle_iff,and_assoc]

def donation (f : Facts) (g : Generosity) :=
  g.performer == f.person && g.beneficiary == f.bond.debtor &&
  g.debt == f.bond.key && g.intent && g.assented

def Gift (f : Facts) (g : Generosity) :=
  g.performer = f.person ∧ g.beneficiary = f.bond.debtor ∧ g.debt = f.bond.key ∧
    g.intent = true ∧ g.assented = true

theorem gift_iff (f : Facts) (g : Generosity) :
    donation f g = true ↔ Gift f g := by simp [donation,Gift,and_assoc]

def covered (f : Facts) :=
  (f.own.map DebtCredit.amount).getD 0 + f.otherCompensation

def shortfall (f : Facts) : Option Nat :=
  if f.own.all (off f) && decide (covered f ≤ f.paid) then some (f.paid - covered f)
  else none

theorem gap_iff (f : Facts) (n : Nat) :
    shortfall f = some n ↔
    (∀ d, f.own = some d → Own f d) ∧ n + covered f = f.paid := by
  have u : f.own.all (off f) = true ↔ ∀ d, f.own = some d → Own f d := by
    cases f.own <;> simp [Option.all,own_iff]
  unfold shortfall
  rw [← u]
  split
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp [h.1]; omega
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨(fun e => by cases e),fun ⟨a,b⟩ => False.elim (h ⟨a,b ▸ Nat.le_add_left _ _⟩)⟩

def consistent (f : Facts) :=
  (f.own.all (off f) && decide (covered f ≤ f.paid)) &&
  (f.gift.all (fun g => donation f g && covered f == 0) && !f.t.elsewhereDefective && f.bond.debtor != f.bond.creditor && f.t.frame.intact)

def Coherent (f : Facts) :=
  (∀ d, f.own = some d → Own f d) ∧ covered f ≤ f.paid ∧
    (∀ g, f.gift = some g → Gift f g ∧ covered f = 0) ∧ f.t.elsewhereDefective = false ∧
    f.bond.debtor ≠ f.bond.creditor ∧ f.t.frame.intact=true

theorem consistent_iff (f : Facts) : consistent f = true ↔ Coherent f := by
  have u : f.own.all (off f) = true ↔ ∀ d, f.own = some d → Own f d := by
    cases f.own <;> simp [Option.all,own_iff]
  unfold consistent Coherent
  simp only [Bool.and_eq_true,u,decide_eq_true_eq]
  cases f.gift <;> simp [Option.all,gift_iff,and_assoc]

inductive Reading where
  | quotation
  | explanation
  | splitAmount
  | indivisibleAct
  deriving Repr, DecidableEq

inductive View where
  | unreconciled
  | noPerformance
  | noTransfer
  | notDetermined
  | entitled (amount : Nat)
  deriving Repr, DecidableEq

def initiative (f : Facts) := !f.t.frame.assigned && f.independentInterest && f.t.frame.intact

def solution (v : Reading) (f : Facts) :=
  if !consistent f then View.unreconciled
  else if !taken f.t f.received then .noPerformance
  else if v == .quotation then .entitled f.paid
  else if f.gift.isSome || covered f == f.paid then .noTransfer
  else if !initiative f then .notDetermined
  else if covered f == 0 then .entitled f.paid
  else match v with
    | .splitAmount => .entitled (f.paid-covered f)
    | .indivisibleAct => .noTransfer
    | _ => .notDetermined

def Executed (f : Facts) := Outsider f.t.frame ∧ Same f.t.frame ∧ f.received = true
def Voluntary (f : Facts) := (¬Commissioned f.t.frame ∧ f.independentInterest = true) ∧
  f.t.frame.intact=true
def Uncovered (f : Facts) := f.gift = none ∧ covered f ≠ f.paid

theorem paid_bounds (f : Facts) (e : Executed f) : 0 < f.paid ∧ f.paid ≤ f.bond.units := by
  have p := (receipt_iff _ _).mpr e
  simp [Facts.paid,p,Facts.act,Facts.bond]
  exact ⟨e.2.1.1.2.2.2,e.2.1.2⟩

theorem primary (v : Reading) (f : Facts) (n : Nat) :
    solution v f = .entitled n ↔
    Coherent f ∧ Executed f ∧
    ((v = .quotation ∧ n = f.paid) ∨
     (Uncovered f ∧ Voluntary f ∧
       ((covered f = 0 ∧ n = f.paid) ∨
         (v = .splitAmount ∧ covered f ≠ 0 ∧ n = f.paid-covered f)))) := by
  have t : taken f.t f.received = true ↔ Executed f := receipt_iff _ _
  have s : initiative f = true ↔ Voluntary f := by
    simp [initiative,Voluntary,← assigned_iff]
  simp only [solution,← consistent_iff,← t,← s,Uncovered]
  cases consistent f <;> cases taken f.t f.received <;> simp
  cases v <;> cases f.gift <;> cases initiative f <;> simp [eq_comm (a:=n)]
  all_goals by_cases hz : covered f = f.paid <;> simp [hz]
  all_goals by_cases h0 : covered f = 0 <;> simp [h0,eq_comm (a:=n)]

def internalBalance (f : Facts) : Option (Nat × Nat) := do
  let d ← f.own
  if consistent f && taken f.t f.received then
    some (f.bond.units-f.paid,d.against.units-d.amount)
  else none

theorem no_second (f : Facts) (v : Reading)
    (ok : Coherent f) (ex : Executed f) (author : v ≠ .quotation)
    (h : f.gift ≠ none ∨ covered f = f.paid) : solution v f = .noTransfer := by
  have pair : (f.gift.isSome || covered f == f.paid) = true := by
    cases e : f.gift <;> simp_all
  have yes : taken f.t f.received = true := (receipt_iff _ _).mpr ex
  simp only [solution,(consistent_iff f).mpr ok,yes,pair]
  simp [author]

theorem inner_iff (f : Facts) (p k : Nat) :
    internalBalance f = some (p,k) ↔
    Coherent f ∧ Executed f ∧ ∃ d, f.own = some d ∧
      p + f.paid = f.bond.units ∧ k + d.amount = d.against.units := by
  unfold internalBalance
  have key : taken f.t f.received = true ↔ Executed f := receipt_iff _ _
  cases e : f.own with
  | none => simp
  | some d =>
    change (if consistent f && taken f.t f.received then some (f.bond.units-f.paid,d.against.units-d.amount) else none) = some (p,k) ↔ _
    split
    · next h =>
      rw [Bool.and_eq_true,consistent_iff,key] at h
      have p1 := (paid_bounds f h.2).2
      have p2 := (h.1.1 d e).2.2.2.2.2.2.2.2
      simp [h.1,h.2]
      omega
    · next h =>
      rw [Bool.and_eq_true,consistent_iff,key] at h
      exact ⟨(fun ex => by cases ex),fun ⟨a,b,_⟩ => False.elim (h ⟨a,b⟩)⟩

theorem within {v : Reading} {f : Facts} {n : Nat}
    (h : solution v f = .entitled n) : 0 < n ∧ n ≤ f.paid ∧ f.paid ≤ f.bond.units := by
  obtain ⟨co,ex,g⟩ := (primary _ _ _).mp h
  obtain ⟨a,b⟩ := paid_bounds f ex
  have k := co.2.1
  rcases g with ⟨_,e⟩|⟨⟨_,m⟩,_,(⟨_,e⟩|⟨_,_,e⟩)⟩ <;> omega



def findings (v : Reading) (fs : List Facts) :=
  Joint.run fs consistent (fun f => (f.paid,solution v f))

theorem findings_iff (v : Reading) (fs : List Facts) (p n : Nat) :
    (p,View.entitled n) ∈ findings v fs ↔ ∃ f ∈ fs, f.paid = p ∧
    Coherent f ∧ Executed f ∧
      ((v = .quotation ∧ n = f.paid) ∨ (Uncovered f ∧ Voluntary f ∧
        ((covered f = 0 ∧ n = f.paid) ∨
          (v = .splitAmount ∧ covered f ≠ 0 ∧ n = f.paid-covered f)))) := by
  simp only [findings,Joint.run,List.mem_map,List.mem_filter,Prod.mk.injEq,primary,consistent_iff]
  exact ⟨fun ⟨f,⟨g,_⟩,h,x⟩ => ⟨f,g,h,x⟩,fun ⟨f,g,h,x⟩ => ⟨f,⟨g,x.1⟩,h,x⟩⟩
end Dogma.Replacement
