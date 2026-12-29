import Dogma.BankPurportRule





set_option autoImplicit false

namespace Dogma.Guarantee.BankPurport
open Issuance Issuance.Sole Issuance.Sole.Accessory

structure Loan where
  main : Bond
  request : Order
  due : Moment
  cash : List (Item Delivery)

def asSale (x : Facts) (l : Loan) (p : Bool) : Sale :=
  ⟨fileWith x p, l.main, l.request, l.due, l.cash⟩

def nominalAt (r : Reading) (x : Facts) : Option Nat := do
  let p ← forRule r x
  nominal (fileWith x p)

def evaluate (r : Reading) (x : Facts) (l : Loan) : Option (Nat × Nat) := do
  let p ← forRule r x
  result (asSale x l p)

theorem legacy (r : Reading) (x : Facts) (l : Loan) (p : Bool)
    (h : forRule r x = some p) :
    evaluate r x l = result (asSale x l p) := by rw [evaluate, h]; rfl



def Priced (x : Facts) (n : Nat) : Prop :=
  0 < n ∧ Intake.inspect (Intake.original x.sent)
    (Intake.chronology x.sent silent x.asOf) x.asOf = .nominal n

theorem possible_iff (x : Facts) (p : Bool) (n : Nat) :
    Possible (fileWith x p) n ↔ InScope x ∧ p = true ∧ Favorable x ∧ Priced x n := by
  simp only [Possible, ← Intake.documented]
  change (Authentic (fileWith x false) ∧ x.paper.text.issuerKind = .other ∧
    Complete x.paper.text ∧ (x.free == .yes) = true ∧ p = true ∧ Favorable x ∧
    0 < n ∧ Intake.inspect (substitute x.paper.text)
      (Intake.chronology x.sent silent x.asOf) x.asOf = .nominal n) ↔ _
  rw [beq_iff_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,k⟩
    refine ⟨⟨a,b,c,d⟩,e,f,g,?_⟩
    have eq : substitute x.paper.text = Intake.original x.sent := a.2.2.1
    rw [← eq]
    exact k
  · rintro ⟨⟨a,b,c,d⟩,e,f,g,k⟩
    refine ⟨a,b,c,d,e,f,g,?_⟩
    have eq : substitute x.paper.text = Intake.original x.sent := a.2.2.1
    rw [eq]
    exact k

theorem nominal_iff (r : Reading) (x : Facts) (n : Nat) :
    nominalAt r x = some n ↔ Justified r x ∧ Priced x n := by
  have yes : forRule r x = some true ↔ Basis r x := forRule_iff r x true
  rw [nominalAt, Justified, ← yes]
  cases f : forRule r x with
  | none => simp
  | some p =>
    change nominal (fileWith x p) = some n ↔ _
    rw [eligible, possible_iff]
    simp only [prior_scope f, true_and, Option.some.injEq, and_assoc]



def Linked (x : Facts) (l : Loan) : Prop :=
  issue .applicant x.sent.text l.main l.request = true ∧
  (∃ c, l.main.object = Object.money c ∧ x.sent.text.object = .money c) ∧
  l.main.conduct = .doAct ∧ 0 < l.main.units ∧ l.due.through x.asOf = true ∧
  Trace.Admissible l.cash ∧ ∀ e ∈ l.cash, e.time.through x.asOf = true

theorem linked_iff (x : Facts) (l : Loan) (p : Bool) :
    valid (asSale x l p) = true ↔ Linked x l := by
  simp only [valid, asSale, fileWith, Linked, Bool.and_eq_true, money_iff,
    beq_iff_eq, decide_eq_true_eq, Trace.ordered_iff, List.all_eq_true, and_assoc]

theorem evaluate_iff (r : Reading) (x : Facts) (l : Loan) (n k : Nat) :
    evaluate r x l = some (n,k) ↔
      Justified r x ∧ Priced x n ∧ Linked x l ∧
      ∃ v, Received l.main x.asOf l.cash v ∧ min n (l.main.units - v) = k := by
  rw [← and_assoc, ← and_assoc, ← nominal_iff]
  unfold evaluate nominalAt
  cases forRule r x with
  | none => simp
  | some p =>
    change result (asSale x l p) = some (n,k) ↔
      (nominal (fileWith x p) = some n ∧ Linked x l) ∧ _
    rw [exactResult, linked_iff, eligible]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨b,a⟩,c⟩, fun ⟨⟨b,a⟩,c⟩ => ⟨a,b,c⟩⟩

theorem no_result_iff (r : Reading) (x : Facts) (l : Loan) :
    evaluate r x l = none ↔ ¬ (Justified r x ∧ (∃ n, Priced x n) ∧ Linked x l) := by
  constructor
  · rintro h ⟨a,⟨n,b⟩,c⟩
    let v := volume l.main x.asOf l.cash
    have t := (evaluate_iff r x l n (min n (l.main.units - v))).mpr
      ⟨a,b,c,v,(received_iff ..).mp rfl,rfl⟩
    rw [h] at t
    cases t
  · intro h
    cases e : evaluate r x l with
    | none => rfl
    | some z =>
      obtain ⟨n,k⟩ := z
      obtain ⟨a,b,c,_⟩ := (evaluate_iff ..).mp e
      exact False.elim (h ⟨a,⟨n,b⟩,c⟩)



theorem needs_presumption (x : Facts) (l : Loan) (n k : Nat)
    (h : evaluate .presume x l = some (n,k)) :
    evaluate .requireEvidence x l = none ↔ infer .presume x = .presumed := by
  obtain ⟨⟨⟨a,b,c,_⟩,i⟩,q,d,_⟩ := (evaluate_iff ..).mp h
  have price : ∃ m, Priced x m := ⟨n,q⟩
  rw [no_result_iff, infer_iff]
  simp [Explained, Justified, Basis, a, b, c, i, price, d]



theorem withdrawal (r : Reading) (x : Facts) (l : Loan) (m : Mark)
    (before : infer .presume x = .presumed)
    (newFact : m = .noIntent ∨ m = .informationOnly) :
    let y := addFinding x m
    y.paper.text.review = .ok (.suretyRules y.paper.text) ∧
    forRule r y = some false ∧ evaluate r y l = none := by
  have ref : Refuted (addFinding x m) := (infer_iff ..).mp (rebut r x m before newFact)
  have no : forRule r (addFinding x m) = some false :=
    (forRule_iff r _ false).mpr ref
  refine ⟨referral _ ref.1.2.1, no, (no_result_iff ..).mpr ?_⟩
  exact fun h => h.1.1.2.2.1 ref.2.2

theorem named {x : Facts} {l : Loan} (a : InScope x) (b : Linked x l) :
    x.paper.text.beneficiary = some l.main.creditor ∧
    x.paper.text.secured = some l.main.key ∧
    x.paper.text.guarantor = some x.sent.text.parties.guarantor := by
  obtain ⟨_,_,_,_,_,debt,_,_,who,_⟩ := (links ..).mp b.1
  have eq := a.1.2.2.1
  rw [debt, who]
  exact ⟨congrArg (fun d => d.beneficiary) eq, congrArg (fun d => d.secured) eq,
    congrArg (fun d => d.guarantor) eq⟩



theorem beneficiary_iff (r : Reading) (x : Facts) (l : Loan) (who : Person)
    (n m : Nat) (positive : 0 < m) :
    (who = l.main.creditor ∧ ∃ k, evaluate r x l = some (n,k) ∧ m ≤ k) ↔
      x.paper.text.beneficiary = some who ∧ Justified r x ∧ Priced x n ∧
      Linked x l ∧ m ≤ n ∧ ∃ v, Received l.main x.asOf l.cash v ∧ v + m ≤ l.main.units := by
  constructor
  · rintro ⟨rfl,k,h,le⟩
    obtain ⟨a,b,c,v,d,e⟩ := (evaluate_iff ..).mp h
    exact ⟨(named a.1.1 c).1,a,b,c,by omega,v,d,by omega⟩
  · rintro ⟨w,a,b,c,le,v,d,limit⟩
    have id := Option.some.inj (w.symm.trans (named a.1.1 c).1)
    exact ⟨id,_,(evaluate_iff ..).mpr ⟨a,b,c,v,d,rfl⟩,by omega⟩



theorem issuer_limits (r : Reading) (x : Facts) (l : Loan) (n k : Nat)
    (ok : evaluate r x l = some (n,k)) :
    let paid := volume l.main x.asOf l.cash
    x.paper.text.review = .ok (.suretyRules x.paper.text) ∧
    k ≤ n ∧ k ≤ l.main.units - paid ∧
    (k < n ↔ l.main.units < paid + n) ∧ (k = 0 ↔ l.main.units ≤ paid) := by
  obtain ⟨a,⟨pos,_⟩,_,v,d,e⟩ := (evaluate_iff ..).mp ok
  have eq := (received_iff ..).mpr d
  dsimp only
  rw [eq]
  exact ⟨referral x a.1.1.2.1,by omega,by omega,by omega,by omega⟩

end Dogma.Guarantee.BankPurport
