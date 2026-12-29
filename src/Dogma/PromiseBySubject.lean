import Dogma.PromiseDisagreement



set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Personal.Promise.Selection.Disagreement.Identified

structure Request where
  debt : Record
  demand : Suit
  deriving Repr, DecidableEq

def address (x : Bond) (b : DebtBalance) :=
  b.file.debt.deal == x.deal && b.file.debt.key == x.key

def only : List DebtBalance → Option DebtBalance
  | [x] => some x
  | _ => none

theorem only_iff (xs x) : only xs = some x ↔ xs = [x] := by
  cases xs with
  | nil => simp [only]
  | cons a ys => cases ys <;> simp [only]

def ledger (c : Case) (x : Bond) := c.books.filter (address x)

def forOne (c : Case) (d : Description) : Option Request := do
  let r ← select d c.debts
  let b ← only (ledger c r.bond)
  let z ← claim (drafting c d .writtenAgreement) c.debts b c.cut
  pure ⟨r,z⟩

def Good (c : Case) (d : Description) (q : Request) :=
  Determined d c.debts q.debt ∧ ∃ b, ledger c q.debt.bond = [b] ∧
    claim (drafting c d .writtenAgreement) c.debts b c.cut = some q.demand

theorem forOne_iff (c d q) : forOne c d = some q ↔ Good c d q := by
  simp only [forOne,bind,Option.bind_eq_some,only_iff,pure,Option.pure_def,
    Option.some.injEq,confirm]
  constructor
  · rintro ⟨r,a,b,t,z,p,rfl⟩
    exact ⟨a,_,t,p⟩
  · rintro ⟨a,b,t,p⟩
    exact ⟨_,a,_,t,_,p,rfl⟩

theorem onFile {c : Case} {x b} (t : ledger c x = [b]) : b ∈ c.books := by
  have h : b ∈ ledger c x := t.symm ▸ List.mem_cons_self ..
  exact (List.mem_filter.mp h).1

theorem grounded {c d q} (h : Good c d q) :
    q.debt ∈ c.debts.entries ∧ q.debt.bond.key = q.demand.principal ∧
    ∃ b ∈ c.books, q.debt.bond = b.file.debt ∧
      claim (drafting c d .writtenAgreement) c.debts b c.cut = some q.demand := by
  obtain ⟨a,b,t,p⟩ := h
  obtain ⟨r,w,_,e,_,g⟩ := (entitlement ..).mp p
  have z := Option.some.inj (((confirm ..).mpr w).symm.trans ((confirm ..).mpr a))
  subst r
  refine ⟨a.2.1,?_,_,onFile t,e,p⟩
  rw [((recover_iff ..).mp g).2.2]
  exact congrArg Bond.key e

def stable (c : Case) (ds : List Description) : Option Request := do
  let first ← ds.head?
  let q ← forOne c first
  if ds.all (fun d => forOne c d == some q) then some q else none

def alternatives (c : Case) (ds : List Description) := ds.filterMap (forOne c)

theorem stable_iff (c ds q) : stable c ds = some q ↔
    ds ≠ [] ∧ ∀ d ∈ ds, Good c d q := by
  cases ds with
  | nil => simp [stable]
  | cons a xs =>
    simp only [stable,List.head?_cons,Option.bind_some]
    cases h : forOne c a with
    | none => simp [← forOne_iff,h]
    | some y =>
      by_cases t : y = q
      · subst y
        simp [List.all_eq_true,← forOne_iff,h]
      · simp [List.all_eq_true,← forOne_iff,h,t]

theorem any_iff (c ds q) : q ∈ alternatives c ds ↔ ∃ d ∈ ds, Good c d q := by
  induction ds with
  | nil => simp [alternatives,List.filterMap]
  | cons d ds ih =>
    change q ∈ List.filterMap (forOne c) (d::ds) ↔ _
    unfold alternatives at ih
    have step : (∃ u ∈ d :: ds, Good c u q) ↔ Good c d q ∨ ∃ u ∈ ds, Good c u q := by
      constructor
      · rintro ⟨u,m,g⟩
        rcases List.mem_cons.mp m with rfl|p
        · exact .inl g
        · exact .inr ⟨_,p,g⟩
      · rintro (g|⟨u,p,g⟩)
        · exact ⟨_,List.mem_cons_self ..,g⟩
        · exact ⟨_,List.mem_cons_of_mem _ p,g⟩
    rw [step,← ih,← forOne_iff]
    cases h : forOne c d <;> simp [List.filterMap,h,eq_comm]

theorem refines {c ds q} (h : stable c ds = some q) :
    certain c ds q.demand = true := by
  obtain ⟨n,g⟩ := (stable_iff ..).mp h
  refine (certainty ..).mpr ⟨n,?_⟩
  intro d m
  obtain ⟨b,a,_,f⟩ := (grounded (g d m)).2.2
  exact ⟨b,a,f⟩
end Dogma.Personal.Promise.Selection.Disagreement.Identified
