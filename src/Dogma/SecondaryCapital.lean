import Dogma.Secondary
import Dogma.Performance
import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Secondary.Capital

structure Charter where
  company : Person
  issue : Deal
  capitalKey : Key
  owners : List Person
  currency : Nat
  nominal : Nat
  begins : Moment
  deriving DecidableEq, Repr

abbrev Entry := Item Dogma.Delivery

def fits (a : Charter) (t : Moment) (e : Entry) :=
  e.deal == a.issue && e.what.forKey == a.capitalKey &&
    decide (e.what.giver ∈ a.owners) && e.what.recipient == a.company &&
    e.what.object == .money a.currency && e.time.through t && decide (0 < e.what.units)

def Contribution (a : Charter) (t : Moment) (e : Entry) :=
  e.deal = a.issue ∧ e.what.forKey = a.capitalKey ∧ e.what.giver ∈ a.owners ∧
  e.what.recipient = a.company ∧ e.what.object = .money a.currency ∧
  e.time.through t = true ∧ 0 < e.what.units

theorem proper (a : Charter) (t : Moment) (e : Entry) :
    fits a t e = true ↔ Contribution a t e := by simp [fits,Contribution,and_assoc]

def total (a : Charter) (t : Moment) : List Entry → Nat
  | [] => 0
  | e :: es => (if fits a t e then e.what.units else 0) + total a t es

def Valid (a : Charter) (b : Bond) (t : Moment) (es : List Entry) :=
  b.debtor = a.company ∧ b.creditor ≠ a.company ∧ 0 < b.units ∧
  (b.deal ≠ a.issue ∨ b.key ≠ a.capitalKey) ∧
  a.company ∉ a.owners ∧ a.owners ≠ [] ∧ Many.Distinct a.owners ∧
  0 < a.nominal ∧ a.begins.through t = true ∧ Trace.Admissible es

def valid (a : Charter) (b : Bond) (t : Moment) (es : List Entry) :=
  b.debtor == a.company && b.creditor != a.company && decide (0 < b.units) &&
    decide (b.deal ≠ a.issue ∨ b.key ≠ a.capitalKey) &&
    decide (a.company ∉ a.owners ∧ a.owners ≠ []) && Many.distinct a.owners &&
    decide (0 < a.nominal) && a.begins.through t && Trace.ordered es

theorem complete (a : Charter) (b : Bond) (t : Moment) (es : List Entry) :
    valid a b t es = true ↔ Valid a b t es := by
  simp [valid,Valid,Trace.ordered_iff,Many.distinct_iff,and_assoc]

def relation (a : Charter) (b : Bond) (p : Person) (t : Moment) (es : List Entry) : Relation :=
  ⟨b,p,b.units,a.begins,.company a.owners a.nominal (total a t es),true⟩

def covered (a : Charter) (b : Bond) (p : Person) (t : Moment) (es : List Entry)
    (certified : Bool) : Option Bool :=
  if certified && valid a b t es then some (existsAt .summary (relation a b p t es) t)
  else none

theorem money (a : Charter) (t : Moment) (es : List Entry) :
    total a t es = (es.filter (fits a t)).foldr (fun e n => e.what.units + n) 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : fits a t e <;> simp [total,h,ih,List.filter,List.foldr]

theorem atCut (a : Charter) (b : Bond) (p : Person) (t : Moment) (es : List Entry)
    (certified : Bool) :
    covered a b p t es certified = some true ↔
    certified = true ∧ Valid a b t es ∧ p ≠ b.creditor ∧ p ∈ a.owners ∧
    (es.filter (fits a t)).foldr (fun e n => e.what.units + n) 0 < a.nominal := by
  unfold covered
  split <;> rename_i ok <;> rw [Bool.and_eq_true,complete] at ok
  · obtain ⟨c,v⟩ := ok
    have sub := v
    obtain ⟨db,cr,n,_,no,_,_,_,d,_⟩ := sub
    simp only [Option.some.injEq,source_iff,Established,relation,named]
    simp [c,v,db,cr,n,d,money,and_assoc]
    exact ⟨fun h => h.2.2,fun h => ⟨Ne.symm cr,fun eq => no (eq ▸ h.2.1),h⟩⟩
  · exact ⟨fun h => by contradiction,fun h => (ok ⟨h.1,h.2.1⟩).elim⟩

theorem incomplete (a : Charter) (b : Bond) (p : Person) (t : Moment) (es : List Entry)
    (certified : Bool) :
    covered a b p t es certified = none ↔ ¬(certified = true ∧ Valid a b t es) := by
  unfold covered
  split <;> rename_i ok <;> rw [Bool.and_eq_true,complete] at ok <;> simp [ok]

theorem later (a : Charter) (t u : Moment) (es : List Entry) (tu : t.through u = true) :
    total a t es ≤ total a u es := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    simp only [total]
    apply Nat.add_le_add _ ih
    by_cases h : fits a t e = true
    · have hu : fits a u e = true := by
        obtain ⟨d,k,o,r,m,l,n⟩ := (proper _ _ _).mp h
        apply (proper _ _ _).mpr
        refine ⟨d,k,o,r,m,?_,n⟩
        rw [Moment.through_iff] at tu l ⊢
        omega
      simp [h,hu]
    · simp [h]

theorem distinctFund (a : Charter) (b : Bond) (t : Moment) (es : List Entry)
    (e : Entry) (v : Valid a b t es) (h : fits a t e = true) :
    b.direct e = false := by
  have cr := v.2.1
  have toCo := ((proper _ _ _).mp h).2.2.2.1
  exact wrong_recipient b e (by rw [toCo]; exact Ne.symm cr)

end Dogma.Secondary.Capital
