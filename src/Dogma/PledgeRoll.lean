import Dogma.PledgeTrials
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Roll




structure Lot where
  id : Key
  face : Nat
  applied : Nat
  deriving Repr, DecidableEq

structure Leaf where
  bond : Bond
  asset : Key
  effective : Moment
  scope : Scope
  pieces : List Key
  deriving Repr, DecidableEq

structure Book where
  anchor : Leaf
  rest : List Leaf
  portions : List Lot
  deriving Repr, DecidableEq

def Book.docs (w : Book) := w.anchor::w.rest



def count (m : Lot → Bool) : List Lot → Interest
  | [] => ⟨0,0⟩
  | x::xs =>
    let z := count m xs
    if m x then ⟨x.face-x.applied+z.old,x.applied+z.fresh⟩ else z

def total := count (fun _ => true)
def owns (d : Leaf) (x : Lot) := decide (x.id ∈ d.pieces)
def portion (d : Leaf) := count (owns d)

inductive Shares (m : Lot → Bool) : List Lot → Nat → Nat → Prop
  | nil : Shares m [] 0 0
  | take {x xs a b} : m x=true → Shares m xs a b →
      Shares m (x::xs) (x.face-x.applied+a) (x.applied+b)
  | skip {x xs a b} : m x=false → Shares m xs a b → Shares m (x::xs) a b

theorem count_iff (m xs a b) :
    (count m xs).old=a ∧ (count m xs).fresh=b ↔ Shares m xs a b := by
  induction xs generalizing a b with
  | nil =>
    constructor
    · rintro ⟨rfl,rfl⟩;exact .nil
    · intro h;cases h;exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨rfl,rfl⟩
      have p := (ih _ _).mp ⟨rfl,rfl⟩
      cases h : m x
      · simpa [count,h] using Shares.skip h p
      · simpa [count,h] using Shares.take h p
    · intro g
      cases g with
      | take h p => obtain ⟨rfl,rfl⟩ := (ih _ _).mpr p; simp [count,h]
      | skip h p => obtain ⟨rfl,rfl⟩ := (ih _ _).mpr p; simp [count,h]

theorem included (m xs) :
    (count m xs).old ≤ (total xs).old ∧ (count m xs).fresh ≤ (total xs).fresh := by
  unfold total
  induction xs with
  | nil => simp [count]
  | cons x xs ih => cases e : m x <;> simp [count,e] <;> omega

theorem identical {d e : Leaf} (xs : List Lot)
    (eq : ∀ x ∈ xs, x.id ∈ d.pieces ↔ x.id ∈ e.pieces) :
    portion d xs=portion e xs := by
  unfold portion
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have p := ih fun y h => eq y (by simp [h])
    have h : owns d x=owns e x := by simp [owns,eq x (by simp)]
    simp only [count,h,p]

def checkLot (x : Lot) := decide (0<x.face ∧ x.applied≤x.face)

def partition (w : Book) (z : Result) :=
  Many.distinct (w.portions.map Lot.id) && w.portions.all checkLot &&
  total w.portions == ⟨z.held,z.successor.units⟩

def Partition (w : Book) (z : Result) :=
  Many.Distinct (w.portions.map Lot.id) ∧
  (∀ x ∈ w.portions, 0<x.face ∧ x.applied≤x.face) ∧
  Shares (fun _ => true) w.portions z.held z.successor.units

theorem split_iff (w z) : partition w z=true ↔ Partition w z := by
  simp only [partition,Partition,checkLot,Bool.and_eq_true,Many.distinct_iff,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq,←count_iff,←and_assoc,total]
  cases count (fun _ => true) w.portions
  simp [and_assoc]

def checkLeaf (b : Case) (z : Result) (xs : List Lot) (d : Leaf) :=
  let g := d.scope
  let v := portion d xs
  d.bond==b.payment.primary.b && g.lien.secured==z.successor.key &&
    d.effective.earlier z.date && other b g && Many.distinct d.pieces &&
    d.pieces.all (fun k => decide (k ∈ xs.map Lot.id)) &&
    decide (0<g.maximum) && v.old+v.fresh==g.maximum && choose g v.fresh

def Existing (b : Case) (z : Result) (xs : List Lot) (d : Leaf) :=
  d.bond=b.payment.primary.b ∧ d.scope.lien.secured=z.successor.key ∧
  d.effective.earlier z.date=true ∧
  d.scope.lien.provider≠b.payment.i.surety ∧ d.scope.lien.provider≠b.payment.primary.b.creditor ∧
  Many.Distinct d.pieces ∧ (∀ k ∈ d.pieces, k ∈ xs.map Lot.id) ∧ 0<d.scope.maximum ∧
  ∃ a u, Shares (owns d) xs a u ∧ a+u=d.scope.maximum ∧
      ∀ n, d.scope.assigned=some n → n=u

theorem existing_iff (b z xs d) : checkLeaf b z xs d=true ↔ Existing b z xs d := by
  simp only [checkLeaf,Existing,portion,←count_iff,choose_iff,other_iff,Bool.and_eq_true,
    beq_iff_eq,Many.distinct_iff,List.all_eq_true,decide_eq_true_eq,and_assoc]
  simp

def table (b : Case) (w : Book) (z : Result) :=
  clause b .security==some true && z.terms.security==some w.anchor.scope.lien.id &&
  Many.distinct (w.docs.map fun d => d.scope.lien.id) &&
  partition w z && w.docs.all (checkLeaf b z w.portions)

def Linked (b : Case) (w : Book) (z : Result) :=
  clause b .security=some true ∧ z.terms.security=some w.anchor.scope.lien.id ∧
  Many.Distinct (w.docs.map fun d => d.scope.lien.id) ∧
  Partition w z ∧ ∀ d ∈ w.docs, Existing b z w.portions d

theorem table_iff (b w z) : table b w z=true ↔ Linked b w z := by
  simp [table,Linked,Many.distinct_iff,split_iff,existing_iff,List.all_eq_true,and_assoc]

end Dogma.Personal.Transfer.Collateral.Roll
