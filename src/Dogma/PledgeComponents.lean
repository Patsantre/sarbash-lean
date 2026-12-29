import Dogma.PledgeRollLinks



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Roll.ByArticle
open Obligations.Surety (Component)

structure KeyList where
  debt : Bond
  labels : List (Key × Component)
  deriving DecidableEq

def assigned (m : KeyList) (i : Component) (k : Key) :=
  decide ((k,i) ∈ m.labels)

def value (m : KeyList) (i : Component) (v : Lot → Nat) : List Lot → Nat
  | [] => 0
  | x::xs => (if assigned m i x.id then v x else 0) + value m i v xs

def paid (b : Case) : Component → Nat
  | .principal => b.paid.price
  | .interest => b.paid.previous
  | .penalty => b.paid.penalty
  | .damages => b.paid.loss
  | .courtCosts => b.paid.costs

def components := [Component.principal,.interest,.penalty,.damages,.courtCosts]
def agrees (b : Case) (w : Book) (m : KeyList) :=
  m.debt==b.payment.primary.b &&
    Many.distinct (m.labels.map Prod.fst) &&
    m.labels.all (fun l => decide (l.1 ∈ w.portions.map Lot.id)) &&
    w.portions.all (fun x => decide (x.id ∈ m.labels.map Prod.fst)) &&
    components.all (fun i =>
      value m i Lot.face w.portions == Volume.net b.claim i &&
      value m i Lot.applied w.portions == paid b i)

def Aligned (b : Case) (w : Book) (m : KeyList) :=
  m.debt=b.payment.primary.b ∧
  Many.Distinct (m.labels.map Prod.fst) ∧
  (∀ l ∈ m.labels, l.1 ∈ w.portions.map Lot.id) ∧
  (∀ x ∈ w.portions, x.id ∈ m.labels.map Prod.fst) ∧
  ∀ i, value m i Lot.face w.portions=Volume.net b.claim i ∧
    value m i Lot.applied w.portions=paid b i

theorem identity (b w m) : agrees b w m=true ↔ Aligned b w m := by
  have each (i : Component) : i ∈ components := by cases i <;> simp [components]
  simp only [agrees,Aligned,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,
    List.all_eq_true,decide_eq_true_eq,each,true_implies,and_assoc]

def chart (b : Case) (w : Book) (m : KeyList) : Option Reply :=
  if agrees b w m then some (Roll.inspect b w) else none

theorem coverage (b w m z d v) :
    (∃ r, chart b w m=some r ∧ r.claim=some z ∧ (d,v) ∈ r.collateral) ↔
      Aligned b w m ∧ Entitled b z ∧ Linked b w z ∧
      d ∈ w.docs ∧ Shares (owns d) w.portions v.old v.fresh := by
  constructor
  · rintro ⟨r,h,c,p⟩
    unfold chart at h
    split at h
    · rename_i u
      cases h
      exact ⟨(identity ..).mp u,(title_iff ..).mp c,(entry_iff c d v).mp p⟩
    · contradiction
  · rintro ⟨a,c,p⟩
    have q := (title_iff b w z).mpr c
    exact ⟨_,by simp [chart,(identity ..).mpr a],q,(entry_iff q ..).mpr p⟩

def post (b : Case) (w : Book) (m : KeyList) (es : List Row) :=
  if agrees b w m then Roll.post b w es else none

theorem record (b w m es ys) : post b w m es=some ys ↔
    Aligned b w m ∧ ∃ z, Entitled b z ∧ Linked b w z ∧ Trace.Admissible es ∧
    (∀ e ∈ es, Identified b w z e) ∧ Course w.portions es ys := by
  cases h : agrees b w m <;> simp only [post,h,←identity,←post_iff] <;> simp

def spend (m : KeyList) (i : Component) : List Row → Nat
  | [] => 0
  | e::es => (if assigned m i e.what.lot then e.what.amount else 0) + spend m i es

theorem oneRow (m i k n xs ys) (p : Applied k n xs ys) :
    value m i Lot.applied ys + (if assigned m i k then n else 0)=value m i Lot.applied xs := by
  induction p with
  | head x xs h v =>
    subst k
    cases w : assigned m i x.id <;> simp [value,w] <;> omega
  | next x _ _ ih =>
    simp only [value,Nat.add_assoc,ih]

theorem statement (m i xs es ys) (p : Course xs es ys) :
    value m i Lot.applied ys + spend m i es=value m i Lot.applied xs := by
  induction p with
  | nil => rfl
  | cons d _ ih =>
    have r := oneRow m i _ _ _ _ d
    rw [spend]
    omega

theorem limit {b w m es ys} (h : post b w m es=some ys) (i : Component) :
    value m i Lot.applied ys + spend m i es=paid b i ∧ spend m i es≤paid b i := by
  obtain ⟨a,_,_,_,_,_,k⟩ := (record ..).mp h
  have eq := (statement m i _ _ _ k).trans (a.2.2.2.2 i).2
  exact ⟨eq,by omega⟩

theorem allLimits {b w m es ys} (h : post b w m es=some ys) :
    (total ys).fresh+principal es=b.payment.paid.attributed ∧
    (total ys).old+b.payment.paid.attributed=b.payment.primary.b.units ∧
    principal es≤b.payment.paid.attributed :=
  once ((post_iff ..).mpr ((record ..).mp h).2)

end Dogma.Personal.Transfer.Collateral.Roll.ByArticle
