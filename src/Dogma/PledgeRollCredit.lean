import Dogma.PledgeRollTitle
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Roll





structure Credit where
  doc : Leaf
  right : Bond
  lot : Key
  amount : Nat
  deriving Repr, DecidableEq
abbrev Row := Item Credit

def deduct (k : Key) (n : Nat) : List Lot → Option (List Lot)
  | [] => none
  | x::xs =>
    if x.id=k then
      if n≤x.applied then some (⟨k,x.face-n,x.applied-n⟩::xs) else none
    else (deduct k n xs).map (x::·)

inductive Applied (k : Key) (n : Nat) : List Lot → List Lot → Prop
  | head (x : Lot) (xs : List Lot) : x.id=k → n≤x.applied →
    Applied k n (x::xs) (⟨k,x.face-n,x.applied-n⟩::xs)
  | next (x : Lot) {xs ys} : x.id≠k → Applied k n xs ys → Applied k n (x::xs) (x::ys)

theorem deduct_iff (k n xs ys) : deduct k n xs=some ys ↔ Applied k n xs ys := by
  induction xs generalizing ys with
  | nil => exact iff_of_false (by simp [deduct]) (by intro p;cases p)
  | cons x xs ih =>
    rw [deduct]
    constructor
    · split
      next a =>
        split
        next h => intro eq;cases eq; exact .head x xs a h
        next => simp
      next a =>
        rw [Option.map_eq_some']
        rintro ⟨u,h,rfl⟩
        exact .next x a ((ih _).mp h)
    · intro g
      cases g with
      | head x xs a h => simp [a,h]
      | next x a h => simp [a,(ih _).mpr h]

def linked (b : Case) (w : Book) (z : Result) (e : Row) :=
  decide (e.what.doc ∈ w.docs ∧ e.what.lot ∈ e.what.doc.pieces) &&
  e.what.right==z.successor && e.deal==z.successor.deal && e.uid != b.payment.paid.delivery.uid &&
  z.date.earlier e.time && e.time.through b.cut && decide (0<e.what.amount)

def Identified (b : Case) (w : Book) (z : Result) (e : Row) :=
  e.what.doc ∈ w.docs ∧ e.what.lot ∈ e.what.doc.pieces ∧
  e.what.right=z.successor ∧ e.deal=z.successor.deal ∧ e.uid≠b.payment.paid.delivery.uid ∧
  z.date.earlier e.time=true ∧ e.time.through b.cut=true ∧ 0<e.what.amount

theorem linked_iff (b w z e) : linked b w z e=true ↔ Identified b w z e := by
  simp [linked,Identified,and_assoc]

def consume : List Lot → List Row → Option (List Lot)
  | xs, [] => some xs
  | xs, e::es => (deduct e.what.lot e.what.amount xs).bind fun ys => consume ys es

inductive Course : List Lot → List Row → List Lot → Prop
  | nil (xs) : Course xs [] xs
  | cons {xs p ys} {e : Row} {es} :
      Applied e.what.lot e.what.amount xs p → Course p es ys → Course xs (e::es) ys

theorem consume_iff (xs es ys) : consume xs es=some ys ↔ Course xs es ys := by
  induction es generalizing xs with
  | nil =>
    simp only [consume,Option.some.injEq]
    exact ⟨fun h => by subst ys;exact .nil _,fun h => by cases h;rfl⟩
  | cons e es ih =>
    simp only [consume,Option.bind_eq_some,deduct_iff,ih]
    constructor
    · rintro ⟨_,h,g⟩; exact .cons h g
    · intro h;cases h with
      | cons p q => exact ⟨_,p,q⟩

def post (b : Case) (w : Book) (es : List Row) : Option (List Lot) := do
  let z ← titleOf b
  if table b w z && Trace.ordered es && es.all (linked b w z) then
    consume w.portions es
  else none

theorem post_iff (b w es ys) : post b w es=some ys ↔
    ∃ z, Entitled b z ∧ Linked b w z ∧ Trace.Admissible es ∧
      (∀ e ∈ es, Identified b w z e) ∧ Course w.portions es ys := by
  have gate (u : Bool) (a : Option (List Lot)) :
      (if u then a else none)=some ys ↔ u=true ∧ a=some ys := by cases u <;> simp
  simp only [post,bind,Option.bind_eq_some,gate,consume_iff,Bool.and_eq_true,table_iff,
    Trace.ordered_iff,List.all_eq_true,linked_iff,Entitled,titleOf,cross,and_assoc]

def principal : List Row → Nat
  | [] => 0
  | e::es => e.what.amount+principal es

theorem one {k n xs ys} (h : Applied k n xs ys) :
    (total ys).fresh+n=(total xs).fresh ∧ (total ys).old=(total xs).old := by
  unfold total
  induction h with
  | head x xs a h => simp only [count,if_true]; omega
  | next x a h ih => simp only [count,if_true];omega

theorem many {xs es ys} (h : Course xs es ys) :
    (total ys).fresh+principal es=(total xs).fresh ∧ (total ys).old=(total xs).old := by
  induction h with
  | nil => simp [principal]
  | cons p _ ih =>
    obtain ⟨a,b⟩ := one p
    simp only [principal]
    omega

theorem once {b w es ys} (ok : post b w es=some ys) :
    (total ys).fresh+principal es=b.payment.paid.attributed ∧
    (total ys).old+b.payment.paid.attributed=b.payment.primary.b.units ∧
    principal es≤b.payment.paid.attributed := by
  obtain ⟨z,title,link,_,_,history⟩ := (post_iff ..).mp ok
  obtain ⟨due,debt,_,_⟩ := sameDebt ((title_iff b w z).mpr title)
  obtain ⟨old,owned⟩ := (count_iff ..).mpr link.2.2.2.1.2.2
  obtain ⟨a,b⟩ := many history
  unfold total at *
  omega

end Dogma.Personal.Transfer.Collateral.Roll
