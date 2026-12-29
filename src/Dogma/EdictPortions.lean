import Dogma.Edict
set_option autoImplicit false
namespace Dogma.Edict
open Redress.Delay (Part Calendar openAt)
open Personal.End (count)

structure Effect where
  part : Part
  result : Status
  deriving Repr, DecidableEq

def allows (f : Status → Bool) (i : Nat) (zs : List Effect) :=
  zs.all (fun v => !v.part.covers i || f v.result)

theorem authorized (f i zs) :
    allows f i zs=true ↔ ∀ v ∈ zs, v.part.lo≤i → i<v.part.hi → f v.result=true := by
  simp only [allows,List.all_eq_true]
  apply forall_congr';intro x;apply forall_congr';intro _
  by_cases a : x.part.lo≤i <;> by_cases b : i<x.part.hi <;> simp [Part.covers,a,b]

theorem double (f i xs ys) :
    allows f i (xs++ys++xs)=allows f i (xs++ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [authorized,Joint.append]
  constructor
  · intro h z u;exact h z (Or.inl u)
  · rintro h z (u|u)
    · exact h z u
    · exact h z (.inl u)

def unit (c : Calendar) (t : Moment) (xs : List Effect) (f : Status → Bool) (i : Nat) :=
  openAt c i t && allows f i xs

def amount (c : Calendar) (t : Moment) (xs : List Effect) (f : Status → Bool) :=
  count (unit c t xs f) c.debt.units

theorem position (c t xs f i) :
    unit c t xs f i=true ↔
    i<c.debt.units ∧ (∀ p ∈ c.stops, p.1.covers i=true → t.earlier p.2=true) ∧
    ∀ v ∈ xs, v.part.lo≤i → i<v.part.hi → f v.result=true := by
  simp only [unit,openAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,authorized,and_assoc]
  have h (x y : Bool) : (!x || y)=true ↔ (x=true → y=true) := by cases x <;> cases y <;> decide
  simp only [h]

theorem once (c t xs ys f) :
    amount c t (xs++ys++xs) f=amount c t (xs++ys) f := by
  have g : unit c t (xs++ys++xs) f=unit c t (xs++ys) f := by
    funext i;rw [unit,unit,double]
  exact congrArg (fun x => count x c.debt.units) g

theorem subcount (f g : Nat → Bool) (n) (h : ∀ i,f i=true → g i=true) :
    count f n ≤ count g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have k := h n
    cases a : f n <;> cases b : g n <;> simp [count,a,b] at k ⊢ <;> omega

theorem capacity (c t xs) :
    amount c t xs Status.canShip≤amount c t xs Status.legal ∧
    amount c t xs Status.legal≤c.debt.units := by
  refine ⟨subcount _ _ _ ?_,Personal.End.maximum _ _⟩
  intro i k
  obtain ⟨h,g,v⟩ := (position ..).mp k
  exact (position ..).mpr ⟨h,g,fun x e u y => lawful _ (v x e u y)⟩



structure Shipment where
  obligation : Key
  sender : Person
  recipient : Person
  object : Object
  part : Part
  deriving Repr, DecidableEq

def tied (b : Bond) (e : Item Shipment) :=
  e.deal==b.deal && e.what.obligation==b.key && e.what.sender==b.debtor &&
  e.what.recipient==b.creditor && e.what.object==b.object && e.what.part.fits b.units

def calendar (b : Bond) (due : Moment) (es : List (Item Shipment)) : Calendar :=
  ⟨b,due,es.map (fun p => (p.what.part,p.time)),[]⟩

def acceptable (b : Bond) (d : Moment) (restrictions : Moment → List Effect)
    (es : List (Item Shipment)) :=
  Trace.ordered es && es.all fun p =>
    tied b p && p.what.part.members.all (fun i =>
      unit (calendar b d (es.filter (fun z => z.time.earlier p.time))) p.time
        (restrictions p.time) Status.canShip i)

theorem shipped (b d r es) :
    acceptable b d r es=true ↔ Trace.Admissible es ∧
    ∀ p ∈ es, tied b p=true ∧ ∀ i,p.what.part.lo≤i → i<p.what.part.hi →
      unit (calendar b d (es.filter (fun z => z.time.earlier p.time))) p.time
        (r p.time) Status.canShip i=true := by
  simp only [acceptable,Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true,Redress.Delay.part,and_imp]

theorem notAgain (b d r es) (h : acceptable b d r es=true)
    (p q) (a : p ∈ es) (g : q ∈ es) (prior : p.time.earlier q.time=true) (i)
    (u : p.what.part.covers i=true) : q.what.part.covers i=false := by
  have k := ((shipped ..).mp h).2 q g
  rw [←Bool.not_eq_true]
  intro c
  simp [Part.covers] at c
  have z := ((position ..).mp (k.2 i c.1 c.2)).2.1
  have y := z (p.what.part,p.time) (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨a,prior⟩,rfl⟩) u
  change q.time.earlier p.time=true at y
  simp only [Moment.before_iff] at y prior;omega
end Dogma.Edict
