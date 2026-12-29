import Dogma.EndConsequencesSources
import Dogma.AgreementAfter




set_option autoImplicit false
namespace Dogma.EndConsequences
open EndScope

abbrev Payment := Item Delivery

structure File where
  part : Part
  pact : Agreement
  cut : Moment
  assigned : Obligation
  segment : Segment
  price : Bond
  history : List Payment
  deriving DecidableEq, Repr

def relevant (b : Bond) (t : Moment) (e : Payment) :=
  e.time.earlier t && b.direct e

def entries (f : File) := f.history.filter (relevant f.price f.pact.effective)

def PriorPayment (f : File) (e : Payment) :=
  e ∈ f.history ∧ (e.time.day < f.pact.effective.day ∨
    e.time.day = f.pact.effective.day ∧ e.time.pos < f.pact.effective.pos) ∧
    Qualifies f.price e

theorem entries_iff (f e) : e ∈ entries f ↔ PriorPayment f e := by
  simp [entries,PriorPayment,List.mem_filter,relevant,Moment.before_iff,direct_iff]

def total (xs : List Payment) := xs.foldr (fun e n => e.what.units + n) 0

def prior (xs : List Payment) (t : Moment) := xs.filter fun e => e.time.earlier t

theorem amount_eq (b : Bond) (t : Moment) (xs : List Payment) :
    total (xs.filter (relevant b t)) = volume b t (prior xs t) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have add (ys : List Payment) : total (e::ys) = e.what.units + total ys := rfl
    cases h : e.time.earlier t with
    | false => simp [prior,relevant,List.filter,h] at ih ⊢; exact ih
    | true =>
      have le : e.time.through t = true := by simp [Moment.through,h]
      cases g : b.direct e <;>
        simp [prior,relevant,List.filter,h,g,le,volume,add] at ih ⊢ <;> rw [ih]

theorem received (f : File) (n : Nat) :
    total (entries f) = n ↔
      Received f.price f.pact.effective (prior f.history f.pact.effective) n := by
  rw [entries,amount_eq,received_iff]




def instalment (f : File) (e : Payment) : Advance.Reference :=
  ⟨f.assigned,f.segment,{f.price with units := e.what.units},e,f.pact⟩

def valid (f : File) :=
  Trace.ordered f.history &&
  (entries f).all (fun e => Advance.settled (instalment f e) f.part e) &&
  decide (0 < total (entries f)) && decide (total (entries f) ≤ f.price.units)

def Accounted (f : File) (n : Nat) :=
  Trace.Admissible f.history ∧
  (∀ e, PriorPayment f e → Advance.Belongs (instalment f e) f.part e) ∧
  Received f.price f.pact.effective (prior f.history f.pact.effective) n ∧
  0 < n ∧ n ≤ f.price.units

theorem valid_iff (f n) :
    (valid f = true ∧ total (entries f) = n) ↔ Accounted f n := by
  simp only [Accounted,← received,valid,Bool.and_eq_true,Trace.ordered_iff,
    List.all_eq_true,entries_iff,Advance.attached,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,b,p,l,rfl⟩
    exact ⟨a,b,rfl,p,l⟩
  · rintro ⟨a,b,rfl,p,l⟩
    exact ⟨a,b,p,l,rfl⟩

theorem unique (f n) (h : Accounted f n) (e g : Payment)
    (a : e ∈ entries f) (b : g ∈ entries f) (same : e.uid = g.uid) : e = g :=
  Trace.unique_id h.1 ((entries_iff ..).mp a).1 ((entries_iff ..).mp b).1 same

def without (id : Key) (xs : List Payment) := xs.filter (fun e => e.uid != id)

theorem untouched (k : Key) (xs : List Payment) (h : ∀ b ∈ xs, b.uid ≠ k) :
    without k xs = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have d := (bne_iff_ne ..).mpr (h a (.head _))
    have g := ih (fun b m => h b (.tail _ m))
    simp [without,List.filter,d] at g ⊢
    exact g

theorem remove_one (xs : List Payment) (h : Trace.Admissible xs)
    (e : Payment) (m : e ∈ xs) :
    total (without e.uid xs) + e.what.units = total xs := by
  have add (a : Payment) (ys : List Payment) : total (a::ys) = a.what.units + total ys := rfl
  induction h with
  | nil => cases m
  | cons a as _ sep ih =>
    rcases List.mem_cons.mp m with eq|tail
    · subst a
      have stay := untouched e.uid as (fun b hb => Ne.symm (sep b hb).1)
      simp [without,List.filter,add] at stay ⊢
      rw [stay,Nat.add_comm]
    · have d := (bne_iff_ne ..).mpr (sep e tail).1
      have sub := ih tail
      simp [without,List.filter,d,add,Nat.add_assoc] at sub ⊢
      rw [sub]

theorem counted_once (f n) (h : Accounted f n) (e) (m : PriorPayment f e) :
    total (without e.uid (entries f)) + e.what.units = n := by
  rw [remove_one (entries f) (Trace.ordered_subset h.1 _) e ((entries_iff ..).mpr m)]
  exact (received ..).mpr h.2.2.1

theorem collision (f : File) (a : Payment) (xs : List Payment)
    (b : Payment) (m : b ∈ xs) (same : a.uid = b.uid) :
    valid {f with history := a::xs} = false := by
  cases h : valid {f with history := a::xs} with
  | false => rfl
  | true =>
    have ok := ((valid_iff ..).mp ⟨h,rfl⟩).1
    cases ok with
    | cons _ _ _ sep => exact False.elim ((sep b m).1 same)

end Dogma.EndConsequences
