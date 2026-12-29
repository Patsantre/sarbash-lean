import Dogma.AgencyLedger


set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Agency.Ledger
open Recipient

abbrev Pay := Item Delivery
def put (e : Pay) : List Pay → List Pay
  | [] => [e]
  | x::xs => if e.time.earlier x.time then e::x::xs else x::put e xs
def arrange : List Pay → List Pay
  | [] => []
  | e::es => put e (arrange es)

theorem inserted (e y es) : y∈put e es ↔ y=e ∨ y∈es := by
  induction es with
  | nil => simp [put]
  | cons x xs ih =>
    simp only [put]; split <;> simp [ih,or_left_comm]

theorem orderedSet (y es) : y∈arrange es ↔ y∈es := by
  induction es with
  | nil => rfl
  | cons x xs ih => simp [arrange,inserted,ih]

theorem adding (b t x ys) : volume b t (put x ys)=volume b t (x::ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [put]
    split
    · rfl
    · rw [volume,ih]
      simp only [volume]
      omega

theorem aggregate (b t xs) : volume b t (arrange xs)=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [arrange,adding,volume,ih]
    rfl

def allRows (g : Leg → List Pay) : List Leg → List Pay
  | [] => []
  | x::xs => g x ++ allRows g xs

theorem combined (x : Pay) (xs ys : List Pay) : x∈xs++ys ↔ x∈xs ∨ x∈ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,or_assoc]

theorem member (g xs e) : e∈allRows g xs ↔ ∃ a∈xs,e∈g a := by
  induction xs with
  | nil => simp [allRows]
  | cons a xs ih => simp [allRows,combined,ih,or_and_right,exists_or]

def rows (xs : List Leg) := arrange (allRows (fun a => a.first::a.later) xs)
def payments (v f xs) := arrange (allRows (events v f) xs)
def accepted (f : File) (xs : List Leg) :=
  Trace.ordered (rows xs) && xs.all (sound f)

theorem history (f xs) : accepted f xs=true ↔
    Trace.Admissible (rows xs) ∧ ∀ a∈xs, Chain f a := by
  simp [accepted,Trace.ordered_iff,List.all_eq_true,sound_iff]

theorem physical (xs y) : y∈rows xs ↔ ∃ a∈xs, y=a.first ∨ y∈a.later := by
  simp only [rows,orderedSet,member,List.mem_cons]

def sum (v : Reading) (f : File) (t : Moment) : List Leg → Nat
  | [] => 0
  | a::xs => value v f a t + sum v f t xs

theorem appended (b t xs ys) :
    volume b t (xs++ys)=volume b t xs+volume b t ys := by
  induction xs with
  | nil => simp [volume]
  | cons x xs ih => simp [volume,ih,Nat.add_assoc]

theorem whole (v f xs t) (h : accepted f xs=true) :
    volume f.bond t (payments v f xs)=sum v f t xs := by
  have e := ((history ..).mp h).2
  clear h
  rw [payments,aggregate]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [allRows,appended,posted _ _ _ _ (e x (by simp)),
        ih (fun y m => e y (List.mem_cons_of_mem _ m)),sum]

inductive Counted (v : Reading) (f : File) (t : Moment) : List Leg → Nat → Prop
  | nil : Counted v f t [] 0
  | next {x : Leg} {xs u n} (r : routed v f x.first x.later t=some u)
      (h : Counted v f t xs n) : Counted v f t (x::xs) (u.credited+u.extra+n)

theorem exactSum (v f t xs n) (h : ∀ a∈xs,Chain f a) :
    sum v f t xs=n ↔ Counted v f t xs n := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      have e := (circuit v f x t (h x (by simp))).1
      have k := ((settle_iff f.bond.units (value v f x t) _).mp rfl).2.1
      have g := Counted.next e (ih (fun y m => h y (List.mem_cons_of_mem _ m)))
      rwa [k] at g
  · intro d
    induction d with
    | nil => rfl
    | @next x xs u n a _ ih =>
      have e := (circuit v f x t (h x (by simp))).1
      rw [e] at a
      rw [sum,ih (fun y m => h y (List.mem_cons_of_mem _ m)),
        ((settle_iff ..).mp (Option.some.inj a)).2.1]

theorem every (v f t xs n) (h : accepted f xs=true) :
    volume f.bond t (payments v f xs)=n ↔ Counted v f t xs n := by
  rw [whole _ _ _ _ h,exactSum _ _ _ _ _ ((history ..).mp h).2]

end Dogma.Agency.Ledger
