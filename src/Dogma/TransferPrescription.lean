import Dogma.PledgeReview
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Prescription
open Collateral

structure Mark where
  key : Key
  author : Person
  time : Moment
  effective : Bool
  deriving Repr, DecidableEq

def entry (u : Mark) : Admission := ⟨u.key,u.author,u.time.day,u.effective⟩

def Uses (v : Construction) (z : Result) (newKey first len : Nat) (t : Moment) (u : Mark) :=
  u.key=(identity v z newKey).1 ∧ u.author=z.successor.debtor ∧ u.effective=true ∧
  origin v z first ≤ u.time.day ∧ u.time.day < origin v z first+len ∧ u.time.through t=true ∧
  (v=.substitute → z.date.through u.time=true)
instance (v z newKey first len t u) : Decidable (Uses v z newKey first len t u) := by
  unfold Uses;infer_instance

def reset (v : Construction) (z : Result) (newKey first len : Nat) (t : Moment) (a : Option Mark) :=
  match a with
  | none => origin v z first
  | some u => if Uses v z newKey first len t u then u.time.day else origin v z first
def left (v z newKey first len) (t : Moment) (a) :=
  reset v z newKey first len t a+len-t.day

theorem extend_iff (v z k f n t u) :
    left v z k f n t (some u)>left v z k f n t none ↔
      Uses v z k f n t u ∧ origin v z f<u.time.day ∧ t.day<u.time.day+n := by
  simp only [left,reset]
  split
  · rename_i h
    constructor
    · intro e;exact ⟨h,by omega,by omega⟩
    · rintro ⟨_,p,q⟩;omega
  · rename_i no
    exact iff_of_false (Nat.lt_irrefl _) (fun h => no h.1)

theorem old (z k f n) (t : Moment) (u : Mark)
    (visible : u.time.day≤t.day → u.time.through t=true) :
    left .law z k f n t (some u)=term .law z f n t.day (some (entry u)) := by
  have j : u.time.through t=true ↔ u.time.day≤t.day :=
    ⟨fun h => by rw [Moment.through_iff] at h;omega, visible⟩
  simp [left,reset,Uses,identity,origin,term,recognizes,entry,j,and_assoc]

theorem separate (z k f n t u) (fresh : z.successor.key≠k) :
    ¬(Uses .law z k f n t u ∧ Uses .substitute z k f n t u) := by
  intro h
  exact fresh (h.1.1.symm.trans h.2.1)

theorem legacy (z k f n t) (u : Mark) (fresh : z.successor.key≠k) (h : u.key=z.successor.key) :
    left .substitute z k f n t (some u)=left .substitute z k f n t none := by
  simp [left,reset,Uses,identity,h,fresh]

namespace Filing



def available (v : Construction) (b : Case) (k : Key) :=
  v=.substitute → k≠b.payment.i.id ∧ k≠b.payment.primary.b.key ∧
    b.payment.primary.terms.security≠some k
instance (v b k) : Decidable (available v b k) := by unfold available; infer_instance

end Filing

def report (v : Construction) (b : Case) (k f n : Nat) (a : Option Mark) :=
  (titleOf b).bind fun z =>
  if Filing.available v b k ∧ 0<n ∧ (v=.substitute → z.held=0 ∧ z.successor.key≠k) then
    some (identity v z k,z.successor.debtor,z.successor.creditor,z.successor.units,
      origin v z f,reset v z k f n b.cut a,left v z k f n b.cut a)
  else none

theorem report_iff (v b k f n a y) : report v b k f n a=some y ↔
    ∃ z, titleOf b=some z ∧ Filing.available v b k ∧ 0<n ∧ (v=.substitute → z.held=0 ∧ z.successor.key≠k) ∧
      y=(identity v z k,z.successor.debtor,z.successor.creditor,z.successor.units,
        origin v z f,reset v z k f n b.cut a,left v z k f n b.cut a) := by
  simp only [report,Option.bind_eq_some]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨h.1,h.2.1,h.2.2,e.symm⟩,fun e => e.2.2.2.symm⟩
  · rename_i no
    exact iff_of_false (by intro e;cases e) (fun e => no ⟨e.1,e.2.1,e.2.2.1⟩)
end Dogma.Personal.Transfer.Prescription
