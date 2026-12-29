import Dogma.AgencyPrior


set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Agency.Ledger
open Recipient

structure Leg where
  first : Item Delivery
  later : List (Item Delivery)
  deriving Repr,DecidableEq

def spent : List (Item Delivery) → Nat
  | [] => 0
  | y::ys => y.what.units+spent ys

def sound (f : File) (a : Leg) :=
  let x := a.first
  x.what.giver != x.what.recipient && (towards f x).direct x && Trace.ordered (x::a.later) &&
    a.later.all (fun y => sentOut f x y y.time) && decide (spent a.later≤x.what.units)

def Chain (f : File) (a : Leg) :=
  a.first.what.giver≠a.first.what.recipient ∧ Qualifies (towards f a.first) a.first ∧
    Trace.Admissible (a.first::a.later) ∧
    (∀ y∈a.later,Spent f a.first y y.time) ∧ spent a.later≤a.first.what.units

theorem sound_iff (f a) : sound f a=true ↔ Chain f a := by
  simp [sound,Chain,direct_iff,Trace.ordered_iff,List.all_eq_true,sent_iff,and_assoc]

theorem bound (f x t ys) : flow f x t (fun _ => true) ys≤spent ys := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [flow,spent]
    split <;> omega

def value (v : Reading) (f : File) (a : Leg) (t : Moment) :=
  if a.first.time.through t then
    if atSource v f a.first then a.first.what.units else flow f a.first t (arrives f) a.later
  else 0

theorem circuit (v f a t) (h : Chain f a) :
    routed v f a.first a.later t=some (settle f.bond.units (value v f a t)) ∧
      value v f a t≤a.first.what.units := by
  have g := Nat.le_trans (bound f a.first t a.later) h.2.2.2.2
  constructor
  · simp only [routed,(direct_iff ..).mpr h.2.1,(Trace.ordered_iff ..).mpr h.2.2.1,
      decide_eq_true g,Bool.and_self,if_true,value]
    split <;> rfl
  · simp only [value]
    split
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (within ..) g
    · exact Nat.zero_le _

def closing (b : Bond) (y : Item Delivery) :=
  {y with what:={y.what with giver:=b.debtor,recipient:=b.creditor,forKey:=b.key}}

def received (f : File) : List (Item Delivery) → List (Item Delivery)
  | [] => []
  | y::ys =>
    if arrives f y then closing f.bond y::received f ys else received f ys

def events (v : Reading) (f : File) (a : Leg) :=
  if atSource v f a.first then [asCreditor f.bond a.first] else received f a.later

theorem relay (f x y) (h : Spent f x y y.time) :
    f.bond.direct (closing f.bond y)=true ∧
    ∀ t,sentOut f x y t=y.time.through t := by
  have e := (sent_iff ..).mpr h
  simp only [sentOut,Bool.and_eq_true] at e
  have k := e.2
  simp [Bond.direct,onwards] at k
  exact ⟨by simp [Bond.direct,closing,k],fun t => by simp [sentOut,e.1.2,e.2]⟩

theorem transmitted (f x t ys) (h : ∀ y∈ys, Spent f x y y.time) :
    volume f.bond t (received f ys)=flow f x t (arrives f) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have p := relay f x y (h y (by simp))
    have q := ih (fun z a => h z (List.mem_cons_of_mem _ a))
    cases g : arrives f y <;> simp [received,g,volume,p.1,p.2,q,flow] <;> rfl

theorem hidden (f x t ys) (h : Trace.Admissible (x::ys)) (k : x.time.through t=false) :
    flow f x t (arrives f) ys=0 := by
  cases h with
  | cons _ _ tail b =>
    clear tail
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have e := (b y (by simp)).2
      have n : y.time.through t=false := by
        apply Bool.eq_false_iff.mpr
        intro u
        rw [Moment.through_iff] at u
        have a : x.time.through t=true := (Moment.through_iff ..).mpr (by omega)
        simp [a] at k
      have q := ih (fun z a => b z (List.mem_cons_of_mem _ a))
      simp only [flow,q]
      simp [sentOut,n]

theorem posted (v f a t) (h : Chain f a) :
    volume f.bond t (events v f a)=value v f a t := by
  have p := (direct_iff ..).mpr h.2.1
  rw [direct] at p
  cases r : atSource v f a.first
  · simp only [events,r,Bool.false_eq_true,if_false,value,
      transmitted f a.first t _ h.2.2.2.1]
    cases e : a.first.time.through t
    · exact hidden f a.first t _ h.2.2.1 e
    · rfl
  · simp [events,r,volume,p,value]
    rfl
end Dogma.Agency.Ledger
