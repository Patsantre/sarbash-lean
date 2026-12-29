import Dogma.RightBeforeSuretyBridge
import Dogma.BuyerChoice
import Dogma.Quality





set_option autoImplicit false

namespace Dogma.Personal.SuretyQuality
open RightBeforeSurety
open Plea Alternative

structure Retest where
  atTime : Moment
  seller : Person
  value : Nat
  deriving DecidableEq, Repr

structure UnitTest where
  value : Nat
  afterWork : Option Retest := none
  deriving DecidableEq, Repr

structure Notice where
  byWhom : Person
  toWhom : Person
  reached : Moment
  act : Act
  byTime : Moment
  deriving DecidableEq, Repr

structure Lot where
  offer : Quality.Event
  site : Nat
  lastPos : Nat
  minimum : Nat
  units : List UnitTest
  choice : Option Notice
  deriving DecidableEq, Repr

def item (f : Input) := Bargain.goods f.sale
def limit (f : Input) (l : Lot) : Moment := ⟨f.sale.supplyDay,l.lastPos⟩
def terms (f : Input) (l : Lot) : Quality.Order :=
  ⟨item f,limit f l,[⟨.term,l.site⟩]⟩
def report (f : Input) (l : Lot) := Quality.inspect .alternative (terms f l) l.offer
def seen (l : Lot) (t : Moment) := l.offer.act.time.through t
def taken (l : Lot) (t : Moment) := seen l t && l.offer.received

def bad (l : Lot) (u : UnitTest) := decide (u.value < l.minimum)
def fixed (l : Lot) (t : Moment) (u : UnitTest) :=
  u.afterWork.any fun w => w.atTime.through t && decide (l.minimum ≤ w.value)
def faults (l : Lot) := (l.units.filter (bad l)).length
def pending (l : Lot) (t : Moment) :=
  if taken l t then (l.units.filter (fun u => bad l u && !fixed l t u)).length else 0

def Unfixed (l : Lot) (t : Moment) (u : UnitTest) :=
  u.value < l.minimum ∧
  ∀ w, u.afterWork=some w → w.atTime.through t=true → w.value < l.minimum

theorem unit_iff (l t u) :
    (bad l u && !fixed l t u)=true ↔ Unfixed l t u := by
  cases h : u.afterWork with
  | none => simp [bad,fixed,Unfixed,h,Option.any]
  | some w =>
    cases e : w.atTime.through t <;> simp [bad,fixed,Unfixed,h,Option.any,e]

theorem pending_iff (l t) : 0 < pending l t ↔
    l.offer.act.time.through t=true ∧ l.offer.received=true ∧
    ∃ u∈l.units, Unfixed l t u := by
  have pos (xs : List UnitTest) : 0 < xs.length ↔ ∃ u, u∈xs := by
    cases xs with
    | nil => simp
    | cons a xs => exact iff_of_true (by simp) ⟨a,by simp⟩
  unfold pending
  split
  · next h =>
    rw [pos]
    simp only [taken,Bool.and_eq_true,seen] at h
    simp only [List.mem_filter,unit_iff,h.1,h.2,true_and]
  · next h =>
    simp only [taken,Bool.and_eq_true,seen] at h
    simp
    exact fun a b => (h ⟨a,b⟩).elim

theorem pending_bound (l t) : pending l t ≤ faults l ∧ faults l ≤ l.units.length := by
  have bound (xs : List UnitTest) :
      (xs.filter (fun u => bad l u && !fixed l t u)).length ≤ (xs.filter (bad l)).length ∧
      (xs.filter (bad l)).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases h : bad l a <;> cases k : fixed l t a <;> simp [List.filter,h,k] <;> omega
  have := bound l.units
  unfold pending faults
  split <;> omega

theorem repairs_only (l : Lot) (s t : Moment) (a : taken l s=true)
    (st : s.through t=true) : pending l t ≤ pending l s := by
  have step (u : UnitTest) (h : fixed l s u=true) : fixed l t u=true := by
    cases e : u.afterWork with
    | none => simp [fixed,e,Option.any] at h
    | some w =>
      simp only [fixed,e,Option.any,Bool.and_eq_true,Moment.through_iff] at h ⊢
      rw [Moment.through_iff] at st
      exact ⟨by omega,h.2⟩
  have down (xs : List UnitTest) :
      (xs.filter (fun u => bad l u && !fixed l t u)).length ≤
      (xs.filter (fun u => bad l u && !fixed l s u)).length := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      have k := step u
      cases b : bad l u <;> cases c : fixed l s u <;> cases d : fixed l t u <;>
        simp [List.filter,b,c,d] at k ⊢ <;> omega
  rw [pending,pending,if_pos a]
  split
  · exact down _
  · exact Nat.zero_le _



def elected (f : Input) (l : Lot) (m : Notice) :=
  m.byWhom==(item f).creditor && m.toWhom==(item f).debtor &&
  l.offer.act.time.through m.reached && m.reached.through f.sale.record.atTime &&
  Buyer.response ⟨RightBeforeSurety.price f,0,m.byTime,[]⟩ m.act m.reached m.reached ==
    some (.remove m.byTime 0)

def Election (f : Input) (l : Lot) (m : Notice) :=
  m.byWhom=(item f).creditor ∧ m.toWhom=(item f).debtor ∧
  l.offer.act.time.through m.reached=true ∧ m.reached.through f.sale.record.atTime=true ∧
  m.act=Buyer.fixDefect ∧ m.reached.earlier m.byTime=true

theorem elected_iff (f l m) : elected f l m=true ↔ Election f l m := by
  simp [elected,Election,Buyer.cases_iff,and_assoc]

def remedies (f : Input) (l : Lot) :=
  match l.choice with
  | none => (!l.offer.received || faults l == 0) && l.units.all (·.afterWork.isNone)
  | some m => l.offer.received && decide (0 < faults l) && elected f l m &&
    l.units.all fun u => u.afterWork.all fun (w : Retest) =>
      bad l u && w.seller==(item f).debtor && m.reached.earlier w.atTime &&
        w.atTime.through f.sale.record.atTime

def Remedy (f : Input) (l : Lot) : Prop :=
  match l.choice with
  | none => (l.offer.received=false ∨ faults l=0) ∧ ∀ u∈l.units, u.afterWork=none
  | some m => l.offer.received=true ∧ 0 < faults l ∧ Election f l m ∧
    ∀ u∈l.units, ∀ w, u.afterWork=some w → u.value < l.minimum ∧
      w.seller=(item f).debtor ∧ m.reached.earlier w.atTime=true ∧
      w.atTime.through f.sale.record.atTime=true

theorem remedies_iff (f l) : remedies f l=true ↔ Remedy f l := by
  have all (u : UnitTest) (p : Retest → Bool) :
      u.afterWork.all p=true ↔ ∀ w, u.afterWork=some w → p w=true := by
    cases u.afterWork <;> simp [Option.all]
  have no (r : Option Retest) : r.isNone=true ↔ r=none := by cases r <;> simp
  cases h : l.choice <;>
    simp [remedies,Remedy,h,List.all_eq_true,elected_iff,no,all,bad,and_assoc]



def batch (l : Lot) := if l.offer.received then [l.offer.act] else []

def linked (f : Input) (l : Lot) :=
  let s := f.sale.record.terms
  Sale.admitted (Bargain.skeleton f.sale) && Bargain.attached f.sale &&
  decide (s.concluded.day ≤ f.sale.supplyDay ∧ f.sale.supplyDay < f.sale.dueDay) &&
  f.cut.through f.sale.record.atTime && s.concluded.earlier l.offer.act.time &&
  l.offer.act.time.through f.sale.record.atTime && l.offer.act.uid != s.origin &&
  (report f l).partiesObject && decide (l.offer.act.what.units ≤ f.sale.quantity) &&
  l.units.length == l.offer.act.what.units &&
  (tape f).filter (item f).direct == batch l &&
  (tape f).all (fun e => e.time.through f.sale.record.atTime &&
    (e == l.offer.act || (e.uid != l.offer.act.uid && (cash f).direct e))) &&
  remedies f l && s.concluded.through (limit f l) &&
  decide (volume (cash f) f.sale.record.atTime (tape f) ≤ s.price)

def Linked (f : Input) (l : Lot) :=
  let s := f.sale.record.terms
  Sale.InScope (Bargain.skeleton f.sale) ∧
  f.sale.seller=(s.seller,Bargain.signed f.sale) ∧
  f.sale.buyer=(s.buyer,Bargain.signed f.sale) ∧
  s.concluded.day ≤ f.sale.supplyDay ∧ f.sale.supplyDay < f.sale.dueDay ∧
  f.cut.through f.sale.record.atTime=true ∧ s.concluded.earlier l.offer.act.time=true ∧
  l.offer.act.time.through f.sale.record.atTime=true ∧ l.offer.act.uid ≠ s.origin ∧
  Qualifies (item f) l.offer.act ∧ l.offer.act.what.units ≤ f.sale.quantity ∧
  l.units.length=l.offer.act.what.units ∧
  (tape f).filter (item f).direct=batch l ∧
  (∀ e∈tape f, e.time.through f.sale.record.atTime=true ∧
    (e=l.offer.act ∨ e.uid≠l.offer.act.uid ∧ Qualifies (cash f) e)) ∧ Remedy f l ∧
  s.concluded.through (limit f l)=true ∧
  volume (cash f) f.sale.record.atTime (tape f) ≤ s.price

theorem linked_iff (f l) : linked f l=true ↔ Linked f l := by
  have ok : (report f l).partiesObject=(item f).direct l.offer.act := rfl
  simp [linked,Linked,ok,Sale.admission,Bargain.attached,List.all_eq_true,
    direct_iff,remedies_iff,and_assoc]


inductive Count (l : Lot) (t : Moment) : List UnitTest → Nat → Prop where
  | nil : Count l t [] 0
  | add {u xs n} : Count l t xs n → Unfixed l t u → Count l t (u::xs) (n+1)
  | omit {u xs n} : Count l t xs n → ¬ Unfixed l t u → Count l t (u::xs) n

theorem count_iff (l t xs n) :
    (List.filter (fun u => bad l u && !fixed l t u) xs).length=n ↔ Count l t xs n := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons u xs ih =>
      rw [List.filter]
      split
      · next h => exact .add ih ((unit_iff ..).mp h)
      · next h => exact .omit ih (mt (unit_iff ..).mpr (by rw [h]; decide))
  · intro h
    induction h with
    | nil => rfl
    | add _ p ih => simp only [List.filter,(unit_iff ..).mpr p,List.length_cons,ih]
    | omit _ p ih => simp only [List.filter,Bool.not_eq_true _ |>.mp (mt (unit_iff ..).mp p),ih]

def Remainder (l : Lot) (t : Moment) (n : Nat) :=
  if taken l t then Count l t l.units n else n=0

theorem remainder_iff (l t n) : pending l t=n ↔ Remainder l t n := by
  unfold pending Remainder
  split
  · exact count_iff ..
  · exact eq_comm


def receivedUnits (l : Lot) (t : Moment) :=
  if taken l t then l.offer.act.what.units else 0

theorem physical (f l) (h : Linked f l) :
    volume (item f) f.cut (tape f)=receivedUnits l f.cut ∧
    pending l f.cut ≤ receivedUnits l f.cut ∧ receivedUnits l f.cut ≤ f.sale.quantity := by
  obtain ⟨_,_,_,_,_,_,_,_,_,same,qty,size,events,_⟩ := h
  have erase (xs : List (Item Delivery)) :
      volume (item f) f.cut xs = volume (item f) f.cut (xs.filter (item f).direct) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases e : (item f).direct x <;> simp [List.filter,volume,e,ih]
  rw [erase,events]
  have bound := pending_bound l f.cut
  refine ⟨?_,?_⟩
  · cases r : l.offer.received <;>
      simp [batch,r,volume,receivedUnits,taken,seen,(direct_iff ..).mpr same]
  unfold receivedUnits
  split
  · exact ⟨by omega,qty⟩
  · next no => simp [pending,no]



def openGoods (f : Input) (l : Lot) :=
  if born f then f.sale.quantity - receivedUnits l f.cut + pending l f.cut else 0

theorem interest_iff (f l) :
    0 < openGoods f l ↔ born f=true ∧
      (receivedUnits l f.cut < f.sale.quantity ∨
        (taken l f.cut=true ∧ ∃ u∈l.units, Unfixed l f.cut u)) := by
  have p : 0 < pending l f.cut ↔ taken l f.cut=true ∧ ∃ u∈l.units, Unfixed l f.cut u := by
    simp only [pending_iff,taken,seen,Bool.and_eq_true,and_assoc]
  rw [← p]
  cases h : born f <;> simp [openGoods,h] <;> omega

theorem conservation (f l) (h : Linked f l) (b : born f=true) :
    openGoods f l + (receivedUnits l f.cut - pending l f.cut) = f.sale.quantity := by
  obtain ⟨_,a,c⟩ := physical _ _ h
  rw [openGoods,if_pos b]
  omega

inductive Flaw where
  | quality | late | place
  deriving DecidableEq, Repr



def deviates (f : Input) (l : Lot) : Flaw → Bool
  | .quality => l.units.any (bad l)
  | .late => !(report f l).time
  | .place => (report f l).place == .no

def Deviation (f : Input) (l : Lot) : Flaw → Prop
  | .quality => ∃ u∈l.units, u.value < l.minimum
  | .late => (limit f l).earlier l.offer.act.time=true
  | .place => l.offer.place ≠ l.site

theorem deviates_iff (f l k) : deviates f l k=true ↔ Deviation f l k := by
  cases k with
  | quality => simp [deviates,Deviation,List.any_eq_true,bad]
  | late =>
    change (!l.offer.act.time.through (limit f l))=true ↔ _
    simp [Deviation,Moment.before_iff,← Bool.not_eq_true,Moment.through_iff]
    <;> omega
  | place =>
    change (Standard.response .alternative [⟨.term,l.site⟩] l.offer.place == .no)=true ↔ _
    simp [Deviation,Standard.response,Standard.possibilities,Standard.program,
      Standard.cumulative,Standard.Source.primary,List.filter,List.isEmpty]
    <;> split <;> simp_all [eq_comm]

def observed (f : Input) (l : Lot) (k : Flaw) :=
  linked f l && born f && seen l f.cut && deviates f l k

theorem observed_iff (f l k) :
    observed f l k=true ↔ Linked f l ∧ born f=true ∧
      l.offer.act.time.through f.cut=true ∧ Deviation f l k := by
  simp [observed,linked_iff,deviates_iff,seen,and_assoc]

theorem receipt_independent (f l r k) :
    deviates f {l with offer:={l.offer with received:=r}} k=deviates f l k := by
  cases k <;> rfl

def repairLate (l : Lot) (t : Moment) :=
  l.choice.any fun m => m.byTime.earlier t && decide (0 < pending l t)

theorem repairLate_iff (l t) : repairLate l t=true ↔
    ∃ m, l.choice=some m ∧ m.byTime.earlier t=true ∧
      l.offer.act.time.through t=true ∧ l.offer.received=true ∧
      ∃ u∈l.units, Unfixed l t u := by
  cases h : l.choice <;> simp [repairLate,h,Option.any,pending_iff]




def correction (f : Input) (l : Lot) : Option (Notice × Nat) :=
  if linked f l && decide (0 < pending l f.cut) then
    (l.choice.filter fun m => m.reached.through f.cut).map fun m => (m,pending l f.cut)
  else none

theorem correction_iff (f l m n) : correction f l=some (m,n) ↔
    Linked f l ∧ l.choice=some m ∧ Election f l m ∧ m.reached.through f.cut=true ∧
      Remainder l f.cut n ∧ 0<n := by
  have choice (h : Linked f l) (a : l.choice=some m) : Election f l m := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,_⟩ := h
    rw [Remedy,a] at r
    exact r.2.2.1
  have found :
      (l.choice.filter fun r => r.reached.through f.cut).map (fun r => (r,pending l f.cut))
        =some (m,n) ↔ l.choice=some m ∧ m.reached.through f.cut=true ∧ pending l f.cut=n := by
    cases h : l.choice with
    | none => simp [Option.filter]
    | some a =>
      by_cases eq : a=m
      · subst a
        cases r : m.reached.through f.cut <;> simp [Option.filter,r]
      · cases r : a.reached.through f.cut <;> simp [Option.filter,r,eq]
  rw [correction,← remainder_iff]
  split
  · next h =>
    obtain ⟨ok,p⟩ := (Bool.and_eq_true ..).mp h
    have good := (linked_iff ..).mp ok
    rw [found]
    exact ⟨fun ⟨a,v,z⟩ => ⟨good,a,choice good a,v,z,z ▸ of_decide_eq_true p⟩,
           fun ⟨_,a,_,v,z,_⟩ => ⟨a,v,z⟩⟩
  · next no =>
    refine iff_of_false (by simp) ?_
    rintro ⟨ok,_,_,_,rfl,p⟩
    exact no ((Bool.and_eq_true ..).mpr ⟨(linked_iff ..).mpr ok,decide_eq_true p⟩)

end Dogma.Personal.SuretyQuality
