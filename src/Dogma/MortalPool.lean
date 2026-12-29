import Dogma.MortalTrials
set_option autoImplicit false
namespace Dogma.Mortal.Pool
open Competition Personal.Rank




structure Support where
  original : Bond
  provider : Person
  cap : Nat
  last : Moment
  deriving Repr, DecidableEq
structure Ledger where
  early : List (Item Delivery)
  aid : List (Item Delivery)
  paidBack : List (Item Delivery)
  deriving Repr, DecidableEq

def pledge (b : Bond) (p : Support) := {b with debtor:=p.provider}
def title (b : Bond) (p : Support) := {b with creditor:=p.provider}

def linked (f : Case) (a : Assent) (c : Moment) (b : Bond) (p : Support) (xs : Ledger) :=
  f.role==Cession.Side.debtor && permits f.shape .creditor .singular && f.debt==p.original &&
    p.provider != f.debt.debtor && p.provider != b.debtor && p.provider != b.creditor &&
    c.through p.last && after f a b c xs.early &&
    Trace.ordered (f.receipts++xs.early++xs.aid++xs.paidBack) &&
    (xs.aid.all fun e => (pledge b p).direct e && a.date.through e.time && e.time.through c) &&
    (xs.paidBack.all fun e => (title b p).direct e && a.date.through e.time && e.time.through c)

def Connected (f : Case) (a : Assent) (c : Moment) (b : Bond) (p : Support) (xs : Ledger) :=
  f.role=.debtor ∧ permits f.shape .creditor .singular=true ∧ f.debt=p.original ∧ p.provider≠f.debt.debtor ∧ p.provider≠b.debtor ∧
  p.provider≠b.creditor ∧ c.through p.last=true ∧ after f a b c xs.early=true ∧
  Trace.Admissible (f.receipts++xs.early++xs.aid++xs.paidBack) ∧
  (∀ e ∈ xs.aid, Qualifies (pledge b p) e ∧ a.date.through e.time=true ∧ e.time.through c=true) ∧
  ∀ e ∈ xs.paidBack, Qualifies (title b p) e ∧ a.date.through e.time=true ∧ e.time.through c=true

theorem linked_iff (f a c b p xs) : linked f a c b p xs=true ↔ Connected f a c b p xs := by
  simp only [linked,Connected,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Trace.ordered_iff,
    List.all_eq_true,direct_iff,and_assoc]

structure Result where
  came : Bond
  used : Nat
  aid : Nat
  back : Nat
  ask : Nat
  creditor : Nat
  inherited : Nat
  openPool : Nat
  unpaid : Nat
  deriving Repr, DecidableEq

def spent (f : Case) (a : Assent) (h : Nat) :=
  {fund f a with spentElsewhere:=a.consumed+h}

def split (f : Case) (a : Assent) (c : Moment) (b : Bond) (p : Support) (xs : Ledger) :=
  let h := volume b c xs.early
  let u := volume (pledge b p) c xs.aid
  let r := volume (title b p) c xs.paidBack
  let s := spent f a h
  (dossier s c (b.units-h) p.cap u r).map fun z =>
    Result.mk b h u r z.1 z.2.1 z.2.2.1 (remaining s-r) z.2.2.2.2

def check (f : Case) (a : Assent) (c s : Moment) (d l m : Bool) (p : Support) (xs : Ledger) :=
  (enforce f a c s d l m).bind fun u =>
    if u.2.1=.separate ∧ linked f a c u.1 p xs=true ∧
       volume u.1 c xs.early ≤ u.2.2 then split f a c u.1 p xs else none

theorem check_iff (f a c s d l m p xs z) : check f a c s d l m p xs=some z ↔
    ∃ b k, enforce f a c s d l m=some (b,.separate,k) ∧ Connected f a c b p xs ∧
      volume b c xs.early ≤ k ∧ split f a c b p xs=some z := by
  cases e : enforce f a c s d l m with
  | none => simp [check,e]
  | some u =>
    obtain ⟨b,r,k⟩ := u
    cases r <;> simp [check,e,linked_iff,and_assoc]
    split <;> rename_i h <;> simp only [linked_iff,true_and] at h
    · exact ⟨fun k => ⟨h.1,h.2,k⟩,fun k => k.2.2⟩
    · exact iff_of_false (by intro k;cases k) (fun k => h ⟨k.1,k.2.1⟩)

theorem posted (f a c s d l m p xs z) (ok : check f a c s d l m p xs=some z) :
    balanceOf f a c s d l m xs.early=some
      (z.came.units-z.used,min z.came.units (a.value-a.consumed)-z.used,0) ∧
    z.ask=min (z.came.units-z.used) p.cap ∧ z.aid≤z.ask ∧
    z.creditor+z.aid+z.used=z.came.units ∧ z.inherited=z.aid ∧
    z.unpaid+z.back=z.aid ∧ a.consumed+z.used+z.back+z.openPool=a.value := by
  obtain ⟨b,k,e,h,hk,q⟩ := (check_iff ..).mp ok
  obtain ⟨u,_,v⟩ := (recovery ..).mp e
  have lim := v.resolve_right (fun w => by rw [h.1] at w;cases w.1)
  have z0 := ((entitled ..).mp u)
  obtain ⟨_,_,consent,_,_⟩ := z0
  have good := consent.2.2.2.2.2.2.2.2.2
  simp only [split,Option.map_eq_some'] at q
  obtain ⟨⟨n,y,j,o,l⟩,q,rfl⟩ := q
  obtain ⟨_,uu,uc,_,rr,ask,debt,successor,_,loss⟩ := (estate_iff ..).mp q
  have k0 := lim.2
  simp only [remaining,spent,fund] at rr ⊢
  refine ⟨?_,ask,?_,?_,successor,loss,?_⟩
  · simp [balanceOf,e,h.2.2.2.2.2.2.2.1,k0,Nat.sub_eq_zero_of_le hk]
    omega
  · omega
  · omega
  · omega



def plans (v : FreeRule) (z : Result) :=
  (field v .free ⟨z.creditor,z.inherited⟩ (z.openPool+z.back)).filter (fun x => decide (z.back ≤ x.fresh))

theorem possiblePlan (v z x) :
    x ∈ plans v z ↔ x ∈ field v .free ⟨z.creditor,z.inherited⟩ (z.openPool+z.back) ∧ z.back≤x.fresh := by
  simp [plans,List.mem_filter]

theorem noMore (v z x) (h : x ∈ plans v z) :
    x.old + (x.fresh-z.back) ≤ z.openPool ∧ x.old ≤ z.creditor ∧ x.fresh ≤ z.inherited := by
  obtain ⟨k,m⟩ := (possiblePlan ..).mp h
  cases v
  · rw [open_iff] at k
    simp only [capacity] at k;omega
  · change x ∈ outcomes .originalFirst _ _ at k
    rw [first_iff] at k
    subst x;simp only [first] at m ⊢;omega
  · rw [ratio_iff,open_iff] at k
    simp only [capacity] at k;omega
namespace Checks
open Tests

def promise : Support := ⟨loan 50,8,50,day 20⟩
def leg (id h p q n : Nat) :=
  if n=0 then [] else [small id n (day h) p q]
def book (h u r : Nat) : Ledger :=
  ⟨leg 20 6 6 3 h,leg 21 7 8 3 u,leg 22 8 6 8 r⟩
def inspect (xs : Ledger) (p := promise) :=
  check (borrower .debtor 50) (assent 2 6) now now true false false p xs
def showAmounts (h u r : Nat) :=
  (inspect (book h u r)).map fun z =>
    (z.ask,z.creditor,z.inherited,z.openPool,z.unpaid)
def sortBy (v : FreeRule) (h u r : Nat) :=
  (inspect (book h u r)).map fun z => plans v z

theorem figures :
    showAmounts 40 0 0=some (10,10,0,0,0) ∧
    showAmounts 40 10 0=some (10,0,10,0,10) ∧
    showAmounts 40 50 40=none ∧ showAmounts 40 10 1=none ∧
    showAmounts 0 50 40=some (50,0,50,0,10) ∧ showAmounts 0 50 41=none ∧
    showAmounts 20 30 10=some (30,0,30,10,20) ∧
    showAmounts 41 9 0=none ∧
    inspect (book 20 30 10) {promise with provider:=9}=none ∧
    inspect {book 20 30 10 with paidBack:=leg 22 6 6 8 10}=none ∧
    inspect {book 20 30 10 with paidBack:=leg 21 8 6 8 10}=none := by
  repeat' first | apply And.intro | rfl

theorem priorities :
    sortBy .analogy 0 25 0=some [⟨25,15⟩] ∧
    sortBy .proportional 0 25 0=some [⟨20,20⟩] ∧
    sortBy .analogy 0 25 20=some [] ∧
    sortBy .proportional 0 25 20=some [⟨20,20⟩] ∧
    sortBy .openChoice 40 10 0=some [⟨0,0⟩] := by
  repeat' first | apply And.intro | rfl
end Checks
end Dogma.Mortal.Pool
