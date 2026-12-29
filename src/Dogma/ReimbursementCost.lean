import Dogma.SeriesExtensionCash
import Dogma.InboxAllowance



set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

namespace Dogma.Repeat.ReimbursementCost
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open Slice.Resolution.Next (Transfer)



structure Lot where
  id : Key
  available : Moment
  owner : Life.Person
  holder : Life.Person
  amount : Money
  deriving Repr, DecidableEq



structure Payment where
  day : Day
  wire : Transfer
  lot : Key
  authority : Option Key
  deriving Repr, DecidableEq

def Payment.time (r : Payment) : Moment := ⟨r.day,r.wire.order⟩
def Payment.actual (r : Payment) := r.wire.entry r.day

inductive Instrument where
  | instruction
  | donation
  deriving Repr, DecidableEq




structure Paper where
  id : Key
  issued : Moment
  issuer : Life.Person
  kind : Instrument
  day : Day
  wire : Transfer
  lot : Key
  deriving Repr, DecidableEq

structure Debit where
  id : EventId
  time : Moment
  sender : Life.Person
  lot : Key
  amount : Money
  deriving Repr, DecidableEq

def Payment.debit (r : Payment) : Debit :=
  ⟨r.wire.id,r.time,r.wire.payer,r.lot,r.wire.amount⟩

structure Book where
  lots : List Lot
  papers : List Paper
  other : List Debit
  rows : List Payment
  deriving Repr, DecidableEq

def Book.debits (b : Book) := b.other ++ b.rows.map Payment.debit


def countBy {α : Type} (key : α → Nat) (amount : α → Nat) (n : Nat) : List α → Nat
  | [] => 0
  | x::xs => (if key x=n then amount x else 0) + countBy key amount n xs

theorem count_append {α : Type} (k a : α → Nat) (n : Nat) (xs ys : List α) :
    countBy k a n (xs++ys)=countBy k a n xs + countBy k a n ys := by
  induction xs with
  | nil => simp [countBy]
  | cons x xs ih =>
    change (if k x=n then a x else 0)+countBy k a n (xs++ys)=_
    rw [ih,countBy,Nat.add_assoc]

theorem single_le {α : Type} (k a : α → Nat) {x : α} {xs : List α} (m : x ∈ xs) :
    a x ≤ countBy k a (k x) xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp m with h|h
    · subst y; simp [countBy]; omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left ..)

def spent := countBy Debit.lot Debit.amount
def received := countBy (fun r : Payment => r.wire.source) (fun r => r.wire.amount)

def distinct {α : Type} [DecidableEq α] (id : α → Nat) (xs : List α) :=
  xs.all fun x => decide (xs.filter (fun y => id y == id x)=[x])

def Unique {α : Type} (id : α → Nat) (xs : List α) :=
  ∀ x ∈ xs, xs.filter (fun y => id y == id x)=[x]

theorem distinct_iff {α : Type} [DecidableEq α] (id : α → Nat) (xs : List α) :
    distinct id xs=true ↔ Unique id xs := by
  simp only [distinct,Unique,List.all_eq_true,decide_eq_true_eq]

theorem unique_of_key {α : Type} {id : α → Nat} {xs : List α} (h : Unique id xs)
    {x y} (p : x ∈ xs) (q : y ∈ xs) (e : id x=id y) : x=y := by
  have g := h x p
  rw [e,h y q] at g
  exact (List.cons.inj g).1.symm

def coversDebit (d : Debit) (l : Lot) :=
  d.lot==l.id && d.sender==l.holder && l.available.earlier d.time

def Backed (d : Debit) (l : Lot) :=
  d.lot=l.id ∧ d.sender=l.holder ∧ l.available.earlier d.time=true

def reserves (b : Book) :=
  distinct Lot.id b.lots && distinct Debit.id b.debits &&
  (b.lots.all fun l => decide (spent l.id b.debits ≤ l.amount)) &&
  b.debits.all fun d => decide (0<d.amount) && b.lots.any (coversDebit d)

def Reserves (b : Book) :=
  Unique Lot.id b.lots ∧ Unique Debit.id b.debits ∧
  (∀ l ∈ b.lots, spent l.id b.debits ≤ l.amount) ∧
  ∀ d ∈ b.debits, 0<d.amount ∧ ∃ l ∈ b.lots, Backed d l

theorem reserves_iff (b) : reserves b=true ↔ Reserves b := by
  simp only [reserves,Reserves,distinct_iff,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq,coversDebit,Backed,beq_iff_eq,and_assoc]



theorem available {b : Book} (h : Reserves b) {d : Debit} {xs ys : List Debit}
    (pos : b.debits=xs++d::ys) :
    0<d.amount ∧ ∃ l ∈ b.lots, Backed d l ∧
      spent l.id xs+d.amount+spent l.id ys ≤ l.amount := by
  obtain ⟨p,l,m,z⟩ := h.2.2.2 d (pos ▸ List.mem_append_of_mem_right xs (.head _))
  have u := h.2.2.1 l m
  rw [pos] at u
  simp only [spent,count_append,countBy,z.1,if_true,←Nat.add_assoc] at u
  exact ⟨p,l,m,z,u⟩

theorem noReuse {b : Book} (h : Reserves b) {d e : Debit} {xs ys zs : List Debit}
    (pos : b.debits=xs++d::(ys++e::zs)) (same : d.lot=e.lot) :
    d.id≠e.id ∧ ∃ l ∈ b.lots, Backed d l ∧ Backed e l ∧
      spent l.id xs+d.amount+spent l.id ys+e.amount+spent l.id zs ≤ l.amount := by
  obtain ⟨_,l,m,v,u⟩ := available h pos
  have md : d ∈ b.debits := by rw [pos]; exact List.mem_append_of_mem_right _ (.head _)
  have me : e ∈ b.debits := by
    rw [pos]; exact List.mem_append_of_mem_right _ (.tail _ (List.mem_append_of_mem_right _ (.head _)))
  obtain ⟨_,f,q,w⟩ := h.2.2.2 _ me
  have eq : f=l := unique_of_key h.1 q m (w.1.symm.trans (same.symm.trans v.1))
  subst f
  refine ⟨?_,l,m,v,w,?_⟩
  · intro he
    have a := h.2.1 _ md
    have two : ∀ as bs : List Debit,
        ((as++d::(bs++e::zs)).filter fun t => t.id==d.id)≠[d] := by
      intro as bs
      have inside : e ∈ (bs++e::zs).filter (fun t => t.id==d.id) :=
        List.mem_filter.mpr ⟨List.mem_append_of_mem_right _ (.head _),(beq_iff_eq ..).mpr he.symm⟩
      induction as with
      | nil =>
        simp only [List.nil_append,List.filter_cons,beq_self_eq_true,if_true]
        intro g; rw [(List.cons.inj g).2] at inside; contradiction
      | cons a as ih =>
        simp only [List.cons_append,List.filter_cons]
        split
        · intro g
          have k : d ∈ (as++d::(bs++e::zs)).filter (fun t => t.id==d.id) :=
            List.mem_filter.mpr ⟨List.mem_append_of_mem_right _ (.head _),by simp⟩
          rw [(List.cons.inj g).2] at k; contradiction
        · exact ih
    rw [pos] at a
    exact two xs ys a
  · simp only [spent,count_append,countBy,w.1,if_true,←Nat.add_assoc] at u
    exact u

def matchesPaper (r : Payment) (l : Lot) (p : Paper) :=
  r.authority==some p.id && p.issued.earlier r.time && p.issuer==l.owner &&
  p.day==r.day && p.wire==r.wire && p.lot==r.lot &&
  ((p.kind==.instruction && l.owner==r.wire.debtor) ||
   (p.kind==.donation && l.owner==r.wire.payer))

def Mandate (r : Payment) (l : Lot) (p : Paper) :=
  r.authority=some p.id ∧ p.issued.earlier r.time=true ∧ p.issuer=l.owner ∧
  p.day=r.day ∧ p.wire=r.wire ∧ p.lot=r.lot ∧
  ((p.kind=.instruction ∧ l.owner=r.wire.debtor) ∨
   (p.kind=.donation ∧ l.owner=r.wire.payer))

def authorized (b : Book) (r : Payment) (l : Lot) :=
  if r.wire.payer=r.wire.debtor then r.authority==none && l.owner==r.wire.debtor
  else b.papers.any (matchesPaper r l)

def Authority (b : Book) (r : Payment) (l : Lot) :=
  (r.wire.payer=r.wire.debtor ∧ r.authority=none ∧ l.owner=r.wire.debtor) ∨
  (r.wire.payer≠r.wire.debtor ∧ ∃ p ∈ b.papers, Mandate r l p)

theorem authority_iff (b r l) : authorized b r l=true ↔ Authority b r l := by
  by_cases e : r.wire.payer=r.wire.debtor <;>
    simp [authorized,Authority,e,List.any_eq_true,matchesPaper,Mandate,and_assoc]



def face (c : Life.Terms) (e : Life.Event) : Nat :=
  match e.fact with
  | .paid s k d n => if s=c.surety ∧ k=c.creditor ∧ d=c.original then n else 0
  | _ => 0

theorem face_iff (c e n) (p : 0<n) :
    face c e=n ↔ e.fact=.paid c.surety c.creditor c.original n := by
  cases h : e.fact <;> simp [face,h,Ne.symm (Nat.ne_of_gt p)]
  split
  · next h => simp [h.1,h.2.1,h.2.2]
  · next h =>
    exact iff_of_false (Ne.symm (Nat.ne_of_gt p)) fun ⟨a,b,d,_⟩ => h ⟨a,b,d⟩

def purpose (c : Life.Terms) (r : Payment) :=
  let w := r.wire
  w.debt==c.debt && w.debtor==c.original && w.recipient==c.surety &&
  w.way==.repeatRegress && w.payer != c.creditor && w.payer != c.surety && decide (0<w.amount)

def Purpose (c : Life.Terms) (r : Payment) :=
  let w := r.wire
  w.debt=c.debt ∧ w.debtor=c.original ∧ w.recipient=c.surety ∧
  w.way=.repeatRegress ∧ w.payer≠c.creditor ∧ w.payer≠c.surety ∧ 0<w.amount

def earlierCost (c : Life.Terms) (b : Book) (r : Payment) (e : Life.Event) :=
  e.id==r.wire.source && e.debt==c.debt && (atEvent e).earlier r.time &&
    decide (received e.id b.rows ≤ face c e)

def Origin (c : Life.Terms) (b : Book) (r : Payment) (e : Life.Event) :=
  e.id=r.wire.source ∧ e.debt=c.debt ∧ (atEvent e).earlier r.time=true ∧
    received e.id b.rows ≤ face c e

def timeline (es : List Life.Event) (b : Book) :=
  (es++b.rows.map Payment.actual).map fun e =>
    (⟨e.id,e.debt,atEvent e,e.fact⟩ : Dogma.Item Life.Fact)

def toSurety (c : Life.Terms) (e : Life.Event) :=
  match e.fact with
  | .paid _ k _ _ => k==c.surety
  | _ => false

def verify (c : Life.Terms) (es : List Life.Event) (b : Book) :=
  c.original != c.creditor && c.original != c.surety && c.surety != c.creditor &&
  reserves b && distinct Paper.id b.papers && distinct Life.Event.id (es++b.rows.map Payment.actual) &&
  Trace.ordered (timeline es b) && (es.all fun e => toSurety c e != true) &&
  b.rows.all fun r => purpose c r && es.any (earlierCost c b r) &&
    b.lots.any fun l => coversDebit r.debit l && authorized b r l

def Verified (c : Life.Terms) (es : List Life.Event) (b : Book) :=
  c.original≠c.creditor ∧ c.original≠c.surety ∧ c.surety≠c.creditor ∧
  Reserves b ∧ Unique Paper.id b.papers ∧ Unique Life.Event.id (es++b.rows.map Payment.actual) ∧
  Trace.Admissible (timeline es b) ∧ (∀ e ∈ es, toSurety c e≠true) ∧
  ∀ r ∈ b.rows, Purpose c r ∧ (∃ e ∈ es, Origin c b r e) ∧
    ∃ l ∈ b.lots, Backed r.debit l ∧ Authority b r l

theorem verify_iff (c es b) : verify c es b=true ↔ Verified c es b := by
  simp only [verify,Verified,Trace.ordered_iff,reserves_iff,distinct_iff,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true,authority_iff,coversDebit,Backed,purpose,Purpose,earlierCost,Origin,
    beq_iff_eq,bne_iff_ne,decide_eq_true_eq,and_assoc]

variable {c : Life.Terms} {es : List Life.Event} {b : Book} {r : Payment}

theorem perRow (v : Verified c es b) (m : r ∈ b.rows) :
    Purpose c r ∧ (∃ e ∈ es, Origin c b r e) ∧
    ∃ l ∈ b.lots, Backed r.debit l ∧ Authority b r l ∧ spent l.id b.debits ≤ l.amount := by
  obtain ⟨p,g,l,w,k,a⟩ := v.2.2.2.2.2.2.2.2 r m
  exact ⟨p,g,l,w,k,a,v.2.2.2.1.2.2.1 _ w⟩

theorem oneAndMany (v : Verified c es b) (m : r ∈ b.rows) :
    ∃ e ∈ es, e.id=r.wire.source ∧ e.debt=c.debt ∧ (atEvent e).earlier r.time=true ∧
      e.fact=.paid c.surety c.creditor c.original (face c e) ∧
      0<r.wire.amount ∧ r.wire.amount ≤ received r.wire.source b.rows ∧
      received r.wire.source b.rows ≤ face c e := by
  obtain ⟨p,⟨e,w,k,d,t,u⟩,_⟩ := perRow v m
  have pos := p.2.2.2.2.2.2
  have le : r.wire.amount ≤ received r.wire.source b.rows := single_le (fun x : Payment => x.wire.source) (fun x => x.wire.amount) m
  rw [k] at u
  exact ⟨e,w,k,d,t,(face_iff c e _ (Nat.lt_of_lt_of_le pos (Nat.le_trans le u))).mp rfl,pos,le,u⟩



def own (b : Book) (r : Payment) :=
  b.lots.any fun l => l.id==r.lot && l.owner==r.wire.debtor

def debitOf (b : Book) (r : Payment) := if own b r then r.wire.amount else 0

def expense (b : Book) (id : EventId) :=
  countBy (fun x => x.wire.source) (debitOf b) id b.rows

def cost (c : Life.Terms) (es : List Life.Event) (b : Book) (id : EventId) : Option Nat :=
  if verify c es b then some (expense b id) else none

theorem cost_iff (c es b id n) : cost c es b id=some n ↔ Verified c es b ∧ expense b id=n := by
  simp only [cost,←verify_iff]; split <;> simp [*]

theorem own_iff {l : Lot} (v : Verified c es b) (mem : l ∈ b.lots) (z : Backed r.debit l) :
    own b r=true ↔ l.owner=r.wire.debtor := by
  simp only [own,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  have a : r.lot=l.id := z.1
  constructor
  · rintro ⟨u,q,k,h⟩
    have e : u=l := unique_of_key v.2.2.2.1.1 q mem (k.trans a)
    exact e ▸ h
  · exact fun h => ⟨l,mem,a.symm,h⟩

def funding (b : Book) (r : Payment) : Funding :=
  if own b r then
    if r.wire.payer=r.wire.debtor then .own else .employee
  else .gift

theorem classification (v : Verified c es b) (m : r ∈ b.rows) :
    ∃ l ∈ b.lots, Backed r.debit l ∧
    ((funding b r=.own ∧ r.wire.payer=r.wire.debtor ∧ l.owner=r.wire.debtor ∧ r.authority=none) ∨
     (r.wire.payer≠r.wire.debtor ∧ ∃ p ∈ b.papers, Mandate r l p ∧
       ((funding b r=.employee ∧ p.kind=.instruction ∧ l.owner=r.wire.debtor) ∨
        (funding b r=.gift ∧ p.kind=.donation ∧ l.owner=r.wire.payer)))) := by
  obtain ⟨_,_,l,q,z,h,_⟩ := perRow v m
  refine ⟨l,q,z,?_⟩
  simp only [funding,own_iff v q z]
  rcases h with ⟨a,u,w⟩|⟨a,p,t,g⟩
  · exact Or.inl ⟨by simp [a,w],a,w,u⟩
  · refine Or.inr ⟨a,p,t,g,?_⟩
    rcases g.2.2.2.2.2.2 with ⟨j,o⟩|⟨j,o⟩
    · exact Or.inl ⟨by simp [o,a],j,o⟩
    · exact Or.inr ⟨by simp [o,a],j,o⟩


theorem lineCost (v : Verified c es b) (m : r ∈ b.rows) :
    costToDebtor (funding b r) r.wire.amount=some (debitOf b r) ∧
    (debitOf b r=r.wire.amount ↔ own b r=true) ∧
    (debitOf b r=0 ↔ funding b r=.gift) := by
  have p : 0<r.wire.amount := (perRow v m).1.2.2.2.2.2.2
  cases e : own b r <;> by_cases a : r.wire.payer=r.wire.debtor <;>
    simp [funding,e,a,costToDebtor,debitOf,Nat.ne_of_gt p,Ne.symm (Nat.ne_of_gt p)]

theorem attributable (v : Verified c es b) (m : r ∈ b.rows) :
    own b r=true ↔ ∃ l ∈ b.lots, Backed r.debit l ∧ l.owner=r.wire.debtor ∧
      ((r.wire.payer=r.wire.debtor ∧ r.authority=none) ∨
        (r.wire.payer≠r.wire.debtor ∧ ∃ p ∈ b.papers, Mandate r l p ∧ p.kind=.instruction)) := by
  constructor
  · intro o
    obtain ⟨_,_,l,q,z,h,_⟩ := perRow v m
    have k := (own_iff v q z).mp o
    refine ⟨l,q,z,k,?_⟩
    rcases h with ⟨a,u,_⟩|⟨a,p,t,g⟩
    · exact Or.inl ⟨a,u⟩
    · refine Or.inr ⟨a,p,t,g,?_⟩
      exact (g.2.2.2.2.2.2.resolve_right fun j => a (j.2.symm.trans k)).1
  · rintro ⟨l,q,z,h,_⟩
    exact (own_iff v q z).mpr h
theorem expenseBound (b : Book) (id : EventId) :
    expense b id ≤ received id b.rows := by
  unfold expense received
  induction b.rows with
  | nil => exact Nat.le_refl _
  | cons r xs ih =>
    rw [countBy,countBy]
    apply Nat.add_le_add _ ih
    unfold debitOf
    split
    · split <;> omega
    · exact Nat.zero_le _



theorem equal_iff (v : Verified c es b) (id : EventId) :
    expense b id=received id b.rows ↔
      ∀ x ∈ b.rows, x.wire.source=id → own b x=true := by
  have aux (xs : List Payment) (sub : ∀ x ∈ xs, x ∈ b.rows) :
      let t := countBy (fun x => x.wire.source) (debitOf b) id xs
      t ≤ received id xs ∧
        (t=received id xs ↔ ∀ x ∈ xs, x.wire.source=id → own b x=true) := by
    induction xs with
    | nil => simp [received,countBy]
    | cons x xs ih =>
      obtain ⟨le,iff⟩ := ih (fun u hx => sub u (.tail _ hx))
      have p : 0<x.wire.amount := (perRow v (sub x (.head _))).1.2.2.2.2.2.2
      unfold received at *
      simp only [countBy, List.mem_cons, or_imp, forall_and, forall_eq,←iff]
      by_cases a : x.wire.source=id <;> cases o : own b x <;>
        simp [debitOf,a,o,le]
      all_goals
        have lt := Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_left p)
        first | exact ⟨Nat.le_of_lt lt,Nat.ne_of_lt lt⟩ | exact ⟨Nat.add_le_add_left le _,⟨Nat.add_left_cancel,congrArg (Nat.add _)⟩⟩
  exact (aux b.rows fun _ h => h).2

theorem giftGap (v : Verified c es b) (m : r ∈ b.rows) (g : funding b r=.gift) :
    expense b r.wire.source < received r.wire.source b.rows := by
  have ne : expense b r.wire.source≠received r.wire.source b.rows := by
    intro h
    have ownD := (equal_iff v _).mp h _ m rfl
    unfold funding at g
    rw [if_pos ownD] at g
    split at g <;> contradiction
  exact Nat.lt_of_le_of_ne (expenseBound ..) ne


theorem twoOrigins (v : Verified c es b) {s : Payment} (mr : r ∈ b.rows)
    (ms : s ∈ b.rows) (diff : r.wire.source≠s.wire.source) :
    ∃ e ∈ es, ∃ f ∈ es, e.id=r.wire.source ∧ f.id=s.wire.source ∧ e≠f ∧
      (received e.id b.rows ≤ face c e ∧ received f.id b.rows ≤ face c f) ∧
      expense b e.id+expense b f.id ≤ face c e+face c f := by
  obtain ⟨e,m,k,_,_,_,_,_,x⟩ := oneAndMany v mr
  obtain ⟨f,n,j,_,_,_,_,_,y⟩ := oneAndMany v ms
  rw [←k] at x
  rw [←j] at y
  refine ⟨e,m,f,n,k,j,?_,⟨x,y⟩,
    Nat.add_le_add (Nat.le_trans (expenseBound ..) x) (Nat.le_trans (expenseBound ..) y)⟩
  intro same
  subst f
  exact diff (k.symm.trans j)


def priorSpend (b : Book) (id : Key) (t : Moment) :=
  spent id (b.debits.filter (fun z => z.time.earlier t))

theorem timedBalance (h : Reserves b) {d : Debit} (m : d ∈ b.debits) :
    ∃ l ∈ b.lots, Backed d l ∧ priorSpend b l.id d.time+d.amount≤l.amount := by
  obtain ⟨_,l,w,z⟩ := h.2.2.2 d m
  have sub (ds : List Debit) :
      spent l.id (ds.filter (fun u => u.time.earlier d.time)) ≤ spent l.id ds := by
    induction ds with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.filter_cons]
      split
      · exact Nat.add_le_add_left ih _
      · exact Nat.le_trans ih (Nat.le_add_left ..)
  refine ⟨l,w,z,Nat.le_trans ?_ (h.2.2.1 _ w)⟩
  unfold priorSpend
  revert m
  induction b.debits with
  | nil => intro m; contradiction
  | cons x xs ih =>
    intro m
    rw [List.filter_cons]
    rcases List.mem_cons.mp m with a|a
    · subst x
      have f : d.time.earlier d.time≠true := by simp [Moment.before_iff]
      rw [if_neg f]
      rw [Nat.add_comm]
      change _ ≤ (if d.lot=l.id then d.amount else 0)+spent l.id xs
      rw [if_pos z.1]
      exact Nat.add_le_add_left (sub xs) _
    · have p := ih a
      split
      · change ((if x.lot=l.id then x.amount else 0)+_)+_ ≤ _
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left p _
      · exact Nat.le_trans p (Nat.le_add_left ..)
end Dogma.Repeat.ReimbursementCost
