import Dogma.CostAdvanceLedger
set_option autoImplicit false
namespace Dogma.Cession.Cost.Advance

open Bank (Posting Charge)
open Bank.Price (Case Rate plan priced subject)




structure Statement where
  posting : Posting
  tariff : Rate
  charge : Charge

structure File where
  bank : Case
  spent : Moment
  statement : Option Statement
  other : Line
  log : Journal
  acceptedExpense : Bool := false

inductive Slot where | wire | other
  deriving DecidableEq, Repr

def facts (x : File) : Facts :=
  {subject x.bank with acceptedExpense := x.acceptedExpense}

def wireQuote (u : Case) : Option Quote :=
  if plan u u.proposal.submitted then
    some ⟨u.proposal.forOrder,u.order.payer,u.proposal.submitted,Bank.Price.forecast u⟩
  else none

def invoice (s : Statement) : Bill :=
  let c := s.charge
  ⟨s.posting.id,s.posting.order,c.move,c.customer,c.unit,s.posting.booked,
    c.charged,c.usual,c.caused,c.necessary⟩

def wireBill (u : Case) (s : Statement) : Option Bill :=
  let p := s.posting
  if priced u.placement u.banks s.tariff p s.charge &&
      (Bank.place u.placement p.booked).isSome &&
      (Bank.credit u.placement u.order p p.booked).isSome
    then some (invoice s) else none

theorem wireBill_iff (u s a v box) :
    wireBill u s = some a ↔ a = invoice s ∧
      ∃ z, Bank.Price.itemized u.placement u.banks s.tariff u.order s.posting
        s.charge s.posting.booked v box = some z := by
  simp only [Bank.Price.statement,wireBill]
  cases h : Bank.place u.placement s.posting.booked <;>
    cases g : Bank.credit u.placement u.order s.posting s.posting.booked <;>
    simp [h,g]
  cases priced u.placement u.banks s.tariff s.posting s.charge <;> simp [eq_comm (a:=a)]

def line (x : File) : Slot → Line
  | .wire => ⟨x.bank.order.id,x.bank.order.ordered,x.spent,true,wireQuote x.bank,
                x.statement.bind (wireBill x.bank)⟩
  | .other => x.other

theorem tariff_iff (x t q) : estimate (facts x) (line x .wire) t = some q ↔
    plan x.bank x.bank.proposal.submitted = true ∧
    x.bank.proposal.submitted.through t = true ∧
    q = ⟨x.bank.proposal.forOrder,x.bank.order.payer,x.bank.proposal.submitted,
      Bank.Price.forecast x.bank⟩ := by
  rw [estimate_iff]
  cases g : plan x.bank x.bank.proposal.submitted with
  | false => simp [Estimated,line,wireQuote,g]
  | true =>
    have h := g
    simp only [plan,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,d⟩,_⟩,_⟩,p⟩,_⟩,_⟩,m⟩,_⟩,_⟩,_⟩ := h
    simp only [Estimated,line,wireQuote,g,if_true,Option.some.injEq,true_and]
    constructor
    · rintro ⟨rfl,_,_,_,_,_,e⟩
      exact ⟨e,rfl⟩
    · rintro ⟨e,rfl⟩
      exact ⟨rfl,eq_of_beq d,eq_of_beq p,rfl,rfl,m,e⟩




def visible (x : File) (t : Moment) := x.log.filter fun e => e.time.through t

def docIds (l : Line) (t : Moment) :=
  match l.proof with
  | some a => if a.seen.through t then [a.uid] else []
  | none => []

def reserved (x : File) (t : Moment) :=
  let m := x.bank.placement.m
  [m.id,m.key,x.bank.order.id,x.other.key] ++
    docIds (line x .wire) t ++ docIds x.other t

def apart (l : Line) (t : Moment) :=
  t != l.start && t != l.spent && !(l.quote.any fun q => t == q.made) &&
    !(l.proof.any fun a => t == a.seen)

def Apart (l : Line) (t : Moment) :=
  t ≠ l.start ∧ t ≠ l.spent ∧ (∀ q, l.quote = some q → t ≠ q.made) ∧
    (∀ a, l.proof = some a → t ≠ a.seen)

theorem apart_iff (l t) : apart l t = true ↔ Apart l t := by
  unfold apart Apart
  cases l.quote <;> cases l.proof <;> simp [Option.any,and_assoc]

def consistent (l : Line) (t : Moment) :=
  !(l.proof.any fun a => a.seen.through t && !l.spent.through a.seen)

def audit (x : File) (t : Moment) :=
  let xs := visible x t
  Trace.ordered xs && Many.distinct (reserved x t) &&
    consistent (line x .wire) t && consistent x.other t &&
    xs.all fun e => decide (e.uid ∉ reserved x t) && apart (line x .wire) e.time &&
      apart x.other e.time && e.time != x.bank.placement.m.date

def Consistent (l : Line) (t : Moment) :=
  ∀ a, l.proof = some a → a.seen.through t = true → l.spent.through a.seen = true

def Admissible (x : File) (t : Moment) :=
  Trace.Admissible (visible x t) ∧ Many.Distinct (reserved x t) ∧
  Consistent (line x .wire) t ∧ Consistent x.other t ∧
  ∀ e ∈ visible x t, e.uid ∉ reserved x t ∧ Apart (line x .wire) e.time ∧
    Apart x.other e.time ∧ e.time ≠ x.bank.placement.m.date

theorem audit_iff (x t) : audit x t = true ↔ Admissible x t := by
  have h (l : Line) : consistent l t = true ↔ Consistent l t := by
    unfold consistent Consistent
    cases l.proof <;> simp [Option.any]
    rename_i a
    cases a.seen.through t <;> simp
  simp [audit,Admissible,Trace.ordered_iff,Many.distinct_iff,h,List.all_eq_true,
    apart_iff,and_assoc]

def balance (v : Reading) (w : Limit) (x : File) (i : Slot) (t : Moment) (s : Stage) :=
  let l := line x i
  if audit x t then
    (amountAt v w (facts x) l t s).map (settle (facts x) l.key t x.log)
  else none

theorem balance_iff (v w x i t s z) : balance v w x i t s = some z ↔
    Admissible x t ∧ ∃ n, BasisFor v w (facts x) (line x i) t s n ∧
      Reconciled (facts x) (line x i).key t x.log n z := by
  simp only [balance,← audit_iff,← amount_iff,← settle_iff]
  cases audit x t <;> simp [Option.map_eq_some']



def may (v : Reading) (w : Limit) (x : File) (i : Slot) (t : Moment) (q : Ask) :=
  if audit x t then
    some ((balance v w x i t q.stage).any (fun z => addressed (line x i).key z q))
  else none

def Entitled (v : Reading) (w : Limit) (x : File) (i : Slot) (t : Moment) (q : Ask) :=
  let f := facts x
  let l := line x i
  Admissible x t ∧ ∃ n, BasisFor v w f l t q.stage n ∧ PartiesFor f.event.move f.unit q ∧
    0 < q.units ∧ ∃ paid, Accounts f l.key t x.log paid ∧ paid + q.units ≤ n

theorem may_iff (v w x i t q) : may v w x i t q = some true ↔ Entitled v w x i t q := by
  unfold Entitled
  simp only [may,balance,← amount_iff,← audit_iff,← received_iff]
  cases audit x t with
  | false => simp
  | true =>
    cases h : amountAt v w (facts x) (line x i) t q.stage with
    | none => simp [Option.any]
    | some n =>
      have c := ((amount_iff ..).mp h).2.2.1
      simp [Option.any,cap_iff v _ _ _ _ _ _ c]

theorem refusal_iff (v w x i t q) : may v w x i t q = some false ↔
    Admissible x t ∧ ¬ Entitled v w x i t q := by
  rw [← may_iff,← audit_iff]
  unfold may
  cases audit x t <;> simp




theorem inTransit (v x i early t z q)
    (prior : balance v .instruction x i early .advance = some z)
    (later : early.through t = true) (sent : (line x i).start.through t = true)
    (notice : q.stage = Stage.advance) :
    may v .instruction x i t q ≠ some true ∧
    (may v .spending x i t q = some true ↔
      Admissible x t ∧ t.earlier (line x i).spent = true ∧
      PartiesFor (facts x).event.move (facts x).unit q ∧ 0 < q.units ∧
      received (facts x) (line x i).key t x.log + q.units ≤ z.base) := by
  obtain ⟨_,n,h,r⟩ := (balance_iff ..).mp prior
  have survives := window _ _ _ _ _ _ ((amount_iff ..).mpr h) later
  simp only [ne_eq,may_iff,Entitled,notice,← received_iff,r.2.2.1]
  constructor
  · rintro ⟨_,_,e,_⟩
    have u := e.2.2.2.2.2.1
    simp only [deadline,Moment.before_iff,Moment.through_iff] at sent u
    omega
  · constructor
    · rintro ⟨d,m,j,p,a,k,rfl,b⟩
      have g := (amount_iff ..).mpr j
      have u := beforeSpending g
      have eq := Option.some.inj (g.symm.trans (survives.mpr u))
      exact ⟨d,u,p,a,eq ▸ b⟩
    · rintro ⟨d,u,p,a,b⟩
      exact ⟨d,n,(amount_iff ..).mp (survives.mpr u),p,a,_,rfl,b⟩



def presented (x : File) (i : Slot) (t : Moment) (e : Row) (q : Ask) :=
  decide (e ∈ visible x t) && e.deal == x.bank.placement.m.deal &&
    e.what.sale == x.bank.placement.m && e.what.line == (line x i).key &&
    e.what.act == .request q

theorem presented_iff (x i t e q) : presented x i t e q = true ↔
    e ∈ x.log ∧ e.time.through t = true ∧ e.deal = x.bank.placement.m.deal ∧
    e.what.sale = x.bank.placement.m ∧ e.what.line = (line x i).key ∧
    e.what.act = .request q := by
  simp [presented,visible,List.mem_filter,and_assoc]

def filed (v : Reading) (w : Limit) (x : File) (i : Slot) (t : Moment) (e : Row) (q : Ask) :=
  audit x t && presented x i t e q && may v w x i e.time q == some true

theorem filed_iff (v w x i t e q) : filed v w x i t e q = true ↔
    Admissible x t ∧ e ∈ x.log ∧ e.time.through t = true ∧
    e.deal = x.bank.placement.m.deal ∧ e.what.sale = x.bank.placement.m ∧
    e.what.line = (line x i).key ∧ e.what.act = .request q ∧ Entitled v w x i e.time q := by
  simp [filed,audit_iff,presented_iff,may_iff,and_assoc]

theorem noSharedReceipt (x t e r) (ok : audit x t = true)
    (m : e ∈ visible x t) (n : r ∈ visible x t) (same : e.uid = r.uid)
    (paid : 0 < contribution (facts x) (line x .wire).key t e) :
    contribution (facts x) (line x .other).key t r = 0 := by
  obtain ⟨o,d,_⟩ := (audit_iff ..).mp ok
  apply Nat.eq_zero_of_not_pos
  intro h
  have clash := (exclusive o m n same paid h).1
  simp only [reserved,List.cons_append] at d
  cases d with
  | cons _ d => cases d with
    | cons _ d => cases d with
      | cons ne _ => exact ne (List.mem_cons.mpr (.inl clash))

open Bank.Price in
theorem oldGap (u v rate p c t xs box) (sent : u.order.ordered.through t = true)
    (waiting : t.earlier p.booked = true) :
    anticipated u v t xs = none ∧ finish u v rate p c t xs box = none := by
  constructor
  · cases h : anticipated u v t xs with
    | none => rfl
    | some z =>
      have early := (proposal h).2.2.2
      simp only [Moment.through_iff,Moment.before_iff] at sent early
      omega
  · cases h : finish u v rate p c t xs box with
    | none => rfl
    | some z =>
      obtain ⟨q,k⟩ := z
      obtain ⟨⟨_,j,_⟩,_⟩ := (final_iff ..).mp h
      obtain ⟨_,_,_,_,g,_⟩ := (statement ..).mp j
      have seen := ((Bank.credited_iff ..).mp g).1
      simp only [Bank.posted,Bool.and_eq_true] at seen
      have late := seen.1.2
      simp only [Moment.through_iff,Moment.before_iff] at waiting late
      omega

theorem wireGap (v x s t) (record : x.statement = some s)
    (sent : x.bank.order.ordered.through t = true) (waiting : t.earlier s.posting.booked = true) :
    confirmed (facts x) (line x .wire) t = none ∧
    balance v .instruction x .wire t .advance = none ∧
    (∀ w, balance v w x .wire t .incurred = none) := by
  have pending : confirmed (facts x) (line x .wire) t = none := by
    cases h : confirmed (facts x) (line x .wire) t with
    | none => rfl
    | some a =>
      obtain ⟨k,_,_,_,_,_,late⟩ := (confirmed_iff ..).mp h
      simp only [line,record] at k
      change wireBill x.bank s = some a at k
      dsimp only [wireBill] at k
      split at k
      · cases k
        simp only [invoice,Moment.through_iff,Moment.before_iff] at late waiting
        omega
      · contradiction
  obtain ⟨a,b⟩ := gap v (facts x) (line x .wire) t sent pending
  exact ⟨pending,by simp [balance,a],fun w => by simp [balance,b w]⟩


structure Position where
  origin : Origin
  acceptedExpense : Bool
  estimate : Option Quote
  confirmed : Option Bill
  received : Option Nat
  advance : Option Balance
  incurred : Option Balance
  deriving DecidableEq, Repr

def position (v : Reading) (w : Limit) (x : File) (i : Slot) (t : Moment) : Position :=
  let l := line x i
  let f := facts x
  ⟨source v f t,x.acceptedExpense,estimate f l t,confirmed f l t,
    if audit x t then some (received f l.key t x.log) else none,
    balance v w x i t .advance,balance v w x i t .incurred⟩

theorem separateAssent (v w x i t s agreed) :
    balance v w {x with acceptedExpense := agreed} i t s = balance v w x i t s := by
  have same (k : Key) (xs : Journal) :
      received (facts {x with acceptedExpense := agreed}) k t xs =
        received (facts x) k t xs := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      simp only [received,ih]
      rfl
  have settled (k : Key) :
      settle (facts {x with acceptedExpense := agreed}) k t x.log =
        settle (facts x) k t x.log := by
    unfold settle
    rw [same]
    rfl
  simp only [balance,settled]
  cases i <;> cases s <;> rfl




structure World where
  limit : Limit
  file : File

def assign (x : File) (later bank other : Bool) : World :=
  let b := {x.bank with proposal := {x.bank.proposal with significant := bank}}
  let q := x.other.quote.map fun q => {q with amount := {q.amount with significant := other}}
  ⟨if later then .spending else .instruction,
    {x with bank := b, other := {x.other with quote := q}}⟩

def variants (x : File) (later bank other : Evidence) :=
  later.options.bind fun a => bank.options.bind fun b =>
    other.options.map (assign x a b)

theorem variants_iff (x later bank other h) :
    h ∈ variants x later bank other ↔
    ∃ a, later.allows a = true ∧ ∃ b, bank.allows b = true ∧
      ∃ c, other.allows c = true ∧ assign x a b c = h := by
  simp only [variants,Joint.collect,List.mem_map,Evidence.option_iff]

structure Question where
  reading : Reading
  slot : Slot
  time : Moment
  ask : Ask

def Together (h : World) (qs : List Question) :=
  ∀ q ∈ qs, Entitled q.reading h.limit h.file q.slot q.time q.ask

def Ordered (hs : List World) (qs : List Question) :=
  ∀ h ∈ hs, ∀ q ∈ qs, Admissible h.file q.time



def answer (hs : List World) (qs : List Question) : Option Evidence :=
  if hs.all (fun h => qs.all fun q => audit h.file q.time) then
    some (Evidence.conclude hs fun h => qs.all fun q =>
      may q.reading h.limit h.file q.slot q.time q.ask == some true)
  else none

theorem answer_iff (hs qs b) :
    (answer hs qs).any (fun r => r.allows b) = true ↔
      Ordered hs qs ∧ ∃ h ∈ hs, (Together h qs ↔ b = true) := by
  have test (u : Bool) : u = b ↔ (u = true ↔ b = true) := by cases u <;> cases b <;> decide
  unfold answer
  split
  · rename_i h
    have g : Ordered hs qs := by simpa [Ordered,List.all_eq_true,audit_iff] using h
    simp only [Option.any,Evidence.conclude_iff,g,true_and,Together]
    apply exists_congr
    intro a
    rw [test]
    simp only [List.all_eq_true,beq_iff_eq,may_iff]
  · rename_i h
    have g : ¬ Ordered hs qs := by simpa [Ordered,List.all_eq_true,audit_iff] using h
    simp [g,Option.any]

end Dogma.Cession.Cost.Advance
