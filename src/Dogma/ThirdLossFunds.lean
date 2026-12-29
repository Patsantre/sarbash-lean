import Dogma.ThirdLossTitle






set_option autoImplicit false

namespace Dogma.ThirdLoss
open Competition Replacement CreditSafeguard

inductive Source where
  | auction (market : Market)
  | account (key : Key) (amount : Nat)
  deriving Repr, DecidableEq


structure Paper where
  subject : Person
  confidential : Bool
  readers : List Person
  permitted : List Person
  deriving Repr, DecidableEq

inductive Act where
  | sellAt (price : Nat)
  | freeze (units : Nat)
  | collect (units : Nat)
  | demand (attachment : Paper) (recipient : Person)
  deriving Repr, DecidableEq

structure Exercise where
  actor : Person
  debtor : Person
  debt : Key
  origin : Key
  asset : Key
  act : Act
  deriving Repr, DecidableEq

structure File where
  root : Origin
  prior : List Event
  use : Item Exercise
  source : Source
  close : Moment
  quota : Nat
  deriving Repr

def Source.key : Source → Key
  | .auction m => m.asset
  | .account k _ => k

def identified (x : File) (s : Seats) :=
  let u := x.use
  let f := x.root.f
  u.deal == f.bond.deal && u.what.origin == f.act.uid && u.what.actor == s.actor &&
  u.what.debt == f.bond.key && u.what.debtor == f.bond.debtor &&
  u.what.asset == x.source.key && f.t.due.through u.time && u.time.through x.close &&
  s.holder != s.actor && decide (0 < s.live.original ∧ 0 < s.live.successor)

def Identified (x : File) (s : Seats) :=
  let u := x.use
  let f := x.root.f
  u.deal = f.bond.deal ∧ u.what.origin = f.act.uid ∧ u.what.actor = s.actor ∧
  u.what.debt = f.bond.key ∧ u.what.debtor = f.bond.debtor ∧
  u.what.asset = x.source.key ∧ f.t.due.through u.time = true ∧ u.time.through x.close = true ∧
  s.holder ≠ s.actor ∧ 0 < s.live.original ∧ 0 < s.live.successor

theorem identified_iff (x s) : identified x s = true ↔ Identified x s := by
  simp only [identified,Identified,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,and_assoc]

def dossier (v : Voice) (o : Origin) (a : Cession.Bundle.Satellite) (m : Market) : Dossier :=
  ⟨⟨o.f,o.meaning,v.read,.originalFirst,o.limits,o.terms,a,0⟩,o.inventory,m⟩




structure Funds where
  baseline : Nat
  pool : Nat
  diverted : Nat
  exposed : Bool
  deriving Repr, DecidableEq

def leak (s : Seats) (a : Paper) (who : Person) :=
  a.subject == s.holder && a.confidential &&
    decide (who ∉ a.readers ∧ who ∉ a.permitted) && who != s.holder && who != s.actor

def Disclosure (s : Seats) (a : Paper) (who : Person) :=
  a.subject = s.holder ∧ a.confidential = true ∧ who ∉ a.readers ∧
    who ∉ a.permitted ∧ who ≠ s.holder ∧ who ≠ s.actor

theorem leak_iff (s a who) : leak s a who = true ↔ Disclosure s a who := by
  simp only [leak,Disclosure,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne,and_assoc]

def debit (s : Seats) (n k : Nat) := 0 < k ∧ k ≤ n ∧ k ≤ s.live.successor
instance (s : Seats) (n k : Nat) : Decidable (debit s n k) := by unfold debit; infer_instance



def funds (v : Voice) (x : File) (p : Portion) (s : Seats) : Option Funds :=
  match x.root.lien,x.source,x.use.what.act with
  | some a, .auction m, .sellAt q =>
    let cap := a.amount.getD 0
    if title (dossier v x.root a m) == some (p,cap) && m.close == x.close &&
       decide (0 < q) && m.bids.any (fun b => b.opens.through x.use.time && b.price == q)
    then some ⟨min cap (best m.close m.bids),min cap q,0,false⟩ else none
  | none, .account _ n, .freeze k =>
    if debit s n k then some ⟨n,n-k,0,false⟩ else none
  | none, .account _ n, .collect k =>
    if debit s n k then some ⟨n,n-k,k,false⟩ else none
  | none, .account _ n, .demand a who => some ⟨n,n,0,leak s a who⟩
  | _,_,_ => none

def Sources (v : Voice) (x : File) (p : Portion) (s : Seats) (z : Funds) : Prop :=
  match x.root.lien,x.source,x.use.what.act with
  | some a, .auction m, .sellAt q =>
    let cap := a.amount.getD 0
    Title (dossier v x.root a m) p cap ∧ m.close = x.close ∧ 0 < q ∧
    (∃ b ∈ m.bids, b.opens.through x.use.time = true ∧ b.price = q) ∧
    ∃ price, Top m.bids m.close price ∧ z = ⟨min cap price,min cap q,0,false⟩
  | none, .account _ n, .freeze k =>
    debit s n k ∧ z.pool + k = n ∧ z.baseline = n ∧ z.diverted = 0 ∧ z.exposed = false
  | none, .account _ n, .collect k =>
    debit s n k ∧ z.pool + k = n ∧ z.baseline = n ∧ z.diverted = k ∧ z.exposed = false
  | none, .account _ n, .demand a who =>
    z.baseline = n ∧ z.pool = n ∧ z.diverted = 0 ∧ (z.exposed = true ↔ Disclosure s a who)
  | _,_,_ => False

theorem funds_iff (v x p s z) (h : Identified x s) :
    funds v x p s = some z ↔ Sources v x p s z := by
  have time := h.2.2.2.2.2.2.2.1
  unfold funds Sources
  cases x.root.lien <;> cases x.source <;> cases x.use.what.act <;>
    simp only [Option.some.injEq] <;> try exact ⟨fun h => by cases h,False.elim⟩
  · rename_i _ n k
    cases z
    by_cases ok : debit s n k <;> simp [ok]
    unfold debit at ok
    rename_i b c d flag
    cases flag <;> simp <;> omega
  · rename_i _ n k
    cases z
    by_cases ok : debit s n k <;> simp [ok]
    unfold debit at ok
    rename_i b c d flag
    cases flag <;> simp <;> omega
  · cases z
    simp only [Funds.mk.injEq,← leak_iff,← Bool.eq_iff_iff]
    simp [eq_comm]
  · rename_i a m q
    have pos (close : m.close = x.close) (lo : 0 < q)
        (hit : ∃ b ∈ m.bids, b.opens.through x.use.time = true ∧ b.price = q) :
        0 < best m.close m.bids := by
      obtain ⟨b,mem,g,rfl⟩ := hit
      rw [close]
      exact Nat.lt_of_lt_of_le ((positive_iff ..).mpr ⟨b,mem,g,lo⟩) (best_mono _ time)
    constructor
    · intro u
      split at u
      · next yes =>
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,title_iff] at yes
        obtain ⟨⟨⟨t,c⟩,l⟩,a⟩ := yes
        exact ⟨t,c,l,a,_,(top_iff ..).mpr ⟨pos c l a,rfl⟩,(Option.some.inj u).symm⟩
      contradiction
    · rintro ⟨t,c,l,a,r,top,rfl⟩
      rw [((top_iff ..).mp top).2]
      apply if_pos
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,title_iff]
      exact ⟨⟨⟨t,c⟩,l⟩,a⟩

theorem bounds {v x p s z} (h : Identified x s) (ok : Sources v x p s z) :
    z.pool + z.diverted ≤ z.baseline ∧ z.diverted ≤ s.live.successor := by
  have time := h.2.2.2.2.2.2.2.1
  unfold Sources at ok
  cases l : x.root.lien <;> cases a : x.source <;> cases e : x.use.what.act <;>
    simp only [l,a,e,debit] at ok <;> try contradiction
  all_goals try omega
  obtain ⟨_,c,_,⟨b,mem,g,rfl⟩,r,⟨_,_,top⟩,rfl⟩ := ok
  have ready : b.opens.through _ = true := g
  rw [← c] at time
  have upper := top b mem (by simp only [Moment.through_iff] at time ready ⊢; omega)
  simp only
  omega




structure Allocation where
  full : Award
  drawn : Award
  balance : Rights
  deriving Repr, DecidableEq

def allocate (r : Rights) (pool quota taken : Nat) : Allocation :=
  let rest := after r ⟨0,taken⟩
  let d := first rest (min pool quota)
  ⟨first rest pool,d,after rest d⟩

def AllocationLaw (r : Rights) (pool quota taken : Nat) (a : Allocation) :=
  let rest := after r ⟨0,taken⟩
  a.full ∈ outcomes .protectsAlone rest pool ∧
  a.drawn ∈ outcomes .originalFirst rest (min pool quota) ∧
  a.drawn.old + a.balance.original = r.original ∧
  taken + a.drawn.fresh + a.balance.successor = r.successor

theorem allocate_iff (r pool quota k a) (hk : k ≤ r.successor) :
    allocate r pool quota k = a ↔ AllocationLaw r pool quota k a := by
  rcases a with ⟨x,y,⟨u,v⟩⟩
  simp only [AllocationLaw,alone_iff,first_iff,allocate,Allocation.mk.injEq,Rights.mk.injEq]
  refine and_congr_right fun _ => and_congr_right fun hy => ?_
  subst y
  simp only [after,first,Nat.sub_zero,Rights.mk.injEq]
  omega

theorem no_double_draw (r pool quota k a) (hk : k ≤ r.successor)
    (h : AllocationLaw r pool quota k a) :
    a.drawn.old + a.drawn.fresh ≤ pool ∧ a.drawn.old + a.drawn.fresh ≤ quota ∧
    a.drawn.old ≤ a.full.old ∧ a.full.old = min r.original pool ∧
    a.drawn.old = min r.original (min pool quota) := by
  rw [← (allocate_iff _ _ _ _ _ hk).mpr h]
  simp only [allocate,after,first,Nat.sub_zero,and_true]
  omega

end Dogma.ThirdLoss
