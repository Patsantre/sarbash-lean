import Dogma.CessionBankStages
set_option autoImplicit false




namespace Dogma.Cession.Cost.Advance

inductive Stage where | advance | incurred
  deriving DecidableEq, Repr
inductive Limit where | instruction | spending
  deriving DecidableEq, Repr

structure Quote where
  line : Key
  client : Person
  made : Moment
  amount : Forecast
  deriving DecidableEq, Repr

structure Bill where
  uid : Key
  line : Key
  sale : Move
  client : Person
  unit : Key
  seen : Moment
  charged : Nat
  ordinary : Nat
  caused : Bool
  necessary : Bool
  deriving DecidableEq, Repr

structure Line where
  key : Key
  start : Moment
  spent : Moment
  performance : Bool
  quote : Option Quote
  proof : Option Bill
  deriving DecidableEq, Repr

def deadline (l : Line) : Limit → Moment
  | .instruction => l.start
  | .spending => l.spent

def fits (f : Facts) (l : Line) :=
  l.key != f.event.move.id && l.key != f.event.move.key &&
  f.event.move.id != f.event.move.key && f.event.move.date.earlier l.start &&
  l.start.through l.spent

def Fits (f : Facts) (l : Line) :=
  l.key ≠ f.event.move.id ∧ l.key ≠ f.event.move.key ∧
  f.event.move.id ≠ f.event.move.key ∧ f.event.move.date.earlier l.start = true ∧
  l.start.through l.spent = true

theorem fits_iff (f l) : fits f l = true ↔ Fits f l := by
  simp [fits,Fits,and_assoc]


def estimate (f : Facts) (l : Line) (t : Moment) :=
  l.quote.filter fun q => q.line == l.key && q.client == f.event.move.debtor &&
    q.amount.move == f.event.move && q.amount.unit == f.unit &&
    f.event.move.date.through q.made && q.made.through t

def Estimated (f : Facts) (l : Line) (t : Moment) (q : Quote) :=
  l.quote = some q ∧ q.line = l.key ∧ q.client = f.event.move.debtor ∧
  q.amount.move = f.event.move ∧ q.amount.unit = f.unit ∧
  f.event.move.date.through q.made = true ∧ q.made.through t = true

theorem estimate_iff (f l t q) : estimate f l t = some q ↔ Estimated f l t q := by
  unfold estimate Estimated
  cases l.quote <;> simp [Option.filter,and_assoc]
  constructor
  · rintro ⟨u,v,w,x,y,z,rfl⟩
    exact ⟨rfl,u,v,w,x,y,z⟩
  · rintro ⟨rfl,u,v,w,x,y,z⟩
    exact ⟨u,v,w,x,y,z,rfl⟩

def confirmed (f : Facts) (l : Line) (t : Moment) :=
  l.proof.filter fun a => a.line == l.key && a.sale == f.event.move &&
    a.client == f.event.move.debtor && a.unit == f.unit &&
    l.spent.through a.seen && a.seen.through t

def Confirmed (f : Facts) (l : Line) (t : Moment) (a : Bill) :=
  l.proof = some a ∧ a.line = l.key ∧ a.sale = f.event.move ∧
  a.client = f.event.move.debtor ∧ a.unit = f.unit ∧
  l.spent.through a.seen = true ∧ a.seen.through t = true

theorem confirmed_iff (f l t a) : confirmed f l t = some a ↔ Confirmed f l t a := by
  unfold confirmed Confirmed
  cases l.proof <;> simp [Option.filter,and_assoc]
  constructor
  · rintro ⟨u,v,w,x,y,z,rfl⟩
    exact ⟨rfl,u,v,w,x,y,z⟩
  · rintro ⟨rfl,u,v,w,x,y,z⟩
    exact ⟨u,v,w,x,y,z,rfl⟩

def amountAt (v : Reading) (w : Limit) (f : Facts) (l : Line) (t : Moment) :
    Stage → Option Nat
  | .advance => do
    let q ← estimate f l t
    if fits f l && l.performance && t.earlier (deadline l w) && before v f t q.amount
      then some q.amount.estimate else none
  | .incurred => do
    let a ← confirmed f l t
    if fits f l && l.performance && source v f t == .usual && a.caused &&
        (v == .proposal || a.necessary)
      then some (a.charged - a.ordinary) else none



def BasisFor (v : Reading) (w : Limit) (f : Facts) (l : Line) (t : Moment)
    (s : Stage) (n : Nat) : Prop :=
  Fits f l ∧ l.performance = true ∧ Covers v f t ∧ f.special = false ∧
  match s with
  | .advance => v = .proposal ∧ t.earlier (deadline l w) = true ∧
    ∃ q, Estimated f l t q ∧ q.amount.attributed = true ∧
      q.amount.significant = true ∧ 0 < q.amount.estimate ∧ q.amount.estimate = n
  | .incurred => ∃ a, Confirmed f l t a ∧ a.caused = true ∧
      (v = .proposal ∨ a.necessary = true) ∧ a.charged - a.ordinary = n

private theorem gated (p : Prop) [Decidable p] (n k : Nat) :
    (if p then some n else none) = some k ↔ p ∧ n = k := by
  split <;> simp_all

theorem amount_iff (v w f l t s n) :
    amountAt v w f l t s = some n ↔ BasisFor v w f l t s n := by
  cases s with
  | advance =>
    simp only [amountAt,bind,Option.bind_eq_some,gated,Bool.and_eq_true,
      fits_iff,forecast_iff,(source_iff v f t).1,estimate_iff,BasisFor,Option.some.injEq]
    constructor
    · rintro ⟨q,e,⟨⟨⟨d,p⟩,b⟩,r,⟨c,h⟩,_,_,a,g,u⟩,x⟩
      exact ⟨d,p,c,h,r,b,q,e,a,g,u,x⟩
    · rintro ⟨d,p,c,h,r,b,q,e,a,g,u,x⟩
      exact ⟨q,e,⟨⟨⟨d,p⟩,b⟩,r,⟨c,h⟩,e.2.2.2.1,e.2.2.2.2.1,a,g,u⟩,x⟩
  | incurred =>
    simp only [amountAt,bind,Option.bind_eq_some,gated,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq,fits_iff,(source_iff v f t).1,confirmed_iff,
      BasisFor,Option.some.injEq]
    constructor
    · rintro ⟨a,e,⟨⟨⟨⟨d,p⟩,c,h⟩,g⟩,u⟩,x⟩
      exact ⟨d,p,c,h,a,e,g,u,x⟩
    · rintro ⟨d,p,c,h,a,e,g,u,x⟩
      exact ⟨a,e,⟨⟨⟨⟨d,p⟩,c,h⟩,g⟩,u⟩,x⟩

theorem consent_blocks {f : Facts} (v w l t s)
    (h : yes f.event.move f.event.move.debtor f.event.move.date f.votes = true) :
    amountAt v w f l t s = none := by
  cases eq : amountAt v w f l t s with
  | none => rfl
  | some n =>
    have k := ((amount_iff ..).mp eq).2.2.1.2.2.1
    rw [h] at k
    contradiction

theorem noQuotedAdvance (w f l t) : amountAt .paragraph w f l t .advance = none := by
  cases eq : amountAt .paragraph w f l t .advance with
  | none => rfl
  | some n => cases ((amount_iff ..).mp eq).2.2.2.2.1

theorem beforeSpending {v w f l t n} (h : amountAt v w f l t .advance = some n) :
    t.earlier l.spent = true := by
  obtain ⟨d,_,_,_,_,a,_⟩ := (amount_iff ..).mp h
  have r := d.2.2.2.2
  cases w with
  | instruction =>
    simp only [deadline,Moment.before_iff,Moment.through_iff] at a r ⊢
    omega
  | spending => exact a

theorem noOverlap {f l t a} (h : confirmed f l t = some a) (v w) :
    amountAt v w f l t .advance = none := by
  obtain ⟨_,_,_,_,_,b,c⟩ := (confirmed_iff ..).mp h
  cases eq : amountAt v w f l t .advance with
  | none => rfl
  | some n =>
    have d := beforeSpending eq
    simp only [Moment.before_iff,Moment.through_iff] at b c d
    omega




theorem window (v f l earlier t n)
    (old : amountAt v .instruction f l earlier .advance = some n)
    (later : earlier.through t = true) :
    amountAt v .spending f l t .advance = some n ↔ t.earlier l.spent = true := by
  refine ⟨beforeSpending,?_⟩
  intro future
  obtain ⟨fit,p,⟨⟨s,d⟩,rest⟩,regime,src,_,q,qh,tests⟩ := (amount_iff ..).mp old
  have lift (a : Moment) (h : a.through earlier = true) : a.through t = true := by
    simp only [Moment.through_iff] at h later ⊢
    omega
  obtain ⟨⟨r,i,j,k⟩,b,y⟩ := d
  obtain ⟨a,c,u,m,z,e,g⟩ := qh
  exact (amount_iff ..).mpr
    ⟨fit,p,⟨⟨s,⟨r,i,j,lift r k⟩,lift _ b,y⟩,rest⟩,regime,src,future,q,
      ⟨a,c,u,m,z,e,lift _ g⟩,tests⟩

theorem gap (v f l t) (sent : l.start.through t = true)
    (pending : confirmed f l t = none) :
    amountAt v .instruction f l t .advance = none ∧
    (∀ w, amountAt v w f l t .incurred = none) := by
  refine ⟨?_,fun _ => by simp [amountAt,pending]⟩
  cases eq : amountAt v .instruction f l t .advance with
  | none => rfl
  | some n =>
    have k := ((amount_iff ..).mp eq).2.2.2.2.2.1
    simp only [deadline,Moment.through_iff,Moment.before_iff] at sent k
    omega

theorem settledBase (v w f l t) (q : Option Quote) :
    amountAt v w f {l with quote := q} t .incurred =
      amountAt v .instruction f l t .incurred := rfl

end Dogma.Cession.Cost.Advance
