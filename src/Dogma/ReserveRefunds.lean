import Dogma.ReservePosition



set_option autoImplicit false
namespace Dogma.Reserve.Refunds
structure Case where
  mode : Reading
  view : Illustration
  file : File
  discharge : Option Moment
  redirect : Redirect

def seen (x : Case) (t : Moment) := x.discharge.filter (fun a => a.through t)
def amount (x : Case) (t : Moment) := dated x.mode x.view x.file t (seen x t) x.redirect

theorem active (x t a) : amount x t=some a ↔
    (∀ d, x.discharge=some d → d.through t=true → x.file.born.through d=true) ∧
    settle x.mode x.view x.file t (seen x t) x.redirect=some a := by
  rw [amount,dated_iff]
  apply and_congr_left'
  cases h : x.discharge with
  | none => simp [seen,h,Option.filter]
  | some u => cases k : u.through t <;> simp [seen,h,k,Option.filter]

theorem preserved (x t a) (ok : ∀ d, x.discharge=some d → x.file.born.through d=true) :
    amount x t=some a ↔ dated x.mode x.view x.file t x.discharge x.redirect=some a := by
  cases h : x.discharge with
  | none => simp [amount,seen,h,Option.filter]
  | some u =>
    have b := ok _ h
    cases k : u.through t with
    | true => simp [amount,seen,h,k,Option.filter]
    | false =>
      have g : u.earlier t=false := by
        simp only [Moment.through,Bool.or_eq_false_iff] at k;exact k.2
      simp [amount,seen,h,k,Option.filter,dated_iff,settle,beforeEnd,close,Option.any,g,b]

structure Receipt where
  debt : Key
  sender : Person
  recipient : Person
  asset : Thing
  units : Nat
  received : Bool
abbrev History := List (Item Receipt)

def counts (p : Pact) (e : Item Receipt) :=
  e.deal==p.deal && e.what.debt==p.debt && e.what.sender==p.holder &&
    e.what.recipient==p.giver && e.what.asset==p.asset && e.what.received && decide (0<e.what.units)

theorem linked (p e) : counts p e=true ↔
    e.deal=p.deal ∧ e.what.debt=p.debt ∧ e.what.sender=p.holder ∧
    e.what.recipient=p.giver ∧ e.what.asset=p.asset ∧ e.what.received=true ∧ 0<e.what.units := by
  simp [counts,and_assoc]

def atTime (xs : History) (t : Moment) := xs.filter (fun e => e.time.through t)
def total (p : Pact) : History → Nat
  | [] => 0
  | e::es => (if counts p e then e.what.units else 0)+total p es

def received (x : Case) (xs : History) (t : Moment) :=
  total x.file.pact (atTime xs t)

def timely (x : Case) (xs : History) (e : Item Receipt) :=
  !counts x.file.pact e || (amount x e.time).any (fun a =>
    a.closed && decide (received x xs e.time≤a.back))

def Timely (x : Case) (xs : History) (t : Moment) :=
  ∀ e ∈ xs, e.time.through t=true → counts x.file.pact e=true →
    ∃ a, amount x e.time=some a ∧ a.closed=true ∧ received x xs e.time≤a.back

theorem within (x xs t) : (atTime xs t).all (timely x xs)=true ↔ Timely x xs t := by
  have each (e) : timely x xs e=true ↔
      (counts x.file.pact e=true → ∃ a, amount x e.time=some a ∧
        a.closed=true ∧ received x xs e.time≤a.back) := by
    cases u : counts x.file.pact e <;> cases h : amount x e.time <;>
      simp [timely,Option.any,u,h]
  simp only [atTime,List.all_eq_true,each,List.mem_filter,Timely,and_imp]

structure Resolution where
  detail : Account
  fromHolder : Person
  forGiver : Person
  paid : Nat
  remaining : Nat
  deriving DecidableEq, Repr

def decideOn (x : Case) (xs : History) (t : Moment) : Option Resolution := do
  let a ← amount x t
  let n := received x xs t
  if Trace.ordered (atTime xs t) && (atTime xs t).all (timely x xs) && decide (n≤a.back) then
    some ⟨a,x.file.pact.holder,x.file.pact.giver,n,a.back-n⟩
  else none

theorem settles (x xs t z) : decideOn x xs t=some z ↔
    amount x t=some z.detail ∧ Trace.Admissible (atTime xs t) ∧ Timely x xs t ∧
    z.fromHolder=x.file.pact.holder ∧ z.forGiver=x.file.pact.giver ∧
    z.paid=received x xs t ∧ z.paid+z.remaining=z.detail.back := by
  cases z with
  | mk a p q n r =>
    cases k : amount x t with
    | none => simp [decideOn,k]
    | some b =>
      simp [decideOn,k,within,Trace.ordered_iff,and_assoc,-List.all_eq_true]
      constructor
      · rintro ⟨u,v,le,rfl,rfl,rfl,rfl,rfl⟩;simp_all
      · rintro ⟨rfl,u,v,rfl,rfl,rfl,h⟩
        exact ⟨u,v,by omega,rfl,rfl,rfl,rfl,by omega⟩

end Dogma.Reserve.Refunds
