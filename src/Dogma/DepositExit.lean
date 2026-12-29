import Dogma.Unclaimed
import Dogma.EventKeys
import Dogma.Forgiveness




set_option autoImplicit false
namespace Dogma.Exchange

structure Exit where
  who : Person
  toWhom : Person
  debt : Key
  deriving Repr, DecidableEq

def mayEnd (conditioned excluded : Bool) (due now : Moment) (received obvious : Bool) :=
  conditioned && !excluded && !received && (due.earlier now || obvious)

theorem may_iff (c x : Bool) (d t : Moment) (r o : Bool) :
    mayEnd c x d t r o = true ↔ c = true ∧ x = false ∧ r = false ∧
       (d.earlier t = true ∨ o = true) := by simp [mayEnd,and_assoc]

def directed (b : Bond) (e : Item Exit) (asOf : Moment) :=
  e.deal == b.deal && e.what.debt == b.key && e.what.who == b.debtor &&
    e.what.toWhom == b.creditor && e.time.through asOf

theorem directed_iff (b : Bond) (e : Item Exit) (asOf : Moment) :
    directed b e asOf = true ↔ e.deal = b.deal ∧ e.what.debt = b.key ∧
      e.what.who = b.debtor ∧ e.what.toWhom = b.creditor ∧ e.time.through asOf = true := by
  simp [directed,and_assoc]
end Dogma.Exchange

namespace Dogma.Deposit
open Exchange
structure Sale where
  land : Key
  deadline : Moment
  excluded : Bool
  refusal : Option (Item Exit)
  deriving Repr, DecidableEq

def price : Object → Bool | .money _ => true | _ => false

theorem price_iff (o : Object) : price o=true ↔ ∃ c, o=.money c := by
  cases o <;> simp [price]

def sameSale (f : File) (s : Sale) :=
  price f.debt.object && release f == Release.title s.land && f.context.visit.claim.born.through f.date &&
    f.date.through s.deadline &&
    f.pact.any (fun p => f.context.visit.claim.born.through p.active && p.active.through f.date)

theorem sameSale_iff (f s) : sameSale f s=true ↔
    (∃ c, f.debt.object=.money c) ∧ release f=.title s.land ∧ f.context.visit.claim.born.through f.date=true ∧
    f.date.through s.deadline=true ∧ ∃ p, f.pact=some p ∧
      f.context.visit.claim.born.through p.active=true ∧ p.active.through f.date=true := by
  cases h : f.pact <;> simp [sameSale,h,Option.any,price_iff,and_assoc]

def defaultRight (f : File) (xs : Tape) (s : Sale) (atTime : Moment) :=
  mayEnd (sameSale f s) s.excluded s.deadline atTime
    (has (part xs atTime) (.title s.land)) false

def left (f : File) (xs : Tape) (t : Moment) (s : Sale) :=
  s.refusal.any (fun e => directed f.debt e t && defaultRight f xs s e.time)

def Left (f : File) (xs : Tape) (t : Moment) (s : Sale) :=
  ∃ e, s.refusal = some e ∧ e.deal = f.debt.deal ∧ e.what.debt = f.debt.key ∧
    e.what.who = f.debt.debtor ∧ e.what.toWhom = f.debt.creditor ∧ e.time.through t = true ∧
    sameSale f s=true ∧ s.excluded = false ∧
    (¬ ∃ a ∈ part xs e.time, a.what.move = .title s.land) ∧ s.deadline.earlier e.time = true

theorem left_iff (f : File) (xs : Tape) (t : Moment) (s : Sale) :
    left f xs t s = true ↔ Left f xs t s := by
  have absent (u : Moment) : has (part xs u) (.title s.land) = false ↔
      ¬ ∃ a ∈ part xs u, a.what.move = .title s.land := by
    rw [← has_iff]; cases has (part xs u) (.title s.land) <;> decide
  unfold left Left
  cases s.refusal <;> simp [Option.any,directed_iff,defaultRight,may_iff,absent,and_assoc]

inductive ReasonAfter where | credited | refunded | left | released
  deriving Repr, DecidableEq

structure Balance where
  reason : ReasonAfter
  unpaid : Nat
  canDemand : Bool
  deriving Repr, DecidableEq




def after (f : File) (p : Phase) (ends forgiven received blocked : Bool)
    (changed : Option Nat) : Balance :=
  if !p.restored then ⟨.credited,0,false⟩
  else if ends then ⟨.left,0,false⟩
  else if forgiven then ⟨.released,0,false⟩
  else
    let n := changed.getD f.debt.units
    ⟨.refunded,n,received && !blocked && decide (0 < n)⟩

theorem owed_iff (f : File) (p : Phase) (e g r b : Bool) (c : Option Nat) (n : Nat) :
    (after f p e g r b c).unpaid = n ∧ 0 < n ↔
      p = .out .buyer ∧ e = false ∧ g = false ∧ c.getD f.debt.units = n ∧ 0 < n := by
  cases p with
  | held => simp [after,Phase.restored] <;> omega
  | out k => cases k <;> cases e <;> cases g <;> simp [after,Phase.restored] <;> omega

theorem demand_iff (f : File) (p : Phase) (e g r b : Bool) (c : Option Nat) :
    (after f p e g r b c).canDemand = true ↔
      p = .out .buyer ∧ e = false ∧ g = false ∧ r = true ∧ b = false ∧ 0 < c.getD f.debt.units := by
  cases p with
  | held => simp [after,Phase.restored]
  | out k => cases k <;> cases e <;> cases g <;> simp [after,Phase.restored,and_assoc]

def movements (d : Contribution) (xs : Tape) := d.receipt.uid :: xs.map Item.uid
def saleKeys (d : Contribution) (xs : Tape) (s : Sale) :=
  movements d xs ++ EventKeys.opt s.refusal

def currentKeys (d : Contribution) (xs : Tape) (t : Moment) (s : Sale) :=
  saleKeys d (part xs t) {s with refusal:=s.refusal.filter (fun e => e.time.through t)}

def registered (xs : Tape) (t : Moment) (s : Sale) :=
  let ys := part xs t
  (payments ys).any fun e => has (prior ys e) (.title s.land)

theorem registered_iff (xs t s) : registered xs t s=true ↔
    ∃ e ∈ payments (part xs t), ∃ a ∈ part xs t,
      a.time.earlier e.time=true ∧ a.what.move=.title s.land := by
  simp [registered,List.any_eq_true,has_iff,prior,List.mem_filter,and_assoc]



def saleCheck (f : File) (d : Contribution) (xs : Tape) (t : Moment) (s : Sale) :=
  if EventKeys.distinct (currentKeys d xs t s) && sameSale f s then
    (check f d xs t).filter (fun p => p != .out .seller || !left f xs t s)
  else none

theorem saleCheck_iff (f d xs t s p) : saleCheck f d xs t s=some p ↔
    EventKeys.Unique (currentKeys d xs t s) ∧ sameSale f s=true ∧
    Accounted f d xs t p ∧ (p≠.out .seller ∨ left f xs t s=false) := by
  rw [← EventKeys.distinct_iff,←check_iff]
  unfold saleCheck
  split
  · rename_i h
    obtain ⟨l,k⟩ := (Bool.and_eq_true ..).mp h
    simp only [l,k,true_and]
    cases check f d xs t with
    | none => simp [Option.filter]
    | some z =>
      cases z with
      | held => simp [Option.filter];intro e;subst p;simp
      | out x =>
        cases x <;> cases left f xs t s <;> simp [Option.filter] <;> intro e <;> subst p <;> simp
  · rename_i h
    simp [Bool.and_eq_true] at h
    simp; intro y z; have := h y; rw [z] at this; contradiction

def balanceOnSale (f : File) (d : Contribution) (xs : Tape) (t : Moment) (s : Sale)
    (obstacle : Bool) :=
  (saleCheck f d xs t s).map fun p =>
    after f p (left f xs t s) false (registered xs t s) obstacle none

def apartmentBalance (f d xs t s) := balanceOnSale f d xs t s false

theorem refusal_iff (f : File) (d : Contribution) (xs : Tape) (t : Moment) (s : Sale) :
    apartmentBalance f d xs t s = some ⟨.left,0,false⟩ ↔
     EventKeys.Unique (currentKeys d xs t s) ∧ Accounted f d xs t (.out .buyer) ∧ Left f xs t s := by
  have eq (p : Phase) : after f p (left f xs t s) false (registered xs t s) false none = ⟨.left,0,false⟩ ↔
      p=.out .buyer ∧ left f xs t s=true := by
    cases p with
    | held => simp [after,Phase.restored]
    | out k => cases k <;> cases left f xs t s <;> simp [after,Phase.restored]
  simp only [apartmentBalance,balanceOnSale,Option.map_eq_some',eq,saleCheck_iff,←left_iff]
  constructor
  · rintro ⟨_,⟨k,_,a,_⟩,rfl,q⟩;exact ⟨k,a,q⟩
  rintro ⟨k,a,l⟩
  have b := (left_iff ..).mp l
  obtain ⟨_,_,_,_,_,_,_,m,_⟩ := b
  exact ⟨_,⟨k,m,a,.inl (by decide)⟩,rfl,l⟩

theorem priceDemand (f d xs t s o) :
    (∃ z, balanceOnSale f d xs t s o=some z ∧ z.canDemand=true) ↔
    EventKeys.Unique (currentKeys d xs t s) ∧ sameSale f s=true ∧
    Accounted f d xs t (.out .buyer) ∧ left f xs t s=false ∧
    (∃ e ∈ payments (part xs t), ∃ a ∈ part xs t,
      a.time.earlier e.time=true ∧ a.what.move=.title s.land) ∧ o=false := by
  rw [←registered_iff]
  constructor
  · rintro ⟨z,h,q⟩
    obtain ⟨p,j,rfl⟩ := Option.map_eq_some'.mp h
    obtain ⟨k,m,a,_⟩ := (saleCheck_iff ..).mp j
    obtain ⟨rfl,g,_,u,w,_⟩ := (demand_iff ..).mp q
    exact ⟨k,m,a,g,u,w⟩
  rintro ⟨k,m,a,g,u,w⟩
  have base : Base f := a.1.1.elim (fun x => x.1) (fun x => x.1)
  have h := (saleCheck_iff ..).mpr ⟨k,m,a,Or.inl (by decide)⟩
  exact ⟨_,Option.map_eq_some'.mpr ⟨_,h,rfl⟩,(demand_iff ..).mpr ⟨rfl,g,rfl,u,w,base.2.2.1⟩⟩

end Dogma.Deposit
