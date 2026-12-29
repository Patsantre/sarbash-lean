import Dogma.SeparateAct
set_option autoImplicit false
namespace Dogma.Cession.Bargains.PriceTime
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain



abbrev Sale := Book Key Person Object
abbrev Agreement := Contract Key Person Object
abbrev Receipt := Entry Key (PriceReceipt Key Person Object)
abbrev Extract := Statement Key Person Object

def amount : List Receipt → Nat
  | [] => 0
  | e::es => e.event.units + amount es

def threshold (price collected : Nat) : List Receipt → Option Stamp
  | [] => none
  | e::es =>
    if price ≤ collected+e.event.units then some e.time
    else threshold price (collected+e.event.units) es

def Crossing (price collected : Nat) (es : List Receipt) (t : Stamp) :=
  ∃ pre e rest, es=pre++e::rest ∧ collected+amount pre<price ∧
    price≤collected+amount pre+e.event.units ∧ e.time=t

theorem first_iff (price collected es t) (start : collected<price) :
    threshold price collected es=some t ↔ Crossing price collected es t := by
  induction es generalizing collected with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨pre,_,_,eq,_⟩; cases pre <;> contradiction
  | cons e es ih =>
    rw [threshold]
    constructor
    · split
      · rename_i h
        intro u
        exact ⟨[],e,es,rfl,by simpa [amount] using start,by simpa [amount] using h,Option.some.inj u⟩
      · rename_i h
        intro u
        obtain ⟨p,a,r,j,k,x,y⟩ := (ih _ (Nat.lt_of_not_ge h)).mp u
        refine ⟨e::p,a,r,by simp [j],?_,?_,y⟩ <;> simp only [amount] <;> omega
    · rintro ⟨p,m,r,eq,b,c,d⟩
      cases p with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        simp only [amount] at c
        rw [eq.1,if_pos (by omega),d]
      | cons a p =>
        rw [List.cons_append,List.cons.injEq] at eq
        rw [eq.1]
        simp only [amount] at b c
        rw [if_neg (by omega)]
        exact (ih (collected+a.event.units) (by omega)).mpr ⟨p,m,r,eq.2,by omega,by omega,d⟩

theorem short_iff (price collected es) (start : collected<price) :
    threshold price collected es=none ↔ collected+amount es<price := by
  induction es generalizing collected with
  | nil => simp [threshold,amount,start]
  | cons e es ih =>
    simp only [threshold,amount]
    split
    · simp; omega
    · rename_i h; rw [ih _ (Nat.lt_of_not_ge h)]; omega

def toMoment (s : Stamp) : Moment := ⟨s.day,s.withinDay⟩
def item (e : Receipt) : Item Nat := ⟨e.id,e.right,toMoment e.time,e.event.units⟩

def listed (b : Sale) (cut : Stamp) : Option (List Receipt) :=
  let xs := b.facts.payments.filter (fun e => e.event.version == b.contract.version)
  match rowsThrough b.contract.id ⟨0,0⟩ cut xs true with
  | .ok es => some es
  | .error _ => none

def valid (c : Agreement) (unit : Object) (signed cut : Stamp) (es : List Receipt) :=
  Trace.ordered (es.map item) && es.all fun e =>
    e.right==c.id && e.event.version==c.version && e.event.item==unit &&
    e.event.payer==c.assignee && e.event.payee==c.assignor &&
    !e.time.before signed && !cut.before e.time

def Payments (c : Agreement) (unit : Object) (signed cut : Stamp) (es : List Receipt) :=
  Trace.Admissible (es.map item) ∧ ∀ e ∈ es,
    e.right=c.id ∧ e.event.version=c.version ∧ e.event.item=unit ∧
    e.event.payer=c.assignee ∧ e.event.payee=c.assignor ∧
    e.time.before signed=false ∧ cut.before e.time=false

theorem valid_iff (c unit signed cut es) :
    valid c unit signed cut es=true ↔ Payments c unit signed cut es := by
  simp [valid,Payments,Trace.ordered_iff,List.all_eq_true,and_assoc]

inductive Clause where | onPayment | byDeadline deriving DecidableEq,Repr
inductive Result where
  | awaiting
  | missed
  | ready (paid : Stamp)
  deriving DecidableEq

def test (v : Clause) (due cut : Stamp) (stamp : Option Stamp) :=
  match stamp with
  | some p =>
    if v=Clause.byDeadline ∧ due.before p=true then Result.missed else .ready p
  | none =>
    if v=Clause.byDeadline ∧ cut.before due=false then .missed else .awaiting

def Effect (v : Clause) (due cut : Stamp) (price : Nat) (es : List Receipt) : Result → Prop
  | .ready p =>
    Crossing price 0 es p ∧ (v=.onPayment ∨ due.before p=false)
  | .awaiting =>
    amount es<price ∧ (v=.onPayment ∨ cut.before due=true)
  | .missed => v=.byDeadline ∧
    ((amount es<price ∧ cut.before due=false) ∨
      ∃ p, Crossing price 0 es p ∧ due.before p=true)

theorem result_iff (v due cut price es z) (pos : 0<price) :
    test v due cut (threshold price 0 es)=z ↔ Effect v due cut price es z := by
  have n : amount es<price ↔ threshold price 0 es=none := by simpa using (short_iff _ _ _ pos).symm
  have j (p) : Crossing price 0 es p ↔ threshold price 0 es=some p := (first_iff _ _ _ _ pos).symm
  cases s : threshold price 0 es with
  | none => cases z <;> cases v <;> cases d : cut.before due <;> simp [Effect,n,j,s,test,d]
  | some p =>
    cases z <;> cases v <;> cases d : due.before p <;> simp [Effect,n,j,s,test,d] <;>
      rintro rfl <;> simp_all

end Dogma.Cession.Bargains.PriceTime
