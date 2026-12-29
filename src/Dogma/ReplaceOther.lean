import Dogma.ReplaceValue



set_option autoImplicit false
namespace Dogma.Injury.Replace.Other
open Redress

inductive Head where
  | price
  | freight
  | surcharge
  | independent (event : Key)
  deriving DecidableEq, Repr
structure File where
  contract : Contract
  incident : Incident
  loss : Loss
  classified : Head
  known : Moment
  liable : Bool
  counted : List Key
  valuation : Moment
  priceId : Key
  paid : List (Item Delivery)
  seen : Moment
  deriving DecidableEq, Repr

def separate (f : File) :=
  match f.classified with
  | .independent k => decide (k ∉ f.counted)
  | _ => false

def belongs (f : File) :=
  let c := f.contract
  let i := f.incident
  c.incident==some i.event && i.debt==c.duty &&
    (i.kind==Breach.missing || i.kind==Breach.defective) &&
    c.venue.born.through i.event && i.event.through c.stopped &&
    c.duty.debtor != c.duty.creditor && c.duty.basis==Ground.agreement &&
    c.duty.conduct==Mode.doAct && decide (0<c.duty.units) &&
    f.loss.currency==c.currency && f.loss.atTime.through f.known &&
    f.known.through f.valuation && f.valuation.through f.seen

def still (f : File) :=
  if belongs f && separate f then consequence f.incident f.valuation f.loss f.liable
  else none

theorem other (f b) : still f=some b ↔
    belongs f=true ∧ (∃ k, f.classified=.independent k ∧ k ∉ f.counted) ∧
    Interest f.incident f.valuation f.loss ∧ f.liable=true ∧
    f.loss.id≠f.incident.debt.key ∧ newDuty f.incident f.loss=b := by
  cases h : f.classified <;>
    simp [still,Defects.if_result,cause,separate,h,and_assoc]

def price (f : File) (z : Report) : Bond :=
  let b := f.contract.duty
  ⟨f.priceId,b.deal,b.key,.derived b.key,b.debtor,b.creditor,.doAct,.money f.contract.currency,z.additional⟩

structure Answer where
  difference : Account
  more : Account
  deriving DecidableEq, Repr

def regular (f : File) (z : Report) :=
  z.uncovered==0 && f.priceId != f.contract.duty.key && f.priceId != f.loss.id &&
    Trace.ordered f.paid && f.paid.all (fun p => f.valuation.earlier p.time)

def balanceOf (f : File) (z : Report) := do
  let b ← still f
  if regular f z then
    return Answer.mk (balance (price f z) f.seen f.paid) (balance b f.seen f.paid)
  else none

theorem entries (f z a) : balanceOf f z=some a ↔
    ∃ b, still f=some b ∧ z.uncovered=0 ∧ f.priceId≠f.contract.duty.key ∧
      f.priceId≠f.loss.id ∧ Trace.Admissible f.paid ∧
      (∀ p ∈ f.paid, f.valuation.earlier p.time=true) ∧
      Answer.mk (balance (price f z) f.seen f.paid) (balance b f.seen f.paid)=a := by
  simp [balanceOf,regular,bind,Option.bind_eq_some,Trace.ordered_iff,List.all_eq_true,and_assoc]

theorem onePayment (f z a e) (h : balanceOf f z=some a) :
    ¬ (Qualifies (price f z) e ∧ Qualifies (newDuty f.incident f.loss) e) := by
  obtain ⟨_,_,_,_,m,_⟩ := (entries ..).mp h
  exact fun g => m (g.1.2.1.symm.trans g.2.2.1)

theorem remains (f z a) (h : balanceOf f z=some a) :
    ∃ p q, Received (price f z) f.seen f.paid p ∧
      Received (newDuty f.incident f.loss) f.seen f.paid q ∧
      a.difference.openAmount=z.additional-p ∧ a.more.openAmount=f.loss.units-q ∧
      a.difference.credited+a.more.credited+a.difference.openAmount+a.more.openAmount=
        z.additional+f.loss.units := by
  obtain ⟨b,m,_,_,_,_,_,rfl⟩ := (entries ..).mp h
  obtain ⟨_,_,_,_,_,rfl⟩ := (other ..).mp m
  refine ⟨_,_,(received_iff ..).mp rfl,(received_iff ..).mp rfl,rfl,rfl,?_⟩
  simp only [balance,settle,price,newDuty]
  omega

def joined (f : File) (r : Request) (a : Access) (qs : List Spot) (b : Option Elsewhere) :=
  (run r f.contract f.valuation f.valuation a qs b).filterMap fun z =>
    (balanceOf f z).map fun s => (z,s)
theorem unified (f r a qs b z s) : (z,s) ∈ joined f r a qs b ↔
    justified r f.contract f.valuation f.valuation a qs b z ∧ balanceOf f z=some s := by
  simp only [joined,Forfeit.mapped,Option.map_eq_some',Prod.mk.injEq,run_iff]
  constructor
  · rintro ⟨_,p,_,x,rfl,rfl⟩;exact ⟨p,x⟩
  · exact fun ⟨p,h⟩ => ⟨_,p,_,h,rfl,rfl⟩

theorem afterFull (f r a qs b z s) (h : (z,s) ∈ joined f r a qs b)
    (full : s.difference.openAmount=0)
    (no : volume (newDuty f.incident f.loss) f.seen f.paid=0) :
    s.difference.credited=z.additional ∧ s.more.openAmount=f.loss.units := by
  obtain ⟨_,p⟩ := (unified ..).mp h
  obtain ⟨x,y,_,m,_,e,_⟩ := remains _ _ _ p
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (entries ..).mp p
  have i := (received_iff ..).mpr m
  rw [no] at i
  simp only [balance,price,settle] at full e ⊢
  omega
end Dogma.Injury.Replace.Other
