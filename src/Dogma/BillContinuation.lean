import Dogma.InterestBill




set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Interest.Bonds.More
open Components

abbrev Events := List (Item Delivery)

structure State where
  day : Nat
  capital : Nat
  balance : Nat
  history : Events
  accrued : Nat := 0
  tendered : Nat := 0
  excess : Nat := 0
  deriving Repr, DecidableEq

structure Interval where
  last : Nat
  rate : Rate
  payments : Events := []
  deriving Repr, DecidableEq

def directed (p : Period) (e : Item Delivery) :=
  let b := p.file.c.bond
  e.deal != b.deal || (e.what.forKey != p.feeId &&
    (e.what.forKey != b.key || b.direct e))

def SameAccount (p : Period) (e : Item Delivery) :=
  let b := p.file.c.bond
  e.deal=b.deal → e.what.forKey≠p.feeId ∧ (e.what.forKey=b.key → Qualifies b e)

theorem directed_iff (p e) : directed p e=true ↔ SameAccount p e := by
  simp only [directed,SameAccount,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,direct_iff]
  by_cases a : e.deal=p.file.c.bond.deal <;>
    by_cases b : e.what.forKey=p.file.c.bond.key <;> simp [a,b]

def firstFile (p : Period) :=
  {p with file:={p.file with events:=p.file.events.filter fun e => e.deal==p.file.c.bond.deal}}

def initial (p : Period) (z : Pair) : State :=
  ⟨p.last,z.capital.units,z.charge.units,p.file.events,0,0,0⟩

def beginAt (p : Period) (curve : Schedule) : Option State := do
  let z ← issue (firstFile p) curve
  if Trace.ordered p.file.events &&
      p.file.events.all (fun e => decide (e.time.day≤p.last) && directed p e)
    then some (initial p z) else none

theorem start (p curve s) :
    beginAt p curve=some s ↔
    ∃ z, Due (firstFile p) curve z ∧ Trace.Admissible p.file.events ∧
      (∀ e∈p.file.events, e.time.day≤p.last ∧ SameAccount p e) ∧
      initial p z=s := by
  simp only [beginAt,bind,Option.bind_eq_some,←issue_iff,←Trace.ordered_iff,←directed_iff]
  cases issue (firstFile p) curve with
  | none => simp
  | some z =>
    simp only [Option.some.injEq,exists_eq_left']
    split <;> rename_i t <;>
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at t
    · exact ⟨fun k => ⟨t.1,t.2,Option.some.inj k⟩,fun k => congrArg some k.2.2⟩
    exact ⟨fun k => (by cases k),fun k => False.elim (t ⟨k.1,k.2.1⟩)⟩

def due (p : Period) (s : State) := two p s.capital s.balance
def account (p : Period) (s : State) (k : Interval) : File :=
  let r := p.file.c
  let q := {r.bond with units:=s.capital+s.balance}
  {p.file with c:={r with bond:=q},split:=⟨0,s.balance,s.capital,0,0,0⟩,events:=k.payments}

def model (p : Period) (s : State) :=
  {p.model with start:=Beginning.specified (s.day+1)}

def period (p : Period) (k : Interval) := {p.window with untilDay:=k.last+1}

def input (p : Period) (s : State) (k : Interval) :=
  decide (s.day<k.last) && Trace.ordered (s.history++k.payments) &&
    k.payments.all (fun e => decide (s.day<e.time.day ∧ e.time.day≤k.last) && directed p e)

def Input (p : Period) (s : State) (k : Interval) :=
  s.day<k.last ∧ Trace.Admissible (s.history++k.payments) ∧
  ∀ e∈k.payments, (s.day<e.time.day ∧ e.time.day≤k.last) ∧ SameAccount p e

theorem input_iff (p s k) : input p s k=true ↔ Input p s k := by
  simp [input,Input,directed_iff,Trace.ordered_iff,List.all_eq_true,and_assoc]

def received (p : Period) (s : State) (k : Interval) :=
  volume (account p s k).c.bond ⟨k.last,position k.payments⟩ k.payments

def append (s : State) (k : Interval) (x : Parts) (n paid : Nat) : State :=
  ⟨k.last,x.capital,x.charge+n,s.history++k.payments,s.accrued+n,
    s.tendered+paid,s.excess+(paid-(s.capital+s.balance))⟩

def close (p : Period) (curve : Schedule) (s : State) (k : Interval) : Option State := do
  if input p s k then
    let y := account p s k
    let x ← atClose p.model.order y k.last
    let a ← fee (model p s) y (period p k) k.rate curve
    let n ← (Scale.mk a p.divisor).exact 1
    some (append s k x n (received p s k))
  else none

def Closing (p : Period) (curve : Schedule) (s : State) (k : Interval) (u : State) :=
  Input p s k ∧ ∃ x a n,
    atClose p.model.order (account p s k) k.last=some x ∧
    Payable (model p s) (account p s k) (period p k) k.rate curve a ∧
    (0<p.divisor ∧ n*p.divisor=a) ∧
    append s k x n (received p s k)=u

theorem closes (p curve s k u) : close p curve s k=some u ↔ Closing p curve s k u := by
  unfold close Closing
  rw [←input_iff]
  split <;> rename_i h <;>
    simp [h,bind,Option.bind_eq_some,Scale.exact_iff,←fee_iff,and_assoc]

end Dogma.Interest.Bonds.More
