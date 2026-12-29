import Dogma.AlertTests
import Dogma.PilotControls
set_option autoImplicit false
namespace Dogma.Personal.Parts

structure Bill where
  due : Nat
  booked : Nat
  excess : Nat
  repeated : Nat
  extra : Nat
  deriving Repr, DecidableEq

def post (face d p : Nat) : Bill :=
  let left := face-d
  let more := p-left
  ⟨left-p,min p left,more,min d more,more-d⟩

theorem amounts (face d p : Nat) (z : Bill) (within : d≤face) :
    post face d p=z ↔
      d+z.booked+z.due=face ∧ z.booked+z.excess=p ∧
      (z.due=0 ∨ z.excess=0) ∧ z.repeated+z.extra=z.excess ∧ z.repeated≤d ∧
      (z.repeated=d ∨ z.extra=0) := by
  cases z;simp [post];omega
theorem alternative (face d p : Nat) (h : d≤face) :
    (post face d p).extra=p-face ∧
    (post face d p).repeated=(p-(face-d))-(p-face) := by
  simp [post];omega
theorem entitlement (face d p : Nat) (h : d≤face) :
    0<(post face d p).repeated ↔ 0<d ∧ face<d+p := by
  simp [post];omega

def annotate (face d p : Nat) (warned : Bool) :=
  let z := post face d p
  [z.booked,z.excess,z.repeated,if warned then 0 else z.repeated,
   if warned && 0<z.repeated then 1 else 0,z.due]
theorem comparison (d p : Nat) (w : Bool) :
    (annotate 290 d p w).getD 3 0=Pilot.old112 d p w := by
  cases w <;> rfl

def concurrent (i : Instrument) (b : Bond) (a : Item Delivery) (cut : Moment)
    (ready : Bool) :=
  let credited := if b.direct a && a.time.through cut then min b.units a.what.units else 0
  let left := b.units-credited
  let bound := i.totalPaymentLimit.getD b.units
  let face := if ready && i.selects b.key b.debtor b.creditor then min bound left else 0
  (left,face,decide (0<credited ∧ left=0))

theorem instant (i : Instrument) (b : Bond) (a : Item Delivery) (t : Moment) (r : Bool)
    (h : 0<b.units) :
    concurrent i b a t r=(0,0,true) ↔
      b.direct a=true ∧ a.time.through t=true ∧ b.units≤a.what.units := by
  cases k : b.direct a <;> cases q : a.time.through t <;>
    simp [concurrent,k,q,h]
  all_goals (repeat' split) <;> (try simp_all) <;> omega

inductive Allocation where | uncoveredFirst | coveredFirst
  deriving Repr, DecidableEq
structure State where
  debt : Nat
  secured : Nat
  cash : Nat
  deriving Repr, DecidableEq

def next (r : Allocation) (byD : Bool) (z : State) (x : Nat) : State :=
  let left := z.debt-x
  let live := if r=.coveredFirst then z.secured-x else min left z.secured
  ⟨left,live,z.cash+if byD then z.secured-live else 0⟩

theorem accounted (r : Allocation) (w : Bool) (s : State) (x : Nat) (h : s.secured≤s.debt) :
    (next r w s x).secured ≤ (next r w s x).debt ∧
    (next r w s x).secured+(next r w s x).cash≤s.secured+s.cash ∧
    (w=true → (next r w s x).secured+(next r w s x).cash=s.secured+s.cash) := by
  cases r <;> cases w <;> simp [next] <;> omega

def mixed (v : Allocation) :=
  next .uncoveredFirst true (next v false (next .uncoveredFirst true ⟨3,2,0⟩ 1) 1) 1
def whoFirst (dFirst : Bool) :=
  next .uncoveredFirst (!dFirst) (next .uncoveredFirst dFirst ⟨2,2,0⟩ 1) 1

def item (n : Nat) : Item Delivery := ⟨4,11,⟨2,3⟩,⟨7,0,1,.money 1,n⟩⟩
theorem trials :
    post 290 80 310=⟨0,210,100,80,20⟩ ∧ post 290 290 310=⟨0,0,310,290,20⟩ ∧
    post 290 0 310=⟨0,290,20,0,20⟩ ∧
    concurrent bank old.debt (item 70) ⟨2,2⟩ true=(70,70,false) ∧
    concurrent bank old.debt (item 70) ⟨2,3⟩ true=(0,0,true) ∧
    concurrent bank old.debt (item 69) ⟨2,3⟩ true=(1,1,false) ∧
    concurrent bank old.debt {item 70 with what:=⟨8,0,1,.money 1,70⟩} ⟨2,3⟩ true=(70,70,false) ∧
    mixed .uncoveredFirst=⟨0,0,1⟩ ∧ mixed .coveredFirst=⟨0,0,1⟩ ∧
    whoFirst true=whoFirst false ∧ (whoFirst true).cash=1 := by
  repeat' first | apply And.intro | decide
end Dogma.Personal.Parts
