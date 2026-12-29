import Dogma.GainReturn
import Dogma.EventKeys



set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.One.GainReturn.Movement

structure Posting where
  wire : Item Delivery
  holder : Person
  currency : Key
  was : Nat
  now : Nat
  deriving Repr, DecidableEq

structure Pair where
  debit : Posting
  credit : Posting
  deriving Repr, DecidableEq

def sound (p : Pair) :=
  let d := p.debit
  let c := p.credit
  let e := d.wire.what
  d.wire==c.wire && d.holder != c.holder && d.holder==e.giver &&
    c.holder==e.recipient && d.currency==c.currency && e.object==.money d.currency &&
    decide (0<e.units) && d.was==d.now+e.units && c.now==c.was+e.units

def Actual (p : Pair) :=
  let d := p.debit
  let c := p.credit
  let e := d.wire.what
  d.wire=c.wire ∧ d.holder≠c.holder ∧ d.holder=e.giver ∧ c.holder=e.recipient ∧
    d.currency=c.currency ∧ e.object=.money d.currency ∧
    0<e.units ∧ d.was=d.now+e.units ∧ c.now=c.was+e.units

theorem actual (p) : sound p=true ↔ Actual p := by
  simp [sound,Actual,and_assoc]

def decrease (p : Pair) := p.debit.was-p.debit.now
def increase (p : Pair) := p.credit.now-p.credit.was

theorem mirrored (p) (h : Actual p) :
    decrease p=p.debit.wire.what.units ∧ increase p=p.credit.wire.what.units ∧
    decrease p=increase p ∧ 0<decrease p ∧
    p.debit.was+p.credit.was=p.debit.now+p.credit.now := by
  obtain ⟨w,_,_,_,_,_,k,a,b⟩ := h
  rw [←w]
  unfold decrease increase
  omega




structure Inventory where
  date : Moment
  complete : Evidence
  rights : List Bond
  deriving Repr, DecidableEq

def adverse (p : Pair) (b : Bond) :=
  b.creditor==p.credit.holder && b.debtor==p.debit.holder && decide (0<b.units)

def noneOwed (p : Pair) (j : Inventory) :=
  j.date==p.debit.wire.time && j.complete==.yes && !(j.rights.any (adverse p))

def Absent (p : Pair) (j : Inventory) :=
  j.date=p.debit.wire.time ∧ j.complete=.yes ∧
  ∀ b∈j.rights, b.creditor=p.credit.holder → b.debtor=p.debit.holder → b.units=0

theorem absence (p j) : noneOwed p j=true ↔ Absent p j := by
  simp only [noneOwed,Absent,Bool.and_eq_true,beq_iff_eq,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have eq (x : Bool) : (!x)=true ↔ ¬x=true := by cases x <;> simp
  rw [eq,List.any_eq_true]
  simp [adverse]


def entry (p : Pair) (law : Option Nat) : Item Entry :=
  let e := p.debit.wire
  ⟨e.uid,e.deal,e.time,⟨p.debit.holder,p.credit.holder,p.debit.currency,increase p,
    decide (decrease p=increase p ∧ 0<decrease p),law⟩⟩

def returned (p : Pair) (n : Nat) : Bond :=
  ⟨p.debit.wire.uid,p.debit.wire.deal,p.debit.wire.uid,.enrichment,
   p.credit.holder,p.debit.holder,.doAct,.money p.debit.currency,n⟩

theorem full (p k b) (h : Actual p) :
    Gain.recover (fact (entry p (some k)) k)=some b ↔
      ∃ n, 0<n ∧ k+n=decrease p ∧ b=returned p n := by
  have s := mirrored p h
  rw [Gain.recover_iff]
  simp [Gain.Unjust,fact,entry,returned,h.2.1,←s.2.2.1,s.2.2.2.1]

theorem mistaken (p j) (h : Actual p) (q : Absent p j) :
    Gain.recover (fact (entry p (some 0)) 0)=some (returned p (decrease p)) ∧
    (∀ b∈j.rights, b.creditor=p.credit.holder → b.debtor=p.debit.holder → b.units=0) ∧
    (returned p (decrease p)).units=p.debit.wire.what.units := by
  have s := mirrored p h
  exact ⟨(full _ _ _ h).mpr ⟨_,s.2.2.2.1,Nat.zero_add _,rfl⟩,q.2.2,s.1⟩

end Dogma.One.GainReturn.Movement
