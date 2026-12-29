import Dogma.CessionBank
import Dogma.CessionDates
set_option autoImplicit false
namespace Dogma.Cession.Bank


structure Charge where
  posting : Key
  move : Move
  customer : Person
  unit : Key
  charged : Nat
  usual : Nat
  caused : Bool
  necessary : Bool
  deriving Repr, DecidableEq

def fee (p : Posting) (a : Charge) : Item Cost.Entry :=
  ⟨p.id,a.move.deal,p.booked,.fee a.move a.customer a.unit a.charged a.usual a.necessary a.caused⟩

def matchesFee (x : Placement) (p : Posting) (a : Charge) :=
  a.posting==p.id && a.move==x.m && a.customer==x.m.debtor && a.unit==x.unit

def costs (x : Placement) (p : Posting) (a : Charge) (t : Moment) (v : Cost.Reading) :=
  if matchesFee x p a then Cost.review v .item (source x) t [fee p a] else none

theorem cost_iff (x p a t v z) : costs x p a t v=some z ↔
    a.posting=p.id ∧ a.move=x.m ∧ a.customer=x.m.debtor ∧ a.unit=x.unit ∧
    Cost.review v .item (source x) t [fee p a]=some z := by
  by_cases h : matchesFee x p a=true
  · have y := h; simp [matchesFee] at y
    obtain ⟨⟨⟨r,s⟩,d⟩,u⟩ := y
    simp [costs,h,r,s,d,u]
  · have k : ¬(a.posting=p.id ∧ a.move=x.m ∧ a.customer=x.m.debtor ∧ a.unit=x.unit) := by
      simpa [matchesFee,and_assoc] using h
    rw [costs,if_neg h]
    constructor
    · intro g; contradiction
    · intro z; exact (k ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩).elim

def eligible (a : Charge) (v : Cost.Reading) :=
  a.caused && (v==.proposal || a.necessary)

theorem extra (x p a t v z) (h : costs x p a t v=some z)
    (d : x.m.date.through p.booked=true) (e : p.booked.through t=true) :
    z.openSum=(if eligible a v then a.charged-a.usual else 0) ∧
    z.move=x.m ∧ z.unit=x.unit := by
  obtain ⟨_,r,s,u,q⟩ := (cost_iff ..).mp h
  unfold Cost.review at q
  split at q
  · have k : Cost.cost v (source x) (fee p a) a.move a.customer a.unit a.necessary a.caused=eligible a v := by
      simp [Cost.cost,source,fee,stage,r,s,u,d,eligible]
    simp only [Cost.totals,e,List.filter_cons,fee,List.filter_nil,List.foldl,Cost.add] at q
    unfold fee at k
    rw [k] at q
    cases i : eligible a v <;> simp [i,Cost.actual,Cost.principal,Cost.pay,source,stage] at q <;>
      subst z <;> simp
  contradiction

def ledger (x : Placement) (s : Share) : Mail.State :=
  {first:=x.m.old,current:=s.acquired,history:=[x.m]}

structure Report where
  prior : Nat
  intended : Option Person
  postedTo : Person
  waitForProof : Bool
  statement : Option Mail.ReceiptLine
  expense : Option Cost.Balance
  deriving Repr, DecidableEq

def report (x : Placement) (i : Instruction) (p : Posting) (t : Moment) (a : Charge)
    (v : Cost.Reading) (b : Mail.Box) (s : Share) (e : Item Delivery) : Report :=
  ⟨s.prior.b.units, owner x i.number, e.what.recipient, Mail.wait b e.time x.m,
    if Mail.unresolved b e.time [x.m] (p.number==x.current) then none else some (Mail.entry b (ledger x s) e),
    costs x p a t v⟩



def examine (x : Placement) (i : Instruction) (p : Posting) (t : Moment)
    (a : Charge) (v : Cost.Reading) (b : Mail.Box) : Option Report := do
  let s ← place x t
  let e ← credit x i p t
  return report x i p t a v b s e

theorem examine_iff (x i p t a v b z) : examine x i p t a v b=some z ↔
    ∃ s e, place x t=some s ∧ credit x i p t=some e ∧
      z=report x i p t a v b s e := by
  simp only [examine,bind,pure,Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨s,k,e,q,rfl⟩; exact ⟨s,e,k,q,rfl⟩
  · rintro ⟨s,e,k,q,rfl⟩; exact ⟨s,k,e,q,rfl⟩

theorem principals (x i p t a v b z y) (h : examine x i p t a v b=some z)
    (f : z.statement=some y) :
    z.prior+y.credited+y.balance=x.r.b.units ∧ y.credited+y.balance=x.bargain.quantity ∧
    y.credited+y.unapplied=p.amount ∧ y.actualHolder=x.m.next ∧
    y.event.what.recipient=z.postedTo ∧ owner x p.number=some z.postedTo := by
  obtain ⟨s,e,k,w,rfl⟩ := (examine_iff ..).mp h
  obtain ⟨m,n,g,_⟩ := parts _ _ _ k
  obtain ⟨_,q,l,rfl⟩ := (credited_iff ..).mp w
  simp only [report] at f
  split at f
  · contradiction
  obtain ⟨c,_,u,_,_,_,r,d⟩ := (Mail.receiptLine_iff ..).mp (Option.some.inj f)
  simp only [ledger] at u d
  simp only [report]
  refine ⟨by omega,by omega,r,u.trans g,?_,l⟩
  rw [c]

end Dogma.Cession.Bank
