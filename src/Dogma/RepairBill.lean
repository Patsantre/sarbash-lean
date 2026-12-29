import Dogma.RepairAction



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Billing
open Exchange.Batch (Entries seen)

structure Order where
  rule : Rule
  c : Default
  j : Job
  scale : Scale
  opening : Item Commission

def legal (k : Order) (t : Moment) := opened k.rule k.c k.j k.scale k.opening t
def finished (k : Order) (m : When) (a : Item Completion) (t : Moment) :=
  completed k.rule m k.c k.j k.scale k.opening a t

structure Invoice where
  job : Key
  key : Key
  charged : Person
  supplier : Person
  item : Subject
  materials : Bool
  currency : Key
  amount : Nat
  binding : Bool
  causal : Bool
  deriving Repr,DecidableEq

structure Cost where
  invoice : Item Invoice
  necessity : Nat
  saving : Nat
  claim : Key
  payments : Entries
  deriving Repr,DecidableEq

def owed (v : Item Invoice) : Bond :=
  let b := v.what
  ⟨b.key,v.deal,b.job,.agreement,b.charged,b.supplier,.doAct,.money b.currency,b.amount⟩

def rightBill (k : Order) (v : Item Invoice) (t : Moment) :=
  let b := v.what
  let j := k.j
  v.uid != k.opening.uid && v.deal==k.opening.deal && k.opening.time.earlier v.time &&
    v.time.through t && b.job==j.key && b.key != j.key && b.charged==j.orderedBy &&
    b.supplier != j.orderedBy && b.supplier != k.c.q.debt.debtor &&
    b.item==j.item && b.currency==j.currency && decide (0<b.amount) &&
    b.binding && b.causal &&
    match j.way with
    | .hire p => b.supplier==p && !b.materials && b.amount==j.amount
    | .self => b.materials

def Liable (k : Order) (v : Item Invoice) (t : Moment) :=
  let b := v.what
  let j := k.j
  v.uid≠k.opening.uid ∧ v.deal=k.opening.deal ∧ k.opening.time.earlier v.time=true ∧
    v.time.through t=true ∧ b.job=j.key ∧ b.key≠j.key ∧ b.charged=j.orderedBy ∧
    b.supplier≠j.orderedBy ∧ b.supplier≠k.c.q.debt.debtor ∧
    b.item=j.item ∧ b.currency=j.currency ∧ 0<b.amount ∧ b.binding=true ∧ b.causal=true ∧
    ((∃ p,j.way=.hire p ∧ b.supplier=p ∧ b.materials=false ∧ b.amount=j.amount) ∨
     (j.way=.self ∧ b.materials=true))

theorem party (k v t) : rightBill k v t=true ↔ Liable k v t := by
  cases a : k.j.way <;> simp [rightBill,Liable,a,and_assoc]

def ids (k : Order) (w : Cost) :=
  [w.claim,k.c.q.debt.key,k.j.key,w.invoice.what.key]

def present (w : Cost) (t : Moment) := seen w.payments t
def used (w : Cost) (t : Moment) := volume (owed w.invoice) t (present w t)
def sound (k : Order) (w : Cost) (t : Moment) :=
  let xs := present w t
  legal k t && rightBill k w.invoice t && EventKeys.distinct (ids k w) &&
  EventKeys.disjoint [w.invoice] (prior k.c t) &&
  EventKeys.disjoint xs (prior k.c t) && Trace.ordered xs &&
  (xs.all fun e => e.uid != w.invoice.uid && e.uid != k.opening.uid &&
    w.invoice.time.earlier e.time && (owed w.invoice).direct e) &&
  decide (used w t≤w.invoice.what.amount)

def Sound (k : Order) (w : Cost) (t : Moment) :=
  let xs := present w t
  Open k.rule k.c k.j k.scale k.opening t ∧ Liable k w.invoice t ∧
  EventKeys.Unique (ids k w) ∧
  (∀ e∈prior k.c t,w.invoice.uid≠e.uid) ∧
  (∀ p∈xs,∀ e∈prior k.c t,p.uid≠e.uid) ∧
  Trace.Admissible xs ∧
  (∀ e∈xs,e.uid≠w.invoice.uid ∧ e.uid≠k.opening.uid ∧
    w.invoice.time.earlier e.time=true ∧ Qualifies (owed w.invoice) e) ∧
  used w t≤w.invoice.what.amount

theorem sound_iff (k w t) : sound k w t=true ↔ Sound k w t := by
  simp [sound,Sound,legal,signature,party,EventKeys.distinct_iff,EventKeys.disjoint_iff,
    Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

inductive View where | binding | spent
  deriving Repr,DecidableEq

def base (v : View) (w : Cost) (t : Moment) :=
  if v=.binding then w.invoice.what.amount else used w t

def net (v : View) (w : Cost) (t : Moment) :=
  min (base v w t) w.necessity - w.saving

def amount (v : View) (k : Order) (w : Cost) (t : Moment) :=
  if sound k w t then some (net v w t) else none

theorem cost (v k w t n) : amount v k w t=some n ↔
    Sound k w t ∧ min (base v w t) w.necessity - w.saving=n := by
  cases e : sound k w t <;> simp [amount,←sound_iff,e,net]

theorem fork (k w t n p) (a : amount .binding k w t=some n)
    (b : amount .spent k w t=some p) :
    p≤n ∧ p≤used w t ∧ n≤w.invoice.what.amount ∧ n≤w.necessity ∧
      (p<n ↔ used w t<min w.invoice.what.amount w.necessity ∧
        w.saving<min w.invoice.what.amount w.necessity) := by
  obtain ⟨⟨_,_,_,_,_,_,_,q⟩,r⟩ := (cost ..).mp a
  have m := ((cost ..).mp b).2
  simp [base] at m r;omega

def outlay (v : View) (k : Order) (w : Cost) (t : Moment) : Outlay :=
  ⟨w.claim,k.j.key,k.j.orderedBy,if v=.binding then w.invoice.time else t,
    base v w t,w.necessity,w.saving⟩

theorem linked (v k w t n) (a : amount v k w t=some n) :
    expense (proposal k.rule k.c k.j k.scale) (outlay v k w t) t=n := by
  obtain ⟨⟨⟨_,_,start,tim,_⟩,⟨_,_,d,u,_⟩,_⟩,e⟩ := (cost ..).mp a
  have x : k.j.start.through w.invoice.time=true := by
    rw [start] at d; simp [Moment.before_iff,Moment.through_iff] at d ⊢;omega
  rw [start] at tim
  cases v <;> simp [expense,proposal,outlay,Moment.inside,x,u,tim,
    show t.through t=true from (Moment.through_iff ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩),
    Nat.min_comm w.necessity] <;> exact e
end Dogma.Redress.Replacement.Repair.Billing
