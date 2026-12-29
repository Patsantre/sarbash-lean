import Dogma.EstimateBothCash




set_option autoImplicit false
namespace Dogma.Guarantee.EstimateBoth



structure Statement where
  owner : Person
  currency : Key
  asOf : Moment
  free : Nat
  deriving DecidableEq, Repr

structure Sheets where
  principal : Statement
  activity : Key
  incumbent : Statement
  candidate : Option Statement



structure Prior where
  debt : Bond
  receipt : Item Dogma.Delivery
  seen : Moment

structure DatedBill where
  prior : Prior
  due : Moment

structure LaterDemand where
  prior : Prior
  security : Undertaking
  instruction : Order
  demand : Item Guarantee.Demand

structure History where
  bills : List DatedBill
  demands : List LaterDemand

def observed (p : Plan) (t : Moment) (a : Prior) :=
  a.debt.key != p.base.debt.key && a.debt.deal != p.base.debt.deal &&
    a.debt.debtor != a.debt.creditor && a.debt.object==.money p.base.currency &&
    a.debt.direct a.receipt && a.receipt.what.units==a.debt.units &&
    a.receipt.time.through a.seen && a.seen.through t

def Observed (p : Plan) (t : Moment) (a : Prior) :=
  a.debt.key≠p.base.debt.key ∧ a.debt.deal≠p.base.debt.deal ∧
    a.debt.debtor≠a.debt.creditor ∧ a.debt.object=.money p.base.currency ∧
    Qualifies a.debt a.receipt ∧ a.receipt.what.units=a.debt.units ∧
    a.receipt.time.through a.seen=true ∧ a.seen.through t=true

theorem observed_iff (p t a) : observed p t a=true ↔ Observed p t a := by
  simp [observed,Observed,direct_iff,and_assoc]



def late (p : Plan) (t : Moment) (own : Bool) (a : DatedBill) :=
  observed p t a.prior && a.prior.debt.debtor==p.parties.principal &&
    (a.prior.debt.creditor==p.parties.guarantor)==own && a.due.earlier a.prior.receipt.time

def Delay (p : Plan) (h : History) (t : Moment) (own : Bool) :=
  ∃ a ∈ h.bills, Observed p t a.prior ∧ a.prior.debt.debtor=p.parties.principal ∧
    (a.prior.debt.creditor=p.parties.guarantor ↔ own=true) ∧
    a.due.earlier a.prior.receipt.time=true

theorem delay_iff (p h t own) : (History.bills h).any (late p t own) = true ↔
    Delay p h t own := by
  cases own <;> simp [Delay,late,List.any_eq_true,observed_iff,and_assoc]




def repeated (p : Plan) (t : Moment) (b : Person) (a : LaterDemand) :=
  let g := a.security
  let d := a.demand
  observed p t a.prior && a.prior.debt.creditor==b &&
    issue .applicant g a.prior.debt a.instruction && g.id != (End.Accord.text p.base.x).id &&
    g.object==.money p.base.currency && g.quantity==.fixed a.prior.debt.units &&
    g.issued.through a.prior.receipt.time && a.prior.receipt.uid != d.uid &&
    d.deal==g.id && called g d.what && decide (d.what.amount≤a.prior.debt.units) &&
    a.prior.receipt.time.earlier d.time && d.time.through a.prior.seen &&
    decide (d.time.day≤g.last)

def Signal (p : Plan) (h : History) (t : Moment) (b : Person) :=
  ∃ a ∈ h.demands, Observed p t a.prior ∧ a.prior.debt.creditor=b ∧
    issue .applicant a.security a.prior.debt a.instruction=true ∧
    a.security.id≠(End.Accord.text p.base.x).id ∧ a.security.object=.money p.base.currency ∧
    a.security.quantity=.fixed a.prior.debt.units ∧
    a.security.issued.through a.prior.receipt.time=true ∧ a.prior.receipt.uid≠a.demand.uid ∧
    a.demand.deal=a.security.id ∧ called a.security a.demand.what=true ∧
    a.demand.what.amount≤a.prior.debt.units ∧ a.prior.receipt.time.earlier a.demand.time=true ∧
    a.demand.time.through a.prior.seen=true ∧ a.demand.time.day≤a.security.last

def warning (p : Plan) (h : History) (t : Moment) (b : Person) :=
  h.demands.any (repeated p t b)

theorem signal_iff (p h t b) : warning p h t b=true ↔ Signal p h t b := by
  simp [Signal,warning,repeated,List.any_eq_true,observed_iff,and_assoc]

theorem signalSource (p h t b) (s : warning p h t b=true) :
    ∃ a ∈ h.demands, a.prior.receipt.what.recipient=b ∧
      a.prior.receipt.what.units=a.prior.debt.units ∧
      a.demand.what.byWhom=b ∧ a.demand.what.toWhom=a.security.parties.guarantor ∧
      0<a.demand.what.amount ∧ a.prior.receipt.time.earlier a.demand.time=true ∧
      a.demand.time.through a.prior.seen=true ∧ a.prior.seen.through t=true := by
  obtain ⟨a,m,k,w,i,_,_,_,_,_,_,call,_,l,r,_⟩ := (signal_iff ..).mp s
  obtain ⟨_,_,_,_,⟨_,_,q,_⟩,v,_,u⟩ := k
  obtain ⟨_,_,_,_,_,_,_,_,x,_⟩ := (links ..).mp i
  obtain ⟨_,y,z,_,_,n⟩ := (called_iff ..).mp call
  exact ⟨a,m,q.2.1.symm.trans w,v,y.trans (x.symm.trans w),z,n,l,r,u⟩

theorem unseen (p h t b a) (later : a.prior.seen.through t=false) :
    warning p {h with demands:=a::h.demands} t b=warning p h t b := by
  simp [warning,repeated,observed,later]

def fits (p : Plan) (t : Moment) (who : Person) (s : Statement) :=
  s.owner==who && s.currency==p.base.currency && s.asOf==t

def Fits (p : Plan) (t : Moment) (who : Person) (s : Statement) :=
  s.owner=who ∧ s.currency=p.base.currency ∧ s.asOf=t

theorem fits_iff (p t who s) : fits p t who s=true ↔ Fits p t who s := by
  simp [fits,Fits,and_assoc]


def supplied (p : Plan) (t : Moment) (s : Sheets) :=
  fits p t p.parties.principal s.principal && fits p t p.parties.named s.incumbent &&
    (!p.identified.through t || s.candidate.any (fits p t p.next))

def Supplied (p : Plan) (t : Moment) (s : Sheets) :=
  Fits p t p.parties.principal s.principal ∧ Fits p t p.parties.named s.incumbent ∧
    (p.identified.through t=true → ∃ b, s.candidate=some b ∧ Fits p t p.next b)

theorem supplied_iff (p t s) : supplied p t s=true ↔ Supplied p t s := by
  cases a : s.candidate <;> cases i : p.identified.through t <;>
    simp [supplied,Supplied,fits_iff,a,i,Option.any,and_assoc]

end Dogma.Guarantee.EstimateBoth
